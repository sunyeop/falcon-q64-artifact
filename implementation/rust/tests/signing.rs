use falcon_scalar::{
    preparation::prepare_key_q64,
    signing::{signature_len, SignWorkspace, SigningKey},
    Degree,
};
use sha3::{
    digest::{ExtendableOutput, Update, XofReader},
    Shake256,
};
use std::{fs, path::Path};

fn expanded_fixture(n: usize) -> Vec<u8> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("../keys/case_{n}_00/key_{n}.bin"));
    prepare_key_q64(&fs::read(path).unwrap()).unwrap()
}

#[test]
fn prepared_key_parser_checks_header_length_and_entry_bounds() {
    for (n, degree) in [(512, Degree::N512), (1024, Degree::N1024)] {
        let key = expanded_fixture(n);
        let parses = |bytes: &[u8]| SigningKey::from_prepared(bytes).is_some();
        assert!(parses(&key));
        assert!(!parses(&[]));
        assert!(!parses(&key[..key.len() - 1]));
        let mut longer = key.clone();
        longer.push(0);
        assert!(!parses(&longer));
        for header in [key[0] ^ 0x10, 0x78, 0x7b] {
            let mut altered = key.clone();
            altered[0] = header;
            assert!(!parses(&altered));
        }

        // The first leaf follows the header, h, f, F and n ten-byte root cells.
        let first_leaf = 1 + 4 * n + 10 * n;
        let (lo, hi) = degree.isigma_bounds();
        for i in [0, n - 1] {
            for h in [0u16, 1, 12289, 12290] {
                let mut altered = key.clone();
                let at = 1 + 2 * i;
                altered[at..at + 2].copy_from_slice(&h.to_le_bytes());
                assert_eq!(parses(&altered), (1..=12289).contains(&h), "n={n} h[{i}]={h}");
            }
            for v in [lo - 1, lo, hi, hi + 1] {
                let mut altered = key.clone();
                let at = first_leaf + 8 * i;
                altered[at..at + 8].copy_from_slice(&v.to_le_bytes());
                assert_eq!(parses(&altered), (lo..=hi).contains(&v), "n={n} leaf[{i}]={v}");
            }
        }
    }
}

#[test]
fn signing_respects_context_and_output_limits_with_a_reused_workspace() {
    for logn in [9, 10] {
        let expanded = expanded_fixture(1 << logn);
        let key = SigningKey::from_prepared(&expanded).unwrap();
        let mut work = SignWorkspace::new(logn).unwrap();
        let len = signature_len(logn).unwrap();
        for ctx_len in [0, 1, 255, 256] {
            let ctx = vec![2; ctx_len];
            for msg_len in [0, 135, 136, 137] {
                let msg = vec![4; msg_len];
                let seed = std::array::from_fn(|j| (j + ctx_len + msg_len) as u8);
                let mut out = vec![0xa5; len + 8];
                let written = key.sign_into(&ctx, &msg, &seed, &mut out, &mut work);
                if ctx_len == 256 {
                    assert_eq!(written, None);
                    assert!(out.iter().all(|&b| b == 0xa5));
                } else {
                    assert_eq!(written, Some(len));
                    assert_eq!(&out[..len], key.sign(&ctx, &msg, &seed).unwrap());
                    assert_eq!(out[len..], [0xa5; 8]);
                }
            }
        }
    }
}

#[test]
fn signatures_match_c_selftest_digests() {
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("../keys");
    #[cfg(not(feature = "independent80"))]
    let expected = include_str!("../../c/test/expected-direct.txt");
    #[cfg(feature = "independent80")]
    let expected = include_str!("../../c/test/expected-independent80.txt");
    for logn in [9usize, 10] {
        let n = 1usize << logn;
        let mut transcript = Shake256::default();
        for index in 0..8 {
            let raw = fs::read(fixtures.join(format!("case_{n}_{index:02}/key_{n}.bin"))).unwrap();
            let expanded = prepare_key_q64(&raw).unwrap();
            let key = SigningKey::from_prepared(&expanded).unwrap();
            // Match the inputs and signature order in c/test/selftest.c.
            for round in 0..4 {
                let msg: [u8; 8] = std::array::from_fn(|j| (31 * round + 7 * index + j) as u8);
                let entropy = std::array::from_fn(|j| {
                    (67 * round + 17 * index + 103 * j + logn + 1) as u8
                });
                let sig = key.sign(&[], &msg, &entropy).unwrap();
                transcript.update(&sig);
            }
        }
        let mut digest = [0; 32];
        transcript.finalize_xof().read(&mut digest);
        let hex = digest.iter().map(|b| format!("{b:02x}")).collect::<String>();
        let actual = format!("signatures {n} {hex}");
        assert!(
            expected.lines().any(|line| line.split_whitespace().eq(actual.split_whitespace())),
            "unexpected signature digest for Falcon-{n}: {hex}"
        );
    }
}
