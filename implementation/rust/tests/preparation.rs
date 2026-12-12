use falcon_scalar::preparation::{expanded_key_size, prepare_key_q64, prepare_key_q64_into, ExpandWorkspace};
use sha3::{Shake256, digest::{ExtendableOutput, Update, XofReader}};
use std::{fs, path::Path};

#[test]
fn native_q64_matches_independent_product_rounded_payloads() {
    // SHAKE256 over the eight expanded keys of the C library in fixture order
    // (the expanded-keys lines of c/test/expected-direct.txt).
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../keys");
    for (n, expected) in [
        (512, "4745f65dbe04918563ba417ddac96322ee9a491f972d41d0c0e023c364665530"),
        (1024, "51e09ddee63b073f557522ba8e8bde65af408de080ff70818e50d9f56158a37a"),
    ] {
        let mut transcript = Shake256::default();
        for i in 0..8 {
            let dir = fixtures.join(format!("case_{n}_{i:02}"));
            let raw = fs::read(dir.join(format!("key_{n}.bin"))).unwrap();
            let payload = prepare_key_q64(&raw).unwrap();
            transcript.update(&payload);
        }
        let mut digest = [0; 32];
        transcript.finalize_xof().read(&mut digest);
        let actual = digest.iter().map(|b| format!("{b:02x}")).collect::<String>();
        assert_eq!(actual, expected, "{n}");
    }
}

#[test]
fn caller_workspace_gives_the_same_keys_and_ignores_earlier_contents() {
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("../keys");
    for (n, logn) in [(512usize, 9usize), (1024, 10)] {
        let size = expanded_key_size(logn).unwrap();
        let keys: Vec<Vec<u8>> = (0..8)
            .map(|i| fs::read(fixtures.join(format!("case_{n}_{i:02}/key_{n}.bin"))).unwrap())
            .collect();
        let expected: Vec<Vec<u8>> = keys.iter().map(|k| prepare_key_q64(k).unwrap()).collect();
        // A key whose determinant check fails after f, g, F and part of the
        // expanded key have been written.
        let mut broken = keys[0].clone();
        let field = n * if n == 512 { 6 } else { 5 } / 8;
        broken[1 + 2 * field + 1] ^= 1;
        let mut work = ExpandWorkspace::new(logn).unwrap();
        let mut out = vec![0xAAu8; size + 16];
        for &i in [0usize, 1, 2, 3, 4, 5, 6, 7, 7, 6, 5, 4, 3, 2, 1, 0].iter() {
            assert!(!prepare_key_q64_into(&broken, &mut out, &mut work));
            assert!(out[..size].iter().all(|&b| b == 0), "failed expansion clears the key bytes");
            out[..size].fill(0x55);
            assert!(prepare_key_q64_into(&keys[i], &mut out, &mut work), "{n} {i}");
            assert_eq!(out[..size], expected[i][..], "{n} {i}");
            assert!(out[size..].iter().all(|&b| b == 0xAA), "bytes beyond the key are not written");
        }
        // Rejected arguments leave the output unchanged.
        let before = out.clone();
        assert!(!prepare_key_q64_into(&keys[0], &mut out[..size - 1], &mut work));
        let mut other = ExpandWorkspace::new(19 - logn).unwrap();
        assert!(!prepare_key_q64_into(&keys[0], &mut out, &mut other));
        assert!(!prepare_key_q64_into(&keys[0][..5], &mut out, &mut work));
        assert_eq!(out, before);
    }
}

#[test]
fn altered_and_short_keys() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../keys/case_512_00");
    let mut raw = fs::read(dir.join("key_512.bin")).unwrap();
    assert!(prepare_key_q64(&raw[..5]).is_none());
    // F = 0 gives G = 0, which passes the range checks but not fG - gF = q.
    let mut zero_f = raw.clone();
    zero_f[1 + 768..1 + 768 + 512].fill(0);
    assert!(prepare_key_q64(&zero_f).is_none());
    // The stored hash of the public key is copied without being recomputed,
    // as in the C library.
    let mut hash = raw.clone();
    let last = hash.len() - 1;
    hash[last] ^= 0x10;
    let expanded = prepare_key_q64(&hash).unwrap();
    assert_eq!(&expanded[expanded.len() - 104..expanded.len() - 40], &hash[hash.len() - 64..]);
    // A flipped bit of F changes G = F g/f mod q; the key fails the G range or
    // the determinant check.
    raw[1 + 768 + 1] ^= 1;
    assert!(prepare_key_q64(&raw).is_none());
    // Constant f and g are rejected by the norm bound or as non-invertible f.
    for byte in [0, 0x55, 0x99, 0xff] {
        raw[1..1 + 768].fill(byte);
        assert!(prepare_key_q64(&raw).is_none());
    }
}
