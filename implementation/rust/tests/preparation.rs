use falcon_scalar::preparation::{expanded_key_size, prepare_key_q64, prepare_key_q64_into, ExpandWorkspace};
use sha3::{Shake256, digest::{ExtendableOutput, Update, XofReader}};
use std::{fs, path::Path};

#[test]
fn expanded_keys_match_c_selftest_digests() {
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
        // Alter F so expansion fails after writing part of the key.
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
fn expansion_rejects_short_keys_and_altered_polynomials() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../keys/case_512_00");
    let raw = fs::read(dir.join("key_512.bin")).unwrap();
    assert!(prepare_key_q64(&raw[..5]).is_none());
    let big_f_start = 1 + 2 * (512 * 6 / 8);
    // F = 0 gives G = 0, so fG - gF cannot equal q.
    let mut zero_big_f = raw.clone();
    zero_big_f[big_f_start..big_f_start + 512].fill(0);
    assert!(prepare_key_q64(&zero_big_f).is_none());
    let mut flipped_big_f = raw.clone();
    flipped_big_f[big_f_start + 1] ^= 1;
    assert!(prepare_key_q64(&flipped_big_f).is_none());
    // Repeat a byte across the packed f and g fields, preserving F.
    for byte in [0, 0x55, 0x99, 0xff] {
        let mut repeated = raw.clone();
        repeated[1..big_f_start].fill(byte);
        assert!(prepare_key_q64(&repeated).is_none(), "byte {byte:#04x}");
    }
}

#[test]
fn expansion_copies_the_stored_public_key_hash() {
    let mut raw = *include_bytes!("../../keys/case_512_00/key_512.bin");
    let mut expected = prepare_key_q64(&raw).unwrap();
    // Change only the last hash byte. The expanded key ends in this hash
    // followed by the 40-byte seed derived from f and g.
    *raw.last_mut().unwrap() ^= 0x10;
    let last_hash_byte = expected.len() - 41;
    expected[last_hash_byte] ^= 0x10;
    assert_eq!(prepare_key_q64(&raw).unwrap(), expected);
}
