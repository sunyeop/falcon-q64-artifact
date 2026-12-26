use falcon_scalar::{preparation::prepare_key_q64, signing::SigningKey};
use sha3::{
    digest::{ExtendableOutput, Update, XofReader},
    Shake256,
};
use std::{fs, path::Path};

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
