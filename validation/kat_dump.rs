use falcon_scalar::preparation::prepare_key_q64;
use falcon_scalar::signing::{sign_prepared, SigningKey};
use std::{env, fs, io::{BufWriter, Write}, path::Path};

fn main() {
    let args: Vec<_> = env::args_os().collect();
    let fixtures = Path::new(&args[1]);
    let mut transcript = BufWriter::new(fs::File::create(&args[2]).unwrap());
    for logn in [9_u32, 10] {
        let n = 1_usize << logn;
        for index in 0..8_u32 {
            let dir = fixtures.join(format!("case_{n}_{index:02}"));
            let sk = fs::read(dir.join(format!("key_{n}.bin"))).unwrap();
            let expanded = prepare_key_q64(&sk).unwrap();
            let key = SigningKey::from_prepared(&expanded).unwrap();
            transcript.write_all(&expanded).unwrap();
            for round in 0..4_u32 {
                let msg: [u8; 8] = std::array::from_fn(|j| (31 * round + 7 * index + j as u32) as u8);
                let seed = std::array::from_fn(|j| (67 * round + 17 * index + 103 * j as u32 + logn + 1) as u8);
                let sig = key.sign(&[], &msg, &seed).unwrap();
                assert_eq!(Some(&sig), sign_prepared(&expanded, &[], &msg, &seed).as_ref());
                transcript.write_all(&sig).unwrap();
            }
        }
    }
    transcript.flush().unwrap();
}
