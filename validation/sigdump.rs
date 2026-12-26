//! Rust half of compare_signatures.py: for each of the 16 test keys, write
//! the expanded key and ROUNDS signatures. The inputs are those of
//! compare_signatures.py. Usage: sigdump KEYS ROUNDS OUT [TIMES]
use falcon_scalar::preparation::prepare_key_q64;
use falcon_scalar::signing::{signature_len, SignWorkspace, SigningKey};
use std::{env, fs, io::{BufWriter, Write}, path::Path};
use std::time::Instant;

fn main() {
    let args: Vec<_> = env::args_os().collect();
    let keys = Path::new(&args[1]);
    let rounds: u32 = args[2].to_str().unwrap().parse().unwrap();
    let mut out = BufWriter::new(fs::File::create(&args[3]).unwrap());
    let mut times = args.get(4).map(|path| BufWriter::new(fs::File::create(path).unwrap()));
    for logn in [9_u32, 10] {
        let n = 1_usize << logn;
        for index in 0..8_u32 {
            let dir = keys.join(format!("case_{n}_{index:02}"));
            let sk = fs::read(dir.join(format!("key_{n}.bin"))).unwrap();
            let expanded = prepare_key_q64(&sk).unwrap();
            out.write_all(&expanded).unwrap();
            let key = SigningKey::from_prepared(&expanded).unwrap();
            // One workspace and output buffer for all signatures of the key.
            let mut work = SignWorkspace::new(logn as usize).unwrap();
            let mut sig = vec![0u8; signature_len(logn as usize).unwrap()];
            for r in 0..rounds {
                let (ctx, msg, entropy): (Vec<u8>, Vec<u8>, [u8; 40]) = if logn == 9 && index == 5 && r == 26 {
                    // A fixed input with an eight-byte message and an empty context.
                    let msg = (0..8u32).map(|j| (31 * 26 + 7 * 5 + j) as u8).collect();
                    let entropy = std::array::from_fn(|j| (67 * 26 + 17 * 5 + 103 * j as u32 + 10) as u8);
                    (Vec::new(), msg, entropy)
                } else {
                    let ctx = (0..r % 5).map(|j| (j + 7 * r) as u8).collect();
                    let mut msg = r.to_le_bytes().to_vec();
                    msg.extend((0..r % 37).map(|j| (13 * j + index) as u8));
                    let mut entropy = [0u8; 40];
                    entropy[..4].copy_from_slice(&r.to_le_bytes());
                    entropy[4] = index as u8;
                    entropy[5] = logn as u8;
                    for j in 0..34 {
                        entropy[6 + j] = (103 * j as u32 + 67 * r + 17 * index) as u8;
                    }
                    (ctx, msg, entropy)
                };
                let start = times.as_ref().map(|_| Instant::now());
                key.sign_into(&ctx, &msg, &entropy, &mut sig, &mut work).unwrap();
                if let (Some(t), Some(f)) = (start, &mut times) {
                    let elapsed = t.elapsed().as_nanos();
                    writeln!(f, "{n} {elapsed}").unwrap();
                }
                out.write_all(&sig).unwrap();
            }
        }
    }
    out.flush().unwrap();
    if let Some(mut f) = times {
        f.flush().unwrap();
    }
}
