//! Test-only dump of the constant tables and of the conversions of signed
//! values modulo q' and q, compared with the C library by
//! validation/compare_tables.py.
//! The script sets `FALCON_TABLE_DUMP` to the output path.
extern crate std;
use std::{env, fs, string::String, vec::Vec, format};

#[test]
#[ignore = "run by validation/compare_tables.py"]
fn dump_tables_and_conversion() {
    let path = env::var_os("FALCON_TABLE_DUMP").expect("missing FALCON_TABLE_DUMP");
    let mut tables: Vec<(String, Vec<i128>)> = Vec::new();
    tables.extend(crate::preparation::table_words());
    tables.extend(crate::signing::table_words());
    tables.extend(crate::mq::table_words());
    tables.extend(crate::mq2::table_words());
    tables.extend(crate::direct_group::table_words());
    for (degree, name) in [(crate::Degree::N512, "512"), (crate::Degree::N1024, "1024")] {
        let (lo, hi) = degree.isigma_bounds();
        tables.push((format!("params.{name}"), Vec::from([i128::from(lo), i128::from(hi), i128::from(degree.isigma_scale())])));
    }
    let mut d: Vec<i16> = (i16::MIN..=i16::MAX).collect();
    crate::mq2::signed_to_int(&mut d);
    tables.push((String::from("conversion.mq2_signed_to_int"), d.iter().map(|&x| i128::from(x as u16)).collect()));
    let mut d: Vec<i16> = (i16::MIN..=i16::MAX).collect();
    crate::mq::signed_to_int(&mut d);
    tables.push((String::from("conversion.mq_signed_to_int"), d.iter().map(|&x| i128::from(x as u16)).collect()));
    let mut out = String::new();
    for (name, words) in tables {
        out.push_str(&name);
        for w in words {
            out.push(' ');
            out.push_str(&format!("{w}"));
        }
        out.push('\n');
    }
    fs::write(path, out).unwrap();
}
