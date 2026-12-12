use falcon_scalar::gates::candidate_accepted;
use falcon_scalar::Degree;

#[test]
fn exact_encoder_budget_and_coefficient_cap() {
    for (degree, n, budget) in [(Degree::N512, 512, 392), (Degree::N1024, 1024, 696)] {
        let mut s1 = vec![0; n];
        let mut s2 = vec![0; n];
        s2[..budget].fill(-128);
        assert!(candidate_accepted(degree, &s1, &s2));
        // One more digit exceeds the encoding length limit.
        s2[budget] = 128;
        assert!(!candidate_accepted(degree, &s1, &s2));
        s2[budget] = 0;
        s1[0] = -840;
        assert!(candidate_accepted(degree, &s1, &s2));
        s1[0] = -841;
        assert!(!candidate_accepted(degree, &s1, &s2));
        s1.fill(i16::MIN);
        s2.fill(i16::MAX);
        assert!(!candidate_accepted(degree, &s1, &s2));
    }
}

#[test]
fn slices_of_another_length_are_rejected() {
    for (degree, n) in [(Degree::N512, 512), (Degree::N1024, 1024)] {
        let zero = vec![0; n + 1];
        assert!(candidate_accepted(degree, &zero[..n], &zero[..n]));
        assert!(!candidate_accepted(degree, &zero[..n - 1], &zero[..n]));
        assert!(!candidate_accepted(degree, &zero[..n], &zero[..n - 1]));
        assert!(!candidate_accepted(degree, &zero, &zero[..n]));
        assert!(!candidate_accepted(degree, &zero[..n], &zero));
        assert!(!candidate_accepted(degree, &[], &[]));
    }
}

#[test]
fn squared_norm_endpoint_is_inclusive() {
    for (degree, n, limit) in [(Degree::N512, 512, 34_034_726u32),
                                (Degree::N1024, 1024, 70_265_242u32)] {
        let mut s1 = vec![0; n];
        let s2 = vec![0; n];
        let mut remaining = limit;
        for x in &mut s1 {
            if remaining == 0 {
                break;
            }
            let coeff = remaining.isqrt().min(840);
            *x = coeff as i16;
            remaining -= coeff * coeff;
        }
        assert_eq!(remaining, 0);
        assert!(candidate_accepted(degree, &s1, &s2));
        assert_eq!(s1[n-1], 0);
        s1[n-1] = 1;
        assert!(!candidate_accepted(degree, &s1, &s2));
    }
}

// The definition with 64-bit sums, for comparison with the 32-bit sums of
// candidate_accepted.
fn reference(n: usize, s1: &[i16], s2: &[i16]) -> bool {
    let (norm_limit, digit_limit) = if n == 512 { (34_034_726u64, 392u64) } else { (70_265_242u64, 696u64) };
    let mut norm = 0u64;
    let mut cap = true;
    let mut digits = 0u64;
    for i in 0..n {
        let (a, b) = (i64::from(s1[i]).unsigned_abs(), i64::from(s2[i]).unsigned_abs());
        norm += a * a + b * b;
        cap &= a <= 840 && b <= 840;
        digits += b >> 7;
    }
    cap && norm <= norm_limit && digits <= digit_limit
}

#[test]
fn thirty_two_bit_sums_match_the_definition() {
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    for (degree, n) in [(Degree::N512, 512), (Degree::N1024, 1024)] {
        for trial in 0..20_000u32 {
            let range = [300i64, 841, 2000, 32768][(trial % 4) as usize];
            let mut s1 = vec![0i16; n];
            let mut s2 = vec![0i16; n];
            for i in 0..n {
                s1[i] = ((next() % (2 * range as u64)) as i64 - range) as i16;
                s2[i] = ((next() % (2 * range as u64)) as i64 - range) as i16;
            }
            if trial % 5 == 0 {
                s1[(trial as usize) % n] = i16::MIN;
            }
            assert_eq!(candidate_accepted(degree, &s1, &s2), reference(n, &s1, &s2), "trial {trial}");
        }
        // All magnitudes 840 (sum below 2^32) and all i16::MIN (sum wraps).
        let full = vec![840i16; n];
        assert_eq!(candidate_accepted(degree, &full, &full), reference(n, &full, &full));
        let min = vec![i16::MIN; n];
        assert!(!candidate_accepted(degree, &min, &min));
    }
}
