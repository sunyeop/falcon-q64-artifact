use super::{attempt_label, pseudorandom_stream, xof};

#[test]
fn salt_and_sampler_share_the_pseudorandom_stream_at_offset_40() {
    let hedge = [23; 40];
    let mut expected = [0; 4 * 136];
    xof(&[&hedge, &[0]]).read(&mut expected);
    let mut salt = [0; 40];
    let mut stream = pseudorandom_stream(&hedge, 0, &mut salt);
    assert_eq!(&salt, &expected[..40]);
    let mut rest = [0; 4 * 136 - 40];
    stream.read(&mut rest);
    assert_eq!(&rest[..], &expected[40..]);
}

#[test]
fn attempt_labels_are_unsigned_leb128() {
    let cases: [(u64, &[u8]); 9] = [
        (0, &[0]),
        (1, &[1]),
        (26, &[26]),
        (127, &[127]),
        (128, &[0x80, 1]),
        (300, &[0xac, 2]),
        (16383, &[0xff, 0x7f]),
        (16384, &[0x80, 0x80, 1]),
        (u64::MAX, &[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 1]),
    ];
    for (attempt, expected) in cases {
        let mut label = [0xa5; 10];
        let len = attempt_label(attempt, &mut label);
        assert_eq!(&label[..len], expected, "attempt {attempt}");
    }
    // Recovering the index checks that the tested attempts have distinct labels.
    for attempt in (0..70000u64).chain([u64::MAX - 1, 1 << 63, (1 << 56) - 1]) {
        let mut label = [0; 10];
        let len = attempt_label(attempt, &mut label);
        let mut value = 0u64;
        for (i, &b) in label[..len].iter().enumerate() {
            assert_eq!(b >= 0x80, i + 1 < len);
            value |= u64::from(b & 0x7f) << (7 * i);
        }
        assert_eq!(value, attempt);
    }
}

#[test]
fn each_attempt_reads_salt_then_sampler_bytes_from_its_own_pseudorandom_stream() {
    let hedge = [41; 40];
    for attempt in [0u64, 1, 26, 127, 128, 300] {
        let mut label = [0; 10];
        let len = attempt_label(attempt, &mut label);
        let mut expected = [0; 3 * 136];
        xof(&[&hedge, &label[..len]]).read(&mut expected);
        let mut salt = [0; 40];
        let mut stream = pseudorandom_stream(&hedge, attempt, &mut salt);
        assert_eq!(&salt, &expected[..40]);
        let mut rest = [0; 3 * 136 - 40];
        stream.read(&mut rest);
        assert_eq!(&rest[..], &expected[40..]);
    }
}

#[cfg(not(feature = "independent80"))]
#[test]
fn seventh_reserve_word_can_select_a_neighbor_then_an_exhausted_reserve_returns_the_mode() {
    // The C self-test packs the same 20-bit prefix twice in the last pair.
    // At center 0 these prefixes select the boundary for offset -6.
    let cutoff = 0x8dda_0eae_6ea3_ec00u64;
    for (logn, prefix) in [(9, 0x0075du64), (10, 0x0079d)] {
        let mut block = [0; crate::direct_group::BLOCK_BYTES];
        let pair = (prefix | (prefix << 20)).to_le_bytes();
        block[315..320].copy_from_slice(&pair[..5]);
        let mut cells = [0; crate::direct_group::BLOCK_DRAWS];
        crate::direct_group::decode_block(&block, logn, &mut cells);
        // The last word selects -6 only below the cutoff. The second draw
        // always encounters an exhausted reserve and returns the mode.
        for (word, mut used, expected, after) in [
            (cutoff - 1, 6, [-6, 0], 8),
            (cutoff, 6, [0, 0], 8),
            (cutoff - 1, 7, [0, 0], 9),
        ] {
            block[368..376].copy_from_slice(&word.to_le_bytes());
            let out = crate::direct_group::draw_pair(
                0xaaaa_aaaa_aaaa_aaaa, [0, 0], 63, &block, &cells, &mut used,
            );
            assert_eq!((out, used), (expected, after), "logn={logn}");
        }
    }
}

#[test]
fn public_group_schedule_refills_once_per_block_after_salt() {
    let hedge = [23; 40];
    let mut expected = [0; 40 + 2 * crate::direct_group::BLOCK_BYTES + 1];
    xof(&[&hedge, &[0]]).read(&mut expected);
    let mut salt = [0; 40];
    let mut stream = pseudorandom_stream(&hedge, 0, &mut salt);
    let mut group = super::LeafGroup::new(9);
    for block in expected[40..expected.len()-1].chunks_exact(crate::direct_group::BLOCK_BYTES) {
        for slot in 0..crate::direct_group::BLOCK_DRAWS / 2 {
            group.draw(0xaaaa_aaaa_aaaa_aaaa, [0, u64::MAX], slot, &mut stream);
            assert_eq!(&group.bytes[..], block);
        }
    }
    let mut last = [0; 1];
    stream.read(&mut last);
    assert_eq!(last[0], expected[expected.len() - 1]);
}
