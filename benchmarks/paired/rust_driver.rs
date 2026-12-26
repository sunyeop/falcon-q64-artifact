//! Benchmark adapter for sign_only.c. Only the driver uses this ABI.
//! The Rust library remains safe Rust. The three calls follow the lifetimes
//! of the expanded key and buffers specified in falcon_q64.h.
use falcon_scalar::signing::{SignWorkspace, SigningKey};
use std::{ffi::c_void, ptr, slice};

struct BenchKey<'a> {
    key: SigningKey<'a>,
    work: SignWorkspace,
}

// The driver keeps the expanded bytes alive and unchanged until bench_free.
#[no_mangle]
unsafe extern "C" fn bench_open(input: *const u8, len: usize) -> *mut c_void {
    let expanded = unsafe { slice::from_raw_parts(input, len) };
    let Some(key) = SigningKey::from_prepared(expanded) else {
        return ptr::null_mut();
    };
    let Some(work) = SignWorkspace::new(usize::from(expanded[0] & 15)) else {
        return ptr::null_mut();
    };
    Box::into_raw(Box::new(BenchKey { key, work })).cast()
}

// sign_only.c uses an empty context, one live handle, disjoint buffers and
// 40 bytes of entropy. The common driver initializes sig before the first
// call. Rust reuses its typed workspace across calls.
#[no_mangle]
unsafe extern "C" fn bench_sign(
    handle: *mut c_void,
    _ctx: *const c_void,
    ctx_len: usize,
    msg: *const u8,
    msg_len: usize,
    entropy: *const [u8; 40],
    sig: *mut u8,
    sig_len: usize,
    _tmp: *mut c_void,
    _tmp_len: usize,
) -> usize {
    if ctx_len != 0 {
        return 0;
    }
    let state = unsafe { &mut *handle.cast::<BenchKey<'_>>() };
    let message = unsafe { slice::from_raw_parts(msg, msg_len) };
    let seed = unsafe { &*entropy };
    let out = unsafe { slice::from_raw_parts_mut(sig, sig_len) };
    state
        .key
        .sign_into(&[], message, seed, out, &mut state.work)
        .unwrap_or(0)
}

// The driver releases each handle exactly once, after the last signing call.
#[no_mangle]
unsafe extern "C" fn bench_free(handle: *mut c_void) {
    drop(unsafe { Box::from_raw(handle.cast::<BenchKey<'_>>()) });
}
