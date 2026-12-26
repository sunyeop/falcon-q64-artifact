/// Polynomial degree supported by the signer.
#[derive(Clone, Copy)]
pub enum Degree {
    /// Degree 512 (`logn = 9`).
    N512,
    /// Degree 1024 (`logn = 10`).
    N1024,
}

impl Degree {
    /// Inclusive bounds (V-, V+) on a stored isigma word (reciprocal standard deviation). With
    /// x_min = w_s q/sqrt(M) and x_max = w_s sqrt(M) for M=16823, V- = floor(x_min - 1/2)
    /// and V+ = ceil(x_max + 1/2): each bound lies at least half a word
    /// outside the ideal range.
    pub fn isigma_bounds(self) -> (u64, u64) {
        match self {
            Self::N512 => (10545473239735499730, 14436202808370926194),
            Self::N1024 => (10379392415608314711, 14208846822994440428),
        }
    }

    /// The scale word w_s = 2^64/sigma_sig of the isigma words, rounded to nearest.
    pub(crate) fn isigma_scale(self) -> u64 {
        match self {
            Self::N512 => 111301560193809557,
            Self::N1024 => 109548670169493017,
        }
    }
}
