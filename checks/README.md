# Numerical certificates

From the repository root, run the following commands with Python 3.12.

```sh
python -m pip install -r checks/requirements.txt
python checks/run.py
```

The runner checks both Falcon degrees. It writes intermediate certificates to a temporary directory and returns a nonzero status on a failed assertion or changed numerical result. Python assertions must be enabled. The interval arithmetic uses python-flint 0.9.0.

| Command | Result checked |
| --- | --- |
| `python checks/run.py --only generator` | Direct and dual squared-norm bounds for the pinned generator and the Q32.32 norm cutoff of an earlier ntrugen release. This command uses only the standard library. |
| `python checks/run.py --only tree` | Error and representability bounds for key expansion and the signing traversal. |
| `python checks/run.py --only direct` | The distribution of the SamplerZAC leaf with its uniform 84-bit integer U, including rounding, the interval partitions and the finite supply of reserve words. [Sampling rule](samplerzac.md) |
| `python checks/run.py --only direct-tree` | The tree comparison of the signer at its Rényi orders 5120 (Falcon-512) and 1664 (Falcon-1024), from the center-error parameters certified in Lean. |
| `python checks/run.py --only direct-security` | The signer's forgery-exponent losses at both degrees (papers, section "Distributional Analysis and Security Bound"), including adaptive targets, retries within the attempt limit and the integer-reconstruction exception. This also runs the leaf and tree-comparison checks. [Assumptions and bounds](samplerzac.md) |

`data/rotations.bin` holds the rotation words of the signing traversal; the tree check compares it with the Rust table. The tree check also generates the constants of the real self-adjoint transform that computes the Gram diagonal, as intervals together with their Q64 words and 32-bit tails. It compares them with every shipped copy: the c-fn-dsa words `RX_SQRT2` and `RNJ` read by the C code, the C literal `RX_SQRT2` and tail table `selfadj_tail.h`, and the Rust words and tails in `selfadj_tables.rs`. Copies with a perturbed entry must fail this comparison. The same holds for the Newton seed words 32/17 and 48/17 of the root division: the c-fn-dsa `RX_32_17` and `RX_48_17`, the C copies in `newton_root.h` and the Rust copies in `strict_spectrum.rs` must equal the nearest Q64 words, and the error bound of the division is computed from these words. `expected/` contains the numerical results used for regression comparison: the tree records for both degrees, and the exact rational quantities behind the tree comparison of the signer. Each execution generates these values before reading the comparison file.

The input key domain has direct squared norm at most 16822 and dual squared norm at most 16823. Tree bounds use 16823 as a common upper bound for both means. The generator checks establish separate sufficient conditions for this domain. `generators/` also contains the [argument for the Falcon reference binary64 generator](generators/reference_fft.md) with its own checker.
