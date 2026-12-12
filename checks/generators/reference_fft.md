# Gram–Schmidt norm of keys returned by the Falcon reference scalar binary64 generator

For the scalar native-double key generator in the [Falcon team's 2021-11-01 archive](https://falcon-sign.info/Falcon-impl-20211101.zip), the following source-level argument gives
\[
 S\le16822,\qquad T<16822.412350705
\]
for every returned Falcon-512 or Falcon-1024 key. Assume round-to-nearest binary64 for each scalar operation and source literal, with gradual underflow, the source's scalar expression order, and the prescribed FFT twiddles. The result describes this arithmetic model. A compiler build using a different arithmetic model requires its own justification. The proof below is mathematical, with exact tests of its numerical inequalities and rigorous ball enclosures for the twiddles. It has not been formalized in Lean.

## Reproduction

Install Python and the python-flint package with Arb support. Run the following from this directory with assertions enabled.

    python check_reference_fft.py

An offline run accepts the same unmodified public archive with --archive PATH. The checker authenticates the archive by SHA-256, reads its actual native C constant table and comparison threshold, and compares all 2,046 used sine and cosine components to 224-bit Arb enclosures. It then checks the aggregate inequalities below using exact rational arithmetic.

## Exact key facts

Write \(n\in\{512,1024\}\), \(m=n/2\), and \(q=12289\). For one member \(z_j\) of each conjugate pair of negacyclic roots, write \(v_j=(f(z_j),g(z_j))\). Then
\[
 S=\|f\|_2^2+\|g\|_2^2,\qquad
 T=(q^2/m)\sum_{j=1}^m\|v_j\|_2^{-2}.
\]
The reference compares the integer norm to 16823 and checks the NTRU equation after bounding the coefficients of \(F,G\) by 127. Its determinant check modulo 2147473409 implies the integer equation \(fG-gF=q\) in the negacyclic ring: every coefficient of the residual has size at most \(2n\,127^2+q < 2147473409\). This uses the bounds on the signed small coefficients of the returned key. At each root,
\[
  q\le\|v_j\|_2\,\|(F(z_j),G(z_j))\|_2
     \le\|v_j\|_2\,127n\sqrt2.
\]
Consequently \(\|v_j\|_2>1/16\) even for the larger degree. The generator tests its floating norm before finding \(F,G\), but the theorem is about keys ultimately returned, for which the determinant identity is available. [Key-generator and solver source](https://falcon-sign.info/impl/keygen.c.html)

## Forward and inverse FFT

Set \(u=2^{-53}\), \(\tau=2^{-1022}\). The operation-wise bound \(|\mathrm{fl}(x)-x|\le u|x|+\tau\) includes subnormal results. The packed FFT starts with an exact permutation of the real coefficients into complex slots and performs \(d=\log_2 n-1\le9\) butterfly stages. Every exact stage is \(\sqrt2\) times a unitary map. The exact inverse uses the conjugate transposes and the final power-of-two factor \(1/m\).

Here are details of a conservative stage estimate, in Euclidean norm. Each complex multiplier component of the source table differs from the intended unit root by less than \(u\). In multiplying \(b\) by such a root, replacing the root contributes at most \(2u|b|\). In each real output component the sum of absolute magnitudes of its two real products is at most \((1+2u)|b|\) by Cauchy–Schwarz. Two roundings (including the final sum) consequently contribute at most \(3u|b|+4\tau\) per component. The resulting complex product has error bounded by \(10u|b|+8\tau\). For a forward pair \((a+bw,a-bw)\), final additions contribute at most \(u\) times the Euclidean norm of their unrounded outputs, plus \(2\tau\). For an inverse pair \((a+b,(a-b)\bar w)\), first apply the same addition bound to the pair and then the complex multiplication bound to its second component. In either order, dividing both outputs by the ideal stage scaling \(\sqrt2\), the relative norm perturbation is at most \(64u\) and the additive error per block is at most \(64\tau\). The normalization is for analysis only.

Composition of the stage bounds gives \(\eta=(1+64u)^9-1\), less than \(2^{-43}\). There are at most 512 butterflies per stage across both polynomials. Adding the absolute floors in quadrature per stage and summing over all nine yields less than \(2^{-960}\) in the normalized FFT. Indeed \(9(1+64u)^9\,64\sqrt{512}\tau<2^{-960}\); before normalization, absolute floors of a later stage have smaller weight. This gives the same estimate in the inverse case before the exact final scale, with one final rounding floor per output if scaling underflows. In particular forward outputs \(v'_j\) satisfy
\[
 \|v'_j-v_j\|_2
 \le\sqrt m(\eta\sqrt S+2^{-960})
 <23(130\eta+2^{-960})<2^{-31}.
\]
Thus \(\|v'_j\|\le(1+2^{-27})\|v_j\|\), \(D'_j=\|v'_j\|^2>1/512\), and \(\|v'_j\|<4096\). [FFT, inverse, and pointwise routines](https://falcon-sign.info/impl/fft.c.html) · [Source twiddles](https://falcon-sign.info/impl/fpr.c.html)

## Pointwise arithmetic and final norm

For these floating forward outputs, consider the ideal dual \(h'_j=q\overline{v'_j}/D'_j\), and let \(H=\|h'\|_2/\sqrt m\). The preceding upper bound on \(\|v'_j\|\) gives \(H\ge\sqrt T/(1+2^{-27})\). Also \(H>1\) since \(\|v'_j\|<4096<q\).

The source computes \(D'_j\) as four rounded squares, pairwise sums, and a final sum. Positivity bounds its error by \(((1+u)^3-1)D'_j+8\tau<4uD'_j\), and gives the analogous lower relative bound. Taking one correctly rounded reciprocal then incurs at most \(6u\) relative error. The two products per output component first multiply by the exact \(q\) and then by this approximate reciprocal, which is less than 513. Their aggregate relative error is less than \(9u\), up to an additive \(1024\tau\) per component. Since \(\|h'_j\|>1\), the result jointly at all roots is within \(32u\|h'\|_2\) of \(h'\). All stated operation magnitudes are in range: the accepted input coefficient norm is less than 130, the largest transform scale is \(\sqrt m\), the inverse input samples have norm less than \(q\sqrt{512}(1+32u)<2^{19}\), and the inverse butterflies have at most nine doublings before final scaling.

The inverse FFT and its final scaling now give a coefficient vector with norm at least \((1-L)H\), where
\[
 L=1-(1-32u)(1-\eta)+u <2^{-43}.
\]
Here the last \(uH\) covers all absolute inverse rounding floors, since \(H>1\); the power-of-two final scaling is exact in the normal range. The code squares and sums \(2n\) coefficients sequentially and compares the result to the binary64 encoding \(b_*\) of 16822.4121. Positivity gives a multiplicative loss bounded by \(L_s=1-(1-u)^{2049}+u<2^{-41}\) for the sum of squares. The aggregate absolute floor from squares and additions is less than \(2^{-800}\) since fewer than 4,100 operations contribute and all following additions have coefficient at most \((1+u)^{2048}\). In particular,
\[
 \texttt{bnorm}
 \ge (1-L_s)(1-L)^2H^2-2^{-800}
 \ge (1-2^{-39})T/(1+2^{-27})^2-2^{-800}.
\]
Acceptance requires \(\texttt{bnorm}<b_*\). Rearranging gives the claimed \(T<16822.412350705\), and hence \(T<16823\).
