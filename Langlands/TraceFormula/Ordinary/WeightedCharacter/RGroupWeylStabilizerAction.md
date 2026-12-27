# Projective Weyl action on a normalized induction

`RGroup.WeylStabilizerActionStatement` concerns a semistandard Fourier
fiber over a nonarchimedean local field. Fix an inducing representative
$A$, a section of the compact Weyl lifts, and a positive invariant form
on $A$. Use semistandard comparison data, modular normalization,
inversion-invariant quotient Haar measures satisfying
`SourceMeasure.IntrinsicQuotientNormalization`, affine split components
with normal rational image, finite-index split valuation image at the
chosen parabolic, and a finite relative Weyl group.

Give the stabilizing Weyl classes $W$ any group structure with the
identity and products prescribed by `StabilizerMultiplication`. Let $E$
be the smooth normalized induction, with compact form $B$ and Fourier
tensor coordinates $e$. The statement constructs `WeylAction` on the
normed carrier of $B$. Its operators $U_w$ commute with the ambient group,
preserve the norm, have $U_1=1$, and satisfy
$U_{wv}=c(w,v) U_w U_v$ for some nonzero complex scalars. Each $U_w$
is represented by an intertwining equivalence, and applying it and its
inverse pullback on the two tensor factors realizes the stabilizer term
$T_w$ in the coordinates $e$.

For $v,y\in E$, take the inverse image under $e$ of
$v\otimes B(y,\cdot)$. After applying `stabilizerSum`, returning to
Fourier coordinates and evaluating the tensor as an operator at $x$,
the result is

$$\sum_{w\in W} B(U_w y,x)\,U_w v.$$

This is the rank sum in `WeylSpanStatement`. The construction combines
`WeylStabilizerCompositionStatement` with `WeylStabilizerUnitaryStatement`.
The product law on tensors determines the product of implementing
operators up to scalar. Terms outside the stabilizer vanish, so the sum
can be indexed by $W$ alone. This is an internal step toward applying
the scalar quotient construction of `RGroupQuotient` to these operators.
