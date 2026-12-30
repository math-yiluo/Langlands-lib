# The class of an enlarged translation

This extends the calculation of `SpecialBracketReductionProof` from the
original inner group to the translations needed in `SpecialPeriodicity`.
Write \(j\) for the original group embedding, \(\iota\) for the torus
embedding and \(\pi\) for the enlarged simply connected cover map. Use the
same notation for their maps on geometric adelic points. Write \(b\) for
the image of \(g\in Y.B(\mathbb A_F)\) there. Assume that for an adelic
point \(t\) of the enlarged torus the difference \(bt^{-1}\) belongs to the
image of \(j\). By the cover factorization in `InnerLaws`,
\[
 b=\pi(X)T,\qquad T=\iota(s)t
\]
where \(s\) is a geometric adelic point of the original torus. The torus
embeddings into the ambient groups are implicit in these formulas.

## The ambient cycle

Lift the twisting cochain to \(U_\sigma\) on the simply connected cover,
modulo a central factor. The central factor maps to the centre of the
enlargement, so `action_wide` gives
\(b\pi(U_\sigma)=\pi(U_\sigma)\sigma(b)\).
Conjugation by \(T\) lifts to the cover. Call the image of \(U_\sigma\)
under that action \(y_\sigma\). Projecting
\[
 (U_\sigma\sigma(X))^{-1}Xy_\sigma
\]
to the enlargement gives \(\sigma(T)T^{-1}\), which comes from
\(\sigma(s)s^{-1}\) because \(t\) is adelic. Injectivity of \(j\) and
`exists_tsc_of_toral'` give a point \(w_\sigma\) of the covering torus
satisfying
\[
 Xy_\sigma=U_\sigma\sigma(X)w_\sigma,\qquad
 r(w_\sigma)=\sigma(s)s^{-1}.
\]
The formula on the cover gives local constancy. Applying \(\sigma\) to the
equation for \(\tau\), the conjugation by \(\sigma(T)\) is that by \(T\)
followed by conjugation by \(w_\sigma\). The defect of \(U\) is central
and is fixed by lifted conjugation. Cancelling this defect gives
\(\sigma(w_\tau)w_\sigma=w_{\sigma\tau}\). Thus \((1,w,s)\) is an ambient
cycle. Changing the lift \(U\) multiplies both sides of the first equation
by the same central factor. This lets `exists_shift_cycle` use one cycle
for all transporter factorizations.

## Effect on each representative

In `represents_acts`, write the transporter as \(\pi(A.X)A.t\). The new
cover factor is \(A.X\) times the conjugate of \(X\) by \(A.t\), and the
new torus factor is \(A.t\,T\). The discrepancy is unchanged, so the
stable factorization and its defect stay fixed. The equation for
\(w_\sigma\), together with `residual_mul_action`, multiplies the ambient
defect of the old representative by \(w\). The last coordinate acquires
\(v(s)\) and the image of \(t\) under the enlarged quotient map \(P.v\).
The projected triple is therefore the product of three cycles. They give
the old class, the ambient image of \((1,w,s)\), and the edge of \(P.v(t)\).
Uniqueness in `TransporterClassStatement` identifies this product with the
class selected for the translated coset. In particular the ambient factor
is independent of the coset.
