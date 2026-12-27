# Prescribing the ambient cycle in the cover reduction

In the cokernel construction of Labesse, *Stable twisted trace formula,
elliptic terms* (2004), §IV.2, pp. 513–515, the ambient class comes from
the original group. The following change of coordinates is derived from
`ObstructionClass`, `TotalZero` and `CriterionCover`.

For a cycle \(Z\) of the original ambient complex, suppose a factorization
\(A\) of \(x\) represents the image of \([Z]\). Then
`Factorization.exists_prescribedReduction` gives another factorization of
**the same** \(x\) and a cover reduction whose ambient cycle is exactly \(Z\).
In particular one can choose the identity cycle if the represented class
itself is trivial. Triviality after passing to the cokernel alone says that
the represented class lies in the ambient image.

## The change of coordinates

Apply `exists_hasDiagonalDefects` and `hasDiagonalDefects_iff_coverReduction`.
The resulting reduction uses some cycle \(Z'\) with \([Z']=[Z]\).
Write \(w_Z,t_Z\) for the cochain and torus components of \(Z\), and use the same
notation for \(Z'\). The ambient complex has trivial degree \(-2\) term.
Expanding a total boundary in `exists_ambient_boundary` gives a single
\(v\in T_{\mathrm{sc}}(\bar F\otimes_F\mathbb A_F)\) with
\[
  w_{Z'}(\sigma)v=\sigma(v)w_Z(\sigma),\qquad
  t_{Z'}=r(v)t_Z.
\]
Use \(V\) for the image of \(v\) in the simply connected ambient group.
`Factorization.shift` replaces the two factors \((X,t)\) of \(x\) by
\((XV,\mathrm{incl}(r(v))^{-1}t)\). The square `ambientCover_torus`
shows the product is unchanged. The second boundary identity gives the
required degree-zero equation, with the same stable and geometric torus
points. None of the inputs to the stable equation change.

## The two lifted conjugations

Let \(y,u\) be the witnesses in the old ambient equation. The new witnesses
are \(V^{-1}yV\) and \(u\sigma(V)\). The first follows from
`adjust_ambient_conj`. For the second, `residual_eq` puts the conjugating
point in the enlarged torus. On each test where a lift modulo the center
exists, its projection therefore centralizes the image of the covering
torus. The derived inclusion and enlargement inclusion are monomorphisms.
Reflection of the torus centralizer along the central isogeny and the
maximal torus centralizer theorem put the lift itself in the covering
torus. Hence it commutes with the pullback of \(\sigma(V)\), as used in
`ambient_conj_mul_torus`.

The new left side of the ambient equation is \(XyV\). The first boundary
identity moves the extra \(V\) through the old defect, leaving \(\sigma(V)\)
after \(u\) and replacing \(w_{Z'}\) by \(w_Z\) while keeping the same
diagonal factor. This proves `ambientEquation_shift` and completes the
normalization. The arithmetic globalization of a transporter is a separate
step in the criterion.
