# Geometric isomorphisms on tests over the geometric adeles

`TestIso.ofClosure` evaluates an isomorphism over the algebraic closure on
all tests over the geometric adeles. This is a functor-of-points construction
for the change of base point in Labesse, *Stable twisted trace formula,
elliptic terms*, Lemma IV.2.1, p. 513. It gives local maps for use with the
transporter condition in IV.2, pp. 513–514.

For a test map $v$ and section $x$, `applyClosure` uses `CosetChart.lift`
to combine the scalar structure of $v$ with $x$. It applies the isomorphism
and projects back to the original ground field. The pullback projections
prove naturality. On a test already over the algebraic closure, `applyClosure_forget`
identifies the formula with evaluation by `baseChangePointsEquiv`. Every test
is isomorphic to one of this form by `CosetChart.rebase`, so the inverse law,
multiplication law and preservation of commuting squares follow by cancellation
of that isomorphism. On the full geometric adelic test, the result is
`TorusResolution.atWide`.

`closure_square_of_points` obtains a square of group morphisms from equality
on geometric points when the source of the square is smooth and the target
affine. Smoothness supplies reducedness over the algebraic closure, and
affineness supplies separatedness for rational-point extensionality.

For the isomorphism $\operatorname{Int}(h)\psi$, `transport_forget` evaluates
conjugation using the constant section of $h$. Rebasing again gives
`transport_atTest` for arbitrary tests. Finally `transport_gal` applies
`CosetChart.chart_galois` and the action on the diagonal section to obtain
conjugation by $h u_\sigma\sigma(h)^{-1}$ when changing the scalar structure.
