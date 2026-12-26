# Galois descent for the adelic chart

The theorem `adelicChartDescent` proves `AdelicChartDescentStatement` from
`SpecialSpaceInputs`. Let \(F\) be a number field, \(A=\mathbb A_F\),
\(B=\overline F\otimes_F A\) and \(\Gamma=\mathrm{Gal}(\overline F/F)\).
Write \(G^*\) for the group of the quasi-split chart and \(\theta^*\) for its
twist. The twisted inner form \(D\) gives a group isomorphism \(\psi\) over
\(\overline F\), an origin \(r\in G^*(\overline F)\) and the cochains \(u,z\).
In formulas over \(B\), we suppress the diagonal inclusion of geometric points.

## Fixed points

`exists_adele_of_fixed` shows that every \(\Gamma\)-fixed element of \(B\)
is of the form \(1\otimes a\). Choose an \(F\)-basis \((b_i)\) of \(A\).
The family \((1\otimes b_i)\) is a basis over \(\overline F\). By tensor
induction, the coordinates of the transform of an element \(x\) by
\(\sigma\) are the transforms of the coordinates of \(x\). Hence the
coordinates of a fixed element belong to \(F\), by
`InfiniteGalois.mem_bot_iff_fixed`. Sum the corresponding multiples of
\(b_i\) over the finite support of \(x\) to recover \(a\).

For an affine group, the same argument on each coordinate gives
`exists_extend_of_fixed`. Here `CocharacterDatum.exists_affineMap_eq`
reconstructs the adelic point from membership of all the coordinates in the
image of \(A\hookrightarrow B\).

## Equivariance

`reductive_of_chart` transports connected reductivity from the quasi-split
group after base change to \(\overline F\) along the chart isomorphism, then
uses `IsConnectedReductive.of_fieldExtension` to descend it to \(G\).
This also supplies the affineness needed above.

`specSigma_action` and `psiAdelic_action` extend the argument of
`CriterionGalois` to arbitrary \(y\in G(B)\). On the base change of \(G\),
precomposing the point with the spectrum of the action on \(B\) gives the
point for \(\sigma(y)\) followed by `galPullback`. The two projections of
the pullback verify this assertion, the second by `specSigma_structure`.
By `galConj_groupIso` the conjugate of the group isomorphism is its composite
with conjugation by \(u_\sigma^{-1}\). Evaluating on the point and using
`affineBaseChangeEquiv_constantPoint` gives
\[
  \sigma(\psi(y))=u_\sigma^{-1}\psi(\sigma(y))u_\sigma.
\]
The space descent identity at the identity element gives
\(\sigma(r)=u_\sigma^{-1}z_\sigma r\theta^*(u_\sigma)\).
As \(z_\sigma\) is a point of the scheme centre, its diagonal image commutes
with every geometric adelic point. Multiplying the identities therefore gives
`action_chart`,
\[
  \sigma(\psi(y)r)=u_\sigma^{-1}z_\sigma\psi(\sigma(y))r\theta^*(u_\sigma).
\]

## Image and injectivity

For \(y\) extended from an adelic point, `action_extend` removes the action
on \(y\) in this formula, giving the desired transformation law.
Conversely write any \(g\) satisfying that law as \(\psi(y)r\), using the
inverse chart isomorphism on the group. Comparing the two formulas for
\(\sigma(g)\) and cancelling factors gives \(\psi(\sigma(y))=\psi(y)\).
Injectivity of `psiAdelic` makes \(y\) fixed, so it descends by the first
part of the proof.

Finally \(A\hookrightarrow B\) and \(\overline F\hookrightarrow B\) are
injective. The corresponding maps on points of affine groups are injective
by `CocharacterDatum.affineMap_injective`. The chart on adelic points
composes extension with \(\psi\) and translation by \(r\), both injective.
