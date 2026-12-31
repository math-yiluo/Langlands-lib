# Rectangular neighborhoods and the mass identity for gauge levels

This module constructs [gauge levels](RationalGaugeLevels.md) and relates
finite products of local masses to the complementary measures of
[TraceDensityInsertion](TraceDensityInsertion.md).

## Existence

Take a compact identity neighborhood \(C\) in the adelic group. Let
\(U_p\) be its image at the place \(p\) and let \(K\) consist of the
adelic points whose projections all lie in the corresponding \(U_p\).
It contains \(C\), so it is a neighborhood. The local images are compact.
For each regular function, its values on \(C\) form a compact subset of
the adeles. By `eventually_integral_on_isCompact` in
`Global.Factors.HeckeAdditiveConductors`, these values are uniformly
integral outside a finite set of finite places. Evaluation commutes
with projection, so the same bounds hold on the local images. The
compactness criterion `isCompact_setOf_forall_atPlace_mem` in
`Global.AdelicRestrictedProductTest` gives compactness of \(K\).

With a closed matrix representation and a rational Lie basis fixed,
`exists_gaugeLevel` obtains a Haar measure at the specified positive
strip mass from `connected_existsUnique_isCovolume` in
[StripCovolume](StripCovolume.md). It transports this measure to the
top subgroup by `topInclusion`, whose composite with the subtype map
is the identity. The one-place measures come from
[the local chart construction](RationalGaugeLocal.md). The adelic
mass of \(K\) is positive and finite. The preimage of \(K\) in every
one-place subgroup is a compact identity neighborhood by closedness
and continuity, so its mass is positive and finite as well. This
proves positivity of `GaugeLevel.volume` for every finite set of places.

## Splitting a rectangle

Write \(K^s\) for the preimage of \(K\) in the subgroup trivial on
\(s\), and \(K_p\) for the preimage in the subgroup supported at \(p\).
For \(p\notin s\), `insertSlice_rectangle` identifies \(K^s\) with
the products of elements of \(K^{s\cup\{p\}}\) and \(K_p\). Indeed,
given \(x\) in the first set, insert its projection at \(p\) to form
\(y\) supported there. Both \(xy^{-1}\) and \(y\) lie in the rectangle
because each projection is either the original one or the identity.
The converse follows by checking each projection of the product.

For any system `b` of box measures with global measure \(m\) on the top
subgroup and local measures \(m_p\), `mass_eq_away_mul_prod` gives

\[
  m(\operatorname{val}^{-1}K)
    = b.\mathrm{away}(s)(K^s)\prod_{p\in s}m_p(K_p).
\]

Here the left side is expressed in Lean using the pushforward of \(m\).
The empty set case follows from the box formula. The insertion identity
and `BoxMeasures.away_insert` give the induction step. The freedom to
use other local measures with the same global measure allows this
identity to be applied after rescaling the local factors.
