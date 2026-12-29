# A single place of an adelic stabilizer

Let \(P\) be an adelic pair with closed immersion \(a:A\to H\), and let
\(x\) be a representative. Write \(R_p=\bar F\otimes_F F_p\) and let
\(x_p\) denote the specialization of \(x\) in \(H(R_p)\).
`AdelicPair.stabAt` is the subgroup of \(H(F_p)\) consisting of the
points whose extensions to \(R_p\), conjugated by \(x_p\), lie in the
image of \(A(R_p)\). This is the local version of `AdelicPair.stab`
from [AdelicTransport](AdelicTransport.md).

`AdelicPair.stab_isPlacewise` proves that membership in the adelic
stabilizer is equivalent to membership of every projection in this
local subgroup. Apply `GeometricTransport.mem_range_iff_specialize`
from [InnerStabilizerLocal](InnerStabilizerLocal.md) to the closed
immersion \(a\). Specialization preserves conjugation and takes the
extension of the adelic point to the extension of its projection by
`GeometricTransport.specialize_extend`. These identities give exactly
the conditions defining `stabAt`.

## From boxes to tubes

For any subgroup \(S\) of the adelic points of an affine group,
`TraceDensity.outside_singleton` identifies the outside subgroup for
\(\{p\}\) with `away S p`. Let \(C\) be a subset of this subgroup and
let \(c\) be a chart of `atOnly S p`. Elements in these two subgroups
commute because at each place at least one of their projections is the
identity. Thus the tube \(c(B_r) C\) is the singleton box \(C c(B_r)\)
in `Chart.tube_eq_box`, where \(B_r\) denotes the open parameter ball
about zero and the factors are viewed in the ambient group.

For measures satisfying `BoxMeasures` from
[TraceDensityInsertion](TraceDensityInsertion.md), `BoxMeasures.tube`
therefore gives the real mass of this tube as
\[
  \nu_{\{p\}}(C)\,m_p(c(B_r)).
\]
The formula uses the pushforward of the measure on \(S\) along its
inclusion. The product has just one local term, and the preimage of
its image under the one-place inclusion is the original chart image.
All masses here use `ENNReal.toReal`, which assigns zero to infinite
mass. The identity requires no size or measurability condition on \(C\).
