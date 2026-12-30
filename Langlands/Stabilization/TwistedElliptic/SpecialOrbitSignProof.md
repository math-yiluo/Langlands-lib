# Local signs along a special orbit

`specialOrbitSign` proves `SpecialOrbitSignStatement` in
[SpecialOrbitalReduction](SpecialOrbitalReduction.md). This is a local
comparison used in the averaging argument for J.-P. Labesse, *Stable
twisted trace formula: elliptic terms* (2004), §V.3, pp. 525–526.

Choose representatives $g,h$ in the enlarged inner adelic group of the
two orbit classes. The second representative of the special point is
obtained from the first by right translation by $g^{-1}h$. The descent
hypothesis on the special space supplies the two transporter equations
for their prescribed endpoints. Apply `SpecialOrbit.projected_neutral`
from [SpecialOrbitNeutral](SpecialOrbitNeutral.md) to this translation,
using the projection to the completion at the chosen place.

A local sign witness at the first endpoint supplies quasi-semisimplicity,
which consequently holds at the second endpoint. `neutralReductive` and
the existence lemmas of [OrbitalSignReduction](OrbitalSignReduction.md)
give a sign witness there. The neutral centralizers are isomorphic over
the completion, and uniqueness of the quasi-split inner model identifies
the models up to isomorphism. Thus `HasFiniteSign.eq_of_iso` at a finite
place compares the split ranks, and `HasRealSign.eq_of_iso` at a real
place compares the positive indices of the Killing forms. In either case
the second witness has the prescribed sign. This argument is pointwise
at each place and assumes no finiteness of the set of negative signs.
