# Local constancy of conjugation on geometric torus morphisms

`GeometricEvaluation.lc_conjugate` concerns a homomorphism of tori over the
algebraic closure of a number field. Its conjugates form a locally constant
function of the absolute Galois group. This gives local constancy as a family
of morphisms, as needed when comparing the corrections of `RationalTransport`.

`Descent.FiniteStage.homModel` supplies a finite field of definition.
`LatticeGaloisContinuity.descent_comm_of_model` and `descentConjugate_eq_iff`
show that the subgroup fixing this field fixes the given map. The formula
`atGeom_conjugate` evaluates the conjugate at a translated point by acting
on the original value. Applying this twice shows that the conjugates for
$\sigma\tau$ and $\sigma$ coincide on geometric points when $\tau$ fixes the
finite field of definition. Geometric points determine maps between the tori
by `hom_ext_geom_torus`, and the fixing subgroup is open.
