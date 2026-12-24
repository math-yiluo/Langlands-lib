# Cocharacter directions and the ordinary radius

`HasCocharacterBasis C` is a condition on the real form chosen in the
complex Cartan. It asks for a complex basis whose vectors belong to the real
span of the radius basis and project at every complexified place to
differentials of cocharacters. `HasCocharacterBasis.of_basis` handles the
case when the radius basis already consists of such directions. Allowing
two bases accommodates orthonormalization of algebraic coordinates and
keeps the condition on the central directions explicit.

The construction specializes `AdelicTwist.traceFrame` from
`Stabilization.Global.HeckeAdaptedFrame` to the identity automorphism and
trivial character. For a connected reductive group and maximal compact
subgroup at infinity this gives a single adapted family of tangent
vectors. `HasTraceCasimir.hasCartanCasimir` identifies its signed squares
with a Casimir and gives positivity of the inverse quadratic form in the
cocharacter basis. A complex linear functional with real values on the
radius basis has real values throughout its real span, by induction on
linear combinations. Hence `CartanFrame.nonnegative_of_realSpan` gives
positivity in the required coordinates. The resulting family is independent
of both the test and the radius.

`DiscreteComponent.finiteProfiles_of_cocharacters` applies
`finiteProfiles_of_tests` to this family. `estimated_of_cocharacters`
then gives the translate estimates for every norm-one test and every
radius. Both results assume canonical discrete trace class for the group
and compactness of smooth averages in its inducing representations.
