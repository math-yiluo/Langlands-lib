# Ambient compatibility from transporter classes

`RationalAmbientReductionStatement` is an internal implication between the
comparison conditions in `RationalTransportSteps`. It concerns Labesse's
change of base point for a rational prenorm (IV.2.1) and the right action used
with the special space in V.3. Its specific hypotheses and conclusion come
from the torus model in the Library.

The premises are `ConnectedEnlargementStatement`,
`AdelicAbelianizationStatement`, `SpecialSpaceStatement`,
`SpecialBracketStatement` and `RationalClassCompatibilityStatement`, all
at the same universe. The conclusion is `RationalAmbientCompatibilityStatement`
for every induced transport and every pair of ambient values for the same
adelic point.

The first and third premises supply an enlargement and a correspondence
from adelic cosets to the special space, which contains the rational base
point. The formula $y\mapsto w\psi(y)$ respects right translation by $g$
when the target acts through $\psi(g)$. On each side, the second and fourth
premises give the change of relative class as multiplication by the relevant
ambient image. Applying the last premise to a coset and its translate and
cancelling the initial class gives the asserted equality. This argument
only requires a single coset and allows several orbits.
