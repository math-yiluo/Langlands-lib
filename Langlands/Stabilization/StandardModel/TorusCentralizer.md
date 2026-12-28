# Reductivity of the connected centralizer of a torus

Expand the entries of the torus chart in characters. The union of
their finite supports gives a single expansion with constant matrix
coefficients. The lemma `regular_weights` applies whenever the character
values are pairwise distinct. Choose a torsion point separating these characters by
`TorsionSeparation.exists_point`. On its nonnegative powers the
characters are distinct multiplicative functions of the additive
monoid of natural numbers. Their linear independence holds entry by
entry. If a matrix commutes with this point, it commutes with every
power and hence with every coefficient of the expansion. This proves
`representative`, the equality of the two centralizers.

For a possibly disconnected reductive group, `neutral_reductive`
first proves reductivity of its identity component. A tangent vector
of a normal algebraic unipotent subgroup there is nilpotent and
trace orthogonal to every ambient tangent vector, since exponential
curves lie in the identity component. The trace radical argument
forces it to vanish.

For a torus inside the identity component, the result now follows
from finite-order centralizer reductivity applied to the representative.
Passing to the identity component of the ambient group before taking
the connected centralizer leaves the resulting subgroup unchanged.
