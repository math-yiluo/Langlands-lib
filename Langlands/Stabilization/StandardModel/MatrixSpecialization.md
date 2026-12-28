# Specialization of a matrix and its inverse

Let $A$ be a complex subalgebra of functions on an index set and let
$\varphi:A\to\mathbf C$ be a complex algebra homomorphism. `Takes`
records both that a function belongs to $A$ and that its value under
$\varphi$ is the given scalar. The relation respects finite sums, products,
differences and polynomial evaluation. If the reciprocal of a nowhere
zero function also belongs to $A$, its specialization is nonzero by the
product identity.

`MatrixValue` records the relation entry by entry. It respects products
by the matrix multiplication formula. When the matrices take values in
an algebraic subgroup and both matrix and inverse entries belong to
$A$, the two specialized matrices still multiply in both orders to the
identity. The defining polynomial identities also specialize, so `group`
returns an element of the same subgroup and its inverse. These facts
allow the parameter families in `TorusFamily` to be specialized.
