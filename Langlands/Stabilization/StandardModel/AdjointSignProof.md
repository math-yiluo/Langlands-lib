# Descent of the adjoint sign

`adjointSign` proves `AdjointSignStatement` from the supplied tensor basis,
its pairings and the local central values. The proof uses two properties of
the adjoint action in addition to the determinant calculation.

## Determinants

A matrix $U$ preserving a nonsingular bilinear form $J$ satisfies
$\det(U)^2\det(J)=\det(J)$. Cancel the nonzero determinant of $J$.
In symplectic coordinates, use `SymplecticGroup.det_eq_one` and invariance
of determinant under simultaneous reindexing to obtain determinant one.
Thus the full selected product squares to one. Every selected term outside
`minus` is symplectic on its multiplicity space, so `Finset.prod_subset`
identifies the product with the reduced one.

## Descent

Each determinant is continuous, so the product is continuous. Its image
lies in the discrete two-point set $\{1,-1\}$. On the identity component
it is constant and therefore one.

For a fixed central element $s$, differentiate the identity
$s a(t)=a(t)s$ entry by entry along a curve in the dual group through
its identity. Uniqueness of the derivative gives $sX=Xs$ on each tangent
vector. In particular the action on every tensor basis vector is trivial.
Fix one index in each of the two source factors and compare the expansions
for $s$ and for the identity. Linear independence gives equality of the
columns of the two centralizer matrices. This proves `fixed_action` and
hence triviality of the product on the fixed centre.

The product is multiplicative by the determinant formula for a product
of matrices. `unitValue` selects the corresponding integer unit. Injectivity
of the cast into $\mathbb C$ proves multiplicativity in these coordinates.
The kernel contains the join of the two subgroups above. Lift through the
quotient by that join to define `RootNumbers.epsilon`. Its values on
representatives determine it uniquely.

## Generic parameters

If $\psi$ is generic, the image of $(1,-I)$ is the identity. On a summand
with $\nu_k(-I)=-I$, the tensor action formula would make a basis vector
equal to its negative. Each complex matrix entry would be zero, contrary
to linear independence. Therefore `minus` is empty and the reduced product
is one. `epsilon_generic` deduces equality with the trivial character by
uniqueness.

## Results for later use

Under the hypotheses of `AdjointSignStatement` (an `AdjointBasis` `A` of
the parameter image `ψ` and local values `R : RootNumbers A F`), the
module keeps the following public declarations in the namespaces
`ParameterImage.AdjointBasis` and `ParameterImage.RootNumbers`.

- `RootNumbers.epsilon`: the descended character `ψ.Components →* ℤˣ`.
- `RootNumbers.epsilon_proj`: on a representative $s$ its value, cast to
  $\mathbb C$, is `R.value s`.
- `RootNumbers.epsilon_unique`: any character with these values on
  representatives equals `R.epsilon`.
- `RootNumbers.reduced`: `R.value s` is the product over `minus`.
- `RootNumbers.value_sq`, `value_one`, `value_mul`: the product squares to
  one and is multiplicative.
- `RootNumbers.value_neutral`, `value_fixed`: it is one on the identity
  component and on the fixed centre.
- `AdjointBasis.fixed_action`: every centralizer factor is trivial on the
  fixed centre.
- `AdjointBasis.no_minus`, `RootNumbers.minus_empty`,
  `RootNumbers.value_generic`, `RootNumbers.epsilon_generic`: for generic
  $\psi$ no factor has $\nu_k(-I)=-I$, `minus` is empty, every
  representative has value one, and the character is trivial.
