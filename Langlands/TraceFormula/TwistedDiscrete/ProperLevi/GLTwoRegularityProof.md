# Cocharacters and determinants for the exchanges of GL₂

`glTwoRegularity` proves `GLTwoRegularityStatement` over any commutative
base ring. The determinant is always taken after subtracting the identity
and passing to the quotient by the scalar line, as in [the statement](GLTwoRegularity.md).

## Action on integral cocharacters

The lemmas `diagonal_permute` and `diagonal_pinned` use `hom_ext_points`
to test equality of group scheme maps on every test scheme \(T\) over the base.
A \(T\)-point of the multiplicative group is a unit \(t\) in the ring of
global sections of \(T\). By `pointsEquiv_diagonalCocharacter` its image is
the diagonal matrix with entries \(t^{v_i}\). Conjugating by the permutation
matrix of \(\tau^{-1}\) replaces each entry with indices \((i,j)\) by the
one with indices \((\tau i,\tau j)\). Injectivity of the permutation
preserves the diagonal condition, so the new weight is \(v\circ\tau\).
Taking the transposition gives \((v_1,v_0)\).

For the pinned involution, `pointsEquiv_pinnedIso` and `pinnedMatrix_entry`
express entry \((i,j)\) as the product of \((-1)^{i+j}\) with entry
\((1-j,1-i)\) of the inverse matrix. The diagonal cocharacter is a group
homomorphism, so taking the inverse replaces \(t\) by \(t^{-1}\).
Checking the four entries leaves zero off the diagonal and cancels the
signs on the diagonal. The result has weight \((-v_1,-v_0)\).
For `θ ≪≫ w`, the proof reassociates the composite and applies first
`diagonal_pinned` and then the transposition case of `diagonal_permute`.
This gives \((-v_0,-v_1)\).

## Quotient determinant

The proof checks the corresponding real coordinates at both indices.
In the notation of [`Weight`](Weight.md), `twistTranspose` is negation.
Thus the pinned involution acts by `swapCoordinates ∘ₗ twistTranspose`,
and the pinned involution followed by the exchange acts by `twistTranspose`.
For the pinned involution minus the identity, the generator \((1,1)\) of
the scalar line maps to \((-2,-2)\). For the composite minus the identity,
stability follows by closure under negation and subtraction. For the
ordinary exchange the stability proof is part of the formula in
`quotientDet_swap_sub_one`.

The difference \(x-y\) identifies the quotient by the scalar line with
\(\mathbb R\). Both exchanges negate the difference and the pinned
involution alone fixes it. After subtracting the identity, the induced
scalars are therefore the determinants in the following table. The last
column gives the results applied in Lean.

| Action on \((x,y)\) | Quotient determinant of \(L-1\) | Theorem in `Weight` |
| --- | --- | --- |
| \((y,x)\) | \(-2\) | `quotientDet_swap_sub_one` |
| \((-y,-x)\) | \(0\) | `quotientDet_swap_twist_sub_one` |
| \((-x,-y)\) | \(-2\) | `quotientDet_twist_sub_one` |
