# Constructing the normalized family

`correctedMeasures` proves `CorrectedMeasuresStatement`. The construction
separates the choice of measures from the positivity of class indices.

## Class indices

For an endoscopic datum $A$ and a geometric point $p$ of its group,
`EllipticEndoscopy.finite_components` uses the geometric component bound in
`stableCentralizer`. In coordinates over the algebraic closure, each class
in `A.Components p` has a representative in the full centralizer. Send the
class to the right coset of the stable subgroup in the full centralizer
represented by this element. Equality in this finite quotient gives equality
of the initial classes by `mem_stableGroup_iff`. This proves finiteness by
injection. The identity centralizes $p$ and has trivial Galois differences,
so its coset belongs to `A.Components p`. Thus `Nat.card` is positive.
This argument applies equally to the representatives of original conorms
and to the extra ones.

## Normalization

`EllipticEndoscopy.normalized_measures` chooses the split conorm by
`endoscopicMeasureStatement`, the ambient Tamagawa measure by
`connectedTamagawa` and the split Haar measure by `splitMeasureStatement`.
At each original conorm the link from an admissible triple gives an elliptic
origin by `exists_adjoint`, `endoscopicOriginElliptic` and
`splitRegular_adjoint`. For this twist, evaluate the stable system from
`StableMeasures.exists_of_transport` at the identity to obtain the resolution
and normalized quotient measure.

Apply `Corrected.Indexing.extend` at each member of the system to retain
these measures and choose the additional orbital data from the indexing.
For arbitrary choices of normalized measures, `coefficient_pos` and
`ratio_spec` give the two real positivity assertions. The geometric index
bound gives both remaining assertions independently of all measure choices.
