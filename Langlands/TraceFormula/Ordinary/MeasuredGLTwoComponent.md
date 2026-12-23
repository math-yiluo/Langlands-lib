# Rational GL₂ with the normalized height-fibre measure

`MeasuredGLTwo.component` constructs a `DiscreteComponent` for the rational
Borels of `MeasuredGLTwo.data`. It uses the same three geometric hypotheses
(`GLTwoFamilyStatement`, `LeviHeightActionStatement` and
`GLTwoCoefficientStatement`), real height coordinates and Cartan frame.
The central inputs consist of a `CentralDatum`, triviality of the character
on its principal subgroup, a right invariant probability measure on the
principal quotient of the central kernel, and a compatible quotient measure
for the norm-one group modulo that kernel.

The measure on the norm-one group is `ordinaryDatum.fibreHaar`. This fixes the
scale by disintegration of adelic Haar in the given height coordinates, as in
`NormalizedHaar`. In particular the quotient compatibility hypothesis uses
this scale.

## Why the principal subgroup lies in the Levi

A central rational element \(z\) normalizes the diagonal Levi. The rational
normalizer description in `GLTwoFamilyStatement` gives two possibilities,
the diagonal class and the exchange class. Central conjugation and conjugation
by the identity give identical predicates `LeviHeight.IsAction`, hence the
same height action by the definition of `LeviHeight.action`. In the exchange
class, `LeviDatum.act_mul` would give the exchange the same action too. But
`MeasuredGLTwo.exchange_calculation` gives determinants \(0\) and \(-2\)
for the identity and exchange respectively. This proves
`central_in_diagonal`. Applying it to the principal elements of the central
kernel supplies the `in_levi` field of the component.

## Evaluation

`component_discreteAt` applies `MeasuredGLTwo.discreteAt_lift` to the constructed
component. The result is the central average of the main term plus one quarter
of the central average of the exchange, both taken on the radius set of the
same data with the height-fibre measure. The formula applies to a lift of
the adelic extension when both it and the chosen level lift satisfy the
translate estimates.
