# The change of base point on each cover

`Alignment.Covers` records two multiplicative isomorphisms of geometric
adelic points compatible with the lift from the stable to the ambient
cover and with the two torus isomorphisms in `Alignment`. Its existence
is a separate geometric question.

The actions `stableAct` and `ambientAct` are obtained by transporting
lifted conjugation from the original enlargement. They fix the respective
cover tori pointwise by `AdelicPairTori` and surjectivity of the
isomorphisms on these tori. `lift_act` uses `liftedConjugation_map` to
show that the actions agree along the lift.

The two applications of `IsAction.change` in `AdelicFactorChange`
come from the stable and ambient equations in `AdelicAbelianization`.
For the stable equation we use the toral factors
\(s_\sigma,\sigma s_\tau,s_{\sigma\tau}\) mapped into the enlarged
group. Their relation is `LiftedCocycle.toral_mul`. For the ambient
equation we use \(s_\sigma,\sigma t,t\), with relation `Defects.toral`.
The additional factors \(m,n\) are in the cover tori, so they commute
with the image of the original defect and are fixed by the relevant
toral actions. The resulting formulas retain the order of the
noncommuting cover factors. In both cases the new toral defect is the
image of the original one multiplied by \(m n\).
