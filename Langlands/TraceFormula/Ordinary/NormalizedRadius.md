# Central projection of the normalized sum at fixed radius

For a component $D$, height coordinates $e$ and a normalized Schwartz profile $b$, `DiscreteComponent.normalizedRadius` evaluates `NormalizedDiscrete.atRadius` on the extension of a compact norm-one test. The labels come from the component, and the radius uses its infinitesimal character frame. `normalizedAverage` averages this distribution on the central translates of a lift against the central character, using the probability Haar measure on the quotient by the principal subgroup.

Suppose the family satisfies the translate estimates at radius $t$ on the lift $g$. At each central translate, `normalizedRadius_hasSum` and `normalizedRadius_summable_norm` give the label sum and its absolute convergence. If the outside levels match, the outside algebra is spherical off $V$ and the projection of $g$ has the specified left invariance, `normalizedAverage_spec` proves integrability on the quotient and the formula

$$
  \operatorname{normalizedAverage}(g)
    = \operatorname{fibreFactor}(e)\, D.\operatorname{projected}(t,g).
$$

`normalizedAverage_eq` specializes to the chosen lift of a test $f$, so the last factor is the component distribution `D.discreteAt` applied to $f$. `normalizedAverage_lift` gives that same value for any estimated lift projecting to the adelic extension of $f$, assuming the estimate also for the chosen lift.

The proof restricts the radius estimate to each label and changes Haar measure by `TraceHaar`. `HeightCoefficient` then identifies each normalized coefficient with its ordinary label trace multiplied by the positive fibre factor. `SliceAverage` first sums the traces on the union of the label selections. Only after central projection is coverage of nonzero contributions needed. `LabelExpansion` supplies it from the left invariance of the projected test. Pulling the common scalar out of the quotient integral gives the claimed normalization. Finally `DiscreteComponent.discreteAt_eq` compares lifts.
