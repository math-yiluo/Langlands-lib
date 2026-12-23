# The normalized comparison on a K-group

For a discrete system $D$, let $e_i$ be the height coordinates of component $i$. Choose a normalized Schwartz profile $b_i$ in these coordinates. `DiscreteSystem.compactProfiles` gives one such choice for which the extensions of all compact norm-one lifts are compactly supported, by `compactProfiles_extend`.

At level $L$ and radius $t$, `Level.normalizedLift` takes the finite sum

$$
  \sum_i \frac{\operatorname{normalizedAverage}_i(g_i)}
                  {\operatorname{fibreFactor}_i(e_i)}.
$$

The numerator is the central projection of the untwisted `NormalizedDiscrete.atRadius` on the height extensions of the translated lifts, with the component label set and the finite places of $L$. The denominator converts from the split fibre measure to the component Haar. `Level.normalizedAt` uses the lifts chosen by the level.

Suppose the chosen lifts of $f$ satisfy the radius estimates. `normalizedLift_eq` proves equality to `discreteAt` for every family of estimated lifts projecting to the same adelic extensions of $f$. `normalizedAt_eq` gives this equality for the chosen lifts, independently of the profiles. `normalizedAt_expansion` gives the character series over the tagged support with coefficients `aDisc`.

These are consequences of the component comparison in `NormalizedRadius`. The level gives matching outside data and the hyperspecial condition gives sphericality. Positivity of `fibreFactor` permits cancellation in each summand before summing over the components. Substitution into `discreteAt_expansion` yields the character series.
