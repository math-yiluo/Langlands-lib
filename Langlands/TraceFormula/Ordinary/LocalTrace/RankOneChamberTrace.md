# Products of scalar chamber traces in relative rank one

For a root set $R$ and Levi space $a$, `ChamberTrace R a` consists of a
scalar chamber family $c_S$ agreeing near zero with a smooth
$(G,M)$-family, together with a number $c^0$ such that $c_S(0)=c^0$
for every parabolic $S$. The `weighted` value is the limit of

$$
\sum_S c_S(\Lambda)\theta_S(\Lambda)^{-1}
$$

through the common domain of the denominators, with the conventions of
`WeightedCharacter.LeviWeights`. The germ condition gives existence of
the limit by `LeviWeights.hasWeight_iff`. `pair` uses the product family
in the same parameter, which is a germ by `IsFamilyGerm.mul`.

When the relative space has real dimension one, `weighted_pair` gives

$$
  (cd)_M = c_M d^0 + c^0 d_M.
$$

This is the scalar product calculation for two local factors in a
weighted character. In applications the chamber values are traces and
the second input can already incorporate the contragredient and the
conjugated test. The construction here does not require representation
data.

## Proof

By `dense_theta_domain` choose a direction $\xi$ on which none of the
denominators vanish. Write $N_c(t)$ for `raySum`, obtained by evaluating
the numerators at $t\xi$ and the denominators at $\xi$. Every ray
numerator is differentiable at zero by local equality with a smooth
family. The finite sum has derivative

$$
  N_c'(0)=\sum_S \left.\frac{d}{dt}c_S(t\xi)\right|_{t=0}
                       \theta_S(\xi)^{-1}.
$$

`HasWeight.ray_tendsto` and the rank hypothesis give
$N_c(t)/t\to c_M$. Multiplying by $t$ and using continuity yields
$N_c(0)=0$. Thus the same quotient is the difference quotient at zero,
which proves `weighted_eq_sum_deriv` by uniqueness of the limit. Apply
this identity to the product and both factors. The derivative product
rule and the two common values at zero give the displayed splitting
term by term.
