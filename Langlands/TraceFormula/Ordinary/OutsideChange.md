# Changing the omitted places in the outside coefficient

This is a consequence of the product construction in J. Arthur,
*A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`),
§3, (3.7)–(3.8) and the splitting argument on p. 44. The same splitting
calculation applies to any two sets of factors. Here one set consists of
the finitely many places added to the omitted set.

## Statement in root coordinates

Write $a$ for the initial Levi space and $L$ for the space of an ambient
Levi. For $x\in a\cap L^\perp$, `combine R a p q L x` is

$$
  \sum_{U,W} d_a^L(U,W)\,p_U(\operatorname{pr}_{a\cap U^\perp} x)\,
                         q_W(\operatorname{pr}_{a\cap W^\perp} x).
$$

The sum and determinant use the root subsystem vanishing on $L$.
`subsystem_geometry` identifies its center with $L$ and `subsystem_levi`
places all the summation spaces between $L$ and $a$.

Let $r$ be the signed rank-one factors outside the original set of places.
For the added places $T$ let $b_v$ be the local factors and $s=\prod_{v\in T} b_v$
(`Factors.prod`). Use $r/s$ (`Factors.remove`) outside the enlarged set.
Suppose $r$ and all $b_v$ are regular on common open dense root domains,
there are analytic extensions with weighted integrability for the individual
local coefficients, and $p$ gives such extensions for $r/s$. Here `Extends`
requires agreement on the corresponding regular set for each Levi.
Then `change` identifies the continuation of the original coefficient with
`combine` applied to $p$ and the continuation for $s$, everywhere on each
parameter space. The theorem uses the quotient to define deletion. It does
not identify the supplied factors with automorphic normalizing factors.

## Proof

`raw_mul` compares the limit for the product family with the splitting
of its two factors on the subsystem. The chamber restriction and the
projection in the face limits are built into `family_limits`. The regular
parameters stay regular under both projections. `estimate_combine` uses
the complementary projections for each nonzero determinant to transport
the two integrability estimates. Thus `Extends.mul` proves that the splitting
sum supplies an extension with the same type of estimate. Density gives
uniqueness in `continuation_mul`.

`extends_prod` iterates this argument, beginning with constant coefficients
for the empty product. To delete the finite product, `raw_congr` uses the
first-derivative formula. Equality on an open domain gives equality of the
germs of the two half shifts at zero. Consequently cancellation of $s$ on
the regular set suffices, even when division at exceptional points does not
recover the original value after multiplication by $s$. Uniqueness of the
continuous extension then gives `change`.
