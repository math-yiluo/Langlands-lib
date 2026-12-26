# Compression to the outside fixed vectors

In the passage from (3.14) to (3.15) of Arthur, *A stable trace formula I*,
§3, pp. 48–49, the outside unit restricts a global action to the space of
outside fixed vectors. This module derives the factorization of that action
used in `FibreCompression`.

Write $T(f)$ for the level action on the global section space and $U(f)$
for the local action. Given an isometric linear embedding $i$ of the
local Hilbert space into the global one, put $p=i^*$ and
$g=pT(f)i$ (`WeightedOperators.compressed`). The two-sided ideal property
of trace class operators makes $g$ trace class. The identity $pi=1$
implies that $ip$ fixes the range of $i$. If both $T(f)$ and $T(f)^*$
map into that range, then $ipT(f)=T(f)$ and $ipT(f)^*=T(f)^*$.
Taking the adjoint of the second equality and combining the two gives
$T(f)=igp$ (`factor_compressed`).

A `SectionFamily.FixedModel` identifies the image of $i$ with the vectors
fixed by the outside compact subgroup at the given level. For the selected
inducing label and twist, `SectionFamily.fixed` and `fixed_adjoint` supply
both range inclusions. Thus `FixedModel.factor` holds for every level test.

The remaining comparisons for a global weight $R$, local weight $W$ and
scalar $b$ are
$$
 \langle ix,Riy\rangle=\langle x,Wy\rangle,\qquad
 \langle x,U(f)y\rangle=b\langle ix,T(f)iy\rangle.
$$
The inner product is linear in its second argument. Testing against all
$x$ gives $pRi=W$ and $U(f)=bg$. Hence `FixedModel.compresses` supplies
`WeightedOperators.Compresses` without dividing by $b$. The identification
of spaces and the two matrix coefficient comparisons remain hypotheses.
