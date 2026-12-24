# Descent of the second factor in the splitting formula

Arthur, *A Stable Trace Formula I*, §3, p. 48, uses weighted values on
intermediate Levis for the normalized operator family. This module
derives the scalar identity needed for its matrix coefficients from the
Library's alternate splitting and same-field descent formulas.

Let $R$ be a root set and $a$ a Levi space. Suppose $c$ has face limits
depending only on the Levi space, given by $p$, and $d$ is a smooth
$(G,M)$-family. For each Levi space $U\le a$ in the model, `inducedValue`
is the limit of the weighted sum of the family induced from $d$ to $U$.
`induced_limit` proves this limit exists. `product_induced` proves
$$
\lim_{x\to 0}(cd)_M(\langle x,\cdot\rangle)
  =\sum_U p(U)\,\operatorname{inducedValue}(R,a,d,U)
$$
through the complement of the restricted root walls.

The proof chooses a regular displacement $\xi$ for alternate splitting.
Fix $U$. `compatible_displacement` chooses $u$ as the negative of the
projection of $2\xi$ onto $U^\perp$, so $2\xi+u$ belongs to $U$ and is
orthogonal to the centre. For a second space $W$ with nonzero splitting
determinant, the splitting points satisfy $2\xi=x_1-x_2$, where
$x_1\in U$ and $x_2\in W$ are orthogonal to the centre. Thus $x_2-u$
belongs to $U$ and is orthogonal to the centre. The descent section at
$W$ for displacement $u$ is the second face of this splitting. The same
argument applied to any prospective descent point verifies regularity.

The nonzero determinant also makes $a\cap U^\perp$ and $a\cap W^\perp$
disjoint. Consequently a nonzero restricted root of the subsystem at $W$
stays nonzero upon projection to $U$. `extend_offWalls` therefore permits
the use of the smooth extension of the face sum along parameters extended
from $U$. `extended_face_limit` shows that the limit on this subspace
agrees with the full face limit.

The lemma `descent_sum` takes limits in `GMFamily.descentFormula` away
from its extra finite set of exceptional hyperplanes. Their complement
together with the regular directions still approaches zero. The descent
determinant is the splitting determinant for $(U,W)$. Finally,
`product_induced` takes limits in `splitting_at_parameter`, factors
$p(U)$ out of the inner sum and uses `descent_sum`. Zero determinants
contribute zero throughout. The argument allows different face limits
for $d$ on faces of the same Levi.
