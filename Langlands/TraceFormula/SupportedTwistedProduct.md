# A product orbital count for a discrete subgroup

Let $G$ and $P$ be second countable locally compact Hausdorff groups and
$θ$ a continuous endomorphism of $P$. For $γ∈G$ and $δ∈P$, the test
`ordinaryTwistedTest` on $G×P$ is

$$
F(x,y) = f(x^{-1}γx) φ(y^{-1}δθ(y)).
$$

It is invariant on the left by $H=G_γ×P_{δ,θ}$ by `twistedConj_left_mul`.
`integral_ordinaryTwistedTest` uses the product homeomorphism of the left
quotients to identify the integral of its descent with the ordinary orbital
integral of $f$ times the twisted orbital integral of $φ$. The measure on the
product quotient is the pushforward of the two quotient measures. The proof
checks the integrand at representatives and applies `integral_prod_mul`.

For the counting result, take continuous zero-one tests bi-invariant at compact
open levels $K,L$ of mass one with $θ(L)⊆L$. Assume the local centralizer and
quotient measures are compatible, with the invariance and finiteness hypotheses
of `productQuotientMeasure_isCompatible`. Let $Λ≤H$ be discrete with compatible
counting-normalized quotients in $G×P$ and in $H$, of finite covolume in $H$.
Assume the supported level orbits are free and parametrized by a finite type $X$.
Then `card_ordinaryTwistedTest` proves

$$
\#X = \operatorname{vol}(Λ\backslash H)\, O_γ(f)\, TO_{δ,θ}(φ).
$$

The proof derives right level invariance from bi-invariance and preservation of
$L$. It constructs the product quotient normalization from the two local ones,
applies `card_supportedLevelOrbits_eq_covolume_mul_integral`, and separates the
integral. The equivalence with the supported orbits is a hypothesis, so this
calculation can be used independently of the geometric construction of $X$.
