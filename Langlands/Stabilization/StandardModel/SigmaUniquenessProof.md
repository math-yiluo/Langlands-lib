# Uniqueness from the elliptic expansion

`sigmaUniqueness` proves `SigmaUniquenessStatement` from `SigmaData`.
Suppose two supported families $\sigma$ and $\tau$ have equal elliptic
sums on one common finite transversal for each connected reductive group
with finite centre. Then they agree on every subgroup in every matrix size.

## Induction on the span of the matrices

Fix $n$. For each $H\leq\mathrm{GL}_n(\mathbb C)$ let $V(H)$ be the complex
linear span of its matrices in $M_n(\mathbb C)$, called `matrixSpan` in
Lean. We prove $\sigma(H)=\tau(H)$ by strong induction on $\dim V(H)$.
If the two values differ, at least one is nonzero. Its `SigmaSupport`
hypothesis implies that $H$ is connected and reductive with finite centre.
We can therefore choose a common transversal $R$ with equal sums.

For $s\in R$ write $C_s=C_{H^0}(s)$, so $C_s\leq H^0=H$. If $C_s$ is
proper in $H$, then

$$
V(C_s^0)\subseteq V(H)\cap\{X\in M_n(\mathbb C):Xs=sX\}
\subsetneq V(H).
$$

Indeed, the commutation equation is linear and holds for every generator
of $V(C_s^0)$. If it held on all of $V(H)$, every element of $H$ would
belong to $C_s$. This proves `span_lt_of_cent_ne`. Since the ambient
matrix space is finite dimensional, the dimension strictly decreases.
The induction hypothesis gives $\sigma(C_s^0)=\tau(C_s^0)$ directly,
because the induction ranges over all subgroups of the given matrix group.

## The identity term

When $C_s=H$, its identity component is $H$ and its component index is
one. In `connected_order`, the equality `neutral H = H` shows that every
element of $H$ lies in its identity component, so that subgroup has index
one. In particular $C_1=H$ by `cent_one_eq`. The identity is semisimple
and $Z(C_1^0)=Z(H)$ is finite, so the identity is elliptic. Its conjugacy
class is a singleton. Thus `one_mem_reps` gives $1\in R$.

Suppose $\sigma(H)<\tau(H)$. Each summand in `eWeight` is a coefficient
at $C_s^0$ multiplied by the nonnegative reciprocal of the component
index of $C_s$. The summands for proper centralizers agree by induction.
All others are weakly ordered, and at $1$ the multiplier is one, giving
strict inequality. Hence `strict_weight` gives a strict inequality of sums
by `Finset.sum_lt_sum`. Interchanging $\sigma$ and $\tau$ handles the
opposite ordering. Both contradict equality of the sums. Function
extensionality in $n$ and $H$ gives equality of the families.

This is the uniqueness argument after Proposition 4.1.1 in Arthur,
*The Endoscopic Classification of Representations*, §4.1, pp. 167–168,
(4.1.6)–(4.1.9) (`arthur-2013-endoscopic-classification`, SHA-256
`a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`),
and after Theorem 8.1 in Arthur, *Unipotent Automorphic Representations:
Global Motivation*, §8, p. 55 (`arthur-1990-unipotent-global-motivation`,
SHA-256 `e0a4b560b12121523cb7e109d26da9df5872064270aa504d69961253d8ea71ee`).
Arthur groups the central terms into a multiple by $|Z(H)|$. The strict
comparison needs only the identity among them. The common value of the
sums plays no role, so the proof requires no Weyl formula.
