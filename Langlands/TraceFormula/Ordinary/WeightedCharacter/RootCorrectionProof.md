# Proof of invariance under scalar corrections

`rootCorrection` proves
[`RootCorrectionStatement`](RootCorrection.md) in arbitrary rank.
The main point is that each correction needs only a derivative at the
base point, even when the individual chamber fractions have high order
poles.

## The weighted limit

For each root with nonzero restriction to the Levi space, evaluation on
that restriction is a nonzero linear form on the dual. Indeed, the inner
product with the restriction itself has strictly positive value.
`dense_theta_domain` uses density of the simultaneous nonvanishing set
of these forms and the nonvanishing of the chamber denominators there.
Consequently the filter for `HasWeight` is nontrivial and any two values
agree. Given a smooth family representing the germ, `smoothExtension`
from the theory of [$(G,M)$-families](../../../LinearAlgebra/GMFamilies.md)
gives the limit of the weighted sum. Agreement near zero transfers this
limit to the original family.

## Inserting one factor

Fix a root $\alpha$ and put $t=\Lambda(\alpha|_{\mathfrak a})$ in the
real coordinates of the dual. Define the auxiliary family $b$ in chamber
$S$ by $b_S=t c_S$ if $\alpha\in S$, and $b_S=0$ otherwise.
`linearChamber_germ` proves the wall condition. If the restricted root
is proportional to the wall normal, both sides vanish on the wall.
Otherwise $\alpha$ has the same membership in the two chambers, so the
wall condition follows from that for $c$. Chamberwise smoothness follows
by multiplying by a linear function or taking zero.

Write $A_s(c)$ for the weighted sum after inserting the factors indexed
by $s$. For $\alpha\notin s$, `insert_formula` gives
$$
 A_{s\cup\{\alpha\}}(c)
   = A_s(c) + \frac{g_\alpha(t)-1}{t} A_s(b).
$$
At $t=0$ the quotient is defined as zero. The identity still holds by
$g_\alpha(0)=1$. In `slope_limit`, the derivative hypothesis shows that
this extended quotient is continuous at zero with value zero.

`HasWeight.correct_of_deriv_zero` inducts on $s$ for all family germs.
The induction hypothesis gives both the original limit for $A_s(c)$
and a finite limit for $A_s(b)$, since $b$ itself has a weighted value.
The added term tends to zero by continuity of evaluation at the restricted
root. This avoids any differentiation of the other factors.

## The two specializations

`correction_jets` sets $d(t)=f(0)^{-1}f(t)$, so $d(0)=1$. If $d'(0)=b$,
the chain rule gives $b/2$ and $-b/2$ for the two opposite half shifts.
In $d(t)^{-1}d(t/2)^2$ the derivative is $-b+2(b/2)$, and in
$d(t/2)d(-t/2)$ it is $b/2-b/2$. Each value at zero is one.
Applying the insertion theorem to each product completes the proof
for differentiable factors nonzero at the base point.
