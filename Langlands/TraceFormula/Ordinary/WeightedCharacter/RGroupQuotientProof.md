# Normalized representatives of the R-group

`RGroup.quotient` proves `RGroup.QuotientStatement` in
[`RGroupQuotient`](RGroupQuotient.md), the operator calculation behind the
R-group of Arthur, *On elliptic tempered characters*, Acta Math. 171 (1993),
§2, pp. 85–86. The proof uses only the axioms of a `WeylAction`: $U(1)=1$,
each $U(w)$ preserves the norm, and $U(gh)$ is a nonzero scalar multiple of
$U(g)U(h)$.

## Passing to the quotient

`scalarCongruence` relates two elements when their operators agree up to a
nonzero scalar. Since $U(1)=1$, its identity class consists precisely of the
elements acting by a nonzero scalar operator; this is
`WeylAction.mem_scalarSubgroup`. `QuotientGroup.con_subgroup` recovers the
congruence from that normal subgroup, which proves `WeylAction.project_eq`:
two elements have the same image in `R` exactly when their operators differ
by a nonzero scalar.

`WeylAction.representatives_nonempty` takes a right inverse of the
surjective projection and resets its value at the identity class to $1$.
For every normalized section $t$, `Representatives.span_eq` compares spans.
The span of the $U(t(r))$ lies in the span of all $U(w)$ since it is spanned
by a subfamily. Conversely, $t(\bar w)$ and $w$ have the same projection, so
$U(w)$ is a scalar multiple of $U(t(\bar w))$ by `project_eq`.

## Recovering the multiplier

Write $A(g)=U(t(g))$. The elements $t(gh)$ and $t(g)t(h)$ have the same
projection. Combining the resulting scalar comparison with the product law
for $U$ gives a nonzero factor $f(g,h)$ with $A(gh)=f(g,h)A(g)A(h)$.

From here on $V\ne 0$, and a nonzero vector $v$ is fixed. A norm-preserving
operator $A$ satisfies $Av\neq0$, so $aA=bA$ for scalars $a,b$ forces $a=b$
(the private lemma `cancel_scalar`). If $A=aB$ with both operators
norm-preserving, taking norms of $Av$ gives $|a|=1$ (the private lemma
`norm_factor`). Products of the operators $A(g)$ preserve the norm, so both
lemmas apply to them.

Expanding $A((gh)j)=A(g(hj))$ twice by the product law gives
$$
 f(gh,j)f(g,h)\,A(g)A(h)A(j)=f(h,j)f(g,hj)\,A(g)A(h)A(j),
$$
and cancellation of $A(g)A(h)A(j)$ gives the cocycle identity
$f(gh,j)f(g,h)=f(h,j)f(g,hj)$. The product law at $(1,1)$ reads
$1=f(1,1)\cdot 1$, so $f(1,1)=1$. Thus $f$ is a normalized central two-cocycle
$\eta$ with `HasMultiplier t η`. If $\theta$ is another multiplier for $t$,
then $\theta(g,h)A(g)A(h)=\eta(g,h)A(g)A(h)$, and cancelling $A(g)A(h)$
proves `HasMultiplier.unique`. Applying `norm_factor` to
$A(gh)=\eta(g,h)A(g)A(h)$ proves `HasMultiplier.norm`, that is
$|\eta(g,h)|=1$.

## Comparing two sections

For a second normalized section $t'$ with multiplier $\theta$,
`HasMultiplier.change` compares the two representatives of each class
$g\in R$: by `project_eq` there is a nonzero $b(g)$ with
$U(t'(g))=b(g)U(t(g))$. Since $t(1)=t'(1)=1$, cancellation of the identity
operator gives $b(1)=1$, and `norm_factor` gives $|b(g)|=1$. Substituting
$U(t'(g))=b(g)A(g)$ into $A'(gh)=\theta(g,h)A'(g)A'(h)$, where
$A'(g)=U(t'(g))$, and expanding $A(gh)$ by $\eta$, gives
$$
 b(gh)\eta(g,h)\,A(g)A(h)=\theta(g,h)b(g)b(h)\,A(g)A(h).
$$
Cancelling $A(g)A(h)$ gives $\theta(g,h)b(g)b(h)=b(gh)\eta(g,h)$.

`RGroup.quotient` assembles these results into the conjunction of
`QuotientStatement`.
