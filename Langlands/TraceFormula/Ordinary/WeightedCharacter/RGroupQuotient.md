# From projective self-intertwiners to the R-group

Arthur, *On elliptic tempered characters*, Acta Math. 171 (1993), §2,
pp. 85–86, takes the subgroup $W_\sigma^0$ of the stabilizer $W_\sigma$
whose self-intertwiners are scalar, and sets $R_\sigma=W_\sigma/W_\sigma^0$.
On p. 86 he identifies the quotient with the stabilizer of a chamber.
`QuotientStatement` isolates the operator calculation and allows every
choice of representatives sending the identity to the identity.

## Inputs and quotient

A `WeylAction W V` consists of an operator $U(w)$ for each $w\in W$ on a
complex normed space $V$. The operators preserve the norm, $U(1)=1$,
and $U(gh)$ is a nonzero scalar multiple of $U(g)U(h)$. There is no
chosen system of scalars in the data. The statement assumes $V\ne 0$.
It works for any group $W$, in particular for a finite Weyl stabilizer.
It takes the operators and the product property as inputs. The construction
of self-intertwiners, the root system for $W_\sigma^0$, and the commuting
algebra and dimension theorems are outside its scope.

`scalarCongruence` identifies two elements when their operators differ
by a nonzero scalar. Its identity class `scalarSubgroup` is a normal
subgroup, and `project` maps to the quotient `R`. The statement identifies
this subgroup with the scalar operators and identifies equality in `R`
with equality up to nonzero scalar. It also supplies normalized sections.

## The multiplier

For a normalized section $t$, write $A_t(g)=U(t(g))$. The span of these
operators is the span of all $U(w)$. The statement gives a unique normalized
central cocycle $\eta$ satisfying Arthur's convention
\[
 A_t(gh)=\eta(g,h)A_t(g)A_t(h),\qquad |\eta(g,h)|=1.
\]
Together with $A_t(1)=1$, this is the projective action used in the
splitting construction. For another normalized section $t'$ with multiplier
$\theta$, the statement gives a unitary scalar function $b$, with $b(1)=1$,
satisfying
\[
 A_{t'}(g)=b(g)A_t(g),\qquad
 \theta(g,h)b(g)b(h)=b(gh)\eta(g,h).
\]
The span equality and this explicit change by a coboundary are derived
consequences of the quotient construction. They express how the operator
calculation compares with one using the chamber representatives.
