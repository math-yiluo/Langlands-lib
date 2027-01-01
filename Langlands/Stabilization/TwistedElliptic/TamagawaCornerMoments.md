# Laurent moments from unbounded characters

`TraceDensity.cornerLaurentMoments` proves `CornerLaurentMomentsStatement`.
For a mass-one compact open subgroup, suppose that the Haar measure is also
right and inversion invariant, the Hecke corner is commutative and finitely
generated as a complex algebra, and no character is bounded for the square
norm from evaluation of $f^*f$ at the identity.

By [the identity trace representation](TamagawaMomentRegular.md), there is a
compact probability space of character parameters with
$\int |\chi_x(f)|^2=\operatorname{Re}((f^*f)(1))$. Continuity gives integrability
of these squares. [The projection argument](TamagawaMomentProjection.md)
provides an $a$ such that every level set of $\operatorname{Re}\chi_x(a)$ is null.

Put $u=a+a^*$ and take $b=cu$, where $c$ is the reciprocal of
$1+\|u\|_1+\|x\mapsto\chi_x(u)\|_\infty$. This bounds both the group $L^1$
norm of $b$ and all $|\chi_x(b)|$ by one. The function
$q(x)=|\chi_x(b)|^2=(2c\operatorname{Re}\chi_x(a))^2$ takes values in the
unit interval. Each level set is contained in a union of two null sets by
taking signed square roots.

Commutativity gives $(b^*b)^k=(b^k)^*b^k$. Applying the trace formula to $b^k$
identifies the required sequence with the moments of $q$, including its
zeroth moment. [The circle lift](TamagawaDiffuseMoments.md) supplies the
Laurent polynomial and the absolutely continuous parameter probability.
