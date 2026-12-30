# Finitely many rational Levi factors

The two bounds in `CompactClasses` implement the Levi step of rational twisted class finiteness. They use the splitting in [`CompactSplitFactors`](CompactSplitFactors.md) and the continuous projection in [`AdelicStandardParabolicIwasawa`](../../Global/AdelicStandardParabolicIwasawa.md). This is a direct version of the reduction in [`ClassFinitenessLevi`](../../TraceFormula/GeometricKernel/ClassFinitenessLevi.md).

## Projection to the Levi

Write $P=MU$ for a standard parabolic with Levi $M$, radical $U$, and Levi projection $\pi$. Suppress the subgroup inclusions in formulas. The automorphism $\theta$ preserves $M$. By `restrict_automorphism`, the presentations of the same subgroup before and after applying $\theta$ induce an automorphism $e$ of $M$.

Suppose $q,q'\in P(\mathbb A_F)$ have images in a compact set $B$, $w\in A_M$, $k\in K$ with $K$ compact, $m\in M(F)$, $n\in U(\mathbb A_F)$ and

$$(qwk)^{-1}mn\,q'e(w)\theta(k)\in\Omega.$$

Here $\Omega$ is compact. Removing $k$ and $\theta(k)$ puts $a=(qw)^{-1}mnq'e(w)$ in $K\Omega\theta(K)^{-1}$. The inclusion of $P$ is a closed embedding on adelic points. Pulling the two compact sets back and projecting gives compact bounds for $\pi(q),\pi(q')$ and $\pi(a)$. Since $\pi(n)=1$ and $w,e(w)$ are central in $M$, one obtains

$$\pi(q)\pi(a)\pi(q')^{-1}=w^{-1}e(w)m.$$

The right side is a positive central translate of the principal point of $m$. Applying `finite_principal` in $M$ gives `finite_projected`.

## Siegel representatives

In `finite_siegel_levi`, both $M$ and $P$ are stable under $\theta$. Take $y$ in the Siegel set for all simple roots and assume $\beta(H_0(y))\le L$ for $\beta\in J$, the roots of the Levi. The torus factor of $y$ has the same height as $y$, so its coordinates on $J$ satisfy the box condition with lower endpoints $\beta(T_1)$ supplied by the chamber. The torus splitting writes $y=v w k$ with $k$ in a compact set and $v$ in the compact product of the two initial Siegel factors. This product belongs to the minimal parabolic, hence to $P$. The images $v$ and $\theta(v)$ lift to $q$ and $q'$ in $P$ and lie in a common compact set.

Rational Levi and radical points lift through the representing maps of the family. Naturality of `principal` identifies their images in the displayed relation. Thus `finite_projected` bounds the Levi factors of all $mn$ with $y^{-1}mn\theta(y)\in\Omega$. Mapping this finite set into $G(F)$ gives the conclusion.
