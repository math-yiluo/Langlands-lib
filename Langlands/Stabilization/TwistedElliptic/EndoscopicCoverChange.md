# Comparing the covering representatives

Use the cover comparison to work in a common simply connected cover $C$ of the derived group, with map $p$ to the ambient group. Write $i,i'$ for the two torus inclusions and $j,j'$ for the inclusions of their covering tori into $C$. Write $e,B$ for the comparison of tori and covering tori. With the comparison conjugator $x$ and a normalized `CommutatorLift` $m$, put

$$k(t)=m(x,i(t)).$$

On adelic points use the diagonal image of $x$. The commutator projection and `Lift.ambient` give $p(k(t))i(t)=i'(e(t))$. This holds on geometric adeles by `Represents.wide_eq`.

## The identity on a product of tori

For $z\in T_{\rm sc}$ and $t\in T$, put $s=r(z)t$. The cover square and the formula `d_proj` give

$$r'(B(z)d_\sigma(s)) e(t)=\sigma(e(\sigma^{-1}s)).$$

The proof compares two morphisms on $T_{\rm sc}\times T$,

$$j'(B(z)d_\sigma(s))k(t),\qquad m(\sigma x,i(s))j(z).$$

Apply $p$ and multiply on the right by $i(t)$. For the first expression use the preceding identity and the formula for $p(k(t))$. For the second use $p(j(z))=i(r(z))$ and the commutator projection with conjugator $\sigma x$. Both results equal $i'(\sigma(e(\sigma^{-1}s)))$, by translating the ambient comparison. This is `cover_proj`.

The morphisms agree at the unit by the normalization of $m$. Since $p$ has finite kernel, `Represents.cancel` identifies the morphisms and their evaluations on geometric adeles. When $s=\sigma t$, equivariance of $m$ gives `cover_change`,

$$j'(B(z)d_\sigma(\sigma t)) k(t)=\sigma(k(t))j(z).$$

## Lifted conjugation

`Adelic.liftedConjugation_adjust` treats the fppf witnesses in `LiftedConjugation` directly. If $b=p(k)a$ and a local lift $v$ realizes the conjugation by $b$ modulo the center, multiply it on the left by the pullback of $k^{-1}$. The new central discrepancy is the old one conjugated by the pullback of $p(k)^{-1}$, hence unchanged. The output of the lifted conjugation becomes $k^{-1}yk$.
