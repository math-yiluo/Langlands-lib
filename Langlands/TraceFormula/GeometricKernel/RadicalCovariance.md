# Radical translations of the class kernel

`classRow` is the contribution of a rational Levi element before integration
in the second kernel formula of Labesse–Waldspurger, *La formule des traces
tordue*, §10.1 (`1204.2888.tex`, lines 10267–10271). Here the formula is
extended to a selection of rational elements. We use the left coordinate
$m$ of a twisted Levi point and write $\theta$ for the action of the base
point. With $f_1$ the average over the positive split centre, the row is

\[
 L_m(x,y;n)=1_s(m)\,\omega(y) f_1(x^{-1}n^{-1}m\theta(y)).
\]

`Adelic.hasSum_classRow` works with a transported based action, a continuous
circle character trivial on rational points and the positive split centre,
and a continuous compactly supported test on the adelic group. It assumes
$p\theta(r)\in s\iff p\in s$ for rational parabolic $p$ and rational radical
$r$. With $N$ the adelic radical and $dn$ normalized so the rational lattice
has covolume one, it gives

\[
 K_s(x,y)=\sum_{m\in M(F)}\int_N L_m(x,y;n)\,dn
\]

as a `HasSum`. For a fixed pair of arguments, `radicalUnfolding` bounds the
support by a finite set of Levi elements times a compact subset of $N$.
`kernelStructure` gives the rational product parametrization, which we
modify by the restriction of $\theta$ to the lattice. The selection now
depends only on $m$. The summability from `parabolicDescent` allows regrouping
the rational sum into periodizations of the rows composed with
$n\mapsto (m\theta(n)m^{-1})^{-1}$. Quotient integration unfolds each
periodization, and `RadicalUnfolding.measurePreserving_inv_apply` removes
this change of variable.

For $u,v\in N$, `classRow_translate` uses the substitution
$n\mapsto (m\theta(v)m^{-1})^{-1} n u$. Bi-invariance of $dn$ and summation
then give `Adelic.kernel_radical_mul`,

\[
 K_s(ux,vy)=\omega(v) K_s(x,y).
\]

In particular the diagonal is invariant under the radical when the
character restricts trivially there. Triviality on the adelic radical is
not assumed in the translation formula.
