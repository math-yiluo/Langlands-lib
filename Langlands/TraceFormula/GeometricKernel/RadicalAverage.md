# Comparing translation with twisted conjugation on one Levi row

Let $N$ denote the radical of a standard twisted parabolic. Identify the
rational Levi element $m$ with its principal image. For a function $f$ on
the adelic group, `translationRow` sums $f(nm\theta(x))$ over $n\in N(F)$
at the chosen representative $x$ of a point of $N(F)\backslash N(\mathbb A_F)$.
Assume that $u\mapsto f(um)$ is integrable on the adelic radical, with
Haar measure normalized to give the rational lattice covolume one.

`integral_translationRow` gives absolute convergence at every representative
of almost every coset and integrability of the row. Its average is
$\int_{N(\mathbb A_F)} f(um)\,du$. Indeed, the automorphism
$e(x)=m\theta(x)m^{-1}$ preserves the lattice, so it preserves this Haar
measure by the fundamental domain formula. Periodizing $x\mapsto f(e(x)m)$
and reindexing the lattice by $e$ gives the claimed sum and integral.

When the quasi-semisimple part of $m$ has trivial rational centralizer in
$N$, `radical_average` compares this computation with
`integral_rationalRadicalRow` to give

$$\int_{[N]}\sum_{n\in N(F)} f(x^{-1}nm\theta(x))\,dx
=\int_{[N]}\sum_{n\in N(F)} f(nm\theta(x))\,dx.$$

`radical_average_regular` gives the result under `RegularModel` for $m$.
This internal identity compares two periodizations. Its motivation is
the original display of Lemma 9.2.2 in Labesse–Waldspurger,
arXiv:1204.2888, source `1204.2888.tex`, lines 10009–10019. Appendix A
(x), lines 17378–17385, replaces that display's first expression by a
sum over rational twisted Levi points with an integral over each full
adelic radical centralizer. At a fixed Levi point with trivial radical
centralizer the corrected integrand has a single conjugation term.
The left side above retains every rational radical translate. Hence
the identity here does not assert the corrected lemma. The proof keeps
absolute convergence and Haar normalization explicit throughout and
makes no interchange with a sum over Levi points.
