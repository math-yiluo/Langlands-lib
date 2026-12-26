# Rational coordinates for the twisted radical

Fix a based twist $\theta$, a stable standard parabolic with Levi $M$ and
radical $N$, and $m\in M(F)$. Let $s$ be its quasi-semisimple part. Define

\[
 C = \{y\in N(F)\mid y s=s\theta(y)\}.
\]

For each left coset $q\in C\backslash N(F)$ choose a representative $x_q$.
`radicalEquiv` is a bijection

\[
 (C\backslash N(F))\times C \longrightarrow N(F),\qquad
 (q,y)\longmapsto x_q^{-1}y m\theta(x_q)m^{-1}.
\]

The representative in Lean is `Quotient.out`. This is the rational-point
form of the radical coordinates in Labesse and Waldspurger, *La formule
des traces tordue d'après le Friday Morning Seminar*, `1204.2888.tex`,
lines 9946–10007, lemma `surjnil`. The automorphism in that lemma is
$\operatorname{Ad}(m)\circ\theta$. The formula uses a left radical factor
in $y m$. It allows a nontrivial unipotent part of $m$.

`isSemisimplePart_mul_iff` proves that $y m$ has quasi-semisimple part $s$
exactly when $y\in C$. Indeed, writing $m=u s=s\theta(u)$, the Levi
unipotent part $u$ times a radical element is unipotent by the cocharacter
limit criterion. Conjugating gives unipotence in the reverse order. The two
identities for the Jordan decomposition then give the equivalence.

Every $n m$ has quasi-semisimple part $x^{-1}s\theta(x)$ for some
$x\in N(F)$ by `leviSemisimpleConjugacy`, applied to $m(m^{-1}n m)$.
Uniqueness of this part determines the left coset of $x$. Conjugating back
by its chosen representative gives the unique remaining coordinate in
$C$. This proves bijectivity. `tsum_radical` reindexes a summable complex
row by these coordinates and uses absolute convergence for the iterated
sum. The result concerns rational points and makes no change of adelic
Haar measure.
