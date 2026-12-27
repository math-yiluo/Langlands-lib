# Averaging the rational kernel on a regular coarse class

Write $P=MN$ for a standard parabolic stable under the based action of
$\theta$, and $[N]=N(F)\backslash N(\mathbb A_F)$ with its probability
measure. For $f$ continuous of compact support, write $f^1$ for its
positive split centre average. Define `rationalKernel` by

$$R_{P,o}(x,y)=\sum_{p\in P(F)\cap o}\omega(y)f^1(x^{-1}p\theta(y)).$$

For $o$ the coarse class of a strongly regular rational element,
`kernel_regularClass` proves integrability in the following formula and
the equality itself, with $K$ the parabolic kernel `Adelic.kernel`.

$$\int_{[N]}R_{P,o}(ux,uy)\,du=K_{P,o}(x,y).$$

The statement uses the chosen representatives and assumes that $\omega$
is continuous. When $\omega$ is also trivial on rational points,
`rationalKernel_mul` proves invariance under simultaneous translation by
$P(F)$ for any coarse class, by reindexing the rational sum and using
Jordan class invariance. Hence `rationalKernel_out` gives the same value
at every representative of the radical coset.

This is an internal comparison for one parabolic and two outer arguments.
The diagonal $R_{P,o}(x,x)$ retains all the rational radical translates
in the original regular expression in Labesse–Waldspurger,
arXiv:1204.2888, source `1204.2888.tex`, lines 9944–9950. Appendix A (x),
lines 17378–17385, supersedes both that definition of
$j_{\widetilde P,\mathfrak o}$ and the first expression of Lemma 9.2.2.
It sums over rational twisted Levi points and integrates over their full
adelic radical centralizers. A trivial centralizer leaves one term per
Levi point. In the comparison here, `ParabolicRows` and `KernelRows`
split the sum over the rational parabolic on **both** sides, retaining
a periodization even on the conjugation side. Thus the proof does not
identify the rational kernel with the corrected $j$ or establish the
corrected lemma. No integral over the global automorphic quotient is
taken in this file.

By `character_unipotent`, the factor $\omega(uy)$ equals $\omega(y)$.
`exists_finite_kernelRows` writes both kernels' integrands using the same
finite set of Levi points. For each such point $m$, take a quasi-semisimple
part $a$ conjugate to the regular representative. If a rational radical
element $n$ centralizes $a$ in the twisted space, then $nm$ also has part
$a$. Conjugating back to the regular representative and applying
`eq_of_regular_semisimplePart` to both elements gives $nm=m$. This proves
the triviality needed by `radical_average`. Summing its integrable row
identities gives the formula.
