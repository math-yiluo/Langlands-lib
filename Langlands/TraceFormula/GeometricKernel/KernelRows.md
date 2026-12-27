# A common finite set of Levi rows

Let $P=MN$ be standard and stable under the based action of $\theta$.
For a continuous compactly supported test $f$, write $f^1$ for its
average over the positive split centre. `kernelTestAt` fixes the two
outer arguments of the parabolic kernel and sets

$$\phi(d)=\omega(y)f^1(x^{-1}d\theta(y)).$$

For each coarse class $o$, `exists_finite_kernelRows` gives one finite
subset $S\subset M(F)\cap o$ for which, simultaneously for all
$u,v\in N(\mathbb A_F)$,

$$\sum_{p\in P(F)\cap o}\phi(u^{-1}p\theta(v))
=\sum_{m\in S}\sum_{n\in N(F)}\phi(u^{-1}nm\theta(v)).$$

The theorem also proves integrability of $t\mapsto\phi(tm)$ on the
adelic radical for every rational Levi point, using covolume-one Haar.
These two facts justify using the same finite sum for the translation
and conjugation averages in the regular case of Labesse–Waldspurger,
arXiv:1204.2888, source `1204.2888.tex`, lemma `intsurjnil`.

The central average satisfies `KernelTest`. Finiteness on compact sets
of the ambient rational sum gives summability at each pair $(u,v)$.
For the uniform assertion, `radicalUnfolding` bounds the support of
$(m,t)\mapsto\phi(tm)$ by a finite set of Levi points and a compact
set in the radical, after inversion of its radical variable. The latter
bound and continuity give integrability. Since $m\theta(v)m^{-1}$ is
in the radical, every argument $u^{-1}nm\theta(v)$ is of the form $tm$.
Thus the former bound applies for every $u,v$. The proof reindexes by
`tsum_parabolicRows` and restricts the finite set to the class $o$.
