# Compact profiles of an adelic Hecke test

For `D : TestCompacts F G`, `adelicTest D f` keeps the ordinary Hecke
test $f$ on the full group $G(\mathbb A_F)$ as a continuous compactly
supported function. Let $K$ be the compact group of an `IwasawaChart`
for this adelic group. Suppose the archimedean projection of $K$ is
contained in `D.K`.

`leftFinite_ordinary` proves that the functions $k\mapsto f(k^{-1}g)$
on $K$ all lie in a single finite-dimensional subspace. It uses the
bound in `HeckeData.space`. The finite projection of $K$ is compact,
so finitely many left cosets of the open level in the bound cover it.
Choose a representative $r(k)$ from that finite list with
$k_f=r(k)z$ for a level element $z$. In adelic coordinates,

$$
f(k^{-1}g)=f(k_\infty^{-1}r(k)^{-1}g)
$$

by left level invariance. For each fixed representative the right side
is an archimedean profile in the given coefficient space. Evaluation
using $r(k)$ and $k_\infty$ is a linear map from a finite product of
that space. Its image is the required finite-dimensional bound.

For $G$ locally of finite type, `trace_ordinary` now gives trace class
of the scalar operator at $w=\delta\chi$ and the trace
$\int_M f_\delta(m)\chi(m)\,dm$ with the measures and continuous weights
of `OutsideKernelFinite`. This applies the finite-rank calculation in
that module to the adelic tests used for the inducing terms of
Arthur, *A stable trace formula I*, §3. It requires no containment of
the finite projection of $K$ in the level of $f$.
