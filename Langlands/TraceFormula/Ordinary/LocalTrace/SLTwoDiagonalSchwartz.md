# Schwartz decay and Hecke density on the diagonal Levi

Let \(F\) be a nontrivially normed locally compact ultrametric field,
\(U\) its units of norm one, and \(M\) the diagonal subgroup of
\(\mathrm{SL}_2(F)\). Use the coordinates \(m(n,u)\) of
`SLTwoDiagonalCharacters`, with uniformizer \(p\) and spacing
\(\ell=-\log\|p\|\). For a subgroup \(Z\le U\) write \(Y=m(0,Z)\),
defined by `central`, and let \(\zeta\) be a unitary character of \(Y\).
`includeCentral` maps \(Z\) continuously to \(Y\).

The model `Uniformizer.Schwartz` is `CentralSchwartz` on the matrix
subgroup with the torus weight \(\Xi=1\) and
\[
 \sigma(x)=|H_0(x)|/\ell,\qquad \sigma(m(n,u))=|n|.
\]
The formulas `length_eq` and `length_point` follow from the height
calculation. The function is continuous since the integer coordinate
is discrete. It is invariant on both sides by \(m(0,U)\), which is
compact as an image of \(U\) and open as the fibre of zero.

`schwartz_level` extracts bi-invariance under a compact open subgroup
and the finiteness of all weighted seminorms. `schwartz_bound` applies
`HarishChandraSchwartz.norm_le_of_nu` with exponent two, giving
\[
 |f(m(n,u))|\le \nu_2(f)(1+|n|)^{-2}.
\]
This gives the summable majorant for `slices`, a `LatticeTorus.Test`
with one lattice coordinate. Its compact tests have the prescribed
inverse transformation law for the pullback of \(\zeta\), since
\(m(0,c)m(n,u)=m(n,cu)\).

For a smooth unitary central character, `heckeInclusion` is a
continuous injective linear map with dense range. Indeed the diagonal
subgroup inherits local compactness and total disconnectedness from
the field coordinates. The subgroup \(Y\) is central. The sublevel
\(\sigma\le N\) lies in the union of the compact slices indexed by
integers from \(-\lceil N\rceil\) to \(\lceil N\rceil\). These facts
verify the hypotheses of `NonarchimedeanHecke.denseRange_toCentralSchwartz`.

These results specialize the Library's nonarchimedean test spaces to
the split torus for the passage to Schwartz tests in Arthur,
*A stable trace formula III*, §6, Proposition 6.1. The estimate is
derived from the chosen torus seminorms. No estimate for weighted
characters of the ambient group is used.
