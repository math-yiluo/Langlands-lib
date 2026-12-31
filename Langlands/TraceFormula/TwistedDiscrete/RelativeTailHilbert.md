# Hilbert sections for relative tails

At a proper standard face \(S\), let \(Y\) be the product of the norm-one Levi and the chosen compact subgroup, with `leviCompactMeasure`. Write \(c\) for the relative coroot coordinates, \(z(c)\) for the split point, and \(\delta(c)\) for its modular density. For \(y=(m,k)\), define
\[
 V_f(c,y)=(\Lambda^{T,S} f)(z(c)\,\iota(m)k),\qquad
 P_f(c,y)=\sqrt{\delta(c)}\,V_f(c,y).
\]
These are `relativeTailValue` and `relativeTailProfile`. With the split cutoff \(\chi_T\) of `RelativeSplitChamber`, `relativeTailKernel` is \(\chi_T(c)V_g(c,y)\overline{V_f(c,y)}\).

`IsRelativeTailSection` says that a continuous \(L^2(Y)\)-valued function \(u\) represents \(P_f(c,\cdot)\) at every height, with a finite expansion in decreasing polynomial exponential modes. Such a function is unique. `RepresentsEigenrow.relative_sections` supplies one for every truncation parameter at which the diagonal kernel is integrable in \(y\) for almost every \(c\). The list of exponents and polynomial degree bound can be chosen before the truncation parameter.

## Derivation

Rational invariance and continuity of the representative give measurability of relative truncation. On the open split chamber the cutoff equals one, so diagonal integrability gives a square-integrable profile for almost every height there. `RelativeTruncationModes` places every scalar profile in a single finite-dimensional polynomial exponential space. The good heights separate this space by continuity and the identity theorem on a nonempty open set. `exists_hilbertProfiles_of_separating` therefore reconstructs the Hilbert-valued function everywhere, including the walls and the exterior of the chamber.

For the sections of two representatives, `IsRelativeTailSection.pair` proves
\[
 \delta(c)\int_Y \chi_T(c)V_g(c,y)\overline{V_f(c,y)}\,dy
 = \chi_T(c)\langle u_f(c),u_g(c)\rangle.
\]
The proof uses the integral formula for the \(L^2\) inner product, substitutes the representatives almost everywhere at the fixed height and multiplies the two square roots of the density.
