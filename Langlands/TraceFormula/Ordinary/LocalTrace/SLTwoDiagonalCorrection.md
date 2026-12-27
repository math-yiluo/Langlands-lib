# A torus correction for the ambient SL₂ distribution

Let $D$ denote the diagonal subgroup of $G=\mathrm{SL}_2(F)$ over a locally
compact nontrivially normed ultrametric field. Fix a uniformizer $\pi$ and
put $\ell=-\log\|\pi\|$. The measure on the height line is $\ell^{-1}$ times
Lebesgue measure. The Haar measure $dt$ gives the compact units of $D$ mass one.

The calculation applies the recursion of `SplitSLTwo` to the concrete volume
integrals of `SLTwoVolumeWeight`. Let $s$ be a given finite sum of products of
Schwartz tests on $D$ with trivial central subgroup. Denote its diagonal value
by $s(t,t)$ and its summed truncated distribution by $J^D(s)$ as in
`SLTwoDiagonalSum`. For an ambient pair $f=f_1\otimes\overline{f_2}$ set
\[
  I_s(f)=J^G(f)+\tfrac12 J^D(s),\qquad
  I_{D,s}(t,f)=J^G_D(t,f)-s(t,t).
\]
Here `correctedDistribution` uses `volumeDistribution` for $J^G$, and
`correctedOrbital` uses `volumeOrbital` for $J^G_D$. The coefficient of the
proper Levi in the expansion is $-1/2$ by the Weyl ratio and the rank difference
computed in `SplitSLTwo`. Solving the recursion for the ambient distribution
therefore adds half of the torus distribution.

## Geometric calculation

Assume the volume expansion for this pair and integrability of the volume
orbital integral. `corrected_geometric` proves integrability of $I_{D,s}$ and
\[
  I_s(f)=\operatorname{ellipticTerm}(f)
       -\tfrac12\int_{D_{\mathrm{reg}}} I_{D,s}(t,f)\,dt.
\]
It inserts `sumDistribution_regular`, restricts the volume integral by
`volumeGeometricSide_regular`, and uses integrability of both terms to subtract
under the integral. `corrected_geometric_hecke` obtains these hypotheses from
`SLTwoVolumeExpansionStatement` and `SLTwoConvergenceStatement` in characteristic
zero, with the prescribed Weil quotient measure, locally constant compactly
supported tests of the same central character and $0<\delta\le 2$. The central
character condition there refers to the centre of $G$. The integral over $D$
uses the entire diagonal group as in the volume expansion.

## Character calculation and scope

Use the invariant probability measures of `SLTwoDiagonalSum`, weak regularity
on the compact unit quotient and continuous torus central character. By
`corrected_congr`, equality of the full two-variable transforms of two sums
implies equality of both corrections. For the orbital integrand this follows
from `sumOrbital_congr`, and for the distribution it follows by integration.

For a specified function $J_D(p)$ of torus parameters let
`correctedCharacter` be $J_D(p)-\widehat s(p,p)$, where `sumSpectral` computes
$\widehat s(p,p)$ including conjugation of the second value. Assume
$J_D(p)=\widehat s(p,p)$ for all $p$. This gives vanishing pointwise, and
`sumDistribution_spectral` computes the integral for `LatticeTorus.orbitMeasure`.
The relative Weyl space for the torus itself is zero, so the index from
`CompactTorus.rData` is one by `CompactTorus.index_one`.
`corrected_spectral` assumes the ambient expansion in the form
\[
  J^G(f)=d-\tfrac12\int i^D(p)J_D(p)\,dp.
\]
It proves integrability of the proper term and cancels its integral against the
correction to give $I_s(f)=d$. `corrected_trace` combines the two equalities.

The scalar $d$ stands for the ambient discrete term. The result is conditional
on the indicated expansions, the geometric integrability hypothesis and the
specified diagonal character identity. It does not construct the ambient
spectral data or a lift of a canonical weighted character. The finite-sum
hypothesis limits the class of torus images treated here.
