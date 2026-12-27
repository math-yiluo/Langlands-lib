# Diagonal torus trace identity on central Schwartz tests

This calculation specializes the product Fourier identity of `LatticeCentralTrace`
to the matrix diagonal torus $D$ of $\mathrm{SL}_2(F)$. Assume $F$ is a locally
compact nontrivially normed ultrametric field, with uniformizer $\pi$. Let $Z$
be a closed subgroup of the norm-one units $U$, and $\zeta$ a continuous
circle character of its image $i(Z)$ in $D$. Write $\eta=\zeta\circ i$ on $Z$.
Both tests $f,g$ belong to `π.Schwartz ζ`, so they transform by $\zeta^{-1}$.

Use Borel spaces on $U/Z$ and $D/i(Z)$, a weakly regular left invariant
probability $\mu$ on $U/Z$, and left invariant probability $\nu$ on the
circle, indexed in Lean by `Unit`. Put $dm=$ `π.diagonalMeasure Z μ`.
For each continuous unitary character $\chi$ of $D$ restricting to $\zeta$,
define
\[
  T_f(\chi)=\int_{D/i(Z)} f(x)\chi(x)\,dm(x).
\]
The restriction condition in `Fibre` is on all elements of $Z$.
`fibre_restrict` transports it to $i(Z)$. The products $f\chi$ and
$f\overline g$ thus descend to continuous functions `untwist` and `orbital`.
The compact open level of a Schwartz test gives its continuity.

For $\tau$ a continuous character of $U$ extending $\eta$ and $z$ on the
circle, let $\chi_{\tau,z}(\pi^n u)=\tau(u)z^{-n}$ in field-unit coordinates.
`characters` parametrizes the entire fibre without repetitions. The identity
`hasSum_spectral` is
\[
 \sum_{\tau}\int T_f(\chi_{\tau,z})\overline{T_g(\chi_{\tau,z})}\,d\nu(z)
   =\int_{D/i(Z)} f(x)\overline{g(x)}\,dm(x).
\]
The sum is unordered. `integrable_spectral` and
`summable_integral_norm_spectral` prove integrability on each circle and
summability of the integrals of the absolute values.

`orbital_point` identifies each geometric slice with its compact quotient
integrand. The bound `LatticeTorus.summable_norm_orbital` and `integrate_slices`
give integrability and the formula for the geometric integral. For the
character integral, the absolute value on each slice is bounded by the
summable Schwartz majorant from `slices`, since $|\chi|=1$. Using
`untwist_point` in the resulting series of integrals gives `character_eq`,
with the conjugated lattice character in the Fourier series. The spectral
statements now follow from the integrable Fourier pairing and the absolute
convergence and sum theorems of `LatticeCentralTrace`, applied to the
pullback $\eta$. This treats the torus as a group in its own right. The
weighted characters of the ambient matrix group are outside this identity.
