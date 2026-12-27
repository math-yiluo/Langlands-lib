# Invariant character image for the diagonal torus

Let $D$ be the split diagonal torus of $\mathrm{SL}_2(F)$. Use the
locally compact nontrivially normed ultrametric field, choice of uniformizer,
closed subgroup $Z$ of norm-one units, continuous character $\zeta$ on
$i(Z)$ and measures of `SLTwoDiagonalDistribution`. In particular the
Borel quotients carry the measure $dm$ normalized by weakly regular left
invariant probability on the compact unit quotient. The twist measure
$\nu$ is left invariant probability on the circle.

`transform` is the complex linear map taking a central Schwartz test $f$
to its character integrals $T_f(\chi)$ on the whole unitary character
fibre over $\zeta$. Linearity uses integrability of each descended product
$f\chi$. For this torus the common kernel of these evaluations is zero.
Indeed, if every character integral vanishes, the spectral sum of
`SLTwoDiagonalTrace` with both tests equal to $f$ gives
\[
 \int_{D/i(Z)} |f(x)|^2\,dm(x)=0.
\]
The real part of the continuous self-pairing is nonnegative and hence zero
almost everywhere. Positivity of the Haar measure on every nonempty open
set upgrades this to pointwise vanishing. Evaluating at every coset
representative gives $f=0$. Thus `toImage` is a linear equivalence onto
`Image`, the range of the simultaneous transform. This realizes the
quotient by the common kernel algebraically.

For two functions $a,b$ in this image, `invariantPairing` integrates
$a(\chi_{\tau,z})\overline{b(\chi_{\tau,z})}$ for the Borel orbit measure
of `LatticeTorusOrbits`. Taking preimages under `toImage` and applying
`distribution_spectral` proves integrability and identifies this pairing
on transforms with the truncated distribution. `invariantPairing_geometric`
identifies it with the geometric integral of the product of the recovered
tests, conjugating the second. These are the two descriptions of the
invariant pairing for the torus, which has no proper Levi corrections.
