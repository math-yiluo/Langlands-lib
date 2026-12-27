# The full chamber product on the split diagonal Levi

Let $D$ be the diagonal torus in $\mathrm{SL}_2(F)$ over a locally compact
nontrivially normed ultrametric field with uniformizer. Use its character
coordinates $P=T\times\mathbb T^{\mathrm{Unit}}$ at fixed central
restriction, with $T$ the set of compact-unit labels. The measures on the
circle and on the compact-unit quotient are invariant probabilities.

For `OrbitFunction` data $b$ on $P$, `orbitSynthesis` sums the
single-orbit Schwartz tests from `SLTwoDiagonalSynthesis` over the finite
set of labels. Linearity of the character integrals and
`character_synthesize` give `transform_orbitSynthesis` at every $p\in P$,
including the labels outside that set. Write $U(b)$ for this test.

## Two factors and a common chamber parameter

Let $c,d$ be two `ChamberSpectrum` families on $P$ for the same root
set and Levi space of relative rank one. Use $c^0,c_M,d^0,d_M$ for
their common values at zero and weighted limits as functions of the
respective character variables. The hypotheses on the germs ensure
all four are `OrbitFunction` data by `ChamberSpectrum`. The second family
is understood to include the contragredient parameter and conjugated
test when it comes from traces.

`chamberLift` constructs the paired test

$$
  U(c_M)\otimes\overline{U(\overline{d^0})}
  + U(c^0)\otimes\overline{U(\overline{d_M})}.
$$

For all $p,q\in P$, `eval_chamberLift` identifies the image with

$$
  c_M(p)d^0(q)+c^0(p)d_M(q)
  = \lim_{\Lambda\to0}
      \sum_S \frac{c_{p,S}(\Lambda)d_{q,S}(\Lambda)}
                      {\theta_S(\Lambda)}.
$$

The conjugation in `TensorSum.eval` cancels the conjugation of the
right-hand spectral functions. The equality with the common-parameter
weight follows from `ChamberTrace.weighted_pair`. The precise limit
through the common denominator domain is `hasWeight_chamberLift`.

`sumOrbital_eq_chamberLift` compares with any finite presentation
satisfying the same limit for **all pairs**. Uniqueness of the limit
and surjectivity of the parametrization give equality of the two full
images. `sumOrbital_congr` now gives pointwise equality on the group
diagonal for closed central subgroup, continuous character and weakly
regular compact quotient probability. For `sumSpectral_chamberLift`,
the limit hypothesis on $J_t(p)$ is needed only at $q=p$.

## Conditional trace identity

`corrected_trace_chamberLift` uses the trivial central subgroup on $D$
and Haar measure of mass one on the diagonal units. Assume the geometric
volume expansion and integrability of the proper orbital term from
`SLTwoDiagonalCorrection`, the diagonal chamber limit for $J_t$, and
the spectral expansion $J=\mathrm{disc}-\tfrac12\int_P J_t\,dP$, with
the sum of the orbit probabilities. Then the constructed test $s$ gives

$$
  J_{\rm ell}
    -\tfrac12 \int_{D_{\rm reg}} (J_D(\gamma)-s(\gamma,\gamma))\,dt(\gamma)
    = \mathrm{disc}.
$$

Here $J_D$ is `volumeOrbital` for height measure scaled by the inverse
uniformizer step. Both the corrected orbital density and $J_t$ are
integrable, and the corrected proper character vanishes pointwise.
These follow from `corrected_trace` by the spectral diagonal comparison
and the unit torus index. The theorem does not construct the ambient
expansions or the chamber spectra of the ambient tests.
