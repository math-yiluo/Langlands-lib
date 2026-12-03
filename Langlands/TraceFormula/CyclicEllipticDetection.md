# Tempered twisted traces detect σ-elliptic orbital integrals: the global argument

This module contains the global step of the proof of Arthur–Clozel, *Simple Algebras, Base
Change, and the Advanced Theory of the Trace Formula* (1989), Chapter 1, Proposition 2.7
(proof on printed pp. 16–17), for a σ-elliptic element. A cyclic extension of number fields
`L/K` is given, together with a finite place `p₀` where it completes to the local extension
`E/F`. A test function `φ` on `GL_{r+1}(E)` that kills all irreducible tempered twisted
traces is embedded in a global test whose simple twisted trace formula has a single nonzero
geometric term. Its spectral side vanishes. This forces every σ-orbital integral of `φ` at
a σ-elliptic element to vanish. The module derives `False` from a nonzero such orbital
integral, and the local statement follows once a suitable globalization is chosen.

## Helpers

- `eq_one_of_prod_eq_one_of_binary`: if finitely many complex numbers lie in `{0, 1}` and
  their product is `1`, then each of them is `1`.
- `finitePlacePointInclusion_eq_ofPlace`: inserting a local point at a finite place via the
  norm-one construction `finitePlacePointInclusion` equals the adelic insertion `ofPlace`. Both
  have the same components at every place (`ext_atPlace`).
- `cyclicLowerTestFactor_eq_of_prod`: let `ψ` be a family of local tests at the finite places
  of `L` above `p`. Suppose the product of the `ψ w` along the upper components of the adelic
  comparison `cyclicWeilAdelicMap` equals `φ` at the `p`-component, for every adelic point of
  the Weil restriction. Then the lower factor `cyclicLowerTestFactor` built from `ψ` equals
  `φ`. Every local point is the `p`-component of its insertion (`atPlace_ofPlace_same`), and
  `cyclicLowerTestFactor_atPlace` evaluates the lower factor there. The latter uses the
  adelic localization statement `GeneralLinearWeilAdelicLocalizationStatement`, which is a
  hypothesis here.
- `isolateOrbit_of_averageSupport`: a point where the averaged test is nonzero has a
  point of the original test's support with the same local component. The binary
  coarse cutoff equals `1` at that component whenever the finer cutoff is nonzero.
  The resulting orbit witness satisfies the supplied isolation condition.
- `trace_ne_zero_of_geometricTerm`: a trace equal to a single geometric term is
  nonzero when the orbital value is nonzero and the rational covolume is finite.
  Compatibility of the rational measure gives the remaining nonvanishing of the
  covolume.

## The global contradiction

`cyclicEllipticDetection_false` takes the following data.

- The localization statement `hL`.
- A generator `s` of the cyclic extension `L/K` of degree `m + 1`.
- Three distinct finite places `p₀, p₁, p₂` of `K`.
- A bicontinuous ring isomorphism `eE` from the completed tensor algebra
  `LocalBaseChangeAlgebra K L (.inr p₀)` onto a nonarchimedean local field `E` of
  characteristic zero, carrying `s` to the generator `σ` of `E/F` (`hσ : IsCyclicAlgebra σ l`).
- At `p₁` and `p₂`, `K_{p}`-algebra isomorphisms `c₁, c₂` of the completed tensor algebras
  with `K_p^{m+1}` that carry `s` to the cyclic shift `splitCyclicShift`.
- A Haar measure on `GL_{r+1}(E)` and `φ` killing all irreducible admissible tempered twisted
  traces `twistedDistribution` for every `SigmaIntertwiner`.
- A σ-elliptic `δ`, a right-invariant Haar measure on its σ-centralizer and a compatible
  quotient measure, with nonzero σ-orbital integral of `φ`.

The conclusion is `False`. Write `W` for the Weil restriction of `GL_{r+1}` from `L` to `K`
and `Φ` for its adelic comparison with `GL_{r+1}(𝔸_L)`.

The proof proceeds as follows.

1. **Global setup.** `parabolicDynamic` proves the parabolic dynamic statement.
   `isConnectedReductive_weilGroup` shows that `W` is connected reductive, and
   `normOneHaarRightInvariant` gives right invariance of Haar measure on its norm-one subgroup.
   `exists_galoisFixed_centralSplitTorus` provides a central split torus of `W` whose
   positive real points are fixed by the Galois twist `τ` attached to `s`.
2. **Local open sets.** `exists_distinguishedLocalOrbitalNeighborhood` gives an open set `U₀`
   of local points at `p₀`. At each point of `U₀` the local twisted orbital integral of
   `φ ∘ bE` is nonzero, where `bE = weilFinitePlaceGroupEquiv` is the local chart.
   `exists_splitWeilCuspidalTest` gives, at `p₁`, a test `φ₁` that is a product of upper
   factors `ψ₁` with one cuspidal factor at an upper place `w₁`. It also gives an open set
   `U₁` on which the local twisted orbital integrals of `φ₁` are nonzero.
   `splitWeilEllipticProduct_isOpen_nonempty` gives a nonempty open set `U₂` of points at `p₂`
   whose ordered product of split coordinates is regular elliptic.
3. **The rational point.** `exists_cyclicRationalNormOnePoint_mem_three_finite_places`
   chooses `t ∈ GL_{r+1}(L)` whose rational norm-one point `δr` lies in `U₀`, `U₁`, `U₂` at
   the three places. `isSigmaElliptic_of_splitWeil_twistedConj` at `p₂` makes `t` rationally
   σ-elliptic and hence σ-regular. `cyclicWeilAdelicMap_cyclicRationalNormOnePoint`
   identifies `Φ(δr)` with the rational matrix `t`. Then `generalLinearWeilTwistedClosedOrbit`
   shows that the twisted orbit of `δr` is closed, and
   `twistedCentralizer_commutative_of_isSigmaElliptic` shows that its twisted centralizer is
   commutative.
4. **Factors of the global test.** `exists_nonneg_kernel_pos` gives nonnegative archimedean
   kernels `α`, `α'`, positive at `1` and at the archimedean component of `Φ(δr)`.
   `exists_positiveCyclicTestExterior` gives a finite set `S` of places of `L` and
   nonnegative exterior factors `b` positive at `Φ(δr)`.
   `exists_distinguishedUpperPlaceTest` realizes `φ ∘ bE` at the unique upper place over
   `p₀`. The upper factors are combined into a family `Fam F₂` by `Function.update`. It has
   the distinguished factor at `p₀`, `ψ₁` at `p₁`, a variable family `F₂` at `p₂` and `b`
   elsewhere. `archimedeanFiniteTensor_eq_threePlaceTensor` writes every such tensor as
   `φ ∘ bE` at `p₀` times `φ₁` at `p₁` times the lower factor of `F₂` at `p₂`, times an
   exterior factor.
5. **A compact support bound.** `exists_splitWeilOrbitTest` with an empty list of rational
   classes gives a coarse binary cutoff `φc` at `p₂`. It equals `1` at `δr`, and its support
   lies in the locus of regular elliptic ordered products. The set `Ωad` of adelic points `g`
   with `Φ(g)` having archimedean component in `supp α · supp α'` and finite component in the
   support of the finite tensor built from `φc` is compact. It is the preimage of a product
   of compact sets under the homeomorphisms `AdelicGL.split` and `cyclicWeilAdelicEquiv`.
   `positiveAverageOrbitSupport` gives a compact set `Ω₁` of the norm-one subgroup that
   contains the support of the positive-torus average of any test supported in `Ωad`. Each
   such support point also has a point of the test's support with the same finite-place
   components. The compact set `Ω` is `Ω₁` intersected with the closed set where `φc`
   equals `1` at `p₂`. Its points have regular elliptic ordered products at `p₂`.
6. **Isolation.** `exists_isolatingSplitWeilOrbitTest` gives a binary test `φ₂` at `p₂`.
   Its support lies inside that of `φc` and it equals `1` at `δr`. Every rational point
   twisted conjugate into `Ω` at a point where `φ₂` is nonzero is rationally twisted
   conjugate to `δr`. Its upper factors `ψ₂` are binary, and by
   `eq_one_of_prod_eq_one_of_binary` each equals `1` at the upper components of `Φ(δr)`.
7. **The convolution test.** `exists_cyclicConvolution_twistedOrbital_ne_zero` gives a
   compact open subgroup `K'` and the convolution `fC` of `f₁ = α ⊗ 1_{K'}` and
   `f₂ = α' ⊗ (finite tensor of Fam ψ₂)`. `fC` is a tensor with archimedean factor
   `cK = cyclicArchimedeanConvolution`, and its twisted orbital integral at `δr` is nonzero
   for all orbital measure data. By `cyclicArchimedeanConvolution_mem_of_ne_zero` and the
   inclusion `supp φ₂ ⊆ supp φc`, the support of `fC` lies in `Ωad`.
8. **The trace formula.** `cyclicWeil_radicalIntegral_eq_zero_of_tensor` kills the radical
   integrals of `f₂` through its cuspidal factor at `w₁`, and `cyclicAdelicTensor_isHilbertSchmidt`
   gives the Hilbert–Schmidt conditions. `nonempty_twistedGeometricMeasures_of_commutative`
   provides geometric measure data `d₀` at `δr`. The lemma `isolateOrbit_of_averageSupport`
   applies the support description from step 5 and the binary cutoff from step 6. A twisted
   orbit with nonzero average has a point in `Ω₁` whose `p₂`-component agrees with that of a
   point where `fC`, and hence `φ₂`, is nonzero. The coarse cutoff equals `1` at that component,
   so the orbit meets `Ω` and the isolation result applies. The lemma
   `isolatedCyclicConvolution_false` applies
   `generalLinearRationalEllipticSingleOrbitTwistedTrace`. It obtains trace class of the
   integrated operator `R` and identifies `tr(R ∘ S)` with the term for `d₀` evaluated on
   the positive-torus average of the convolution. The orbital integral is nonzero by step 7,
   and the trace formula gives finiteness of the rational covolume in this case.
   `trace_ne_zero_of_geometricTerm` gives the nonvanishing of the trace.
9. **Spectral vanishing.** The test `fC` is `φ ∘ bE` at `p₀` times a function `fw`
   invariant under right translation at `p₀`, by `cyclicTestExterior_mul_finitePlacePointInclusion`
   and `finitePlacePointInclusion_eq_ofPlace`. `cyclicWeil_integratedAction_mem_cuspidal_of_tensor`
   shows that the integrated operator has cuspidal range. The lemma
   `weilTwistedTrace_eq_zero_of_factorization` substitutes the factorization of the convolution
   and applies `weilTwistedTrace_eq_zero_of_tempered` to deduce `tr(R ∘ S) = 0`. This
   contradicts the trace value obtained in step 8.

The argument follows AC's proof, with the modifications below. The spectral side is made
to vanish by `weilTwistedTrace_eq_zero_of_tempered`. That theorem extends the tempered
hypothesis to all irreducible admissible representations by
`twistedDistribution_eq_zero_of_tempered` and applies it to the components at `p₀` of the
cuspidal spectrum. This replaces AC's use of the genericity of those components. The test at `p₁` is a cuspidal test at one upper place rather than a
matrix coefficient. Isolation of the orbit of `δr` uses the regular elliptic product locus
at the separate split place `p₂`. AC instead approximate `δ` by a twisted orbit `δ*` and
use smoothness of twisted orbital integrals near `δ`. Here the open set `U₀` from step 2
contains `δr` at `p₀` and already gives nonvanishing there.
