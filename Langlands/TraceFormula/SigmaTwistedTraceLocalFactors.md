# Local test factors for the σ-twisted globalization

This module builds the local components of the global test function used in
`SigmaTwistedTraceGlobalizationProof`: the factor at a finite place `p` of `K` with a single
place of `L` above it, carrying a given function `φ` with nonzero twisted trace, and the factor
at a split place, detecting supercuspidal local components. Both are given as families of
functions `F₀ w` on the upper completions `GL_{r+1}(L_w)`, `w | p`, whose grouped lower factor
`cyclicLowerTestFactor` on the local points of `W = Res_{L/K} GL_{r+1}` at `p` has nonzero local
twisted orbital integrals (`LocalTwistedOrbitalNonvanishingAt`) on a nonempty open set. That is
the input format of `exists_cyclicConvolution_twistedOrbital_ne_zero_of_four` (module
`CyclicAdelicFourPlaceTensor`) and of the four-place global test of `SigmaTwistedTraceGlobalTest`.

Throughout, `K_p ⊗_K L` carries its module topology over `K_p`, `σp = id ⊗ s` for
`s ∈ Aut(L/K)`, `GL_{r+1}(K_p ⊗_K L)` carries the Borel σ-algebra, and the local points of `W`
at `p` are identified with `GL_{r+1}(K_p ⊗_K L)` by `localPointsEquiv` (as a topological group
isomorphism, `localPointsHomeomorph`). Under this identification the twist of `W` by `s`
(`unitGaloisAut`) is the entrywise action of `σp` (`localPointsEquiv_twist`).

## Tensor products over at most one index

`singletonTensorPullbackEquiv`. For an index type `J` with at most one element, `j : J`, ring
maps `h i : B → C i` and representations `ρ i` of `GL_n(C i)`, the tensor product
`tensorPullbackRepresentation n h ρ` of the pulled-back representations is equivalent to the
pullback of `ρ j` along `GL_n(h j)`; the underlying linear map is
`PiTensorProduct.subsingletonEquiv j`.

`exists_twistedDistribution_ne_zero_of_subsingleton`. In this situation, an admissible
`tensorPullbackRepresentation n h ρ` with an isomorphism `A` onto its `σ`-conjugate and
`tr (·(φ) ∘ A) ≠ 0` gives the same for the pullback of `ρ j`: admissibility passes along the
equivalence (`isAdmissible_of_equiv`), `A` is transported (`SigmaIntertwiner.transport`), and the
twisted trace is unchanged (`twistedDistribution_eq_of_equivalent`).

## Exposed split supercuspidal factors

`exists_splitSupercuspidalFactors`. Let `F` be a nonarchimedean local field of characteristic
zero and `n = r + 1`. There are Schwartz–Bruhat functions `χ₀, …, χ_l` on `GL_n(F)` such that

1. `χ₀` has vanishing constant terms (`HasVanishingConstantTerms`);
2. if irreducible admissible representations `ρ₀, …, ρ_l` of `GL_n(F)` (on spaces in any
   universe `uW`) have a tensor product `ρ`, read on `GL_n(F^{l+1})` through the coordinate
   projections, which is admissible and has an isomorphism `A` onto its conjugate by the cyclic
   shift (`splitCyclicShift`) with `tr (ρ(χ₀ ⊗ ⋯ ⊗ χ_l) ∘ A) ≠ 0` for some Haar measure, then every
   `ρᵢ` is supercuspidal;
3. there is a nonempty open set `U ⊆ GL_n(F^{l+1})` of σ-elliptic elements at which the
   σ-orbital integral of `χ₀ ⊗ ⋯ ⊗ χ_l` (`splitTensorTest`) is nonzero for every Haar measure and
   every compatible pair of measures on the σ-centralizer and the quotient.

Construction. `χ₀` is the selection test `selectionTest ϖ ψ A₀` of the module
`Langlands.Representation.AffineGeneric.SelectionTest`, for a uniformizer `ϖ`, a nontrivial
additive character `ψ` of the residue field and a matrix `A₀` with nonzero Kloosterman sum
(`exists_kloosterman_ne_zero`). Each of `χ₁, …, χ_l` is the normalized indicator `e` of a compact
open subgroup under which `χ₀` is bi-invariant. Then `e * e = e` and `χ₀ * e = χ₀`, so the
convolution product `χ₀ * χ₁ * ⋯ * χ_l` is `χ₀` (`convolutionProduct_cons_of_idempotent`).

- (1) is `hasVanishingConstantTerms_selectionTest`.
- (2): a nonzero twisted trace against the split tensor gives `ρᵢ(χⱼ) ≠ 0` for all `i` and `j`
  (`integratedAction_ne_zero_of_twistedDistribution_splitTensorTest_ne_zero`), in particular
  `ρᵢ(χ₀) ≠ 0`, and this forces `ρᵢ` to be supercuspidal
  (`isSupercuspidal_of_integratedAction_selectionTest_ne_zero`).
- (3): `U` is the set of `δ` whose ordered product of split coordinates
  `δ₀ δ₁ ⋯ δ_l` (`splitGLCoordinates`) lies in the open selection set
  `{γ ∈ iwahoriRadical r | coordProd ϖ γ = A₀}`; it is open (`isOpen_selectionSet`) and nonempty
  (`selectionSet_nonempty`, with the point `(γ, 1, …, 1)`). Every element of the selection set is
  regular elliptic (`isRegularElliptic_of_coordProd_ne_zero`) and has nonzero orbital integral of
  `χ₀`, hence of the convolution product, for every compatible measure
  (`orbitalIntegral_selectionTest_ne_zero`). `sigmaOrbitalIntegral_splitTensor_ne_zero_of_prod_mem`
  turns this into σ-ellipticity of `δ` and nonvanishing of the σ-orbital integral of the split
  tensor at `δ`.

This is the content of the Library's `splitSupercuspidalTest` (module
`Langlands.BaseChange.SplitSupercuspidalSelection`) with the factors `χᵢ` exposed, so that the
upper-place factors at a split place of a number field can be read off.

## Compatible measures at σ-regular elements

`exists_isCompatible_of_isSigmaRegular`. For a cyclic `F`-algebra `E` (`IsCyclicAlgebra σ l`)
over a nonarchimedean local field of characteristic zero, a Haar measure `μ` on `GL_n(E)` and a
σ-regular `δ`, there are a left and right invariant Haar measure on the σ-centralizer of `δ` and a
quotient measure compatible with `μ`. They are the measures of the regular orbital profile
`regularOrbitalProfileExistence` at `δ`.

`localTwistedOrbitalNonvanishingAt_of_sigmaRegular`. Let `b` be an isomorphism of topological
groups from the local points of an affine group scheme `G` over `K` at a finite place `p` onto
`GL_n(B)`, for a cyclic algebra `B` over a nonarchimedean local field, carrying the twist by an
automorphism `a` of `G` to the entrywise action of `σ`. If `b x` is σ-regular and the σ-orbital
integrals of `f` at `b x` are nonzero for every compatible choice of measures with a Haar measure
`μE`, then `f ∘ b` has nonzero local twisted orbital integral at `x`. The proof takes the
compatible measures of the previous lemma and applies `localTwistedOrbitalNonvanishingAt_of_equiv`
(module `LocalTwistedOrbitalTransport`).

## Split coordinates and twisted traces

`exists_twistedDistribution_ne_zero_of_splitCoordinates`. Let `e : E ≃ F^{m+1}` be an
isomorphism of `F`-algebras with `e(σ y)ᵢ = e(y)_{i+1}` (indices mod `m + 1`), and
`κ : GL_{r+1}(E) ≃ GL_{r+1}(F^{m+1})` the induced isomorphism (`generalLinearRingEquiv`). Let
`ρ₀, …, ρ_m` be representations of `GL_{r+1}(F)`. If their tensor product read on `GL_{r+1}(E)`
through the coordinates of `e` is admissible and has an isomorphism `A` onto its `σ`-conjugate
with `tr (·(φ₀ ∘ κ) ∘ A) ≠ 0` for a Haar measure `μ`, then the tensor product read on
`GL_{r+1}(F^{m+1})` through the coordinate projections is admissible and has an isomorphism `A'`
onto its conjugate by the cyclic shift with `tr (·(φ₀) ∘ A') ≠ 0` for the Haar measure `κ_* μ`.
Admissibility passes along `κ⁻¹` (`isAdmissible_comp_continuousMulEquiv`), `A'` is
`SigmaIntertwiner.ofGeneralLinearRingEquiv`, and `twistedDistribution_comp_equiv` compares the
two traces.

## The factor at a place with one place above it

`exists_uniquePlaceWeilTest`. Let `p` be a finite place of `K` with a single place `w` of `L`
above it and `s` a generator of a cyclic structure of degree `l` on `L/K`
(`IsCyclicAlgebra s l`). Let `μE` be a Haar measure on `GL_{r+1}(K_p ⊗_K L)` and `φ` a
Schwartz–Bruhat function on it such that `tr (τ(φ) ∘ A) ≠ 0` for some irreducible admissible
`τ` and isomorphism `A : τ ≅ τ^{σp}`. Then there are upper factors `F₀` and a nonempty open set
`U` of local points of `W` at `p` such that the lower factor of `F₀` has nonzero local twisted
orbital integrals (for the twist by `s`) at every point of `U`, and equals `φ` read through
`localPointsEquiv`.

Proof. `K_p ⊗_K L` is a cyclic `K_p`-algebra for `σp` (`isCyclicAlgebra_localGalois`).
`twistedTraceOrbitalNonvanishingReduction`, applied to the local integrability of twisted
characters `twistedCharacterLocalIntegrability`, gives a nonempty open set `U_E` of σ-regular
elements of `GL_{r+1}(K_p ⊗_K L)` at which the σ-orbital integrals of `φ` are nonzero for every
compatible choice of measures. The factor at the place `w' | p` (there is only one) is `φ` read on
`GL_{r+1}(L_{w'})` through the inverse of the completion isomorphism `K_p ⊗_K L ≅ L_{w'}`
(`tensorUniqueCompletion`). Its lower factor is `φ ∘ b` for `b = localPointsHomeomorph`, and
`U = b⁻¹(U_E)`. `localTwistedOrbitalNonvanishingAt_of_sigmaRegular` gives the nonvanishing on
`U`.

## The factor at a split place

`exists_splitPlaceWeilTest`. Let `p` be a finite place of `K` at which
`K_p ⊗_K L ≅ K_p^{m+1}` with `σp` acting by the cyclic shift (`IsCyclicShiftSplit`). There are a
Schwartz–Bruhat function `fv` on `GL_{r+1}(K_p ⊗_K L)`, upper factors `F₀` and a nonempty open set
`U` of local points of `W` at `p` such that:

- if irreducible admissible local realizations `Π_w` of `GL_{r+1}(L_w)` (`w | p`) have a tensor
  product `ρp`, read on `GL_{r+1}(K_p ⊗_K L)` through the components of `finiteTensorMap p`, with
  `tr (ρp(fv) ∘ A) ≠ 0` for some isomorphism `A : ρp ≅ ρp^{σp}` and some Haar measure, then every
  `Π_w` is supercuspidal;
- the lower factor of `F₀` has nonzero local twisted orbital integrals at every point of `U`, and
  equals `fv` read through `localPointsEquiv`;
- some `F₀ w` has vanishing constant terms.

Proof. Let `e : K_p ⊗_K L ≃ K_p^{m+1}` be the splitting, `κ` the induced isomorphism of
`GL_{r+1}`, and `χ` the factors of `exists_splitSupercuspidalFactors`. Then
`fv = (χ₀ ⊗ ⋯ ⊗ χ_m) ∘ κ`. `exists_splitUpperMatrixCoordinates` (module `SplitUpperPlaceTests`)
gives a bijection `a` between the places above `p` and the coordinates and, for each `w`, an
isomorphism `GL_{r+1}(K_p) ≅ GL_{r+1}(L_w)` matching the matrix components of `finiteTensorMap p`
with the split coordinates and preserving vanishing constant terms; `F₀ w` is `χ_{a(w)}` read
through it. The lower factor of `F₀` is then the split tensor composed with
`β = localSplitGLHomeomorph ∘ localPointsHomeomorph`, which carries the twist to the cyclic shift.

- Detection: the places above `p` are matched with the coordinates by `splitPlaceCoordinates`,
  and `splitPlaceTensorEquiv` identifies `ρp` with the tensor product of the `Π_w`, each read on
  `GL_{r+1}(K_p)` through `K_p ≅ L_w` (bijective by
  `completionMap_bijective_of_cyclicShiftSplit`), in the coordinates of `e`. These factors are
  irreducible and admissible (`isIrreducible_comp_degreeOne_iff`,
  `isAdmissible_comp_continuousMulEquiv` with `degreeOneGeneralLinearEquiv`).
  `exists_twistedDistribution_ne_zero_of_splitCoordinates` moves the nonzero twisted trace to
  `GL_{r+1}(K_p^{m+1})`, where part (2) of `exists_splitSupercuspidalFactors` makes all factors
  supercuspidal, and `isSupercuspidal_of_cyclicShiftSplit` returns to the `Π_w`.
- Nonvanishing: `U = β⁻¹(U₀)` for the set `U₀` of part (3). Its points are σ-elliptic, hence
  σ-regular, and `localTwistedOrbitalNonvanishingAt_of_sigmaRegular` applies (the split algebra is
  cyclic for the shift, `isCyclicAlgebra_splitCyclicShift`).
- Vanishing constant terms: the factor `F₀ (a⁻¹ 0)` is `χ₀` read through an isomorphism that
  preserves vanishing constant terms.

## Origin

The factor at the place with one place above it is step 1 of the proof of the target statement
`SigmaTwistedTraceGlobalizationStatement` (see its Markdown): from `tr (τ(φ) ∘ A) ≠ 0`, the
local integrability of the twisted character and the twisted Weyl integration formula
(Henniart–Lemaire, *Changement de base et induction automorphe pour `GL_n` en caractéristique
non nulle*, Mém. SMF 124 (2011), II.2.10) give nonzero σ-orbital integrals of `φ` on an open set
of σ-regular elements, the condition used in II.6.16 there. The split-place factor is step 2
there: it replaces the condition (3′) of Arthur–Clozel, *Simple algebras, base change, and the
advanced theory of the trace formula* (1989), Chapter 1 (printed p. 14), with a tensor whose first
factor detects supercuspidality and whose other factors are idempotents, and its σ-orbital
integrals are computed by the comparison of Arthur–Clozel, Chapter 1, §5 (printed pp. 48–49), as
in Lemma 2.5 there. The lemmas on tensor products, compatible measures and coordinate transport
are internal bookkeeping for these two constructions.
