import Langlands.TraceFormula.CyclicInductionFactoredSpectralLevel

/-!
# Factored spectral comparison for cyclic automorphic induction

For an extension `L/K` of number fields of degree `l + 1` (cyclic in the application),
`H = GL_{m+1}` over `L` and `G = GL_{(m+1)(l+1)}` over `K`, this file combines the trace identity
for tensor tests (`CyclicInductionTensorTraceComparison`) with the spherical expansions of the
ordinary cuspidal trace of `H` and of the determinant-twisted cuspidal trace of `G`. For fixed
tests at a finite set `s` of finite places of `K`, and spherical tests inserted at further
places `p ∉ s` whose upper transfers are finite sums of tensors of spherical functions at the
places of `L` above `p`, the two expansions are summable, with sums in the ratio `(l + 1) · c`.
See `CyclicInductionFactoredSpectralComparison.md`.
-/

noncomputable section

universe u uι

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct CompactlySupported Classical
open Langlands.Global hiding InfinitePlace FinitePlace
open Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.BaseChange Langlands.Hecke Langlands.HarmonicAnalysis Langlands.Unramified

namespace Langlands.TraceFormula

open GlobalizationTensor
open scoped Langlands.TraceFormula.PlaceCompletion

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000

open CyclicInductionFactored

attribute [local instance] CyclicInductionFactored.factoredSpectralAffine
  CyclicInductionFactored.factoredSpectralSmooth CyclicInductionFactored.factoredSpectralMeasurable
  CyclicInductionFactored.factoredSpectralBorel CyclicInductionFactored.factoredSpectralLocallyCompact
  CyclicInductionFactored.factoredSpectralTotallyDisconnected
  CyclicInductionFactored.factoredSpectralHaar

section Comparison

open Langlands.JacquetLanglands

attribute [local instance] generalLinearInductionMatchingIsAffine
  generalLinearInductionMatchingSmooth generalLinearInductionMatchingPlaceMeasurable
  generalLinearInductionMatchingPlaceBorel generalLinearInductionMatchingLocalMeasurable
  generalLinearInductionMatchingLocalBorel

attribute [local instance] CyclicInductionFactored.factoredSpectralMatrixMeasurable
  CyclicInductionFactored.factoredSpectralMatrixBorel

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

variable [FiniteDimensional K L] (l : ℕ) (b : Module.Basis (Fin (l + 1)) K L) (m : ℕ)

set_option hygiene false in
local notation "N" => ((m + 1) * l + m + 1)
set_option hygiene false in
local notation "Hₙ" => cyclicBaseGroup L (m + 1)
set_option hygiene false in
local notation "Gₙ" => cyclicBaseGroup K N

variable (hPDL hPDK : ParabolicDynamicStatement.{u})
  (TH : CommGroupScheme (Spec (CommRingCat.of L))) (iH : TH.toGrp ⟶ Hₙ)
  (hiH : Function.Injective (characterRestrict iH)) [(characterRestrict iH).range.FiniteIndex]
  (IH : Type u) [Fintype IH] (eH : TH.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) IH)
  (hcH : IsCentral iH) [(Measure.haar : Measure (normOneSubgroup L Hₙ)).IsMulRightInvariant]
  (TG : CommGroupScheme (Spec (CommRingCat.of K))) (iG : TG.toGrp ⟶ Gₙ)
  (hiG : Function.Injective (characterRestrict iG)) [(characterRestrict iG).range.FiniteIndex]
  (IG : Type u) [Fintype IG] (eG : TG.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) IG)
  (hcG : IsCentral iG) [(Measure.haar : Measure (normOneSubgroup K Gₙ)).IsMulRightInvariant]
  (detChar : HeckeCharacter K) (hdetChar : detChar.HasFiniteOrder)
  (μG : (i : Place K) → Measure (GeneralLinear N (placeCompletion K i)))
  (μH : (i : Place K) → Measure (GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L i)))
  (Δ : (i : Place K) → GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L i) → ℂ)
  (νK : Measure (InfiniteAdelicGL K N)) (νL : Measure (InfiniteAdelicGL L (m + 1)))
  (s : Finset (Langlands.Global.FinitePlace K)) (c : ℝ)

set_option hygiene false in
local notation "SU" => numberFieldExceptionalPreimage (L := L) s
set_option hygiene false in
local notation "TailK" => {p : Langlands.Global.FinitePlace K // p ∉ s}
set_option hygiene false in
local notation "TailL" => {w : Langlands.Global.FinitePlace L // w ∉ SU}
set_option hygiene false in
local notation "dK" => GeneralLinearGroupPoints.infiniteHomeomorph K N
set_option hygiene false in
local notation "dL" => GeneralLinearGroupPoints.infiniteHomeomorph L (m + 1)
set_option hygiene false in
local notation "mInfK" => νK.map (dK).symm
set_option hygiene false in
local notation "mInfL" => νL.map (dL).symm
set_option hygiene false in
local notation "hGL" => isConnectedReductive_generalLinear L (Fin (m + 1))
set_option hygiene false in
local notation "hGK" => isConnectedReductive_generalLinear K (Fin N)
set_option hygiene false in
local notation "SL" => fullAEL2CuspidalSubmodule L Hₙ hPDL hGL TH iH hiH IH eH hcH
set_option hygiene false in
local notation "UL" => baseSpectralIntegralSubgroup L (m + 1)
set_option hygiene false in
local notation "UK" => baseSpectralIntegralSubgroup K N
set_option hygiene false in
local notation "FactorsL" P => RestrictedCuspidalTraceFactors L Hₙ hPDL hGL TH iH hiH IH eH hcH
  UL (baseSpectralFiniteHaar L (m + 1)) mInfL Measure.haar P
set_option hygiene false in
local notation "FactorsK" P => RestrictedCuspidalTraceFactors K Gₙ hPDK hGK TG iG hiG IG eG hcG
  UK (baseSpectralFiniteHaar K N) mInfK Measure.haar P
set_option hygiene false in
local notation "ωK" => (adelicUnitaryDeterminant K N detChar hdetChar).toMonoidHom
set_option hygiene false in
local notation "hΓK" =>
  adelicUnitaryDeterminant_trivial_positiveRational K N detChar hdetChar TG iG IG eG
set_option hygiene false in
local notation "SpectraK" => GeneralLinearCharacterCuspidalSpectra K N hPDK TG iG hiG IG eG hcG ωK
  hΓK (adelicUnitaryDeterminant K N detChar hdetChar).continuous
  (adelicUnitaryDeterminant_trivial_radical K N detChar hdetChar hPDK)
set_option hygiene false in
local notation "JL" => (positiveQuotientCharacterMultiplier K (cyclicBaseGroup K ((m + 1) * (l + 1)))
  TG iG hiG IG eG hcG ωK hΓK
  (adelicUnitaryDeterminant K N detChar hdetChar).continuous).toContinuousLinearEquiv.toContinuousLinearMap
set_option hygiene false in
local notation "JK" => (positiveQuotientCharacterMultiplier K Gₙ TG iG hiG IG eG hcG ωK hΓK
  (adelicUnitaryDeterminant K N detChar hdetChar).continuous).toContinuousLinearEquiv.toContinuousLinearMap
set_option hygiene false in
local notation "FixedK" D => {Q : (D).summands // (D).perm Q = Q}
set_option hygiene false in
local notation "emb[" i "]" => algebraRestrictionEmbedding
  (show Module.Basis (Fin (l + 1)) (placeCompletion K i) (LocalBaseChangeAlgebra K L i) from
    b.baseChange (placeCompletion K i)) (m + 1)
set_option hygiene false in
local notation "ωloc[" i "]" => MonoidHom.comp ωK ((AdelicGroupPoints.ofPlace K Gₙ i).comp
  (localGLEquiv K N i).symm.toMonoidHom)
set_option hygiene false in
local notation "unitL" => fun w => TestFunction.characteristic (UL w).isClopen
  (isCompact_glIntegralSubgroup L (m + 1) w)
set_option hygiene false in
local notation "unitK" => fun p => TestFunction.characteristic (UK p).isClopen
  (isCompact_glIntegralSubgroup K N p)

set_option maxHeartbeats 1000000 in
/-- **Factored spectral comparison for cyclic induction.** Fix the data of the spherical
expansion of the ordinary cuspidal trace of `GL_{m+1}` over `L` outside the places above `s`,
and of the determinant-twisted cuspidal trace of `GL_{(m+1)(l+1)}` over `K` outside `s`
(their summation clauses `CuspidalSphericalExpansionSums` and
`DeterminantSphericalExpansionSums`). Suppose that the tests of `CyclicInductionLevelTests` at
every level `∞ ∪ s'` with `s ⊆ s'` satisfy the trace identity with the scalar `c` and the
multiplier by the determinant character. Take tensor tests as in
`CyclicInductionTensorTraceComparisonStatement`, with smooth archimedean factors, and insert
at a finite set `T` of places `p ∉ s` the spherical test `h p` below and, above, the finite
combination `u p` of tensors of spherical functions at the places of `L` above `p`, matched
with `h p`. The two summation clauses use the supplied algebra characters `χ_L`, `χ_K`
and the complex-linear automorphisms `AK` in the twisted traces. The upper weights are
the unit-tail weights times `∏_{p ∈ T}` of the combined values
`∑_α (u p α) ∏_{q | p} χ_L(α_q)`. The lower weights are the unit-tail twisted weights
times `∏_{p ∈ T} χ_K(h p)`. Both families are summable, and the upper sum equals
`(l + 1) · c` times the lower sum. -/
def CyclicInductionFactoredSpectralComparisonStatement : Prop :=
  ∀ (DL : Set (Submodule ℂ SL)) [∀ Q : DL, CompleteSpace Q.val] (CL : ∀ Q : DL, FactorsL Q.val)
    (χL : ∀ (_ : {Q : DL // ∀ w : TailL, fixedVectors ((CL Q).ρ w.1) (UL w.1).toSubgroup ≠ ⊥})
      (w : TailL), SphericalHeckeAlgebra (CompletionPadic.padicField w.1) m →ₐ[ℂ] ℂ),
  CuspidalSphericalExpansionSums L m hPDL TH iH hiH IH eH hcH mInfL Measure.haar SU DL CL χL →
  ∀ (DK : SpectraK) [∀ Q : DK.summands, CompleteSpace Q.val] (CK : ∀ Q : FixedK DK, FactorsK Q.val.val)
    (badK : (FixedK DK) → Finset (Langlands.Global.FinitePlace K))
    (AK : ∀ (Q : FixedK DK) p, (CK Q).V p ≃ₗ[ℂ] (CK Q).V p) (cK : (FixedK DK) → ℂ)
    (χK : ∀ (_ : {Q : FixedK DK // ∀ p : TailK, fixedVectors ((CK Q).ρ p.1) (UK p.1).toSubgroup ≠ ⊥})
      (p : TailK), SphericalHeckeAlgebra (CompletionPadic.padicField p.1) ((m + 1) * l + m) →ₐ[ℂ] ℂ),
  DeterminantSphericalExpansionSums K ((m + 1) * l + m) hPDK TG iG hiG IG eG hcG mInfK Measure.haar s
    detChar hdetChar DK CK badK AK cK χK →
  (∀ s' : Finset (Langlands.Global.FinitePlace K), s ⊆ s' →
    CyclicInductionLevelTests K L (l + 1) b (m + 1) hPDL hPDK hGL TH iH hiH IH eH hcH hGK TG iG hiG
      IG eG hcG ωK μG μH Δ (numberFieldLevelPlaces K s')
      (CyclicInductionTraceIdentity K L (l + 1) (m + 1) TH iH hiH IH eH hcH TG iG hiG IG eG hcG JL c)) →
  νK.IsHaarMeasure → νL.IsHaarMeasure →
  ∀ (bK : ∀ a : Langlands.Global.InfinitePlace K, C_c(GL (Fin N) a.Completion, ℂ))
    (bL : ∀ w : Langlands.Global.InfinitePlace L, C_c(GL (Fin (m + 1)) w.Completion, ℂ)),
  (∀ a, IsSmoothInfiniteLocalTest a (bK a)) → (∀ w, IsSmoothInfiniteLocalTest w (bL w)) →
  ∀ (aK aK' : ArchimedeanGL.SmoothCompactKernel K N)
    (aL aL' : ArchimedeanGL.SmoothCompactKernel L (m + 1)),
    convolutionIntegral νK aK.val.val aK'.val.val =
      (archimedeanTensorTest K N bK : InfiniteAdelicGL K N → ℂ) →
    convolutionIntegral νL aL.val.val aL'.val.val =
      (archimedeanTensorTest L (m + 1) bL : InfiniteAdelicGL L (m + 1) → ℂ) →
    (∀ a : Langlands.Global.InfinitePlace K,
      AreWeightedTransferMatching emb[.inl a] ωloc[.inl a] (Δ (.inl a)) (μG (.inl a))
        (μH (.inl a)) (bK a)
        (fun x => ∏ w : InfinitePlacesAbove L a,
          bL w.1 (infiniteWeilMatrixCoordinates K L a (m + 1) x w))) →
  ∀ (fK : ∀ v : s, SchwartzBruhat (FiniteLocalGL K N v)) {Idx : Type uι} [Fintype Idx]
    (cU : Idx → ℂ) (fL : Idx → ∀ w : SU, SchwartzBruhat (FiniteLocalGL L (m + 1) w))
    (FU : ∀ v : s, SchwartzBruhat (GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr v.1)))),
    (∀ x : ∀ v : s, GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr v.1)),
      ∑ k, cU k * ∏ v, finiteWeilLocalTensorTest K L (m + 1) s (fL k) v (x v) =
        ∏ v, FU v (x v)) →
    (∀ v : s, AreWeightedTransferMatching emb[.inr v.1] ωloc[.inr v.1] (Δ (.inr v.1))
      (μG (.inr v.1)) (μH (.inr v.1)) (fK v) (FU v)) →
    (∃ v₀ : s, (∀ g, fK v₀ g ≠ 0 → IsRegularSemisimple g) ∧
      ∀ h, FU v₀ h ≠ 0 → IsRegularSemisimple (emb[.inr v₀.1] h)) →
    (∃ v : s, HasVanishingConstantTerms (fK v : FiniteLocalGL K N v → ℂ)) →
    (∃ w : SU, ∀ k, HasVanishingConstantTerms (fL k w : FiniteLocalGL L (m + 1) w → ℂ)) →
    (∃ v : s, ∀ g, fK v g ≠ 0 → IsRegularElliptic g) →
    (∃ w : SU, ∀ k g, fL k w g ≠ 0 → IsRegularElliptic g) →
  ∀ (hbK : Integrable ((archimedeanTensorTest K N bK : InfiniteAdelicGL K N → ℂ) ∘ dK) mInfK)
    (hbL : Integrable
      ((archimedeanTensorTest L (m + 1) bL : InfiniteAdelicGL L (m + 1) → ℂ) ∘ dL) mInfL)
    (T : Finset TailK)
    (h : ∀ p : TailK, SphericalHeckeAlgebra (CompletionPadic.padicField p.1) ((m + 1) * l + m))
    (u : ∀ p : TailK,
      (∀ q : FinitePlacesAbove L p.1, SphericalHeckeAlgebra (CompletionPadic.padicField q.1) m) →₀ ℂ),
    (∀ p ∈ T, AreWeightedTransferMatching emb[.inr p.1] ωloc[.inr p.1] (Δ (.inr p.1))
      (μG (.inr p.1)) (μH (.inr p.1)) (finiteSphericalTest p.1 ((m + 1) * l + m) (h p))
      (fun x : GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr p.1)) =>
        (u p).sum fun α z => z * ∏ q : FinitePlacesAbove L p.1,
          finiteSphericalTest q.1 m (α q) (finiteTensorGLCoordinates K L p.1 (m + 1) x q))) →
    ∃ A B : ℂ,
      HasSum (fun Q : {Q : DL // ∀ w : TailL, fixedVectors ((CL Q).ρ w.1) (UL w.1).toSubgroup ≠ ⊥} =>
        (∑ k, cU k * (((CL Q.1).scale : ℂ) *
          archimedeanFactorTrace (C := CL Q.1) (hb := hbL) *
          ∏ w ∈ SU ∪ (CL Q.1).exceptional,
            Character.distribution (baseSpectralFiniteHaar L (m + 1) w) ((CL Q.1).ρ w)
              ((CL Q.1).admissible w)
              (if hw : w ∈ SU then baseSpectralFiniteTest L (m + 1) w (fL k ⟨w, hw⟩)
                else unitL w))) *
          ∏ p ∈ T, (u p).sum fun α z => z * ∏ q, χL Q (tailPlaceAbove K L p q) (α q)) A ∧
      HasSum (fun Q : {Q : FixedK DK // ∀ p : TailK, fixedVectors ((CK Q).ρ p.1) (UK p.1).toSubgroup ≠ ⊥} =>
        (cK Q.1 * archimedeanFactorTrace (C := CK Q.1) (hb := hbK) *
          ∏ p ∈ s ∪ badK Q.1,
            twistedDistribution (baseSpectralFiniteHaar K N p) ((CK Q.1).ρ p) ((CK Q.1).admissible p)
              (AK Q.1 p).toLinearMap
              (if hp : p ∈ s then baseSpectralFiniteTest K N p (fK ⟨p, hp⟩) else unitK p)) *
          ∏ p ∈ T, χK Q p (h p)) B ∧
      A = ((l + 1 : ℕ) : ℂ) * (c : ℂ) * B

set_option hygiene false in
local notation "G'" => cyclicBaseGroup K ((m + 1) * (l + 1))

set_option hygiene false in
local notation "hωK" => (adelicUnitaryDeterminant K N detChar hdetChar).continuous

/-- Changing the value of a sum along an equation. -/
private theorem hasSum_of_eq {β : Type*} {f : β → ℂ} {a a' : ℂ} (hf : HasSum f a) (e : a = a') :
    HasSum f a' :=
  e ▸ hf

/-- Expanding a sum times a product over `T` of finitely supported sums into a sum over the
choices of one element of each support (`sum_prod_finsupp_expand`, with the product over `T`
written as a product over the elements of `T`). -/
private theorem sum_mul_prod_finsupp_eq {Ix τ : Type*} [Fintype Ix] [DecidableEq τ]
    {β : τ → Type*} (T : Finset τ) (u : ∀ p, β p →₀ ℂ) (c X : Ix → ℂ) (Y : ∀ p, β p → ℂ) :
    (∑ k, c k * X k) * ∏ p ∈ T, (u p).sum (fun a z => z * Y p a) =
      ∑ k : Ix × (∀ p : T, (u p.1).support),
        (c k.1 * ∏ p, u p.1 (k.2 p).1) * (X k.1 * ∏ p : T, Y p.1 (k.2 p).1) := by
  rw [← Finset.prod_coe_sort T]
  exact (sum_prod_finsupp_expand T u c X (fun p a => Y p.1 a)).symm

set_option maxHeartbeats 1000000 in
/-- The expansion of the determinant-twisted cuspidal trace of the lower tensor test at the
enlarged level `s ∪ T`. -/
private theorem lowerExpansionAtLevel
    (DK : SpectraK) [∀ Q : DK.summands, CompleteSpace Q.val]
    (CK : ∀ Q : FixedK DK, FactorsK Q.val.val)
    (badK : (FixedK DK) → Finset (Langlands.Global.FinitePlace K))
    (AK : ∀ (Q : FixedK DK) p, (CK Q).V p ≃ₗ[ℂ] (CK Q).V p) (cK : (FixedK DK) → ℂ)
    (χK : ∀ (_ : {Q : FixedK DK // ∀ p : TailK, fixedVectors ((CK Q).ρ p.1) (UK p.1).toSubgroup ≠ ⊥})
      (p : TailK), SphericalHeckeAlgebra (CompletionPadic.padicField p.1) ((m + 1) * l + m) →ₐ[ℂ] ℂ)
    (hKexp : DeterminantSphericalExpansionSums K ((m + 1) * l + m) hPDK TG iG hiG IG eG hcG mInfK
      Measure.haar s detChar hdetChar DK CK badK AK cK χK)
    (hνK : νK.IsHaarMeasure)
    (bK : ∀ a : Langlands.Global.InfinitePlace K, C_c(GL (Fin N) a.Completion, ℂ))
    (hbKs : ∀ a, IsSmoothInfiniteLocalTest a (bK a))
    (hbK : Integrable ((archimedeanTensorTest K N bK : InfiniteAdelicGL K N → ℂ) ∘ dK) mInfK)
    (fK : ∀ v : s, SchwartzBruhat (FiniteLocalGL K N v)) (T : Finset TailK)
    (h : ∀ p : TailK, SphericalHeckeAlgebra (CompletionPadic.padicField p.1) ((m + 1) * l + m))
    (z : ℂ)
    (hpkg : LowerLevelPackage K N hPDK TG iG hiG IG eG hcG ωK hΓK hωK
      (restrictedSphericalLevel K s T) bK (levelLowerTests K ((m + 1) * l + m) T fK h) z) :
    HasSum (fun Q : {Q : FixedK DK // ∀ p : TailK,
        fixedVectors ((CK Q).ρ p.1) (UK p.1).toSubgroup ≠ ⊥} =>
        (cK Q.1 * archimedeanFactorTrace (C := CK Q.1) (hb := hbK) *
          ∏ p ∈ s ∪ badK Q.1,
            twistedDistribution (baseSpectralFiniteHaar K N p) ((CK Q.1).ρ p) ((CK Q.1).admissible p)
              (AK Q.1 p).toLinearMap
              (if hp : p ∈ s then baseSpectralFiniteTest K N p (fK ⟨p, hp⟩) else unitK p)) *
          ∏ p ∈ T, χK Q p (h p)) z := by
  have hpkg' := lowerLevelPackage_restricted K ((m + 1) * l + m) hPDK TG iG hiG IG eG hcG ωK hΓK
    hωK T bK fK h z hpkg
  obtain ⟨hφN, htcN, hcuspN, htrN⟩ := hpkg'
  have hArchK (Q : FixedK DK) : IsTraceClass (integratedIsometricAction mInfK (CK Q).σ
      (CK Q).archNorm (CK Q).archMeas _ hbK) := by
    have hocc := (CK Q).archOccurrence
    obtain ⟨j, -, hj⟩ := hocc
    exact schemeArchimedeanTraceTransport K Gₙ hPDK hGK TG iG hiG IG eG hcG K N
      (GeneralLinearGroupPoints.adelicHomeomorph K N) dK νK (CK Q).σ (CK Q).archNorm
      (CK Q).archMeas (GeneralLinearGroupPoints.adelicHomeomorph_ofInfinite K N)
      (generalLinearCuspidalArchimedeanTraceClass K ((m + 1) * l + m) hPDK hGK TG iG hiG IG eG
        hcG) (CK Q).archIrreducible ⟨j, hj⟩ (archimedeanSmoothTensor bK hbKs) hbK
  have hLower := hasSum_of_eq (hKexp _ hbK hArchK
    (fun p => if hp : p ∈ s then baseSpectralFiniteTest K N p (fK ⟨p, hp⟩) else unitK p) T h
    hφN htcN hcuspN) htrN
  refine hLower.congr_fun fun Q => ?_
  have hpadK (p : Langlands.Global.FinitePlace K) :
      paddedSphericalTests s (fun p => if hp : p ∈ s then
          baseSpectralFiniteTest K N p (fK ⟨p, hp⟩) else unitK p)
        unitK (fun p : TailK => baseSpectralSphericalTest K ((m + 1) * l + m) p.1) ∅
        (fun _ => 1) p =
      if hp : p ∈ s then baseSpectralFiniteTest K N p (fK ⟨p, hp⟩) else unitK p := by
    by_cases hp : p ∈ s <;> simp [paddedSphericalTests, hp]
  simp only [hpadK]

set_option maxHeartbeats 1000000 in
/-- The expansions of the ordinary cuspidal traces of the upper tensor tests at the places above
the enlarged level `s ∪ T`, combined with the coefficients of the grouped upper test. -/
private theorem upperExpansionAtLevel
    (DL : Set (Submodule ℂ SL)) [∀ Q : DL, CompleteSpace Q.val] (CL : ∀ Q : DL, FactorsL Q.val)
    (χL : ∀ (_ : {Q : DL // ∀ w : TailL, fixedVectors ((CL Q).ρ w.1) (UL w.1).toSubgroup ≠ ⊥})
      (w : TailL), SphericalHeckeAlgebra (CompletionPadic.padicField w.1) m →ₐ[ℂ] ℂ)
    (hLexp : CuspidalSphericalExpansionSums L m hPDL TH iH hiH IH eH hcH mInfL Measure.haar SU DL
      CL χL)
    (hνL : νL.IsHaarMeasure)
    (bL : ∀ w : Langlands.Global.InfinitePlace L, C_c(GL (Fin (m + 1)) w.Completion, ℂ))
    (hbLs : ∀ w, IsSmoothInfiniteLocalTest w (bL w))
    (hbL : Integrable
      ((archimedeanTensorTest L (m + 1) bL : InfiniteAdelicGL L (m + 1) → ℂ) ∘ dL) mInfL)
    {Idx : Type uι} [Fintype Idx]
    (cU : Idx → ℂ) (fL : Idx → ∀ w : SU, SchwartzBruhat (FiniteLocalGL L (m + 1) w))
    (T : Finset TailK)
    (u : ∀ p : TailK,
      (∀ q : FinitePlacesAbove L p.1, SphericalHeckeAlgebra (CompletionPadic.padicField q.1) m) →₀ ℂ)
    (hk : ∀ k : Idx × (∀ p : T, (u p.1).support), Integrable (fun g => test L (m + 1)
        (numberFieldExceptionalPreimage (L := L) (restrictedSphericalLevel K s T))
        (archimedeanTensorTest L (m + 1) bL) (levelUpperTests K L m T fL u k)
        (GeneralLinearGroupPoints.adelicHomeomorph L (m + 1) g))
        (Measure.haar : Measure (AdelicGroupPoints L Hₙ)))
    (hktc : ∀ k, IsTraceClass
      (haarQuotientL2IntegratedAction L Hₙ TH iH hiH IH eH hcH Measure.haar _ (hk k)))
    (hkcusp : ∀ k x,
      haarQuotientL2IntegratedAction L Hₙ TH iH hiH IH eH hcH Measure.haar _ (hk k) x ∈ SL) :
    HasSum (fun Q : {Q : DL // ∀ w : TailL, fixedVectors ((CL Q).ρ w.1) (UL w.1).toSubgroup ≠ ⊥} =>
        (∑ k, cU k * (((CL Q.1).scale : ℂ) *
          archimedeanFactorTrace (C := CL Q.1) (hb := hbL) *
          ∏ w ∈ SU ∪ (CL Q.1).exceptional,
            Character.distribution (baseSpectralFiniteHaar L (m + 1) w) ((CL Q.1).ρ w)
              ((CL Q.1).admissible w)
              (if hw : w ∈ SU then baseSpectralFiniteTest L (m + 1) w (fL k ⟨w, hw⟩)
                else unitL w))) *
          ∏ p ∈ T, (u p).sum fun α z => z * ∏ q, χL Q (tailPlaceAbove K L p q) (α q))
      (∑ k : Idx × (∀ p : T, (u p.1).support), (cU k.1 * ∏ p, u p.1 (k.2 p).1) *
        operatorTrace
          (haarQuotientL2IntegratedAction L Hₙ TH iH hiH IH eH hcH Measure.haar _ (hk k))) := by
  have hArchL (Q : DL) : IsTraceClass (integratedIsometricAction mInfL (CL Q).σ
      (CL Q).archNorm (CL Q).archMeas _ hbL) := by
    have hocc := (CL Q).archOccurrence
    obtain ⟨j, -, hj⟩ := hocc
    exact schemeArchimedeanTraceTransport L Hₙ hPDL hGL TH iH hiH IH eH hcH L (m + 1)
      (GeneralLinearGroupPoints.adelicHomeomorph L (m + 1)) dL νL (CL Q).σ (CL Q).archNorm
      (CL Q).archMeas (GeneralLinearGroupPoints.adelicHomeomorph_ofInfinite L (m + 1))
      (generalLinearCuspidalArchimedeanTraceClass L m hPDL hGL TH iH hiH IH eH hcH)
      (CL Q).archIrreducible ⟨j, hj⟩ (archimedeanSmoothTensor bL hbLs) hbL
  have hLsum (k : Idx × (∀ p : T, (u p.1).support)) :
      HasSum (fun Q : {Q : DL // ∀ w : TailL, fixedVectors ((CL Q).ρ w.1) (UL w.1).toSubgroup ≠ ⊥} =>
        (((CL Q.1).scale : ℂ) * archimedeanFactorTrace (C := CL Q.1) (hb := hbL) *
          ∏ w ∈ SU ∪ (CL Q.1).exceptional,
            Character.distribution (baseSpectralFiniteHaar L (m + 1) w) ((CL Q.1).ρ w)
              ((CL Q.1).admissible w)
              (paddedSphericalTests SU (fun w => if hw : w ∈ SU then
                  baseSpectralFiniteTest L (m + 1) w (fL k.1 ⟨w, hw⟩) else unitL w)
                unitL (fun w : TailL => baseSpectralSphericalTest L m w.1) ∅ (fun _ => 1) w)) *
          ∏ w ∈ tailPlacesAbove K L T, χL Q w (tailSphericalElement K L m u k.2 w))
        (operatorTrace (haarQuotientL2IntegratedAction L Hₙ TH iH hiH IH eH hcH Measure.haar _
          (hk k))) := by
    have hUpperFacts : ∀ F : AdelicGroupPoints L Hₙ → ℂ,
        (fun g => test L (m + 1)
          (numberFieldExceptionalPreimage (L := L) (restrictedSphericalLevel K s T))
          (archimedeanTensorTest L (m + 1) bL) (levelUpperTests K L m T fL u k)
          (GeneralLinearGroupPoints.adelicHomeomorph L (m + 1) g)) = F →
        ∃ hF' : Integrable F (Measure.haar : Measure (AdelicGroupPoints L Hₙ)),
          IsTraceClass
            (haarQuotientL2IntegratedAction L Hₙ TH iH hiH IH eH hcH Measure.haar F hF') ∧
          (∀ x, haarQuotientL2IntegratedAction L Hₙ TH iH hiH IH eH hcH Measure.haar F hF' x ∈
            SL) ∧
          operatorTrace
              (haarQuotientL2IntegratedAction L Hₙ TH iH hiH IH eH hcH Measure.haar F hF') =
            operatorTrace (haarQuotientL2IntegratedAction L Hₙ TH iH hiH IH eH hcH Measure.haar _
              (hk k)) := by
      rintro F rfl
      exact ⟨hk k, hktc k, hkcusp k, rfl⟩
    have hFacts := hUpperFacts _ (upperLevelTest_eq K L m T bL fL u k)
    obtain ⟨hF', htc, hcusp, htr⟩ := hFacts
    exact hasSum_of_eq (hLexp _ hbL hArchL
        (fun w => if hw : w ∈ SU then baseSpectralFiniteTest L (m + 1) w (fL k.1 ⟨w, hw⟩)
          else unitL w)
        (tailPlacesAbove K L T) (tailSphericalElement K L m u k.2) hF' htc hcusp) htr
  refine (hasSum_sum (s := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
      (hLsum k).mul_left (cU k.1 * ∏ p, u p.1 (k.2 p).1)).congr_fun fun Q => ?_
  have hpad (k₁ : Idx) (w : Langlands.Global.FinitePlace L) :
      paddedSphericalTests SU (fun w => if hw : w ∈ SU then
          baseSpectralFiniteTest L (m + 1) w (fL k₁ ⟨w, hw⟩) else unitL w)
        unitL (fun w : TailL => baseSpectralSphericalTest L m w.1) ∅ (fun _ => 1) w =
      if hw : w ∈ SU then baseSpectralFiniteTest L (m + 1) w (fL k₁ ⟨w, hw⟩) else unitL w := by
    by_cases hw : w ∈ SU <;> simp [paddedSphericalTests, hw]
  have hY (k : Idx × (∀ p : T, (u p.1).support)) :
      ∏ w ∈ tailPlacesAbove K L T, χL Q w (tailSphericalElement K L m u k.2 w) =
        ∏ p : T, ∏ q : FinitePlacesAbove L p.1.1,
          χL Q (tailPlaceAbove K L p.1 q) ((k.2 p).1 q) := by
    rw [prod_tailPlacesAbove K L T]
    exact Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun q _ => by
      rw [tailSphericalElement_tailPlaceAbove K L m u k.2 p q]
  simp only [hpad, hY]
  exact sum_mul_prod_finsupp_eq T u cU _ _

set_option maxHeartbeats 1000000 in
theorem cyclicInductionFactoredSpectralComparison :
    CyclicInductionFactoredSpectralComparisonStatement K L l b m hPDL hPDK TH iH hiH IH eH hcH TG iG
      hiG IG eG hcG detChar hdetChar μG μH Δ νK νL s c := by
  intro DL _ CL χL hLexp DK _ CK badK AK cK χK hKexp hS hνK hνL bK bL hbKs hbLs aK aK' aL aL'
    hKconv hLconv hArch fK Idx _ cU fL FU hSum hFin hv₀ hcK hcL heK heL hbK hbL T h u hT
  have key := levelTraceComparison K L l b m hPDL hPDK TH iH hiH IH eH hcH
    TG iG hiG IG eG hcG detChar hdetChar μG μH Δ νK νL s c hS hνK hνL bK bL aK aK' aL aL' hKconv
    hLconv hArch fK cU fL FU hSum hFin hv₀ hcK hcL heK heL T h u hT
  obtain ⟨hfk, hF, z, hpkg, heq⟩ := key
  choose hk hktc hkcusp using hfk
  have hlin := operatorTrace_integratedIsometricAction_linearCombination Measure.haar
    (haarQuotientL2BoundedRightAction L Hₙ TH iH hiH IH eH hcH)
    (norm_haarQuotientL2BoundedRightAction L Hₙ TH iH hiH IH eH hcH)
    (haarQuotientL2Orbit_aestronglyMeasurable L Hₙ TH iH hiH IH eH hcH Measure.haar)
    (fun k : Idx × (∀ p : T, (u p.1).support) => cU k.1 * ∏ p, u p.1 (k.2 p).1) _ hk hktc hF
  refine ⟨_, z, upperExpansionAtLevel (hLexp := hLexp) (hνL := hνL) (hbLs := hbLs) (hbL := hbL)
      (cU := cU) (fL := fL) (u := u) (hk := hk) (hktc := hktc) (hkcusp := hkcusp),
    lowerExpansionAtLevel (hKexp := hKexp) (hνK := hνK) (hbKs := hbKs) (hbK := hbK) (fK := fK)
      (h := h) (hpkg := hpkg), ?_⟩
  exact hlin.symm.trans heq

end Comparison

end Langlands.TraceFormula
