import Langlands.BaseChange.SphericalUnitConstantTerm
import Langlands.BaseChange.CyclicInductionSplitConstantTermMatching
import Langlands.BaseChange.SplitPlaceAuxiliaryTests
import Langlands.TraceFormula.CyclicInductionInertSphericalTensorMatching
import Langlands.TraceFormula.CyclicInductionLocalAlgebras
import Langlands.TraceFormula.CyclicInductionFiniteLevel
import Langlands.TraceFormula.CyclicInductionIntegralBasis
import Langlands.TraceFormula.CyclicInductionUniformTraceComparison
import Langlands.TraceFormula.SplitPlaceSphericalTransport
import Langlands.TraceFormula.SplitUpperPlaceCoordinates

/-! # Matching integral unit tests in cyclic automorphic induction -/

noncomputable section

open NumberField IsDedekindDomain MeasureTheory
open Langlands.Automorphic.Unramified Langlands.BaseChange Langlands.Correspondence
open Langlands.GeneralLinear Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Unramified
open Langlands.HarmonicAnalysis Langlands.RankinSelberg Langlands.BaseChange.TwistedVanDijk
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

open SplitSphericalTransport

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

private local instance {A : Type u} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    MeasurableSpace (GeneralLinear n A) := borel _
private local instance {A : Type u} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    BorelSpace (GeneralLinear n A) := ⟨rfl⟩

private theorem sphericalUnitConstantTerm_of_topologicalData {p : ℕ} [Fact p.Prime]
    (F : PadicField.{u} p) (T : F.TopologicalData) (hT : T = F.canonicalTopologicalData)
    {k r : ℕ} {m : Fin k → ℕ} (h : ∑ i, (m i + 1) = r + 1) :
    letI : TopologicalSpace F.Carrier := T.topology
    letI : ValuativeRel F.Carrier := T.valuativeRel
    letI : IsNonarchimedeanLocalField F.Carrier := T.localField
    ∀ f : SchwartzBruhat (GeneralLinear (r + 1) F.Carrier),
      (∀ x, f x = (1 : SphericalHeckeAlgebra F r) x) →
      ∀ y : (succBlockShape m h).Levi F.Carrier,
        normalizedParabolicConstantTerm F.Carrier (succBlockShape m h) f y =
          (leviIntegralCompacts F.Carrier (succBlockShape m h) : Set _).indicator (fun _ => 1) y := by
  subst T
  intro f hf y
  let : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
  let : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
  let : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
  let g : SchwartzBruhat (GeneralLinear (r + 1) F.Carrier) :=
    (Hecke.HeckeAlgebra.Corner.toBiInvariant (sphericalHaar F r) (sphericalOpenSubgroup F r)
      (sphericalOpenSubgroup_isCompact F r) 1).val
  have hfg : f = g := by
    ext x
    exact hf x
  rw [hfg]
  exact sphericalUnitConstantTerm F h y

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] (v : Langlands.Global.FinitePlace K) {l m : ℕ}

set_option hygiene false in local notation "Fᵥ" => v.adicCompletion K
set_option hygiene false in local notation "Eᵥ" => LocalBaseChangeAlgebra K L (.inr v)
set_option hygiene false in local notation "W" => FinitePlacesAbove L v
set_option hygiene false in local notation "P" => CompletionPadic.padicField v
set_option hygiene false in local notation "r" => (m + 1) * l + m
set_option hygiene false in local notation "B" => cyclicInductionSplitBlockShape (m + 1) (l + 1)
  (Nat.succ_pos m)
set_option hygiene false in local notation "μG" => finiteIntegralHaar K (r + 1) v
set_option hygiene false in local notation "μH" => finiteWeilProductHaar K L (m + 1) v

private local instance : Algebra Fᵥ Eᵥ := LocalBaseChangeAlgebra.algebra K L (.inr v)
private local instance : ValuativeRel Fᵥ := (CompletionPadic.topologicalData v).valuativeRel
private local instance : IsNonarchimedeanLocalField Fᵥ :=
  (CompletionPadic.topologicalData v).localField
private local instance : MeasurableSpace ((B).Levi Fᵥ) := borel _
private local instance : BorelSpace ((B).Levi Fᵥ) := ⟨rfl⟩

private theorem localIntegral_eq_integralGL (n : ℕ) :
    (FiniteAdelicGL.localIntegral K (n + 1) v).toSubgroup = integralGL Fᵥ (n + 1) :=
  (FiniteAdelicGL.localIntegral_eq_sphericalSubgroup K v n).trans
    (sphericalOpenSubgroup_eq_integralGL P n)

private theorem finiteSphericalTest_one_eq_indicator (n : ℕ) (g : GeneralLinear (n + 1) Fᵥ) :
    finiteSphericalTest v n 1 g =
      (glUnitSet K (n + 1) (.inr v)).indicator (fun _ => (1 : ℂ)) g := by
  rw [finiteSphericalTest_apply, sphericalHecke_one_apply]
  exact congrArg (fun S : Subgroup (GeneralLinear (n + 1) Fᵥ) =>
    (S : Set _).indicator (fun _ => (1 : ℂ)) g) (localIntegral_eq_integralGL v n).symm

variable (c : Eᵥ ≃ₐ[Fᵥ] (Fin (l + 1) → Fᵥ)) (hc : Continuous c) (hc' : Continuous c.symm)

set_option hygiene false in
local notation "eH" => cyclicInductionSplitLeviContinuousEquiv (Nat.succ_pos m) c hc hc'

set_option maxHeartbeats 2200000 in
private theorem splitLevi_preimage_integralCompacts :
    (eH) ⁻¹' (leviIntegralCompacts Fᵥ B : Set ((B).Levi Fᵥ)) =
      localUnitSet K L (m + 1) (.inr v) := by
  have hCoordinates := splitUpperPlaceCoordinates K L v (l + 1) c
  obtain ⟨index, completion, hCompletion, _, hProjection⟩ := hCoordinates
  ext x
  change (eH) x ∈ (leviIntegralCompacts Fᵥ B : Set ((B).Levi Fᵥ)) ↔
    x ∈ GeneralLinearGroup.integralSubgroup _ _
  rw [coe_leviIntegralCompacts, mem_integralSubgroup_localIntegers_iff]
  have hq (q : W) :
      Matrix.GeneralLinearGroup.map
        ((Pi.evalRingHom (fun q' : W => q'.1.adicCompletion L) q).comp
          (finiteTensorMap (L := L) v).toRingHom) x ∈
        GeneralLinearGroup.integralSubgroup (Fin (m + 1)) (q.1.adicCompletionIntegers L).toSubring ↔
      (eH) x (index q) ∈ integralGL Fᵥ (m + 1) := by
    have hBij : Function.Bijective (FiniteExtension.completionMap v q.1) := by
      rw [← show (completion q : Fᵥ → q.1.adicCompletion L) =
        FiniteExtension.completionMap v q.1 from funext (hCompletion q)]
      exact (completion q).bijective
    have hMap : Matrix.GeneralLinearGroup.map
        ((Pi.evalRingHom (fun q' : W => q'.1.adicCompletion L) q).comp
          (finiteTensorMap (L := L) v).toRingHom) x =
        splitGeneralLinearEquiv v q hBij (m + 1) ((eH) x (index q)) := by
      apply Units.ext
      apply Matrix.ext
      intro i j
      rw [splitGeneralLinearEquiv_apply, cyclicInductionSplitLeviContinuousEquiv_apply]
      exact (hProjection (x i j) q).trans (hCompletion q _)
    rw [hMap]
    exact (SetLike.ext_iff.mp (FiniteAdelicGL.localIntegral_eq_sphericalSubgroup L q.1 m) _).trans
      ((splitGeneralLinearEquiv_mem_sphericalSubgroup_iff v q hBij m _).trans
        (SetLike.ext_iff.mp (sphericalOpenSubgroup_eq_integralGL P m) _))
  refine ⟨fun h q => (hq q).mpr (h (index q)), fun h i => ?_⟩
  obtain ⟨q, rfl⟩ := index.surjective i
  exact (hq q).mp (h q)

include hc hc' in
set_option maxHeartbeats 2000000 in
private theorem splitUnitMatching_normalized (τ : Eᵥ ≃ₐ[Fᵥ] Eᵥ)
    (b : Module.Basis (Fin (l + 1)) Fᵥ Eᵥ) (e : Eᵥ)
    (hτ : IsCyclicAlgebra τ (l + 1)) (hShift : ∀ x, c (τ x) = splitCyclicShift Fᵥ (l + 1) (c x))
    (hUnit : IsUnit e) (hSign : τ e = (-1) ^ ((m + 1) * ((l + 1) - 1)) * e) :
    AreWeightedTransferMatching (algebraRestrictionEmbedding b (m + 1)) 1
      (algebraInductionTransferFactor (LocalField.residueNormalizedAbsoluteValue Fᵥ).toMonoidHom b 1 τ e)
      μG μH ((glUnitSet K (r + 1) (.inr v)).indicator 1)
      ((localUnitSet K L (m + 1) (.inr v)).indicator 1) := by
  have hPre := splitLevi_preimage_integralCompacts (m := m) v c hc hc'
  let C := leviIntegralCompacts Fᵥ B
  have hOpen : IsOpen (C : Set ((B).Levi Fᵥ)) :=
    isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_standardMaximalCompact Fᵥ (m + 1))
  let ν := (μH).map (eH)
  let : ν.IsHaarMeasure := (eH).isHaarMeasure_map μH
  have hMeas : Measurable ((eH) : GeneralLinear (m + 1) Eᵥ → (B).Levi Fᵥ) :=
    (eH).continuous.measurable
  have hHaar : ν = orbitalDescentLeviHaar Fᵥ B := by
    refine ((Measure.haarMeasure_eq_iff C ν).mpr ?_).symm
    change (μH).map (eH) (C : Set ((B).Levi Fᵥ)) = 1
    rw [Measure.map_apply hMeas hOpen.measurableSet, hPre]
    exact finiteWeilProductHaar_self K L (m + 1) v
  have hG : μG (integralGL Fᵥ (r + 1) : Set (GeneralLinear (r + 1) Fᵥ)) = 1 :=
    (congrArg (fun S : Subgroup (GeneralLinear (r + 1) Fᵥ) => μG (S : Set _))
      (localIntegral_eq_integralGL v r)).symm.trans (finiteIntegralHaar_self K (r + 1) v)
  let φ := finiteSphericalTest v r 1
  have hMatch := cyclicInductionSplitConstantTermMatching (Nat.succ_pos m) c hc hc' τ b e
    hτ hShift hUnit hSign μG μH hG hHaar φ
  have hLower : (φ : GeneralLinear (r + 1) Fᵥ → ℂ) = (glUnitSet K (r + 1) (.inr v)).indicator 1 :=
    funext (finiteSphericalTest_one_eq_indicator v r)
  have hUpper : normalizedParabolicConstantTerm Fᵥ B φ ∘ (eH) =
      (localUnitSet K L (m + 1) (.inr v)).indicator 1 := by
    funext x
    have hTerm := sphericalUnitConstantTerm_of_topologicalData P (CompletionPadic.topologicalData v)
      (CompletionPadic.topologicalData_eq_canonicalTopologicalData v)
      (m := fun _ : Fin (l + 1) => m) (B).sum_eq φ (finiteSphericalTest_apply v r 1) ((eH) x)
    refine hTerm.trans ?_
    change (C : Set ((B).Levi Fᵥ)).indicator (fun _ => (1 : ℂ)) ((eH) x) = _
    rw [← hPre]
    exact (Set.indicator_comp_right ((eH) : GeneralLinear (m + 1) Eᵥ → (B).Levi Fᵥ)
      (s := (C : Set _)) (g := fun _ => (1 : ℂ)) (x := x)).symm
  rw [← hLower, ← hUpper]
  exact hMatch

private theorem haar_eq_of_unit_volume {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (ν μ : Measure G) [ν.IsHaarMeasure] [μ.IsHaarMeasure]
    (C : Set G) (hν : ν C = 1) (hμ : μ C = 1) : ν = μ := by
  have h := Measure.isMulLeftInvariant_eq_smul ν μ
  have hc := congrArg (fun η : Measure G => η C) h
  rw [hν, Measure.smul_apply, hμ, ENNReal.smul_def, smul_eq_mul, mul_one] at hc
  have hc₁ : Measure.haarScalarFactor ν μ = 1 := by exact_mod_cast hc.symm
  exact h.trans (by rw [hc₁, one_smul])

variable [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)]
  (σ : L ≃ₐ[K] L) (b : Module.Basis (Fin (l + 1)) K L) (e₀ : L)
  (χ : HeckeCharacter K) (hχ : χ.IsUnitary)

/-- Local unit matching with arbitrary Haar measures giving the two integral
subgroups mass one. -/
def HasCyclicInductionSphericalUnitMatchingAt : Prop :=
  ∀ (νG : Measure (GeneralLinear (r + 1) Fᵥ)) (νH : Measure (GeneralLinear (m + 1) Eᵥ)),
    νG.IsHaarMeasure → νH.IsHaarMeasure →
    νG (glUnitSet K (r + 1) (.inr v)) = 1 → νH (localUnitSet K L (m + 1) (.inr v)) = 1 →
    AreWeightedTransferMatching (algebraRestrictionEmbedding
      (show Module.Basis (Fin (l + 1)) Fᵥ Eᵥ from b.baseChange Fᵥ) (m + 1))
      ((cyclicInductionPlaceCharacter χ hχ (.inr v)).comp GeneralLinear.determinant)
      (cyclicInductionPlaceFactor b χ hχ σ e₀ (.inr v)) νG νH
      ((glUnitSet K (r + 1) (.inr v)).indicator 1) ((localUnitSet K L (m + 1) (.inr v)).indicator 1)

set_option maxHeartbeats 2700000 in
private theorem sphericalUnitMatching_at
    (hFL : CyclicInductionFundamentalLemmaStatement.{u,u})
    (hPrime : (l + 1).Prime) (hσ : IsCyclicAlgebra σ (l + 1)) (hNorm : χ.HasNormKernel L)
    (hLarge : r + 1 < CompletionPadic.residuePrime v)
    (hBasis : ∀ (w : W) (hw : ∀ q, q = w) (x : w.1.adicCompletion L),
      x ∈ w.1.adicCompletionIntegers L ↔
        ∀ i, (inductionBasisAtUniquePlace w hw b).repr x i ∈ v.adicCompletionIntegers K)
    (hNZ : e₀ ≠ 0) (hSign : σ e₀ = (-1) ^ ((m + 1) * ((l + 1) - 1)) * e₀)
    (hRam : ∀ q : W, q.1.asIdeal.ramificationIdx (𝓞 K) = 1 ∧
      algebraMap L (q.1.adicCompletion L) e₀ ∈ q.1.adicCompletionIntegers L ∧
      algebraMap L (q.1.adicCompletion L) e₀⁻¹ ∈ q.1.adicCompletionIntegers L) :
    HasCyclicInductionSphericalUnitMatchingAt (m := m) v σ b e₀ χ hχ := by
  classical
  intro νG νH hνG hνH hMassG hMassH
  let : νG.IsHaarMeasure := hνG
  let : νH.IsHaarMeasure := hνH
  let : Module.Finite Fᵥ Eᵥ := LocalBaseChangeAlgebra.moduleFinite K L (.inr v)
  let : IsModuleTopology Fᵥ Eᵥ := LocalBaseChangeAlgebra.isModuleTopology K L (.inr v)
  let : LocallyCompactSpace (GeneralLinear (m + 1) Eᵥ) :=
    generalLinear_locallyCompactSpace_of_finite Fᵥ Eᵥ (m + 1)
  let : SecondCountableTopology (GeneralLinear (m + 1) Eᵥ) :=
    generalLinear_secondCountableTopology_of_finite Fᵥ Eᵥ (m + 1)
  have hG := haar_eq_of_unit_volume νG μG (glUnitSet K (r + 1) (.inr v)) hMassG
    (finiteIntegralHaar_self K (r + 1) v)
  have hH := haar_eq_of_unit_volume νH μH (localUnitSet K L (m + 1) (.inr v)) hMassH
    (finiteWeilProductHaar_self K L (m + 1) v)
  rw [hG, hH]
  have hCases := (cyclicInductionLocalAlgebras σ (l + 1) hPrime hσ).1 v
  rcases hCases with ⟨⟨c, hShift⟩, hDegree⟩ | ⟨w, hw, _⟩
  · let τ : Eᵥ ≃ₐ[Fᵥ] Eᵥ := tensorFactorAut Fᵥ σ
    let bD : Module.Basis (Fin (l + 1)) Fᵥ Eᵥ := b.baseChange Fᵥ
    let eD : Eᵥ := Algebra.TensorProduct.includeRight e₀
    let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
    have hτ : IsCyclicAlgebra τ (l + 1) := hσ.scalarExtension Fᵥ
    have hUnit : IsUnit eD :=
      (isUnit_iff_ne_zero.mpr hNZ).map (Algebra.TensorProduct.includeRight : L →ₐ[K] Eᵥ)
    have hEig : τ eD = (-1) ^ ((m + 1) * ((l + 1) - 1)) * eD := by
      change (Algebra.TensorProduct.includeRight : L →ₐ[K] Eᵥ) (σ e₀) = _
      rw [hSign, map_mul, map_pow, map_neg, map_one]
    let : TopologicalSpace (Fᵥ ⊗[K] L) := LocalBaseChangeAlgebra.topologicalSpace K L (.inr v)
    let : IsModuleTopology Fᵥ (Fᵥ ⊗[K] L) := ⟨rfl⟩
    have hc : Continuous c := continuous_splitCoordinates v c
    have hc' : Continuous c.symm := continuous_splitCoordinates_symm v c
    have hCoordinates := splitUpperPlaceCoordinates K L v (l + 1) c
    obtain ⟨index, _, _, _, _⟩ := hCoordinates
    let w : W := index.symm 0
    let : w.1.asIdeal.LiesOver v.asIdeal := w.2
    have hκ : cyclicInductionPlaceCharacter χ hχ (.inr v) = 1 := by
      apply MonoidHom.ext
      intro a
      change a ∈ (cyclicInductionPlaceCharacter χ hχ (.inr v)).ker
      rw [cyclicInductionPlaceCharacter_ker_finite v w χ hχ hNorm]
      refine ⟨Units.map (algebraMap Fᵥ (w.1.adicCompletion L)).toMonoidHom a, ?_⟩
      apply Units.ext
      let a' : Fᵥˣ := a
      change Algebra.norm Fᵥ (algebraMap Fᵥ (w.1.adicCompletion L) a'.val) = a'.val
      rw [Algebra.norm_algebraMap, hDegree w, pow_one]
    have hFactor : cyclicInductionPlaceFactor (m := m + 1) b χ hχ σ e₀ (.inr v) =
        algebraInductionTransferFactor (LocalField.residueNormalizedAbsoluteValue Fᵥ).toMonoidHom
          bD 1 τ eD := by
      unfold cyclicInductionPlaceFactor
      rw [hκ, cyclicInductionPlaceAbs_finite_eq_residueNormalizedAbsoluteValue v]
      rfl
    rw [hFactor, hκ, MonoidHom.one_comp]
    exact splitUnitMatching_normalized v c hc hc' τ bD eD hτ hShift hUnit hEig
  · have hInsertion := cyclicInductionInertSphericalTensorMatching (m := m) v w hw σ b e₀ χ hχ
      hFL hσ hNorm (hRam w).1 hLarge (hBasis w hw) hNZ hSign (hRam w).2.1 (hRam w).2.2
    obtain ⟨A, hMatch, _⟩ := hInsertion
    let f : GeneralLinear (m + 1) Eᵥ → ℂ :=
      fun x => A 1 (finiteTensorGLCoordinates K L v (m + 1) x w)
    have hUpper : f = (localUnitSet K L (m + 1) (.inr v)).indicator 1 := by
      funext x
      change A 1 (finiteTensorGLCoordinates K L v (m + 1) x w) = _
      rw [map_one, ← finiteSphericalTest_apply, finiteSphericalTest_one_eq_indicator]
      have hInt : x ∈ localUnitSet K L (m + 1) (.inr v) ↔
          finiteTensorGLCoordinates K L v (m + 1) x w ∈ glUnitSet L (m + 1) (.inr w.1) := by
        refine (mem_integralSubgroup_localIntegers_iff K L v (m + 1) x).trans ?_
        refine ⟨fun h => h w, fun h q => ?_⟩
        have hq := hw q
        subst q
        exact h
      simp only [Set.indicator_apply, Pi.one_apply, hInt]
    have hLower : (finiteSphericalTest v r 1 : GeneralLinear (r + 1) Fᵥ → ℂ) =
        (glUnitSet K (r + 1) (.inr v)).indicator 1 :=
      funext (finiteSphericalTest_one_eq_indicator v r)
    rw [← hLower, ← hUpper]
    exact hMatch 1

/-- Outside a finite level containing prescribed base and upper places, the
characteristic functions of the two integral subgroups match at any mass-one
Haar normalization. -/
def CyclicInductionSphericalUnitMatchingStatement : Prop :=
  have := ‹IsCyclic (L ≃ₐ[K] L)›;
  have := ‹IsGalois K L›;
  CyclicInductionFundamentalLemmaStatement.{u,u} →
  (l + 1).Prime → IsCyclicAlgebra σ (l + 1) → χ.HasNormKernel L →
  e₀ ≠ 0 → σ e₀ = (-1) ^ ((m + 1) * ((l + 1) - 1)) * e₀ →
  ∀ (T : Finset (Langlands.Global.FinitePlace K)) (U : Finset (Langlands.Global.FinitePlace L)),
    ∃ S : Finset (Langlands.Global.FinitePlace K), T ⊆ S ∧ U ⊆ cyclicInductionUpperLevel (E := L) S ∧
      ∀ p ∉ S, HasCyclicInductionSphericalUnitMatchingAt (m := m) p σ b e₀ χ hχ

set_option maxHeartbeats 1800000 in
theorem cyclicInductionSphericalUnitMatching :
    CyclicInductionSphericalUnitMatchingStatement (m := m) σ b e₀ χ hχ := by
  classical
  intro hFL hPrime hσ hNorm hNZ hSign T U
  have hBasis := cyclicInductionIntegralBasis b
  let B₀ := (Filter.eventually_cofinite.mp hBasis).toFinset
  have hLevel := cyclicInductionFiniteLevel (F := K) (E := L) (T ∪ B₀) U χ e₀ (r + 1)
  obtain ⟨S, hS, hU, hGood⟩ := hLevel
  refine ⟨S, fun p hp => hS (Finset.mem_union_left _ hp), hU, fun p hp => ?_⟩
  have hb : p ∉ B₀ := fun h => hp (hS (Finset.mem_union_right _ h))
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hb
  obtain ⟨_, hLarge, hRam⟩ := hGood p hp
  exact sphericalUnitMatching_at (m := m) p σ b e₀ χ hχ
    hFL hPrime hσ hNorm hLarge hb hNZ hSign hRam

end Langlands.TraceFormula
