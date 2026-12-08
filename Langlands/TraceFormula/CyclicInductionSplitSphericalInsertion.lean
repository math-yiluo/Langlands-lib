import Langlands.BaseChange.CyclicInductionSplitConstantTermMatching
import Langlands.BaseChange.SplitPlaceAuxiliaryTests
import Langlands.TraceFormula.CyclicInductionSplitSphericalExpansion
import Langlands.TraceFormula.CyclicTraceLocalHaar
import Langlands.TraceFormula.LocalUnramifiedSphericalTests

/-! # Matching spherical insertion at a split place -/

noncomputable section

open IsDedekindDomain MeasureTheory
open Langlands.Automorphic.Unramified Langlands.BaseChange Langlands.Correspondence
open Langlands.GeneralLinear Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Unramified
open Langlands.HarmonicAnalysis Langlands.RankinSelberg Langlands.BaseChange.TwistedVanDijk
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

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

private theorem sphericalBlockConstantTermTest_of_topologicalData {p : ℕ} [Fact p.Prime]
    (F : PadicField.{u} p) (T : F.TopologicalData) (hT : T = F.canonicalTopologicalData)
    {r : ℕ} (B : BlockShape (r + 1)) (φ : SphericalHeckeAlgebra F r) :
    letI : TopologicalSpace F.Carrier := T.topology
    letI : ValuativeRel F.Carrier := T.valuativeRel
    letI : IsNonarchimedeanLocalField F.Carrier := T.localField
    ∀ f : SchwartzBruhat (GeneralLinear (r + 1) F.Carrier), (∀ x, f x = φ x) →
      ∀ y : B.Levi F.Carrier,
        normalizedParabolicConstantTerm F.Carrier B f y = sphericalBlockConstantTermTest F B φ y := by
  subst T
  intro f hf y
  let : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
  let : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
  let : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
  let g : SchwartzBruhat (GeneralLinear (r + 1) F.Carrier) :=
    (Hecke.HeckeAlgebra.Corner.toBiInvariant (sphericalHaar F r) (sphericalOpenSubgroup F r)
      (sphericalOpenSubgroup_isCompact F r) φ).val
  have hfg : f = g := by
    ext x
    exact hf x
  exact congrArg (fun h => normalizedParabolicConstantTerm F.Carrier B h y) hfg

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] (v : FinitePlace K) {l m : ℕ}

set_option hygiene false in local notation "Fᵥ" => v.adicCompletion K
set_option hygiene false in local notation "Eᵥ" => LocalBaseChangeAlgebra K L (.inr v)
set_option hygiene false in local notation "W" => FinitePlacesAbove L v
set_option hygiene false in local notation "P" => CompletionPadic.padicField v
set_option hygiene false in local notation "Pᵤ" q => CompletionPadic.padicField (q : W).1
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

private theorem adicIntegralGL_normalized (v : FinitePlace K) (n : ℕ) :
    finiteIntegralHaar K (n + 1) v (integralGL (v.adicCompletion K) (n + 1) :
      Set (GeneralLinear (n + 1) (v.adicCompletion K))) = 1 := by
  have h : (FiniteAdelicGL.localIntegral K (n + 1) v).toSubgroup =
      integralGL (v.adicCompletion K) (n + 1) :=
    (FiniteAdelicGL.localIntegral_eq_sphericalSubgroup K v n).trans
      (sphericalOpenSubgroup_eq_integralGL (CompletionPadic.padicField v) n)
  exact (congrArg (fun S : Subgroup _ => finiteIntegralHaar K (n + 1) v (S : Set _)) h).symm.trans
    (finiteIntegralHaar_self K (n + 1) v)

variable (c : Eᵥ ≃ₐ[Fᵥ] (Fin (l + 1) → Fᵥ)) (hc : Continuous c) (hc' : Continuous c.symm)

set_option hygiene false in
local notation "eH" => cyclicInductionSplitLeviContinuousEquiv (Nat.succ_pos m) c hc hc'

set_option maxHeartbeats 1300000 in
private theorem splitLeviHaar_eq_map :
    (μH).map (eH) = orbitalDescentLeviHaar Fᵥ B := by
  have hCoordinates := splitUpperPlaceCoordinates K L v (l + 1) c
  obtain ⟨index, completion, hCompletion, _, hProjection⟩ := hCoordinates
  have hInt (x : Eᵥ) :
      x ∈ localIntegers K L v ↔ ∀ i, c x i ∈ (ValuativeRel.valuation Fᵥ).integer := by
    rw [mem_localIntegers_iff_finiteTensorCoordinates]
    have hq (q : W) :
        finiteTensorMap (L := L) v x q ∈ q.1.adicCompletionIntegers L ↔
          c x (index q) ∈ (ValuativeRel.valuation Fᵥ).integer := by
      let : q.1.asIdeal.LiesOver v.asIdeal := q.2
      rw [hProjection x q, hCompletion q]
      exact (FiniteExtension.completionMap_mem_integers_iff v q.1 _).trans
        (FiniteAdelicGL.mem_localIntegers_iff_canonical K v _)
    refine ⟨fun h i => ?_, fun h q => (hq q).mpr (h (index q))⟩
    obtain ⟨q, rfl⟩ := index.surjective i
    exact (hq q).mp (h q)
  let C := leviIntegralCompacts Fᵥ B
  have hOpen : IsOpen (C : Set ((B).Levi Fᵥ)) :=
    isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_standardMaximalCompact Fᵥ (m + 1))
  have hEntry (x : GeneralLinear (m + 1) Eᵥ) (i : Fin (l + 1)) (a b : Fin (m + 1)) :
      (eH) x i a b = c (x a b) i := by
    rw [cyclicInductionSplitLeviContinuousEquiv_apply]
    rfl
  have hInvEntry (x : GeneralLinear (m + 1) Eᵥ) (i : Fin (l + 1)) (a b : Fin (m + 1)) :
      (((eH) x i)⁻¹) a b = c (x⁻¹ a b) i := by
    rw [← hEntry (x⁻¹) i a b, map_inv]
    rfl
  have hPreimage : (eH) ⁻¹' (C : Set ((B).Levi Fᵥ)) =
      (GeneralLinearGroup.integralSubgroup (Fin (m + 1)) (localIntegers K L v) :
        Set (GeneralLinear (m + 1) Eᵥ)) := by
    ext x
    change (eH) x ∈ (leviIntegralCompacts Fᵥ B : Set ((B).Levi Fᵥ)) ↔ _
    rw [coe_leviIntegralCompacts]
    simp only [Set.mem_ofPred, standardMaximalCompact, SetLike.mem_coe,
      GeneralLinearGroup.mem_integralSubgroup, hEntry, hInvEntry, hInt]
    exact ⟨fun h => ⟨fun a b i => (h i).1 a b, fun a b i => (h i).2 a b⟩,
      fun h i => ⟨fun a b => h.1 a b i, fun a b => h.2 a b i⟩⟩
  let ν := (μH).map (eH)
  let : ν.IsHaarMeasure := (eH).isHaarMeasure_map μH
  have hMeas : Measurable ((eH) : GeneralLinear (m + 1) Eᵥ → (B).Levi Fᵥ) :=
    (eH).continuous.measurable
  refine ((Measure.haarMeasure_eq_iff C ν).mpr ?_).symm
  change (μH).map (eH) (C : Set ((B).Levi Fᵥ)) = 1
  rw [Measure.map_apply hMeas hOpen.measurableSet, hPreimage]
  exact finiteWeilProductHaar_self K L (m + 1) v

omit hc hc' in
/-- At a cyclically split finite place the normalized block constant term gives matching
orbital integrals and a finite expansion that evaluates the corresponding Satake characters. -/
def CyclicInductionSplitSphericalInsertionStatement (τ : Eᵥ ≃ₐ[Fᵥ] Eᵥ)
    (b : Module.Basis (Fin (l + 1)) Fᵥ Eᵥ) (e : Eᵥ) : Prop :=
  IsCyclicAlgebra τ (l + 1) →
  (∀ z, c (τ z) = splitCyclicShift Fᵥ (l + 1) (c z)) →
  IsUnit e → τ e = (-1) ^ ((m + 1) * ((l + 1) - 1)) * e →
  ∀ φ : SphericalHeckeAlgebra P r,
    ∃ (N : ℕ) (α : Fin N → ∀ q : W, SphericalHeckeAlgebra (Pᵤ q) m),
      AreWeightedTransferMatching (algebraRestrictionEmbedding b (m + 1)) 1
        (algebraInductionTransferFactor (LocalField.residueNormalizedAbsoluteValue Fᵥ).toMonoidHom
          b 1 τ e)
        μG μH (finiteSphericalTest v r φ)
        (fun x => ∑ j, ∏ q, α j q (finiteTensorGLCoordinates K L v (m + 1) x q)) ∧
      ∀ (s : Eigenvalues (r + 1)) (t : W → Eigenvalues (m + 1))
        (ω : SphericalHeckeAlgebra P r →ₐ[ℂ] ℂ)
        (χ : ∀ q : W, SphericalHeckeAlgebra (Pᵤ q) m →ₐ[ℂ] ℂ),
        IsSatakeCharacter P r s ω → (∀ q, IsSatakeCharacter (Pᵤ q) m (t q) (χ q)) →
        s.eulerPolynomial = ∏ q, (t q).eulerPolynomial →
        ω φ = ∑ j, ∏ q, χ q (α j q)

set_option maxHeartbeats 1300000 in
private theorem splitInsertionOfHaar (τ : Eᵥ ≃ₐ[Fᵥ] Eᵥ)
    (b : Module.Basis (Fin (l + 1)) Fᵥ Eᵥ) (e : Eᵥ)
    (hHaar : (μH).map (eH) = orbitalDescentLeviHaar Fᵥ B) :
    CyclicInductionSplitSphericalInsertionStatement (m := m) v c τ b e := by
  intro hτ hShift hUnit hEig φ
  have hExp := cyclicInductionSplitSphericalExpansion (L := L) (m := m) v
    (show r + 1 = (m + 1) * (l + 1) from rfl) c φ
  obtain ⟨N, α, hα, hSatake⟩ := hExp
  refine ⟨N, α, ?_, hSatake⟩
  have hMatch := cyclicInductionSplitConstantTermMatching (Nat.succ_pos m) c hc hc' τ b e
    hτ hShift hUnit hEig μG μH (adicIntegralGL_normalized v r) hHaar (finiteSphericalTest v r φ)
  have hFun :
      (fun x => ∑ j, ∏ q, α j q (finiteTensorGLCoordinates K L v (m + 1) x q)) =
        normalizedParabolicConstantTerm Fᵥ B (finiteSphericalTest v r φ) ∘ (eH) := by
    funext x
    have hCT := sphericalBlockConstantTermTest_of_topologicalData P (CompletionPadic.topologicalData v)
      (CompletionPadic.topologicalData_eq_canonicalTopologicalData v) B φ
      (finiteSphericalTest v r φ) (finiteSphericalTest_apply v r φ) ((eH) x)
    refine (hα x).symm.trans ?_
    exact (congrArg (sphericalBlockConstantTermTest P B φ)
      (cyclicInductionSplitLeviContinuousEquiv_apply (Nat.succ_pos m) c hc hc' x).symm).trans hCT.symm
  exact hFun.symm ▸ hMatch

omit hc hc' in
theorem cyclicInductionSplitSphericalInsertion (τ : Eᵥ ≃ₐ[Fᵥ] Eᵥ)
    (b : Module.Basis (Fin (l + 1)) Fᵥ Eᵥ) (e : Eᵥ) :
    CyclicInductionSplitSphericalInsertionStatement (m := m) v c τ b e := by
  let : TopologicalSpace (Fᵥ ⊗[K] L) := LocalBaseChangeAlgebra.topologicalSpace K L (.inr v)
  let : IsModuleTopology Fᵥ (Fᵥ ⊗[K] L) := ⟨rfl⟩
  have hc : Continuous c := continuous_splitCoordinates v c
  have hc' : Continuous c.symm := continuous_splitCoordinates_symm v c
  exact splitInsertionOfHaar v c hc hc' τ b e (splitLeviHaar_eq_map v c hc hc')

end Langlands.TraceFormula
