import Langlands.Representation.Character.CornerTrace
import Langlands.Representation.Smooth.FixedVectors.OrderProof
import Langlands.TraceFormula.CyclicInductionSplitLevelTests
import Langlands.TraceFormula.CyclicInductionInertSphericalTensorMatching
import Langlands.TraceFormula.RegularMatchedFiniteTensor

/-! # Positive upper traces for split finite tests -/

noncomputable section

open MeasureTheory Topology
open Langlands.BaseChange Langlands.GeneralLinear Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.HarmonicAnalysis
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

universe u uV uI

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace

private local instance {A : Type u} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    MeasurableSpace (GeneralLinear n A) := borel _
private local instance {A : Type u} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    BorelSpace (GeneralLinear n A) := ⟨rfl⟩

private theorem subgroupIndicator_trace_pos {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (μ : Measure G) [μ.IsHaarMeasure] (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)
    (J : OpenSubgroup G) (hJ : IsCompact (J : Set G)) {x : V}
    (hx : x ≠ 0) (hFix : x ∈ fixedVectors ρ J.toSubgroup) :
    ∃ t : ℝ, 0 < t ∧ Character.distribution μ ρ hρ (Hecke.TestFunction.subgroupIndicator J hJ) = (t : ℂ) := by
  let : Module.Finite ℂ (fixedVectors ρ J.toSubgroup) := hρ.2 J
  let : Nontrivial (fixedVectors ρ J.toSubgroup) :=
    ⟨⟨⟨x, hFix⟩, 0, fun h => hx (congrArg Subtype.val h)⟩⟩
  have hDim : 0 < Module.finrank ℂ (fixedVectors ρ J.toSubgroup) := Module.finrank_pos
  have hVol : 0 < μ.real (J : Set G) :=
    ENNReal.toReal_pos (J.isOpen.measure_ne_zero μ ⟨1, J.one_mem⟩) hJ.measure_lt_top.ne
  refine ⟨μ.real (J : Set G) * Module.finrank ℂ (fixedVectors ρ J.toSubgroup),
    mul_pos hVol (Nat.cast_pos.mpr hDim), ?_⟩
  rw [Character.distribution_subgroupIndicator, Complex.ofReal_mul, Complex.ofReal_natCast]

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L] {l m : ℕ} (v : FinitePlace K)
  (σ : L ≃ₐ[K] L) (b : Module.Basis (Fin (l + 1)) K L) (e₀ : L)
  (χ : HeckeCharacter K) (hχ : χ.IsUnitary)

set_option hygiene false in local notation "Fᵥ" => v.adicCompletion K
set_option hygiene false in local notation "Eᵥ" => LocalBaseChangeAlgebra K L (.inr v)
set_option hygiene false in local notation "W" => FinitePlacesAbove L v
set_option hygiene false in local notation "H" => FiniteLocalGL L (m + 1)
set_option hygiene false in local notation "G" => GeneralLinear ((m + 1) * l + m + 1) Fᵥ

private local instance : Algebra Fᵥ Eᵥ := LocalBaseChangeAlgebra.algebra K L (.inr v)
private local instance : ValuativeRel Fᵥ := (CompletionPadic.topologicalData v).valuativeRel
private local instance : IsNonarchimedeanLocalField Fᵥ := (CompletionPadic.topologicalData v).localField

variable {I : Type uI} [Fintype I] (V : W → I → Type uV)
  [∀ q j, AddCommGroup (V q j)] [∀ q j, Module ℂ (V q j)] [∀ q j, Nontrivial (V q j)]
  (ρ : ∀ q j, Representation ℂ (H q.1) (V q j)) (hρ : ∀ q j, IsAdmissible (ρ q j))
  (c : Eᵥ ≃ₐ[Fᵥ] (Fin (l + 1) → Fᵥ))

set_option maxHeartbeats 2500000 in
/-- At a cyclically split finite place there is a matching pair with a decomposable
upper test whose factors have positive real trace on a prescribed finite family. -/
def CyclicInductionSplitOrbitTestsStatement
    {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] {l m : ℕ} (v : FinitePlace K) (σ : L ≃ₐ[K] L)
    (b : Module.Basis (Fin (l + 1)) K L) (e₀ : L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary)
    {I : Type uI} [Fintype I] (V : W → I → Type uV) [∀ q j, AddCommGroup (V q j)]
    [∀ q j, Module ℂ (V q j)] [∀ q j, Nontrivial (V q j)]
    (ρ : ∀ q j, Representation ℂ (H q.1) (V q j)) (hρ : ∀ q j, IsAdmissible (ρ q j))
    (c : Eᵥ ≃ₐ[Fᵥ] (Fin (l + 1) → Fᵥ)) : Prop :=
  IsCyclicAlgebra σ (l + 1) → χ.HasNormKernel L →
  e₀ ≠ 0 → σ e₀ = (-1) ^ ((m + 1) * ((l + 1) - 1)) * e₀ →
  (∀ x, c (tensorFactorAut Fᵥ σ x) = splitCyclicShift Fᵥ (l + 1) (c x)) →
  (∀ q : W, let : q.1.asIdeal.LiesOver v.asIdeal := q.2
    Module.finrank Fᵥ (q.1.adicCompletion L) = 1) →
  ∃ (φ : SchwartzBruhat G) (a : ∀ q : W, SchwartzBruhat (H q.1)) (s : ℝ),
    0 < s ∧
    AreWeightedTransferMatching
      (algebraRestrictionEmbedding (show Module.Basis (Fin (l + 1)) Fᵥ Eᵥ from b.baseChange Fᵥ) (m + 1))
      ((cyclicInductionPlaceCharacter χ hχ (.inr v)).comp GeneralLinear.determinant)
      (cyclicInductionPlaceFactor b χ hχ σ e₀ (.inr v)) (finiteIntegralHaar K ((m + 1) * l + m + 1) v)
      (finiteWeilProductHaar K L (m + 1) v) φ
      (fun x => (s : ℂ) * finiteWeilProductTest K L (m + 1) v a x) ∧
    ∀ q j, ∃ t : ℝ, 0 < t ∧
      Character.distribution (finiteIntegralHaar L (m + 1) q.1) (ρ q j) (hρ q j) (a q) = (t : ℂ)

set_option maxHeartbeats 4200000 in
set_option synthInstance.maxHeartbeats 300000 in
theorem cyclicInductionSplitOrbitTests : CyclicInductionSplitOrbitTestsStatement v σ b e₀ χ hχ V ρ hρ c := by
  classical
  intro hσ hNorm hNZ hSign hShift hDegree
  let τ : Eᵥ ≃ₐ[Fᵥ] Eᵥ := tensorFactorAut Fᵥ σ
  let bD : Module.Basis (Fin (l + 1)) Fᵥ Eᵥ := b.baseChange Fᵥ
  let eD : Eᵥ := Algebra.TensorProduct.includeRight e₀
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  let : IsCyclic (L ≃ₐ[K] L) := isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨σ, eq_top_iff.mpr (fun η _ => hσ.isGalois_and_zpowers.2 η)⟩
  have hτ : IsCyclicAlgebra τ (l + 1) := hσ.scalarExtension Fᵥ
  have hUnit : IsUnit eD :=
    (isUnit_iff_ne_zero.mpr hNZ).map (Algebra.TensorProduct.includeRight : L →ₐ[K] Eᵥ)
  have hEig : τ eD = (-1) ^ ((m + 1) * ((l + 1) - 1)) * eD := by
    change (Algebra.TensorProduct.includeRight : L →ₐ[K] Eᵥ) (σ e₀) = _
    rw [hSign, map_mul, map_pow, map_neg, map_one]
  let : TopologicalSpace (Fᵥ ⊗[K] L) := LocalBaseChangeAlgebra.topologicalSpace K L (.inr v)
  let : IsModuleTopology Fᵥ (Fᵥ ⊗[K] L) := ⟨rfl⟩
  obtain ⟨index, _, _, _, _⟩ := splitUpperPlaceCoordinates K L v (l + 1) c
  let w : W := index.symm 0
  let : w.1.asIdeal.LiesOver v.asIdeal := w.2
  have hκ : cyclicInductionPlaceCharacter χ hχ (.inr v) = 1 := by
    apply MonoidHom.ext
    intro a
    change a ∈ (cyclicInductionPlaceCharacter χ hχ (.inr v)).ker
    rw [cyclicInductionPlaceCharacter_ker_finite v w χ hχ hNorm]
    refine ⟨Units.map (algebraMap Fᵥ (w.1.adicCompletion L)).toMonoidHom a, ?_⟩
    apply Units.ext
    change Algebra.norm Fᵥ (algebraMap Fᵥ (w.1.adicCompletion L) a.val) = a.val
    rw [Algebra.norm_algebraMap, hDegree w, pow_one]
  have hFactor : cyclicInductionPlaceFactor (m := m + 1) b χ hχ σ e₀ (.inr v) =
      algebraInductionTransferFactor (LocalField.residueNormalizedAbsoluteValue Fᵥ).toMonoidHom bD 1 τ eD := by
    unfold cyclicInductionPlaceFactor
    rw [hκ, cyclicInductionPlaceAbs_finite_eq_residueNormalizedAbsoluteValue v]
    rfl
  choose x hx using fun q j => exists_ne (0 : V q j)
  choose C hC using fun q j => (hρ q j).1 (x q j)
  let U (q : W) : Set (H q.1) := ⋂ j, (C q j : Set (H q.1))
  have hU (q : W) : U q ∈ 𝓝 1 := by
    exact Filter.iInter_mem.mpr fun j => (C q j).isOpen.mem_nhds (C q j).one_mem
  have hTests := cyclicInductionSplitLevelTests (m := m) v c τ bD eD
  unfold CyclicInductionSplitLevelTestsStatement at hTests
  obtain ⟨φ, s, J, hs, hJ, hSmall, hMatch⟩ := hTests hτ hShift hUnit hEig U hU
  let a (q : W) : SchwartzBruhat (H q.1) := Hecke.TestFunction.subgroupIndicator (J q) (hJ q)
  have ha (x' : GeneralLinear (m + 1) Eᵥ) :
      finiteWeilProductTest K L (m + 1) v a x' = ∏ q : W,
        (J q : Set _).indicator 1 (finiteTensorGLCoordinates K L v (m + 1) x' q) := rfl
  refine ⟨φ, a, s, hs, ?_, ?_⟩
  · simp only [ha, hFactor, hκ, MonoidHom.one_comp]
    exact hMatch
  · intro q j
    have hFix : x q j ∈ fixedVectors (ρ q j) (J q).toSubgroup :=
      fixedVectors_antitone (ρ q j) (fun _ hg => Set.mem_iInter.mp (hSmall q hg) j) (hC q j)
    exact subgroupIndicator_trace_pos (finiteIntegralHaar L (m + 1) q.1)
      (ρ q j) (hρ q j) (J q) (hJ q) (hx q j) hFix

end Langlands.TraceFormula
