import Langlands.TraceFormula.Ordinary.OutsideKernelEntries
import Langlands.TraceFormula.Ordinary.OutsideSplitConstantTerm

/-! # The Levi test for an individual compact kernel value -/

noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

open CategoryTheory AlgebraicGeometry MeasureTheory Set Langlands.QuotientIntegration
open scoped CompactlySupported InnerProductSpace
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.CompactIwasawa

namespace Langlands.TraceFormula.Ordinary.OutsideRatios
namespace InducingKernel
open Local.ConstantTerm

section Chart
variable {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group M] [TopologicalSpace M] (I : IwasawaChart G M) (f : C_c(G, ℂ))
  [T2Space M] [MeasurableSpace G] [BorelSpace G]
  (du : Measure I.U) [IsFiniteMeasureOnCompacts du] (δ : C(M, ℂ)) (k l : I.K)

/-- Descent retaining both compact arguments, without diagonal averaging. -/
def entryTest : C_c(M, ℂ) :=
  compactIntegralFullFactor I.U du
    { toFun := fun (u,m) => δ m * f (k.val⁻¹ * (I.i m * u.val) * l.val)
      continuous_toFun := by fun_prop
      hasCompactSupport' := by
        obtain ⟨s, hs, hz⟩ := support_box I f
        apply HasCompactSupport.intro (hs.image continuous_swap)
        rintro ⟨u,m⟩ h
        exact mul_eq_zero_of_right _ (hz m u (fun a => h ⟨(m,u), a, rfl⟩) k l) }

theorem entryTest_apply (m : M) :
    entryTest I f du δ k l m = δ m * ∫ u : I.U, f (k.val⁻¹ * (I.i m * u.val) * l.val) ∂du := by
  rw [← integral_const_mul]
  rfl

variable [T2Space G] [SecondCountableTopology G] [MeasurableSpace M] [BorelSpace M] (dm : Measure M)
  [IsFiniteMeasureOnCompacts dm] [SFinite dm] [SFinite du]

theorem kernel_eq_integral_entryTest (χ : C(M, ℂ)) :
    kernel I f dm du (δ * χ) (k,l) = ∫ m, entryTest I f du δ k l m * χ m ∂dm := by
  let B : M × I.U → ℂ := fun p => δ p.1 * χ p.1 * f (k.val⁻¹ * (I.i p.1 * p.2.val) * l.val)
  have hc : Continuous B := by unfold B; fun_prop
  have hs : HasCompactSupport B := by
    obtain ⟨s, hs, hz⟩ := support_box I f
    apply HasCompactSupport.intro hs
    rintro ⟨m,u⟩ h
    exact mul_eq_zero_of_right _ (hz m u h k l)
  refine (integral_prod B (hc.integrable_of_hasCompactSupport hs (μ := dm.prod du))).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun m => ?_)
  dsimp only
  rw [entryTest_apply, ← integral_const_mul, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp [B]
  ring

end Chart

open scoped CategoryTheory.MonObj
open private smooth_product from Langlands.TraceFormula.Ordinary.OutsideSmoothDescent

theorem smooth_entryTest {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] {d e : ℕ} (hG : SmoothOfRelativeDimension d G.X.hom)
    (hM : SmoothOfRelativeDimension e M.X.hom)
    (I : IwasawaChart (AdelicGroupPoints F G) (AdelicGroupPoints F M)) (j : M ⟶ G)
    (f : C_c(AdelicGroupPoints F G, ℂ)) (du : Measure I.U) [IsFiniteMeasureOnCompacts du]
    (δ : C(AdelicGroupPoints F M, ℂ)) (k l : I.K) (hi : I.i = AdelicGroupPoints.map F M G j)
    (hf : IsAdelicSmoothFunction F G f) (hδ : IsAdelicSmoothFunction F M δ) :
    IsAdelicSmoothFunction F M (entryTest I f du δ k l) := by
  obtain ⟨s,hs,hz⟩ := support_box I f
  let S := Prod.snd '' s
  have hS : IsCompact S := hs.image continuous_snd
  have hm := hS.isClosed.measurableSet
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let ν := du.comap (Subtype.val : S → I.U)
  let : IsFiniteMeasure ν := ⟨by
    unfold ν
    rw [(MeasurableEmbedding.subtype_coe hm).comap_apply, Set.image_univ, Subtype.range_coe]
    exact hS.measure_lt_top⟩
  let a : C(S, AdelicGroupPoints F G) := ⟨fun _ => k.val⁻¹, continuous_const⟩
  let b : C(S, AdelicGroupPoints F G) := ⟨fun u => u.val.val * l.val,
    (continuous_subtype_val.comp continuous_subtype_val).mul continuous_const⟩
  have he : ⇑(entryTest I f du δ k l) = (fun m => δ m *
      ∫ u, f (a u * AdelicGroupPoints.map F M G j m * b u) ∂ν) := by
    funext m
    rw [entryTest_apply]
    congr 1
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) (fun u hu =>
      hz m u (fun h => hu ⟨(m,u),h,rfl⟩) k l), ← integral_subtype_comap hm, hi]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u => by
      simp only [a, b, ContinuousMap.coe_mk, mul_assoc])
  rw [he]
  exact smooth_product hM hδ (smooth_average ν j a b hG hM hf)

end InducingKernel

namespace SplitDual.Upper
open InducingKernel
open scoped CategoryTheory.MonObj

variable (F : Type) [Field F] [NumberField F]
  (C : TestCompacts F (ambientGroup F)) (hC : IsMaximalCompact C.K) (f : C.ordinary.space)

local notation "I₀" => testChart F C hC
local notation "du" => unipotentMeasure F C hC
local notation "dk" => compactMeasure F C hC
local notation "A₀" => AdelicGroupPoints F (group F)

theorem smooth_torusEntry (k l : (I₀).K) : IsAdelicSmoothFunction F (group F)
    (entryTest I₀ (adelicTest C f) du (density F) k l) :=
  smooth_entryTest (reductive_ambient F).smoothDimension_spec (reductive F).smoothDimension_spec
    I₀ (diagonal F) (adelicTest C f) du (density F) k l (testChart_embed F C hC)
    (C.isTest f).1 (smooth_heightDensity (reductive F).smoothDimension_spec (generator F) 1)

theorem normalizedOp_entry_mem (χ : HeckeCharacter F) (S : Submodule ℂ (ℝ → ℂ))
    (h : ∀ a : C_c(A₀, ℂ), IsAdelicSmoothFunction F (group F) a → testTransform χ a ∈ S)
    (u v : Lp ℂ 2 dk) : (fun x => ⟪u, normalizedOp F C hC f χ x v⟫_ℂ) ∈ S := by
  let w : ℝ → C(A₀, ℂ) := fun x => ⟨onAdeles (twist χ x), continuous_onAdeles _⟩
  refine operator_entry_mem I₀ (adelicTest C f) Measure.haar du dk S (fun x => density F * w x)
    (leftFinite_ordinary I₀ C f (testChart_infinite F C hC))
    (rightFinite_ordinary I₀ C f (testChart_infinite F C hC)) ?_ u v
  intro k l
  let a := entryTest I₀ (adelicTest C f) du (density F) k l
  have he : (fun x => kernel I₀ (adelicTest C f) Measure.haar du (density F * w x) (k,l)) =
      testTransform χ a := funext fun x =>
    kernel_eq_integral_entryTest I₀ (adelicTest C f) du (density F) k l Measure.haar (w x)
  rw [he]
  exact h a (smooth_torusEntry F C hC f k l)

end SplitDual.Upper
end Langlands.TraceFormula.Ordinary.OutsideRatios
