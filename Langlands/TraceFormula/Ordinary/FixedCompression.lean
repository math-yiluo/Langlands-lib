import Langlands.TraceFormula.Ordinary.RightSections
import Langlands.TraceFormula.Ordinary.FibreCompression

/-! # Compressing level actions to outside fixed vectors -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2200000

open Langlands.Analysis.OperatorIdeals MeasureTheory
open scoped Classical InnerProductSpace

namespace Langlands.TraceFormula.Ordinary

universe u v w r

namespace WeightedOperators

variable {V : Type u} [AddCommGroup V] [Module ℂ V] (T : WeightedOperators.{v} V)
  (U : WeightedOperators.{r} V) (i : U.space →ₗᵢ[ℂ] T.space)

/-- The level action on the Hilbert space embedded by `i`. -/
def compressed (f : V) : U.space →L[ℂ] U.space :=
  i.toContinuousLinearMap.adjoint ∘L T.action f ∘L i.toContinuousLinearMap

theorem compressed_traceClass (f : V) : IsTraceClass (T.compressed U i f) :=
  isTraceClass_sandwich (T.action f) i.toContinuousLinearMap.adjoint i.toContinuousLinearMap
    (T.traceClass f)

private theorem projected (x : T.space) (hx : x ∈ Set.range i) :
    i (i.toContinuousLinearMap.adjoint x) = x := by
  obtain ⟨y, rfl⟩ := hx
  exact congrArg i (DFunLike.congr_fun i.adjoint_comp_self y)

theorem factor_compressed (f : V)
    (h : ∀ x, T.action f x ∈ Set.range i)
    (ha : ∀ x, (T.action f).adjoint x ∈ Set.range i) :
    T.action f = i.toContinuousLinearMap ∘L T.compressed U i f ∘L
      i.toContinuousLinearMap.adjoint := by
  let j := i.toContinuousLinearMap
  have e : j ∘L j.adjoint ∘L (T.action f).adjoint = (T.action f).adjoint := by
    ext x : 1
    exact projected T U i _ (ha x)
  have e' := congrArg (fun R => ContinuousLinearMap.adjoint R) e
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] at e'
  ext x : 1
  change T.action f x = i (j.adjoint (T.action f (j (j.adjoint x))))
  exact (DFunLike.congr_fun e' x).symm.trans (projected T U i _ (h _)).symm

theorem compressed_inner (f : V) (x y : U.space) :
    ⟪x, T.compressed U i f y⟫_ℂ = ⟪i x, T.action f (i y)⟫_ℂ :=
  i.toContinuousLinearMap.adjoint_inner_right x _

end WeightedOperators

namespace LeviInputs.Level.SectionFamily

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {N : S.Levi} (A : SectionFamily.{v,w} C N)
  (M : S.Levi) (h : M ≤ N) (σ : (C.component M).support t) (η : L.RelativeTwists h)
  (U : WeightedOperators.{r} (L.Tests N))

local notation "T" => A.system.atLevel M h σ η

/-- A local Hilbert space identified isometrically with the outside fixed vectors. -/
structure FixedModel where
  embed : U.space →ₗᵢ[ℂ] (T).space
  range : ∀ x, x ∈ Set.range embed ↔
    ∀ k, (A.selected M h σ η).ρ ((L.atLevi N).outsideInclusion k) x = x

namespace FixedModel

variable {A M h σ η U} (I : A.FixedModel M h σ η U) (f : L.Tests N)

theorem factor : (T).action f = I.embed.toContinuousLinearMap ∘L (T).compressed U I.embed f ∘L
    I.embed.toContinuousLinearMap.adjoint :=
  (T).factor_compressed U I.embed f (fun x => (I.range _).mpr fun k => A.fixed M h σ η f k x)
    (fun x => (I.range _).mpr fun k => A.fixed_adjoint M h σ η f k x)

theorem compresses (R : (T).space →L[ℂ] (T).space) (b : ℂ)
    (hw : ∀ x y, ⟪I.embed x, R (I.embed y)⟫_ℂ = ⟪x, U.weight y⟫_ℂ)
    (hf : ∀ x y, ⟪x, U.action f y⟫_ℂ = b * ⟪I.embed x, (T).action f (I.embed y)⟫_ℂ) :
    (T).Compresses f R U b := by
  refine ⟨I.embed.toContinuousLinearMap, I.embed.toContinuousLinearMap.adjoint,
    (T).compressed U I.embed f, (T).compressed_traceClass U I.embed f, I.factor f, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    exact (I.embed.toContinuousLinearMap.adjoint_inner_right x (R (I.embed y))).trans (hw x y)
  · apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [smul_apply, inner_smul_right, (T).compressed_inner, hf]

end FixedModel
end LeviInputs.Level.SectionFamily
end Langlands.TraceFormula.Ordinary
