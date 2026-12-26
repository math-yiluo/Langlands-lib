import Langlands.Stabilization.StandardModel.CompanionTrace

/-! # Identifying the negative character in the companion term -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Archimedean Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Global Global.HeckeData

universe u v z k

namespace CompanionAction

variable {H : Type} [Group H] [TopologicalSpace H] {M : HaarData H}
    {Q : Submodule ℂ (H → ℂ)} (T : CompanionAction.{z} M Q)

private theorem act_add (f g : Q) :
    T.induction.act (f + g) = T.induction.act f + T.induction.act g := by
  let := M.measurable
  ext x
  rw [add_apply, T.induction.integrated, T.induction.integrated,
    T.induction.integrated, ← integral_add (T.induction.integrable f x) (T.induction.integrable g x)]
  simp only [Submodule.coe_add, Pi.add_apply, add_smul]

private theorem act_smul (c : ℂ) (f : Q) :
    T.induction.act (c • f) = c • T.induction.act f := by
  let := M.measurable
  ext x
  rw [smul_apply, T.induction.integrated, T.induction.integrated,
    ← integral_smul]
  simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_assoc]

private def traceForm (B : T.induction.V →L[ℂ] T.induction.V) : Q →ₗ[ℂ] ℂ where
  toFun f := operatorTrace (B ∘L T.induction.act f)
  map_add' f g := by
    rw [T.act_add, ContinuousLinearMap.comp_add]
    exact operatorTrace_add _ _ (isTraceClass_postcomp _ _ (T.induction.traceClass f))
      (isTraceClass_postcomp _ _ (T.induction.traceClass g))
  map_smul' c f := by
    rw [T.act_smul, ContinuousLinearMap.comp_smul]
    exact operatorTrace_smul _ _ (isTraceClass_postcomp _ _ (T.induction.traceClass f))

private theorem act_commutes (f : Q) (x : T.induction.V) :
    T.R (T.induction.act f x) = T.induction.act f (T.R x) := by
  let := M.measurable
  rw [T.induction.integrated, T.induction.integrated,
    ← T.R.integral_comp_comm (T.induction.integrable f x)]
  apply integral_congr_ae
  filter_upwards with h
  rw [map_smul]
  exact congrArg (f.val h • ·) (DFunLike.congr_fun (T.commutes h).eq x)

private theorem double (f : Q) :
    orthogonalCompression T.negative ((1 - T.R) ∘L T.induction.act f) =
      (2 : ℂ) • orthogonalCompression T.negative (T.induction.act f) := by
  apply ContinuousLinearMap.ext
  intro x
  change T.negative.orthogonalProjectionOnto
    (T.induction.act f x.val - T.R (T.induction.act f x.val)) =
    (2 : ℂ) • T.negative.orthogonalProjectionOnto (T.induction.act f x.val)
  have hx : T.R x.val = -x.val := eq_neg_of_add_eq_zero_left x.property
  rw [T.act_commutes, hx, map_neg, sub_neg_eq_add, map_add, two_smul]

private theorem formula (h : HilbertSumTraceStatement.{z,k}) : T.Formula := by
  intro f
  have hA := T.induction.traceClass f
  have hR := isTraceClass_postcomp _ T.R hA
  have hB := isTraceClass_postcomp _ (1 - T.R) hA
  refine ⟨hR, hB, ?_, ?_⟩
  · have he : (1 - T.R) ∘L T.induction.act f =
        T.induction.act f + (-1 : ℂ) • (T.R ∘L T.induction.act f) := by
      ext x
      simp [sub_eq_add_neg]
    unfold levi twisted
    rw [he, operatorTrace_add _ _ hA (isTraceClass_smul _ _ hR), operatorTrace_smul _ _ hR]
    ring
  · have hr : ∀ x, ((1 - T.R) ∘L T.induction.act f) x ∈ T.negative := by
      intro x
      let y := T.induction.act f x
      change T.R (y - T.R y) + (y - T.R y) = 0
      rw [map_sub, T.involution, sub_add_sub_cancel, sub_self]
    have hc : IsTraceClass (orthogonalCompression T.negative (T.induction.act f)) :=
      isTraceClass_sandwich _ _ _ hA
    have he : operatorTrace (orthogonalCompression T.negative ((1 - T.R) ∘L T.induction.act f)) =
        operatorTrace ((1 - T.R) ∘L T.induction.act f) := (h.1 _ T.negative _ hB hr).2
    rw [← he, T.double, operatorTrace_smul _ _ hc]
    ring

namespace Decomposition

variable {T} (D : T.Decomposition.{_,k})

private def projection (i : D.I) : T.induction.V →L[ℂ] (D.W i) :=
  (D.W i).orthogonalProjectionOnto ∘L T.negative.orthogonalProjectionOnto

private theorem project (i : D.I) (g : H) (x : D.W i) :
    D.projection i (T.induction.π g x.val.val) = D.π i g x := by
  rw [← D.intertwines i g x]
  simp [projection]

private theorem continuous (i : D.I) : IsContinuousRepresentation (D.π i) := by
  have he : (fun p : H × ↥(D.W i) => D.π i p.1 p.2) =
      fun p => D.projection i (T.induction.π p.1 p.2.val.val) := by
    funext p
    exact (D.project _ _ _).symm
  unfold IsContinuousRepresentation
  rw [he]
  exact (D.projection i).continuous.comp (T.induction.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))

private def block (i : D.I) (f : Q) : ↥(D.W i) →L[ℂ] ↥(D.W i) :=
  orthogonalCompression (D.W i) (orthogonalCompression T.negative (T.induction.act f))

private theorem integration (i : D.I) (f : Q) (x : D.W i) : by
    letI := M.measurable
    exact Integrable (fun g => f.val g • D.π i g x) M.vol ∧
      D.block i f x = ∫ g, f.val g • D.π i g x ∂M.vol := by
  let := M.measurable
  have he : (fun g => f.val g • D.π i g x) =
      fun g => D.projection i (f.val g • T.induction.π g x.val.val) := by
    funext g
    rw [map_smul, D.project]
  rw [he]
  have h := T.induction.integrable f x.val.val
  refine ⟨(D.projection i).integrable_comp h, ?_⟩
  rw [(D.projection i).integral_comp_comm h, ← T.induction.integrated]
  rfl

private def representation (i : D.I) : TestAction M Q where
  V := ↥(D.W i)
  π := D.π i
  continuous := D.continuous i
  act := D.block i
  integrable f x := (D.integration i f x).1
  integrated f x := (D.integration i f x).2
  traceClass f := by
    have hc : IsTraceClass (orthogonalCompression T.negative (T.induction.act f)) :=
      isTraceClass_sandwich _ _ _ (T.induction.traceClass f)
    exact isTraceClass_sandwich _ _ _ hc

private theorem characters (h : HilbertSumTraceStatement.{z,k}) : T.Characters D := by
  refine ⟨D.representation, D.irreducible, fun f => ?_⟩
  have hc : IsTraceClass (orthogonalCompression T.negative (T.induction.act f)) :=
    isTraceClass_sandwich _ _ _ (T.induction.traceClass f)
  have hs := h.2 _ _ D.W D.sum _ hc
  refine ⟨fun i => rfl, hs.2.1, ?_⟩
  rw [(T.formula h f).2.2.1, (T.formula h f).2.2.2]
  exact hs.2.2.1.mul_left (1 / 4)

end Decomposition
end CompanionAction

theorem companionTrace : CompanionTraceStatement.{u,v,z,k} := by
  intro h
  constructor
  · intro H _ _ M Q T
    exact ⟨T.formula h, fun D => D.characters h⟩
  intro hs W _ L P _ ψ F _ _ G _ D σ p X x M T hL hR f
  have hE : X.endo hs x = T.traceForm 1 := by
    have hu := (hs D σ p X.split).2 (X.endoHere x) (X.endoAway x)
    exact hu.unique hu.exists.choose_spec (fun a b => hL a b)
  have hO : X.op hs x = T.traceForm T.R := by
    have hu := (hs D σ p X.split).2 (X.opHere x) (X.opAway x)
    exact hu.unique hu.exists.choose_spec (fun a b => hR a b)
  rw [hE, hO]
  exact ⟨rfl, rfl, (T.formula h f).2.2.1.trans (T.formula h f).2.2.2⟩

end Langlands.Stabilization.StandardModel
