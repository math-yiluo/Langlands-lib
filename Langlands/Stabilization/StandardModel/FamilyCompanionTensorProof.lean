import Langlands.Stabilization.StandardModel.FamilyCompanionTensor

/-! # Unitary companion models and outside fixed vectors -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3600
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Archimedean Langlands.Analysis.OperatorIdeals
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Endoscopy.Tempered Global Global.HeckeData

universe u v w i m j k z b d a₁ b₁ c₁ y r

namespace CompanionAction.Decomposition

variable {H : Type} [Group H] [TopologicalSpace H] {M : HaarData H}
    {Q : Submodule ℂ (H → ℂ)} {T : CompanionAction.{z} M Q} (D : T.Decomposition.{_,b})

private def ontoSummand (i : D.I) : T.induction.V →L[ℂ] (D.W i) :=
  (D.W i).orthogonalProjectionOnto ∘L T.negative.orthogonalProjectionOnto

private theorem projectAction (i : D.I) (g : H) (x : D.W i) :
    D.ontoSummand i (T.induction.π g x.val.val) = D.π i g x := by
  rw [← D.intertwines i g x]
  simp [ontoSummand]

private theorem summandContinuous (i : D.I) : IsContinuousRepresentation (D.π i) := by
  have he : (fun p : H × ↥(D.W i) => D.π i p.1 p.2) =
      fun p => D.ontoSummand i (T.induction.π p.1 p.2.val.val) := by
    funext p
    exact (D.projectAction _ _ _).symm
  unfold IsContinuousRepresentation
  rw [he]
  exact (D.ontoSummand i).continuous.comp (T.induction.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))

private def compressed (i : D.I) (f : Q) : ↥(D.W i) →L[ℂ] ↥(D.W i) :=
  orthogonalCompression (D.W i) (orthogonalCompression T.negative (T.induction.act f))

private theorem integralOnSummand (i : D.I) (f : Q) (x : D.W i) : by
    letI := M.measurable
    exact Integrable (fun g => f.val g • D.π i g x) M.vol ∧
      D.compressed i f x = ∫ g, f.val g • D.π i g x ∂M.vol := by
  let := M.measurable
  have he : (fun g => f.val g • D.π i g x) =
      fun g => D.ontoSummand i (f.val g • T.induction.π g x.val.val) := by
    funext g
    rw [map_smul, D.projectAction]
  rw [he]
  have h := T.induction.integrable f x.val.val
  refine ⟨(D.ontoSummand i).integrable_comp h, ?_⟩
  rw [(D.ontoSummand i).integral_comp_comm h, ← T.induction.integrated]
  rfl

private def unitaryModel (i : D.I) : TestAction M Q where
  V := ↥(D.W i)
  π := D.π i
  continuous := D.summandContinuous i
  act := D.compressed i
  integrable f x := (D.integralOnSummand i f x).1
  integrated f x := (D.integralOnSummand i f x).2
  traceClass f := by
    have hc : IsTraceClass (orthogonalCompression T.negative (T.induction.act f)) :=
      isTraceClass_sandwich _ _ _ (T.induction.traceClass f)
    exact isTraceClass_sandwich _ _ _ hc

private theorem modelUnitary (hu : T.induction.PreservesInner) (l : D.I) :
    (D.unitaryModel l).PreservesInner := by
  intro g (x : D.W l) (y : D.W l)
  change Inner.inner ℂ (D.π l g x).val.val (D.π l g y).val.val = Inner.inner ℂ x.val.val y.val.val
  rw [D.intertwines, D.intertwines]
  exact hu _ _ _

end CompanionAction.Decomposition

open FamilyCompanion

theorem familyCompanionTensor :
    FamilyCompanionTensorStatement.{u,v,w,i,m,j,k,z,b,d,a₁,b₁,c₁,y,r} := by
  intro ho hu hd hs hp hc F _ _ Z I W _ _ L a H datum ell σ C Q E e _ T B hG hx ht
  let π : Models E e T B := ⟨B.unitaryModel, B.irreducible, fun _ _ => rfl⟩
  have hπ : OnSummands E e T B π := fun l =>
    ⟨B.modelUnitary ht l, LinearIsometryEquiv.refl ℂ ↥(B.W l), fun _ _ => rfl⟩
  obtain ⟨U, hU, hscalar⟩ := hu ho (H.Y e) hG hx
  refine ⟨π, U, hπ, hU, ?_⟩
  intro V _ M R _ ψ p hf X x K hord hdata
  have hK : K.SphericalSupport := by
    refine ⟨hord.central, ?_, ?_, ?_, ?_⟩
    · rintro ⟨l | l, hl⟩
      · exact hord.trivial ⟨l, hl⟩
      · exact hx
    · rintro ⟨l | l, hl⟩
      · exact hord.unitary ⟨l, hl⟩
      · exact (hπ l).1
    · rintro ⟨l | l, hl⟩
      · exact hord.spherical ⟨l, hl⟩
      · have he : e ∈ K.U := K.unramified ⟨.inr l, hl⟩
        exact hscalar (K.B.target ⟨e, he⟩) K.B.infinity (hdata he).1 (hdata he).2.1
          (π.rep l) (π.irreducible l) (hπ l).1
    · rintro (l | l) he hv
      · exact hord.support l he hv
      · exact (hdata he).2.2 l hv
  refine ⟨hK, ?_⟩
  intro P hP
  exact (hd ho hs hp hc (F := F) (L := L) (a := a)).1 K P hP hK

end Langlands.Stabilization.StandardModel
