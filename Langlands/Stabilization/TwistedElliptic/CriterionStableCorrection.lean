import Langlands.Stabilization.TwistedElliptic.CriterionStableDefect
import Langlands.Stabilization.TwistedElliptic.CriterionCorrection
import Langlands.Stabilization.TwistedElliptic.CriterionComparison
import Langlands.Stabilization.TwistedElliptic.LiftedConjugationMap

/-! # The Langlands criterion from the two arithmetic inputs -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic GaloisH1

universe u

/-- A locally constant cochain on a simply connected semisimple group
whose defect is geometric and central can be made geometric by changing
its base point over the geometric adeles. -/
def SimplyConnectedDefectStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (C : GroupScheme (Spec (CommRingCat.of F))),
    IsSimplyConnected C → ∀ m : Gal F → WidePoints C, IsLocallyConstant m →
    (∀ σ τ, m σ * action C σ (m τ) * (m (σ * τ))⁻¹ ∈ (diagonal C).range ∧
      m σ * action C σ (m τ) * (m (σ * τ))⁻¹ ∈ (center C).carrier (TransporterConcrete.base F)) →
    ∃ v : WidePoints C, ∀ σ, v * m σ * (action C σ v)⁻¹ ∈ (diagonal C).range

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {L : QuasiSplitChart F} {q : Geom L.group} {M : StableModel L q}
  {R : TorusResolution M.i} {P : Enlargement M R} {D : TwistedInnerForm θ L}
  {x : WidePoints P.H}

namespace Enlargement

/-- Geometric conjugation on the ambient cover preserves the diagonal
in both directions. Here we specify a preimage of a given point. -/
theorem exists_geometric_preimage (E : P.TranslateLaws) {h : WidePoints P.H}
    (hh : h ∈ (diagonal P.H).range) {a : WidePoints R.CG} (ha : a ∈ (diagonal R.CG).range) :
    ∃ g : Geom R.CG, P.EnlConj h (diagonal R.CG g) a := by
  obtain ⟨x, rfl⟩ := hh
  obtain ⟨k, hk⟩ := RationalGeometric.geometric_lift (π := P.ambientCover) (Z := center P.H)
    (P.local_ambient_lift x)
  have hc : diagonal P.H x * (wideMap P.ambientCover (diagonal R.CG k))⁻¹ ∈
      (center P.H).carrier (TransporterConcrete.base F) := by
    rw [wideMap_diagonal, ← map_inv, ← map_mul]
    exact (center P.H).comp_mem _ hk
  have hm : (diagonal R.CG k)⁻¹ * a * diagonal R.CG k ∈ (diagonal R.CG).range :=
    mul_mem (mul_mem (inv_mem ⟨k, rfl⟩) ha) ⟨k, rfl⟩
  obtain ⟨g, hg⟩ := hm
  refine ⟨g, ?_⟩
  have h := TransporterConcrete.lifted_neutral P.ambientCover _ hc
    (E.conj_cover (diagonal R.CG k) (diagonal R.CG g))
  rw [inv_mul_cancel_right, hg, ← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right] at h
  rw [hg]
  exact h

namespace Factorization

variable (A : P.Factorization D x)

/-- The residual action on the image of the stable cover only depends
on the stable torus factor. -/
theorem residual_on_lift (E : P.TranslateLaws) (σ : Gal F) (Y : WidePoints R.CI) :
    P.EnlConj (A.residual σ) (wideMap R.lift Y) (wideMap R.lift (A.stableAction σ Y)) := by
  have hin := TransporterConcrete.Inputs.of_statements enlargementCoverKernel enlargementToralLift
    enlargementStablePreimage enlargementCentre coverGaloisContinuity geometricCoverFactorization
    enlargementAdelicFactorization P
  have hS : P.EnlConj (wideMap P.stableTorus (A.s σ)) (wideMap R.lift Y)
      (wideMap R.lift (A.stableAction σ Y)) :=
    P.toAdelicPair.liftedConjugation_map liftedConjugation _ (P.stableTorus_mem _) _ _
      ((P.toAdelicPair.stable_action liftedConjugation).spec _ (P.stableTorus_mem _) _)
  have h := E.comp_conj _ _ _ _ _ hS (hin.ambient_centerJ (A.centerJ σ) _)
  rw [residual, ← (E.central_j _ (A.central σ) _).inv_left.eq]
  exact TransporterConcrete.lifted_neutral _ _
    (inv_mem ((enlargementCentre P).1 _ (A.central σ))) h

namespace CoverReduction

variable {A}

/-- Remove the geometric lift again after changing the base point.
The resulting equation uses the original stable torus action. -/
theorem exists_shifted_correction {z : R.AmbientH0} (C : A.CoverReduction z)
    (hs : SimplyConnectedDefectStatement.{u}) :
    ∃ V : WidePoints R.CI, ∀ σ : Gal F,
      C.shiftAction (V * A.k σ * (A.stableAction σ (action R.CI σ V))⁻¹) ∈
        (diagonal R.CI).range := by
  obtain ⟨l, hlc, hl⟩ := C.exists_lift_c
  have hm : IsLocallyConstant (C.adjusted l) :=
    (A.k_cont.comp C.shiftAction).mul (hlc.comp (diagonal R.CI))
  obtain ⟨v, hv⟩ := hs R.CI R.coverI.isSimplyConnectedCover.isSimplyConnected _ hm
    (C.adjusted_defect hl)
  let B := P.toAdelicPair.stable_action liftedConjugation
  have hb := P.stableTorus_mem C.a
  let V := B.act _ hb v
  have he : C.shiftAction V = v := by
    have e : (wideMap P.stableTorus C.a)⁻¹ * wideMap P.stableTorus C.a =
        wideMap P.stableCover 1 * wideMap P.stableCover 1 := by rw [inv_mul_cancel, map_one, one_mul]
    have h1 : wideMap P.stableCover 1 ∈ (wideMap P.i).range := by rw [map_one]; exact one_mem _
    have h := B.comp_eq (inv_mem hb) hb h1 h1 e v
    have hi : ∀ X, B.act _ h1 X = X := by
      intro X
      exact (B.inner 1 h1 X).trans (by rw [one_mul, inv_one, mul_one])
    rw [hi, hi] at h
    exact h
  refine ⟨V, fun σ => ?_⟩
  have e : C.shiftAction (V * A.k σ * (A.stableAction σ (action R.CI σ V))⁻¹) =
      v * C.adjusted l σ * (action R.CI σ v)⁻¹ * (diagonal R.CI (l σ))⁻¹ := by
    rw [map_mul, map_mul, map_inv, C.shiftAction_stableAction hl, he, adjusted]
    group
  rw [e]
  exact mul_mem (hv σ) (inv_mem ⟨_, rfl⟩)

variable (C : A.CoverReduction 1)

/-- With unit ambient cycle the torus coordinate of the factorization
is the inverse shift times a diagonal point. -/
theorem exists_torus_preimage (E : P.TranslateLaws) (hZ : C.Z = 1) {Y : WidePoints R.CI}
    (hY : C.shiftAction Y ∈ (diagonal R.CI).range) :
    ∃ g : Geom R.CG, P.EnlConj (wideMap P.t A.t) (diagonal R.CG g) (wideMap R.lift Y) := by
  have ht : wideMap P.t A.t =
      wideMap P.stableTorus C.a * P.constantPoint (onPoints R.t C.t₀) := by
    rw [C.torus, hZ]
    change wideMap P.t (wideMap P.s C.a * wideMap P.incl (1 * diagonal R.T.toGrp C.t₀)) = _
    rw [one_mul, map_mul, ← wideMap_comp P.s, ← wideMap_comp P.incl, P.incl_spec,
      wideMap_comp R.t, wideMap_diagonal]
    rfl
  have hg : P.constantPoint (onPoints R.t C.t₀) ∈ (diagonal P.H).range := by
    rw [constantPoint, MonoidHom.comp_apply, wideMap_diagonal]
    exact ⟨_, rfl⟩
  have hl : wideMap R.lift (C.shiftAction Y) ∈ (diagonal R.CG).range := by
    obtain ⟨y, hy⟩ := hY
    rw [← hy, wideMap_diagonal]
    exact ⟨_, rfl⟩
  obtain ⟨g, h⟩ := exists_geometric_preimage E hg hl
  have hs : P.EnlConj (wideMap P.stableTorus C.a)⁻¹ (wideMap R.lift Y)
      (wideMap R.lift (C.shiftAction Y)) :=
    P.toAdelicPair.liftedConjugation_map liftedConjugation _ (inv_mem (P.stableTorus_mem _)) _ _
      ((P.toAdelicPair.stable_action liftedConjugation).spec _ (inv_mem (P.stableTorus_mem _)) _)
  have hi := E.reverse_conj hs
  rw [inv_inv] at hi
  rw [ht]
  exact ⟨g, E.comp_conj _ _ _ _ _ h hi⟩

/-- Pass from the shifted stable equation to the ambient correction. -/
theorem exists_stableCorrection (E : P.TranslateLaws) (hZ : C.Z = 1)
    (hs : SimplyConnectedDefectStatement.{u}) : ∃ v, A.IsStableCorrection v := by
  obtain ⟨V, hV⟩ := C.exists_shifted_correction hs
  refine ⟨V, fun σ => ?_⟩
  obtain ⟨g, hg⟩ := C.exists_torus_preimage E hZ (hV σ)
  refine ⟨g, _, wideMap R.lift (A.stableAction σ (action R.CI σ V)), hg, ?_, ?_⟩
  · rw [action_wideMap]
    exact A.residual_on_lift E σ (action R.CI σ V)
  · rw [← map_mul, inv_mul_cancel_right]

end CoverReduction
end Factorization
end Enlargement

/-- The two arithmetic assertions suffice for the forward implication
at the level of individual transporter classes. -/
theorem trivialObstructionTransporter_of_defect (hcov : InnerImageCoversStatement.{u})
    (hs : SimplyConnectedDefectStatement.{u}) : TrivialObstructionTransporterStatement.{u} := by
  intro F _ _ G hG θ L D q M R P δ hq x hx A z hA
  have E := translateLaws hG D P hq
  apply (P.hasProductTransporter_iff D hG δ).mp
  exact P.hasProductTransporter_of_correction (innerLaws hG D R hq) E (hcov hG D R hq) hx hA
    (fun _ _ C hZ => C.exists_stableCorrection E hZ hs)

/-- The Langlands criterion follows from the comparison of ambient images
and the change of base point for simply connected groups. -/
theorem langlandsCriterion_of_defect (hcov : InnerImageCoversStatement.{u})
    (hs : SimplyConnectedDefectStatement.{u}) : LanglandsCriterionStatement.{u} :=
  langlandsCriterion_of_comparison (trivialObstructionTransporter_of_defect hcov hs)

end Langlands.Stabilization.TwistedElliptic
