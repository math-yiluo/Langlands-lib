import Langlands.Stabilization.TwistedElliptic.CriterionDefect

/-! # Reducing the stable equation to a simply connected central defect -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.Enlargement

open GroupScheme Adelic

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {L : QuasiSplitChart F} {q : Geom L.group} {M : StableModel L q}
  {R : TorusResolution M.i} {P : Enlargement M R} {D : TwistedInnerForm θ L}
  {x : WidePoints P.H}

namespace Factorization

variable (A : P.Factorization D x)

/-- The action of the stable torus component of the factorization. -/
def stableAction (σ : Gal F) : WidePoints R.CI →* WidePoints R.CI :=
  (P.toAdelicPair.stable_action liftedConjugation).act
    (wideMap P.stableTorus (A.s σ)) (P.stableTorus_mem _)

namespace CoverReduction

variable {A} {z : R.AmbientH0} (C : A.CoverReduction z)

/-- Change coordinates by the inverse of the correcting torus point. -/
def shiftAction : WidePoints R.CI →* WidePoints R.CI :=
  (P.toAdelicPair.stable_action liftedConjugation).act
    (wideMap P.stableTorus C.a)⁻¹ (inv_mem (P.stableTorus_mem _))

/-- Multiply the shifted cochain by a geometric lift of `C.c`. -/
def adjusted (l : Gal F → Geom R.CI) (σ : Gal F) : WidePoints R.CI :=
  C.shiftAction (A.k σ) * diagonal R.CI (l σ)

variable {l : Gal F → Geom R.CI}
  (hl : ∀ σ, P.constantPoint (C.c σ) * (wideMap P.stableCover (diagonal R.CI (l σ)))⁻¹ ∈
    (SubgroupFunctor.range P.i).centralizer.carrier (TransporterConcrete.base F))

include hl in
theorem shiftAction_stableAction (σ : Gal F) (Y : WidePoints R.CI) :
    C.shiftAction (A.stableAction σ (action R.CI σ Y)) =
      diagonal R.CI (l σ) * action R.CI σ (C.shiftAction Y) * (diagonal R.CI (l σ))⁻¹ := by
  let B := P.toAdelicPair.stable_action liftedConjugation
  let b := (wideMap P.stableTorus C.a)⁻¹
  have hb : b ∈ (wideMap P.i).range := inv_mem (P.stableTorus_mem _)
  have hσ := P.toAdelicPair.action_mem_range σ b hb
  have hc : P.constantPoint (C.c σ) ∈ (wideMap P.i).range := by
    rw [← C.stable_eq]
    exact mul_mem (mul_mem hb (P.stableTorus_mem _))
      (P.toAdelicPair.action_mem_range σ _ (P.stableTorus_mem _))
  have e : b * wideMap P.stableTorus (A.s σ) = P.constantPoint (C.c σ) * action P.H σ b := by
    unfold b
    rw [← C.stable_eq, map_inv, mul_inv_cancel_right]
  have he := B.comp_eq hb (P.stableTorus_mem (A.s σ)) hc hσ e (action R.CI σ Y)
  have hg := congrArg (B.act _ hc) (B.gal σ b hb hσ Y)
  have h := TransporterConcrete.lifted_neutral P.stableCover _ (hl σ)
    (TransporterConcrete.lifted_inner _ _ (diagonal R.CI (l σ)) (action R.CI σ (C.shiftAction Y)))
  rw [inv_mul_cancel_right] at h
  exact he.trans (hg.symm.trans (B.of_rel hc h))

include hl in
private theorem discrepancy_adjusted (σ : Gal F) :
    P.discrepancy D C.corrected σ * (wideMap P.stableCover (C.adjusted l σ))⁻¹ ∈
      (SubgroupFunctor.range P.i).centralizer.carrier (TransporterConcrete.base F) := by
  have hp : wideMap P.stableCover (C.shiftAction (A.k σ)) =
      (wideMap P.stableTorus C.a)⁻¹ * wideMap P.stableCover (A.k σ) * wideMap P.stableTorus C.a := by
    have hb := inv_mem (P.stableTorus_mem C.a)
    refine (P.toAdelicPair.stable_project _ hb (A.k σ) _
      ((P.toAdelicPair.stable_action liftedConjugation).spec _ hb _)).trans ?_
    exact congrArg (fun t : WidePoints P.H =>
      (wideMap P.stableTorus C.a)⁻¹ * wideMap P.stableCover (A.k σ) * t)
      (inv_inv (wideMap P.stableTorus C.a))
  have hz : P.constantPoint (A.b σ * C.c σ) *
      (wideMap P.stableCover (diagonal R.CI (l σ)))⁻¹ ∈
      (SubgroupFunctor.range P.i).centralizer.carrier (TransporterConcrete.base F) := by
    rw [map_mul, mul_assoc]
    exact mul_mem ((enlargementCentre P).2.2 _ (A.centerJ σ)) (hl σ)
  have h := hz _ (𝟙 _) _ (P.stableCover_mem (C.shiftAction (A.k σ)))
  rw [Category.id_comp] at h
  change Commute (P.constantPoint (A.b σ * C.c σ) *
    (wideMap P.stableCover (diagonal R.CI (l σ)))⁻¹) (wideMap P.stableCover (C.shiftAction (A.k σ))) at h
  rw [C.discrepancy_eq, ← hp, adjusted, map_mul (wideMap P.stableCover), mul_inv_rev, ← mul_assoc,
    mul_assoc _ (P.constantPoint _), ← h.eq, mul_inv_cancel_right]
  exact hz

include hl in
private theorem adjusted_right_defect (σ τ : Gal F) :
    (C.adjusted l (σ * τ))⁻¹ * C.adjusted l σ * action R.CI σ (C.adjusted l τ) ∈
      (diagonal R.CI).range := by
  obtain ⟨y, hy, he⟩ := C.stable σ τ
  let B := P.toAdelicPair.stable_action liftedConjugation
  have hy' : A.stableAction σ (action R.CI σ (A.k τ)) = y :=
    B.of_rel (P.stableTorus_mem _) hy
  let d := diagonal R.Ssc.toGrp (C.d₀ (σ, τ))
  have hd : C.shiftAction (wideMap R.s d) = wideMap R.s d :=
    B.of_rel _ (P.toAdelicPair.stable_fixes_torus liftedConjugation _
      (inv_mem (show wideMap P.stableTorus C.a ∈ (wideMap P.stableTorus).range from ⟨_, rfl⟩)) d)
  have hk := congrArg C.shiftAction he
  rw [map_mul, map_mul, ← hy', C.shiftAction_stableAction hl, hd] at hk
  have e : (C.adjusted l (σ * τ))⁻¹ * C.adjusted l σ * action R.CI σ (C.adjusted l τ) =
      (diagonal R.CI (l (σ * τ)))⁻¹ * (wideMap R.s d)⁻¹ * diagonal R.CI (l σ) *
        action R.CI σ (diagonal R.CI (l τ)) := by
    unfold adjusted
    rw [← hk, map_mul]
    group
  rw [e, wideMap_diagonal, action_diagonal_smul]
  exact mul_mem (mul_mem (mul_mem (inv_mem ⟨_, rfl⟩) (inv_mem ⟨_, rfl⟩)) ⟨_, rfl⟩) ⟨_, rfl⟩

include hl in
theorem adjusted_defect (σ τ : Gal F) :
    C.adjusted l σ * action R.CI σ (C.adjusted l τ) * (C.adjusted l (σ * τ))⁻¹ ∈
        (diagonal R.CI).range ∧
    C.adjusted l σ * action R.CI σ (C.adjusted l τ) * (C.adjusted l (σ * τ))⁻¹ ∈
        (center R.CI).carrier (TransporterConcrete.base F) := by
  have hc := central_defect_of_discrepancy D C.corrected _ (C.discrepancy_adjusted hl) σ τ
  refine ⟨?_, hc⟩
  have he := (commute_of_mem_center hc (C.adjusted l (σ * τ))).eq
  rw [inv_mul_cancel_right] at he
  have h := C.adjusted_right_defect hl σ τ
  rw [mul_assoc, he, inv_mul_cancel_left] at h
  exact h

end CoverReduction
end Factorization
end Langlands.Stabilization.TwistedElliptic.Enlargement
