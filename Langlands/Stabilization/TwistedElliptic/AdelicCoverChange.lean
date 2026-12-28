import Langlands.Stabilization.TwistedElliptic.AdelicFactorChange
import Langlands.Stabilization.TwistedElliptic.AdelicPairTori
import Langlands.Stabilization.TwistedElliptic.LiftedConjugationProof
import Langlands.Stabilization.TwistedElliptic.LiftedConjugationMap

/-! # Defects in aligned coordinates on the simply connected covers -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic Global TorusResolution

universe u

variable {F : Type u} [Field F] [NumberField F]
    {G I : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
    {i : I ⟶ G} {T : TorusResolution i} (Q : AdelicPair T)
    {L : QuasiSplitChart F} {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} {e : Geom G → Geom L.group} (A : T.Alignment R e)

/-- Lifts of the alignment to the two covers on geometric adelic points. -/
structure TorusResolution.Alignment.Covers where
  stable : WidePoints T.CI ≃* WidePoints R.CI
  ambient : WidePoints T.CG ≃* WidePoints R.CG
  lift : ∀ X, ambient (wideMap T.lift X) = wideMap R.lift (stable X)
  onS : ∀ s, stable (wideMap T.s s) = wideMap R.s (atWide A.a.hom s)
  onT : ∀ t, ambient (wideMap T.tsc t) = wideMap R.tsc (atWide A.b.hom t)

namespace TorusResolution.Alignment.Covers

variable {A} (E : A.Covers)

def stableAct (s : WidePoints Q.S.toGrp) : Monoid.End (WidePoints R.CI) :=
  (Q.stable_action liftedConjugation).push E.stable _ (Q.torus_mem s)

def ambientAct (t : WidePoints Q.T.toGrp) : Monoid.End (WidePoints R.CG) :=
  (Q.ambient_action liftedConjugation).push E.ambient (wideMap Q.t t) (Subgroup.mem_top _)

theorem stable_fixed (s : WidePoints Q.S.toGrp) (m : WidePoints R.Ssc.toGrp) :
    E.stableAct Q s (wideMap R.s m) = wideMap R.s m := by
  have hm := E.onS (atWide A.a.inv m)
  rw [← atWide_comp, A.a.inv_hom_id, atWide_id] at hm
  rw [← hm, stableAct, LiftedConjugation.IsAction.push_apply]
  exact congrArg E.stable ((Q.stable_action liftedConjugation).of_rel _
    (Q.stable_fixes_torus liftedConjugation _ ⟨s, rfl⟩ _))

theorem ambient_fixed (t : WidePoints Q.T.toGrp) (m : WidePoints R.Tsc.toGrp) :
    E.ambientAct Q t (wideMap R.tsc m) = wideMap R.tsc m := by
  have hm := E.onT (atWide A.b.inv m)
  rw [← atWide_comp, A.b.inv_hom_id, atWide_id] at hm
  rw [← hm, ambientAct, LiftedConjugation.IsAction.push_apply]
  exact congrArg E.ambient ((Q.ambient_action liftedConjugation).of_rel _
    (Q.ambient_fixes_torus liftedConjugation _ ⟨t, rfl⟩ _))

theorem lift_act (s : WidePoints Q.S.toGrp) (X : WidePoints R.CI) :
    E.ambientAct Q (wideMap Q.s s) (wideMap R.lift X) =
      wideMap R.lift (E.stableAct Q s X) := by
  obtain ⟨x, rfl⟩ := E.stable.surjective X
  rw [← E.lift, stableAct, ambientAct, LiftedConjugation.IsAction.push_apply,
    LiftedConjugation.IsAction.push_apply, ← E.lift]
  apply congrArg E.ambient
  apply (Q.ambient_action liftedConjugation).of_rel
  rw [← wideMap_comp]
  exact Q.liftedConjugation_map liftedConjugation _ (Q.torus_mem s) _ _
    ((Q.stable_action liftedConjugation).spec _ _ _)

variable {Q} {x : WidePoints Q.H} {C : Q.Factors x}
    {d : Gal F × Gal F → WidePoints T.Ssc.toGrp} {b : Gal F → WidePoints T.Tsc.toGrp}

set_option maxHeartbeats 800000 in
theorem stable_change (hd : C.Defects d b) (σ τ : Gal F)
    (Φ : Monoid.End (WidePoints R.CI)) (K Y Y' : WidePoints R.CI)
    (m n : WidePoints R.Ssc.toGrp)
    (hΦ : ∀ g, E.stable (action T.CI σ g) = K * Φ (E.stable g) * K⁻¹)
    (hK : E.stableAct Q (action Q.S.toGrp σ (C.s τ)) K = K * wideMap R.s m)
    (hY : K * Φ Y * wideMap R.s n = Y') :
    (E.stable (C.k σ) * E.stableAct Q (C.s σ) K) *
      E.stableAct Q (C.s σ) (Φ (E.stable (C.k τ) * E.stableAct Q (C.s τ) Y)) *
      wideMap R.s (atWide A.a.hom (d (σ, τ)) * m * n) =
      E.stable (C.k (σ * τ)) * E.stableAct Q (C.s (σ * τ)) Y' := by
  let act := Q.stable_action liftedConjugation
  obtain ⟨z, hz, he⟩ := hd.1 σ τ
  have ht := LiftedCocycle.toral_mul (S := Points T.Ssc (GeomAdeles F))
    (tor := C.toral) (d := d) Q.stable_project (wideMap_action Q.stableCover)
    C.discrepancy_eq C.toral_mem_range hd.1 σ τ
  have hk : act.push E.stable (action Q.H σ (C.toral τ))
      (Q.action_mem_range σ _ (C.toral_mem_range τ)) K = K * wideMap R.s m := by
    have hv : action Q.H σ (C.toral τ) =
        wideMap (Q.s ≫ Q.t) (action Q.S.toGrp σ (C.s τ)) :=
      (wideMap_action (Q.s ≫ Q.t) σ (C.s τ)).symm
    generalize_proofs h
    unfold LiftedConjugation.IsAction.push
    rw [act.congr (hb := Q.action_mem_range σ _ (C.toral_mem_range τ))
      (hb' := Q.torus_mem _) hv]
    exact hK
  have hc : Commute (wideMap R.s m) (E.stable (wideMap T.s (d (σ, τ)))) := by
    rw [E.onS]
    exact (Commute.all _ _).map (wideMap R.s)
  have h := act.change E.stable σ (C.toral_mem_range σ)
    (Q.action_mem_range σ _ (C.toral_mem_range τ)) (C.toral_mem_range τ)
    (C.toral_mem_range (σ * τ)) (Q.stableCover_mem_range _) ht
    (x := C.k τ) (k := C.k σ) (p := C.k (σ * τ))
    (by rw [act.of_rel _ hz, he]) Φ K Y Y' _ _ hΦ hk
    (E.stable_fixed Q _ _) (E.stable_fixed Q _ _) hc hY
  rw [E.onS] at h
  rw [map_mul (wideMap R.s), map_mul (wideMap R.s)]
  exact h.symm

set_option maxHeartbeats 800000 in
theorem ambient_change (hd : C.Defects d b) (σ : Gal F)
    (Φ : Monoid.End (WidePoints R.CG)) (K : WidePoints R.CI) (Y Y' : WidePoints R.CG)
    (m n : WidePoints R.Tsc.toGrp)
    (hΦ : ∀ g, E.ambient (action T.CG σ g) =
      wideMap R.lift K * Φ (E.ambient g) * (wideMap R.lift K)⁻¹)
    (hK : E.ambientAct Q (action Q.T.toGrp σ C.t) (wideMap R.lift K) =
      wideMap R.lift K * wideMap R.tsc m)
    (hY : wideMap R.lift K * Φ Y * wideMap R.tsc n = Y') :
    wideMap R.lift (E.stable (C.k σ) * E.stableAct Q (C.s σ) K) *
      E.ambientAct Q (wideMap Q.s (C.s σ)) (Φ (E.ambient C.X * E.ambientAct Q C.t Y)) *
      wideMap R.tsc (atWide A.b.hom (b σ) * m * n) =
      E.ambient C.X * E.ambientAct Q C.t Y' := by
  let act := Q.ambient_action liftedConjugation
  obtain ⟨z, hz, he⟩ := hd.2 σ
  unfold AdelicPair.Factors.toral at hz
  have ht := congrArg (wideMap Q.t) (hd.toral σ)
  rw [map_mul, map_mul, wideMap_action, ← Q.map_tsc] at ht
  have hk : act.push E.ambient (action Q.H σ (wideMap Q.t C.t))
      (Subgroup.mem_top _) (wideMap R.lift K) = wideMap R.lift K * wideMap R.tsc m := by
    rw [← wideMap_action]
    exact hK
  have hc : Commute (wideMap R.tsc m) (E.ambient (wideMap T.tsc (b σ))) := by
    rw [E.onT]
    exact (Commute.all _ _).map (wideMap R.tsc)
  have h := act.change E.ambient σ (Subgroup.mem_top _) (Subgroup.mem_top _)
    (Subgroup.mem_top _) (Subgroup.mem_top _) (Subgroup.mem_top _) ht
    (x := C.X) (k := wideMap T.lift (C.k σ)) (p := C.X)
    (by rw [← wideMap_comp, act.of_rel _ hz, he]) Φ _ Y Y' _ _ hΦ hk
    (E.ambient_fixed Q _ _) (E.ambient_fixed Q _ _) hc hY
  rw [E.onT, E.lift] at h
  rw [map_mul (wideMap R.tsc), map_mul (wideMap R.tsc), map_mul (wideMap R.lift),
    ← E.lift_act]
  exact h.symm

end TorusResolution.Alignment.Covers

end Langlands.Stabilization.TwistedElliptic
