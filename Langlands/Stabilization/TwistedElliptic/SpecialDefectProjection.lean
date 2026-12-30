import Langlands.Stabilization.TwistedElliptic.SpecialToralActions

/-! # The two defects modulo geometric points -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution.Alignment.Covers.SpecialProduct

open GroupScheme Adelic

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {F : Type u} [Field F] [NumberField F]

private theorem proj_defect {S : CommGroupScheme (Spec (CommRingCat.of F))}
    {H : GroupScheme (Spec (CommRingCat.of F))}
    {f : S.toGrp ⟶ H} (hf : IsClosedSubgroup f) {d m d' : WidePoints S.toGrp}
    (he : (wideMap f m * wideMap f d)⁻¹ * wideMap f d' ∈ (diagonal H).range) :
    proj S d' = proj S d * proj S m := by
  rw [← map_mul, ← map_inv, ← map_mul] at he
  have h := TransporterConcrete.proj_diagonal S _ (RationalGeometric.diagonal_of_map hf he)
  rw [map_mul, map_inv, map_mul, inv_mul_eq_one] at h
  exact h.symm.trans (mul_comm _ _)

variable {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {D : TwistedInnerForm θ L} {q r : Geom L.group} {M : StableModel L q} {N : StableModel L r}
  {T : TorusResolution M.i} {R : TorusResolution N.i}
  {Q : Enlargement M T} {P : Enlargement N R} {x : WidePoints Q.H} {z : WidePoints P.H}
  {e : Geom L.group → Geom L.group} {A : T.Alignment R e} {E : A.Covers}
  {φ : T.tori.classes.Transport R.tori.classes} {C : Q.Factorization D x}
  {C' : P.Factorization D z} {k : Gal F → WidePoints R.CI} {p : WidePoints R.CG}
  (h : E.SpecialProduct φ C C' k p)

include h in
/-- On the stable cover the translated point used at the second index is
the corresponding value of the translating cochain. -/
theorem stable_classes (hq : D.IsSpecialPoint q)
    {d : Gal F × Gal F → WidePoints T.Ssc.toGrp} {d' : Gal F × Gal F → WidePoints R.Ssc.toGrp}
    (hd : C.StableEquation d) (hd' : C'.StableEquation d') (σ τ : Gal F)
    (m : WidePoints R.Ssc.toGrp)
    (hm : E.stableAct Q.toAdelicPair (action Q.S.toGrp σ (C.s τ)) (k σ) = k σ * wideMap R.s m) :
    proj R.Ssc (d' (σ, τ)) = proj R.Ssc (atWide A.a.hom (d (σ, τ))) * proj R.Ssc m := by
  let a := Q.toAdelicPair.stable_action liftedConjugation
  let a' := P.toAdelicPair.stable_action liftedConjugation
  have hs := Q.stableTorus_mem (C.s σ)
  have ht := Q.stableTorus_mem (C.s τ)
  have hv := Q.stableTorus_mem (C.s (σ * τ))
  have hσ := Q.toAdelicPair.action_mem_range σ _ ht
  obtain ⟨y, hy, he⟩ := hd σ τ
  have hp : C.k (σ * τ) = C.k σ * a.act _ hs (action T.CI σ (C.k τ)) * wideMap T.s (d (σ, τ)) := by
    rw [a.of_rel hs hy, he]
  have hk : a.push E.stable _ hσ (k σ) = k σ * wideMap R.s m := by
    unfold LiftedConjugation.IsAction.push
    rw [a.congr (hb := hσ) (hb' := Q.stableTorus_mem (action Q.S.toGrp σ (C.s τ)))
      (action_wideMap Q.stableTorus σ _)]
    exact hm
  apply proj_defect R.maxSsc.2.1
  rw [← E.onS]
  refine a.compare_defects E.stable σ hs hσ ht hv hp (C.stable_action_product hq hd σ τ E.stable)
    (C'.stableTwist σ) (k σ) (k τ) (k (σ * τ)) (wideMap R.s m) (wideMap R.s (d' (σ, τ)))
    (h.stable σ) hk (E.stable_fixed Q.toAdelicPair _ _) ?_ ?_
    _ h.stable_diag (h.geom_k _) (h.geom_k _) (h.geom_k _)
  · rw [E.onS, ← map_mul, ← map_inv, ← map_mul]
    exact E.stable_fixed Q.toAdelicPair _ _
  · obtain ⟨y', hy', he'⟩ := hd' σ τ
    have ht' : C'.stableTwist σ (C'.k τ) = y' := a'.of_rel (P.stableTorus_mem _) hy'
    rw [← ht', h.discrepancy, h.discrepancy, h.discrepancy] at he'
    exact he'.symm

private theorem lift_residual (C : Q.Factorization D x) (E : A.Covers) (σ : Gal F)
    (l : WidePoints R.CI) :
    (Q.toAdelicPair.ambient_action liftedConjugation).push E.ambient (C.residual σ)
      (Subgroup.mem_top _) (wideMap R.lift l) =
    wideMap R.lift (E.stableAct Q.toAdelicPair (C.s σ) l) := by
  obtain ⟨g, rfl⟩ := E.stable.surjective l
  rw [← E.lift, stableAct, LiftedConjugation.IsAction.push_apply,
    LiftedConjugation.IsAction.push_apply, ← E.lift]
  exact congrArg E.ambient ((Q.toAdelicPair.ambient_action liftedConjugation).of_rel
    (Subgroup.mem_top _) (C.residual_on_lift Q.translateLaws σ g))

include h in
/-- For the ambient equation the additional geometric factor includes the
change of the lift of the inner cochain. -/
theorem ambient_classes {w : Gal F → WidePoints T.Tsc.toGrp} {w' : Gal F → WidePoints R.Tsc.toGrp}
    (hw : C.AmbientEquation w) (hw' : C'.AmbientEquation w') (σ : Gal F)
    (m : WidePoints R.Tsc.toGrp)
    (hm : E.ambientAct Q.toAdelicPair (action Q.T.toGrp σ C.t) (wideMap R.lift (k σ)) =
      wideMap R.lift (k σ) * wideMap R.tsc m) :
    proj R.Tsc (w' σ) = proj R.Tsc (atWide A.b.hom (w σ)) * proj R.Tsc m := by
  let a := Q.toAdelicPair.ambient_action liftedConjugation
  let a' := P.toAdelicPair.ambient_action liftedConjugation
  have ha : C.residual σ ∈ (⊤ : Subgroup (WidePoints Q.H)) := Subgroup.mem_top _
  have ht : wideMap Q.t C.t ∈ (⊤ : Subgroup (WidePoints Q.H)) := Subgroup.mem_top _
  have hσ : action Q.H σ (wideMap Q.t C.t) ∈ (⊤ : Subgroup (WidePoints Q.H)) := Subgroup.mem_top _
  obtain ⟨y, v, hy, hv, he⟩ := hw σ
  have hp : C.X * C.toralTwist σ = wideMap T.lift (C.k σ) * a.act _ ha (action T.CG σ C.X) *
      wideMap T.tsc (w σ) := by
    have hty : C.toralTwist σ = y := a.of_rel ht hy
    rw [hty, a.of_rel ha hv, he]
  have hk : a.push E.ambient _ hσ (wideMap R.lift (k σ)) = wideMap R.lift (k σ) * wideMap R.tsc m := by
    rw [← wideMap_action]
    exact hm
  have hu : a.push E.ambient _ ha (wideMap R.tsc m) = wideMap R.tsc m := by
    unfold LiftedConjugation.IsAction.push
    rw [a.congr (hb := ha) (hb' := Subgroup.mem_top _) (C.residual_eq hw σ)]
    exact E.ambient_fixed Q.toAdelicPair _ _
  obtain ⟨u, hu', htu⟩ := h.toral σ
  let U := E.ambient (diagonal T.CG (C.U σ))
  have hU : U ∈ (diagonal R.CG).range := (h.ambient_diag _).mpr ⟨_, rfl⟩
  have hL : wideMap R.lift (k σ) ∈ (diagonal R.CG).range := by
    obtain ⟨g, hg⟩ := h.geom_k σ
    rw [← hg, wideMap_diagonal]
    exact ⟨_, rfl⟩
  apply proj_defect R.maxTsc.2.1
  rw [← E.onT]
  refine a.compare_defects E.ambient σ ha hσ ht ht hp
    (a.push_comp E.ambient ha hσ (Subgroup.mem_top _) ht (C.residual_product hw σ))
    (C'.ambientTwist σ) (wideMap R.lift (k σ)) p (U⁻¹ * (p * u)) (wideMap R.tsc m) (wideMap R.tsc (w' σ))
    ?_ hk hu ?_ ?_ _ h.ambient_diag hL h.geom_p (mul_mem (inv_mem hU) (mul_mem h.geom_p hu'))
  · intro g
    rw [lift_residual]
    exact h.ambient σ g
  · rw [E.onT, ← map_mul, ← map_inv, ← map_mul]
    exact E.ambient_fixed Q.toAdelicPair _ _
  · obtain ⟨y', v', hy', hv', he'⟩ := hw' σ
    have hty : C'.toralTwist σ = y' := a'.of_rel (Subgroup.mem_top _) hy'
    have htv : C'.ambientTwist σ C'.X = v' := a'.of_rel (Subgroup.mem_top _) hv'
    rw [← hty, ← htv, htu, h.point, h.discrepancy, map_mul (wideMap R.lift)] at he'
    have htU : E.ambient (C.toralTwist σ) = a.push E.ambient _ ht U :=
      (a.push_apply _ _ _ _).symm
    rw [lift_residual, E.lift, map_mul E.ambient, htU, mul_assoc, ← map_mul, mul_inv_cancel_left, map_mul, ← mul_assoc]
    exact he'

end Langlands.Stabilization.TwistedElliptic.TorusResolution.Alignment.Covers.SpecialProduct
