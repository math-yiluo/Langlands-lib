import Langlands.Stabilization.TwistedElliptic.RationalMatching
import Langlands.Stabilization.TwistedElliptic.EnlargementCentreProof
import Langlands.Stabilization.TwistedElliptic.EnlargementContinuity

/-! # Multiplication of matched factors by the base factorization -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic Global TorusResolution Centralizer GaloisH1

universe u

variable {F : Type u} [Field F] [NumberField F]
    {G I : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
    {i : I ⟶ G} {T : TorusResolution i} {Q : AdelicPair T}
    {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}
    {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i} {P : Enlargement M R}
    {e : Geom G → Geom L.group} {A : T.Alignment R e}
    {y₀ : WidePoints P.H} (O : P.Factorization D y₀)

namespace TorusResolution.Alignment.Covers.Matching

variable {E : A.Covers} {w : Geom L.group} (H : E.Matching Q P D w y₀)
  {x : WidePoints Q.H} {y : WidePoints P.H} (C : Q.Factors x)

private theorem stable_cover (X : WidePoints T.CI) :
    H.rel (wideMap Q.stableCover X) (wideMap P.stableCover (E.stable X)) := by
  have h := H.cover (wideMap T.lift X)
  rw [Q.map_lift, E.lift] at h
  exact h

include O in
private theorem discrepancy_cont : IsLocallyConstant (P.discrepancy D y₀) := by
  rw [funext O.discrepancy_eq]
  exact ((O.b_cont.comp P.constantPoint).mul (O.k_cont.comp (wideMap P.stableCover))).mul
    (O.s_cont.comp (wideMap P.stableTorus))

private theorem stable_injective : Function.Injective (wideMap P.stableTorus) := by
  let : Mono P.s.hom.hom := P.closedS.mono_overHom
  let : Mono P.t.hom.hom := P.maxT.2.1.mono_overHom
  let : Mono P.stableTorus.hom.hom := by
    unfold Enlargement.stableTorus
    rw [Grp.comp_hom_hom]
    infer_instance
  exact InnerAbCore.wideMap_injective _

include O in
/-- Removing the matched projection of the cover factor leaves the actual
stable toral factor. Its image in the enlargement determines it uniquely. -/
private theorem stable_factor (hy : H.rel x y) :
    ∃ s : Gal F → WidePoints P.S.toGrp, IsLocallyConstant s ∧
      (∀ σ, H.rel (C.toral σ) (wideMap P.stableTorus (s σ))) ∧
      ∀ σ, P.discrepancy D (y * y₀) σ =
        wideMap P.stableCover (E.stable (C.k σ)) * wideMap P.stableTorus (s σ) *
          P.discrepancy D y₀ σ := by
  let d := P.discrepancy D y₀
  let t := fun σ => (wideMap P.stableCover (E.stable (C.k σ)))⁻¹ *
    (y * (d σ * action P.H σ y * (d σ)⁻¹)⁻¹)
  have ht (σ) : H.rel (C.toral σ) (t σ) := by
    have h := H.mul (H.inv (H.stable_cover (C.k σ))) (H.mul hy (H.inv (H.gal hy σ)))
    rw [C.discrepancy_eq, inv_mul_cancel_left] at h
    exact h
  choose s hs using fun σ => H.stable (C.s σ) (t σ) (ht σ)
  refine ⟨s, ?_, fun σ => by rw [← hs]; exact ht σ, fun σ => ?_⟩
  · have hd : IsLocallyConstant d := discrepancy_cont O
    have hct : IsLocallyConstant t :=
      ((C.k_cont.comp E.stable).comp (wideMap P.stableCover)).inv.mul
        ((IsLocallyConstant.const y).mul
          (((hd.mul (isLocallyConstant_widePoints P.reductive y)).mul hd.inv).inv))
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [hct.eventually_eq σ] with τ he
    apply stable_injective
    rw [← hs, ← hs, he]
  · rw [← hs]
    dsimp only [t, d, Enlargement.discrepancy]
    rw [mul_inv_cancel_left, map_mul]
    group

private theorem commute_b (σ : Gal F) {a : WidePoints P.H} (ha : a ∈ (wideMap P.i).range) :
    Commute (P.constantPoint (O.b σ)) a := by
  have h := (enlargementCentre P).2.2 _ (O.centerJ σ) _ (𝟙 _) a ha
  rwa [Category.id_comp] at h

private theorem point_mul {t' : WidePoints P.T.toGrp}
    (ht : H.rel (wideMap Q.t C.t) (wideMap P.t t')) :
    wideMap P.ambientCover (E.ambient C.X) * wideMap P.t t' * y₀ =
      wideMap P.ambientCover (E.ambient C.X * E.ambientAct Q C.t O.X) *
        wideMap P.t (t' * O.t) := by
  have h : wideMap P.ambientCover (E.ambientAct Q C.t O.X) =
      wideMap P.t t' * wideMap P.ambientCover O.X * (wideMap P.t t')⁻¹ := by
    rw [← H.ambientAct _ _ ht]
    exact P.toAdelicPair.ambient_project _ _ _
      ((P.toAdelicPair.ambient_action liftedConjugation).spec _ (Subgroup.mem_top _) _)
  conv => lhs; rhs; rw [O.point_eq]
  rw [map_mul, map_mul, h]
  group

private theorem stable_mul (σ : Gal F) {s' : WidePoints P.S.toGrp}
    (hs : H.rel (C.toral σ) (wideMap P.stableTorus s')) :
    wideMap P.stableCover (E.stable (C.k σ)) * wideMap P.stableTorus s' *
        P.discrepancy D y₀ σ =
      P.constantPoint (O.b σ) *
        wideMap P.stableCover (E.stable (C.k σ) * E.stableAct Q (C.s σ) (O.k σ)) *
          wideMap P.stableTorus (s' * O.s σ) := by
  have h : wideMap P.stableCover (E.stableAct Q (C.s σ) (O.k σ)) =
      wideMap P.stableTorus s' * wideMap P.stableCover (O.k σ) * (wideMap P.stableTorus s')⁻¹ := by
    rw [← H.stableAct _ _ hs]
    exact P.toAdelicPair.stable_project _ (P.toAdelicPair.torus_mem s') _ _
      ((P.toAdelicPair.stable_action liftedConjugation).spec _ (P.toAdelicPair.torus_mem s') _)
  have hc := commute_b O σ (a := wideMap P.stableCover (E.stable (C.k σ)) *
    wideMap P.stableTorus s') (mul_mem (P.toAdelicPair.stableCover_mem_range _)
      (P.toAdelicPair.torus_mem s'))
  rw [O.discrepancy_eq, map_mul, map_mul, h, ← mul_assoc, ← mul_assoc, ← hc.eq]
  group

private theorem stable_comp {s : WidePoints Q.S.toGrp} {s' : WidePoints P.S.toGrp}
    (hs : H.rel (wideMap (Q.s ≫ Q.t) s) (wideMap P.stableTorus s'))
    (r : WidePoints P.S.toGrp) (X : WidePoints R.CI) :
    (P.toAdelicPair.stable_action liftedConjugation).act _
      (P.toAdelicPair.torus_mem (s' * r)) X =
    E.stableAct Q s ((P.toAdelicPair.stable_action liftedConjugation).act _
      (P.toAdelicPair.torus_mem r) X) := by
  let a := P.toAdelicPair.stable_action liftedConjugation
  rw [← H.stableAct _ _ hs, a.comp]
  exact DFunLike.congr_fun (a.congr (map_mul _ s' r)) X

private theorem ambient_comp {t : WidePoints Q.T.toGrp} {y : WidePoints P.H}
    (ht : H.rel (wideMap Q.t t) y) {t' : WidePoints P.T.toGrp} (he : y = wideMap P.t t')
    {b b' : WidePoints P.H} (hb : b' = y * b) (X : WidePoints R.CG) :
    (P.toAdelicPair.ambient_action liftedConjugation).act b' (Subgroup.mem_top _) X =
    E.ambientAct Q t ((P.toAdelicPair.ambient_action liftedConjugation).act b
      (Subgroup.mem_top _) X) := by
  subst y b'
  let a := P.toAdelicPair.ambient_action liftedConjugation
  rw [← H.ambientAct _ _ ht]
  exact (a.comp _ _ (Subgroup.mem_top _) (Subgroup.mem_top _) X).symm

private theorem residual_mul (σ : Gal F) (s : WidePoints P.S.toGrp) :
    P.constantPoint (O.b σ) * wideMap P.stableTorus (s * O.s σ) *
      (P.constantPoint (O.z σ))⁻¹ = wideMap P.stableTorus s * O.residual σ := by
  have hc := commute_b O σ (a := wideMap P.stableTorus s) (P.toAdelicPair.torus_mem s)
  rw [map_mul, ← mul_assoc, hc.eq, Enlargement.Factorization.residual]
  simp only [mul_assoc]

include H in
set_option maxHeartbeats 700000 in
/-- Matched points and their discrepancy factors multiply to a factorization
having all the prescribed actions and the desired quotient class. -/
theorem product {φ : T.tori.classes.Transport R.tori.classes} {B : A.Correction}
    (hφ : A.Induces B φ) (hO : proj R.V (wideMap P.v O.t) = 1)
    {c : AdelicCoset i} (hc : Q.Presents c x) :
    ∃ y : WidePoints P.H, P.Corresponds D w c y ∧
      ∃ C' : P.Factorization D y, E.Product O φ C C' := by
  obtain ⟨t, ht⟩ := H.torus C.t
  let y := wideMap P.ambientCover (E.ambient C.X) * wideMap P.t t
  have hy : H.rel x y := by
    have hh := H.mul (H.cover C.X) ht
    rw [← C.point_eq] at hh
    exact hh
  obtain ⟨s, hsc, hs, hd⟩ := H.stable_factor O C hy
  have hk : IsLocallyConstant (fun σ => E.stable (C.k σ) * E.stableAct Q (C.s σ) (O.k σ)) := by
    apply (C.k_cont.comp E.stable).mul
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [C.s_cont.eventually_eq σ, O.k_cont.eventually_eq σ] with τ h₁ h₂
    rw [h₁, h₂]
  let C' : P.Factorization D (y * y₀) := {
    U := O.U
    z := O.z
    U_cont := O.U_cont
    z_cont := O.z_cont
    central := O.central
    twist_eq := O.twist_eq
    X := E.ambient C.X * E.ambientAct Q C.t O.X
    t := t * O.t
    point_eq := H.point_mul O C ht
    b := O.b
    k := fun σ => E.stable (C.k σ) * E.stableAct Q (C.s σ) (O.k σ)
    s := fun σ => s σ * O.s σ
    b_cont := O.b_cont
    k_cont := hk
    s_cont := hsc.mul O.s_cont
    centerJ := O.centerJ
    discrepancy_eq := fun σ => (hd σ).trans (H.stable_mul O C σ (hs σ)) }
  refine ⟨_, H.corresponds hy c hc, C', rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · exact fun σ g => H.stable_comp (hs σ) (O.s σ) (action R.CI σ g)
  · intro σ g
    have hs' := hs σ
    rw [C.toral_eq] at hs'
    exact H.ambient_comp hs' (wideMap_comp P.s P.t (s σ)) (residual_mul O σ (s σ))
      (action R.CG σ g)
  · intro σ
    exact H.ambient_comp ht rfl (map_mul (wideMap P.t) t O.t) (diagonal R.CG (O.U σ))
  · change proj R.V (wideMap P.v (t * O.t)) = _
    rw [map_mul, map_mul, hO, mul_one, H.quotient _ _ ht, hφ.2.2.1]

end TorusResolution.Alignment.Covers.Matching

theorem rationalProductReduction : RationalProductReductionStatement.{u} := by
  intro h F _ _ G hG θ L D q M p w hp T R A B φ hφ P Q
  obtain ⟨E, O, hB, hC, hO, ⟨H⟩⟩ := h hG D M p w hp T R A B φ hφ P Q
  exact ⟨E, O, hB, hC, fun _ _ hc C => H.product O C hφ hO hc⟩

end Langlands.Stabilization.TwistedElliptic
