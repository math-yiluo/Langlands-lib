import Langlands.Stabilization.TwistedElliptic.SpecialMatchedCoset
import Langlands.Stabilization.TwistedElliptic.SpecialCochainChange
import Langlands.Stabilization.TwistedElliptic.RationalProduct

/-! # Matching the stable torus part of a discrepancy -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.SpecialComparison

open GroupScheme Adelic Global TorusResolution GaloisH1 TestIso InnerFormTransport SpecialPrenormInner

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {D : TwistedInnerForm θ L} {q r y : Geom L.group} {M : StableModel L q} {N : StableModel L r}
  {T : TorusResolution M.i} {R : TorusResolution N.i}
  {Q : Enlargement M T} {P : Enlargement N R} {x : WidePoints Q.H} {z : WidePoints P.H}
  {e : Geom L.group → Geom L.group} {A : T.Alignment R e}

/-- Matching constant points before translation by the base point. -/
theorem matching_constants (J : A.TestMaps (identityForm L) y)
    (hg : J.group = ofClosure (transport (identityForm L) (onPoints N.i A.k * y)))
    (Q : Enlargement M T) (P : Enlargement N R) (g : Geom L.group) :
    let f := onPoints N.i A.k * y
    (J.matching Q.toAdelicPair P).rel (Q.constantPoint g) (P.constantPoint (f * g * f⁻¹)) := by
  have h := TestIso.Matches.of_j J.subgroup Q.toAdelicPair P.toAdelicPair (𝟙 _) (diagonal _ g)
  have he : J.group.atTest (𝟙 _) (diagonal _ g) =
      diagonal L.group ((onPoints N.i A.k * y) * g * (onPoints N.i A.k * y)⁻¹) := by
    rw [hg, test_conj, Category.id_comp]
    simp only [map_mul, map_inv]
  rw [he] at h
  exact h

variable {E : A.Covers} {f : Geom L.group}
  (H : E.Matching Q.toAdelicPair P (identityForm L) y (P.constantPoint f))
  (hc : ∀ g, H.rel (Q.constantPoint g) (P.constantPoint (f * g * f⁻¹)))
  (C : Q.Factorization D x)

private theorem discrepancy_right (σ : Gal F) :
    Q.discrepancy D x σ = wideMap Q.stableCover (C.k σ) * wideMap Q.stableTorus (C.s σ) *
      Q.constantPoint (C.b σ) := by
  have h := (enlargementCentre Q).2.2 _ (C.centerJ σ) _ (𝟙 _) _
    (mul_mem (Q.toAdelicPair.stableCover_mem_range (C.k σ)) (Q.toAdelicPair.torus_mem (C.s σ)))
  rw [Category.id_comp] at h
  rw [C.discrepancy_eq, mul_assoc]
  exact h.eq

include hc in
private theorem match_discrepancy (hz : H.rel x z) (σ : Gal F) :
    H.rel (wideMap Q.stableCover (C.k σ) * wideMap Q.stableTorus (C.s σ))
      (P.discrepancy D (z * P.constantPoint f) σ *
        (P.constantPoint (f * C.b σ * (σ • f)⁻¹))⁻¹) := by
  have h := H.mul (H.mul (H.mul hz (hc (D.u σ))) (H.inv (H.gal hz σ))) (H.inv (hc (C.b σ)))
  have he : x * Q.constantPoint (D.u σ) * (action Q.H σ x)⁻¹ = Q.discrepancy D x σ := rfl
  erw [he] at h
  rw [discrepancy_right C, mul_inv_cancel_right, RationalGeometric.discrepancy] at h
  have hf : action P.H σ (P.constantPoint f) = P.constantPoint (σ • f) := by
    rw [Enlargement.constantPoint, MonoidHom.comp_apply, action_wideMap, action_diagonal_smul]
    rfl
  have ht : (identityForm L).translatedCochain f σ = f * (σ • f)⁻¹ := by
    change f * 1 * (σ • f)⁻¹ = _
    rw [mul_one]
  rw [ht] at h
  convert h using 1
  change z * P.constantPoint f * P.constantPoint (D.u σ) * (action P.H σ (z * P.constantPoint f))⁻¹ *
      (P.constantPoint (f * C.b σ * (σ • f)⁻¹))⁻¹ = _
  rw [map_mul (action P.H σ), hf]
  simp only [map_mul, map_inv]
  group

private theorem torus_injective : Function.Injective (wideMap P.stableTorus) := by
  let : Mono P.s.hom.hom := P.closedS.mono_overHom
  let : Mono P.t.hom.hom := P.maxT.2.1.mono_overHom
  let : Mono P.stableTorus.hom.hom := by
    unfold Enlargement.stableTorus
    rw [Grp.comp_hom_hom]
    infer_instance
  exact InnerAbCore.wideMap_injective _

include hc in
/-- Recover the stable torus point after removing the full geometric change
of the descent cochain and the matched stable cover point. -/
theorem matched_stable (hz : H.rel x z)
    (ht : IsLocallyConstant (P.discrepancy D (z * P.constantPoint f))) :
    ∃ s : Gal F → WidePoints P.S.toGrp, IsLocallyConstant s ∧
      (∀ σ, H.rel (wideMap Q.stableTorus (C.s σ)) (wideMap P.stableTorus (s σ))) ∧
      ∀ σ, P.discrepancy D (z * P.constantPoint f) σ =
        wideMap P.stableCover (E.stable (C.k σ)) * wideMap P.stableTorus (s σ) *
          P.constantPoint (f * C.b σ * (σ • f)⁻¹) := by
  let b := fun σ => P.constantPoint (f * C.b σ * (σ • f)⁻¹)
  let t := fun σ => (wideMap P.stableCover (E.stable (C.k σ)))⁻¹ *
    (P.discrepancy D (z * P.constantPoint f) σ * (b σ)⁻¹)
  have hb : IsLocallyConstant b :=
    (((IsLocallyConstant.const f).mul C.b_cont).mul (L.lc_conjugator f).inv).comp P.constantPoint
  have hs : IsLocallyConstant t :=
    ((C.k_cont.comp E.stable).comp (wideMap P.stableCover)).inv.mul (ht.mul hb.inv)
  have h (σ) : H.rel (wideMap Q.stableTorus (C.s σ)) (t σ) := by
    have he := H.cover (wideMap T.lift (C.k σ))
    rw [Q.toAdelicPair.map_lift, E.lift] at he
    have h' := H.mul (H.inv he) (match_discrepancy H hc C hz σ)
    change H.rel ((wideMap Q.stableCover (C.k σ))⁻¹ *
      (wideMap Q.stableCover (C.k σ) * wideMap Q.stableTorus (C.s σ))) (t σ) at h'
    rwa [inv_mul_cancel_left] at h'
  choose s he using fun σ => H.stable (C.s σ) (t σ) (h σ)
  refine ⟨s, ?_, fun σ => by rw [← he]; exact h σ, fun σ => ?_⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [hs.eventually_eq σ] with τ hτ
    apply torus_injective (P := P)
    rw [← he, ← he, hτ]
  · rw [← he]
    dsimp only [t, b]
    rw [mul_inv_cancel_left, inv_mul_cancel_right]

end Langlands.Stabilization.TwistedElliptic.SpecialComparison
