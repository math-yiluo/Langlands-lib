import Langlands.Stabilization.TwistedElliptic.SpecialGaloisLifts

/-! # Toral actions for a translated special representative -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.SpecialComparison

open GroupScheme Adelic Global TorusResolution GaloisH1 Enlargement.Factorization

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {D : TwistedInnerForm θ L} {q r w : Geom L.group} {M : StableModel L q} {N : StableModel L r}
  {T : TorusResolution M.i} {R : TorusResolution N.i}
  {Q : Enlargement M T} {P : Enlargement N R} {x : WidePoints Q.H} {z : WidePoints P.H}
  {e : Geom L.group → Geom L.group} {A : T.Alignment R e}

/-- Discard the central factor of the residual element in its action on the cover. -/
theorem residual_action (C : Q.Factorization D x) (σ : Gal F) (g : WidePoints T.CG) :
    C.ambientTwist σ g = (Q.toAdelicPair.ambient_action liftedConjugation).act
      (Q.constantPoint (C.b σ) * wideMap Q.stableTorus (C.s σ)) (Subgroup.mem_top _)
      (action T.CG σ g) := by
  let a := Q.toAdelicPair.ambient_action liftedConjugation
  have hz := inv_mem ((enlargementCentre Q).1 _ (C.central σ))
  apply a.of_rel (Subgroup.mem_top _)
  have h := TransporterConcrete.lifted_neutral Q.ambientCover (center Q.H) hz
    (a.spec (Q.constantPoint (C.b σ) * wideMap Q.stableTorus (C.s σ)) (Subgroup.mem_top _)
      (action T.CG σ g))
  rw [(commute_of_mem_center hz _).eq] at h
  exact h

namespace Translation

variable {E : A.Covers} {f : Geom L.group}
  {H : E.Matching Q.toAdelicPair P (identityForm L) w (P.constantPoint f)}
  {C : Q.Factorization D x} {O : P.Factorization D (z * P.constantPoint f)}
  (V : Translation H C O)

/-- The two different special cochains occur on opposite sides of the Galois discrepancy. -/
theorem change (σ : Gal F) :
    P.constantPoint (f * C.b σ * f⁻¹) * P.constantPoint (f * (σ • f)⁻¹) =
    P.constantPoint (O.b σ) * wideMap P.stableCover (V.k σ) * wideMap P.stableTorus (V.s₀ σ) := by
  rw [← V.stable, ← map_mul]
  congr 1
  group

/-- After acting by the matched stable torus point, the translating cover
factor gives the full inner correction for the stable twist. -/
theorem stable_twist (σ : Gal F) (g : WidePoints T.CI)
    (hg : E.stable (action T.CI σ g) = V.k σ *
      (P.toAdelicPair.stable_action liftedConjugation).act _ (P.toAdelicPair.torus_mem (V.s₀ σ))
        (action R.CI σ (E.stable g)) * (V.k σ)⁻¹) :
    let l := E.stableAct Q.toAdelicPair (C.s σ) (V.k σ)
    V.product.stableTwist σ (E.stable g) = l⁻¹ * E.stable (C.stableTwist σ g) * l := by
  let a := P.toAdelicPair.stable_action liftedConjugation
  have h : V.product.stableTwist σ (E.stable g) = E.stableAct Q.toAdelicPair (C.s σ)
      (a.act _ (P.toAdelicPair.torus_mem (V.s₀ σ)) (action R.CI σ (E.stable g))) := by
    rw [← H.stableAct _ _ (V.hs σ), a.comp]
    exact DFunLike.congr_fun (a.congr (hb := P.stableTorus_mem (V.s σ * V.s₀ σ))
      (map_mul (wideMap P.stableTorus) (V.s σ) (V.s₀ σ))) _
  have hc : E.stable (C.stableTwist σ g) =
      E.stableAct Q.toAdelicPair (C.s σ) (E.stable (action T.CI σ g)) :=
    ((Q.toAdelicPair.stable_action liftedConjugation).push_apply E.stable _
      (Q.toAdelicPair.torus_mem (C.s σ)) _).symm
  dsimp only
  rw [hc, hg, map_mul, map_mul, map_inv, ← h]
  group

/-- Only a geometric factor remains on the right of the ambient equation. -/
theorem toral_twist (σ : Gal F) : ∃ u ∈ (diagonal R.CG).range,
    V.product.toralTwist σ = E.ambientAct Q.toAdelicPair C.t u := by
  let a := P.toAdelicPair.ambient_action liftedConjugation
  have ht : wideMap P.t V.t₀ ∈ (diagonal P.H).range := by
    obtain ⟨u, hu⟩ := V.geom_t
    rw [← hu, wideMap_diagonal]
    exact ⟨_, rfl⟩
  obtain ⟨l, hl, -, he⟩ := Diagonal.ambient_inner (P := P) ht
  refine ⟨a.act (wideMap P.t V.t₀) (Subgroup.mem_top _) (diagonal R.CG (O.U σ)), ?_, ?_⟩
  · rw [he]
    exact mul_mem (mul_mem hl (show diagonal R.CG (O.U σ) ∈ (diagonal R.CG).range from ⟨_, rfl⟩))
      (inv_mem hl)
  · rw [← H.ambientAct _ _ V.ht, a.comp]
    exact DFunLike.congr_fun (a.congr (hb := Subgroup.mem_top _)
      (map_mul (wideMap P.t) V.t V.t₀)) _

private theorem rearrange {B : Type*} [Group B] (c s d b k t : B)
    (h : c * d = b * k * t) (hc : Commute c s) (hk : Commute b k) (hs : Commute b s) :
    c * s * d = s * k * s⁻¹ * (b * (s * t)) := by
  rw [hc.eq, mul_assoc, h, hk.eq, ← mul_assoc b s, hs.eq]
  group

theorem ambient_element (σ : Gal F)
    (hc : P.constantPoint (f * C.b σ * f⁻¹) ∈
      (SubgroupFunctor.range P.i).centralizer.carrier (geomAdelicSpec F)) :
    P.constantPoint (f * C.b σ * f⁻¹) * wideMap P.stableTorus (V.s σ) *
      P.constantPoint (f * (σ • f)⁻¹) =
    wideMap P.ambientCover (wideMap R.lift (E.stableAct Q.toAdelicPair (C.s σ) (V.k σ))) *
      (P.constantPoint (V.product.b σ) * wideMap P.stableTorus (V.product.s σ)) := by
  have hp : wideMap P.ambientCover (wideMap R.lift (E.stableAct Q.toAdelicPair (C.s σ) (V.k σ))) =
      wideMap P.stableTorus (V.s σ) * wideMap P.stableCover (V.k σ) *
        (wideMap P.stableTorus (V.s σ))⁻¹ := by
    erw [← H.stableAct _ _ (V.hs σ), P.toAdelicPair.map_lift]
    exact P.toAdelicPair.stable_project _ (P.toAdelicPair.torus_mem _) _ _
      ((P.toAdelicPair.stable_action liftedConjugation).spec _ (P.toAdelicPair.torus_mem _) _)
  have hb := (enlargementCentre P).2.2 _ (O.centerJ σ)
  have h₁ := hc _ (𝟙 _) _ (P.toAdelicPair.torus_mem (V.s σ))
  have h₂ := hb _ (𝟙 _) _ (P.toAdelicPair.stableCover_mem_range (V.k σ))
  have h₃ := hb _ (𝟙 _) _ (P.toAdelicPair.torus_mem (V.s σ))
  rw [Category.id_comp] at h₁ h₂ h₃
  rw [hp, show V.product.s σ = V.s σ * V.s₀ σ from rfl, map_mul (wideMap P.stableTorus)]
  exact rearrange _ _ _ _ _ _ (V.change σ) h₁ h₂ h₃

end Translation
end Langlands.Stabilization.TwistedElliptic.SpecialComparison
