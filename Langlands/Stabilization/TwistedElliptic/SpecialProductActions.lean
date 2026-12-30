import Langlands.Stabilization.TwistedElliptic.SpecialTranslationActions
import Langlands.Stabilization.TwistedElliptic.SpecialFactorGeometry

/-! # The product identities for special comparisons -/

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
  {D : TwistedInnerForm θ L} {q r w : Geom L.group} {M : StableModel L q} {N : StableModel L r}
  {T : TorusResolution M.i} {R : TorusResolution N.i}
  {Q : Enlargement M T} {P : Enlargement N R} {x : WidePoints Q.H} {z : WidePoints P.H}
  {e : Geom L.group → Geom L.group} {A : T.Alignment R e}
  {J : A.TestMaps (identityForm L) w}

private theorem matched_action {a : WidePoints Q.H} {b : WidePoints P.H}
    (h : J.group.Matches Q.toAdelicPair P.toAdelicPair (𝟙 _) a b) (g : WidePoints T.CG) :
    J.covers.ambient ((Q.toAdelicPair.ambient_action liftedConjugation).act a
      (Subgroup.mem_top _) g) =
    (P.toAdelicPair.ambient_action liftedConjugation).act b (Subgroup.mem_top _)
      (J.covers.ambient g) := by
  symm
  apply (P.toAdelicPair.ambient_action liftedConjugation).of_rel
  have ha := (Q.toAdelicPair.ambient_action liftedConjugation).spec a (Subgroup.mem_top _) g
  conv at ha => arg 1; unfold AdelicPair.ambientCover; rw [← Category.assoc]
  have hl := h.lifted J.subgroup J.squareG (Z' := center P.H) (fun hm => hm.central) ha
  rw [Category.assoc] at hl
  exact hl

local notation "f₀" => (onPoints N.i A.k * w)

namespace Translation

variable {C : Q.Factorization D x} {O : P.Factorization D (z * P.constantPoint (onPoints N.i A.k * w))}
  (V : Translation (J.matching Q.toAdelicPair P) C O)
  (hg : J.group = ofClosure (transport (identityForm L) (onPoints N.i A.k * w)))

include hg in
private theorem centralizes (σ : Gal F) : P.constantPoint (f₀ * C.b σ * f₀⁻¹) ∈
    (SubgroupFunctor.range P.i).centralizer.carrier (geomAdelicSpec F) := by
  have h : J.group.Matches Q.toAdelicPair P.toAdelicPair (𝟙 _) (Q.constantPoint (C.b σ))
      (P.constantPoint (f₀ * C.b σ * f₀⁻¹)) := matching_constants J hg Q P (C.b σ)
  exact h.centralizes J.subgroup ((enlargementCentre Q).2.2 _ (C.centerJ σ))

include hg in
private theorem stable_ratio (σ : Gal F) : P.constantPoint (f₀ * (σ • f₀)⁻¹) *
    (wideMap P.stableCover (V.k σ) * wideMap P.stableTorus (V.s₀ σ))⁻¹ ∈
    (SubgroupFunctor.range P.i).centralizer.carrier (geomAdelicSpec F) := by
  have hc := centralizes (P := P) (C := C) hg σ
  have h := V.change σ
  rw [mul_assoc (P.constantPoint (O.b σ)), ← eq_inv_mul_iff_mul_eq] at h
  rw [h, ← mul_assoc, mul_inv_cancel_right]
  exact mul_mem (inv_mem hc) ((enlargementCentre P).2.2 _ (O.centerJ σ))

include hg in
theorem ambient_twist (σ : Gal F) (g : WidePoints T.CG) :
    let l := wideMap R.lift (J.covers.stableAct Q.toAdelicPair (C.s σ) (V.k σ))
    V.product.ambientTwist σ (J.covers.ambient g) =
      l⁻¹ * J.covers.ambient (C.ambientTwist σ g) * l := by
  let a := P.toAdelicPair.ambient_action liftedConjugation
  let l := wideMap R.lift (J.covers.stableAct Q.toAdelicPair (C.s σ) (V.k σ))
  have h := (J.matching Q.toAdelicPair P).mul (matching_constants J hg Q P (C.b σ)) (V.hs σ)
  have he := V.ambient_element σ (centralizes (P := P) (C := C) hg σ)
  have hh := a.comp_eq (Subgroup.mem_top _) (Subgroup.mem_top _)
    (Subgroup.mem_top _) (Subgroup.mem_top _) he (action R.CG σ (J.covers.ambient g))
  dsimp only
  rw [residual_action, residual_action, matched_action (J := J) (Q := Q) (P := P) h,
    ambient_galois J P, hh]
  erw [a.inner l]
  rw [mul_assoc l, inv_mul_cancel_left, inv_mul_cancel_right]

include hg in
/-- Assemble the two Galois comparisons, the quotient comparison and the
geometric correction factors into the product used in defect transfer. -/
theorem specialProduct {φ : T.tori.classes.Transport R.tori.classes} {B : A.Correction}
    (hφ : A.Induces B φ)
    (hs : ∀ g, J.covers.stable g ∈ (diagonal R.CI).range ↔ g ∈ (diagonal T.CI).range)
    (ha : ∀ g, J.covers.ambient g ∈ (diagonal R.CG).range ↔ g ∈ (diagonal T.CG).range) :
    J.covers.SpecialProduct φ C V.product V.k V.p := by
  refine ⟨hs, ha, V.geom_k, V.geom_p, fun _ => rfl, rfl, ?_, V.ambient_twist hg,
    V.toral_twist, V.quotient hφ⟩
  intro σ g
  exact V.stable_twist σ g
    (stable_galois J (P := P) σ (V.k σ) (V.s₀ σ) (V.geom_s σ) (V.stable_ratio hg σ) g)

end Translation
end Langlands.Stabilization.TwistedElliptic.SpecialComparison
