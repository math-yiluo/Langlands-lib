import Langlands.Stabilization.TwistedElliptic.SpecialDefectChange
import Langlands.Stabilization.TwistedElliptic.CriterionStableCorrection
import Langlands.Stabilization.TwistedElliptic.TranslateLawsProof
import Langlands.Stabilization.TwistedElliptic.RationalGeometricFactors

/-! # Toral actions associated with a special factorization -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.Enlargement.Factorization

open GroupScheme Adelic TransporterConcrete

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
    {D : TwistedInnerForm θ L} {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} {P : Enlargement M R} {x : WidePoints P.H}
    (C : P.Factorization D x) {d : Gal F × Gal F → WidePoints R.Ssc.toGrp}
    {w : Gal F → WidePoints R.Tsc.toGrp}

/-- On the stable cover the centralizing discrepancy in the product of
torus points acts trivially. -/
theorem stable_action_product (hq : D.IsSpecialPoint q) (hd : C.StableEquation d)
    (σ τ : Gal F) {B : Type*} [Group B] (E : WidePoints R.CI ≃* B) (g : B) :
    let a := P.toAdelicPair.stable_action liftedConjugation
    a.push E _ (P.stableTorus_mem (C.s σ))
      (a.push E _ (P.toAdelicPair.action_mem_range σ _ (P.stableTorus_mem (C.s τ))) g) =
    E (wideMap R.s (d (σ, τ))) * a.push E _ (P.stableTorus_mem (C.s (σ * τ))) g *
      (E (wideMap R.s (d (σ, τ))))⁻¹ := by
  have hS : L.SemiSpecial q := by
    obtain ⟨A, hA, hsp⟩ := hq
    exact hA ▸ hsp.1
  let hin := Inputs.of_statements enlargementCoverKernel enlargementToralLift
    enlargementStablePreimage enlargementCentre coverGaloisContinuity geometricCoverFactorization
    enlargementAdelicFactorization P
  obtain ⟨y, hy, he⟩ := (stable_iff hin hS C d).mpr hd σ τ
  obtain ⟨m, hm, h⟩ := (toFact hin hS C).stable_image_mul hy he
  change WidePoints P.H at m
  change wideMap P.stableCover (wideMap R.s (d (σ, τ))) * wideMap P.stableTorus (C.s (σ * τ)) =
    m * (wideMap P.stableTorus (C.s σ) * action P.H σ (wideMap P.stableTorus (C.s τ))) at h
  let a := P.toAdelicPair.stable_action liftedConjugation
  have ht := P.toAdelicPair.action_mem_range σ _ (P.stableTorus_mem (C.s τ))
  have hc := P.toAdelicPair.stableCover_mem_range (wideMap R.s (d (σ, τ)))
  obtain ⟨g, rfl⟩ := E.surjective g
  dsimp only
  rw [a.push_apply, a.push_apply, a.push_apply, ← map_mul, ← map_inv, ← map_mul]
  apply congrArg E
  rw [a.comp, ← a.inner _ hc, a.comp]
  apply Eq.symm
  apply a.of_rel
  have hz := lifted_neutral P.stableCover (SubgroupFunctor.range P.i).centralizer hm
    (a.spec _ (mul_mem (P.stableTorus_mem (C.s σ)) ht) g)
  erw [← h] at hz
  exact hz

/-- Projecting the ambient equation gives the product of the toral factors. -/
theorem residual_product (hw : C.AmbientEquation w) (σ : Gal F) :
    C.residual σ * action P.H σ (wideMap P.t C.t) =
      wideMap P.ambientCover (wideMap R.tsc (w σ)) * wideMap P.t C.t := by
  have he : wideMap P.ambientCover (wideMap R.tsc (w σ)) =
      wideMap P.t (wideMap (R.r ≫ P.incl) (w σ)) := P.toAdelicPair.map_tsc _
  rw [C.residual_eq hw, he, wideMap_comp, map_mul, map_inv, wideMap_action,
    inv_mul_cancel_right, map_mul]

/-- Modulo geometric points the residual torus factor can be replaced by
the stable torus factor. -/
theorem toral_classes (hw : C.AmbientEquation w) (σ : Gal F) :
    proj P.T (wideMap P.s (C.s σ)) * classAction P.T σ (proj P.T C.t) =
      classMap (R.r ≫ P.incl) (proj R.Tsc (w σ)) * proj P.T C.t := by
  let a := wideMap P.s (C.s σ)
  let b := wideMap (R.r ≫ P.incl) (w σ) * C.t * (action P.T.toGrp σ C.t)⁻¹
  have hb : wideMap P.t b = C.residual σ := by
    rw [C.residual_eq hw, ← wideMap_comp]
  have hd (v : Geom L.group) : P.constantPoint v ∈ (diagonal P.H).range := by
    change wideMap P.j (diagonal _ v) ∈ _
    rw [wideMap_diagonal]
    exact ⟨_, rfl⟩
  have h : b * a⁻¹ ∈ (diagonal P.T.toGrp).range := by
    apply RationalGeometric.diagonal_of_map P.maxT.2.1
    have he : wideMap P.t a = wideMap P.stableTorus (C.s σ) := (stableTorus_eq P _).symm
    rw [map_mul, map_inv, hb, he, residual,
      ← (P.commute_constantPoint (C.central σ) _).inv_left.eq, mul_assoc,
      mul_inv_cancel_right]
    exact mul_mem (inv_mem (hd _)) (hd _)
  have h' := proj_diagonal P.T _ h
  rw [map_mul, map_inv, mul_inv_eq_one] at h'
  change proj P.T a * proj P.T (action P.T.toGrp σ C.t) =
    proj P.T (wideMap (R.r ≫ P.incl) (w σ)) * proj P.T C.t
  rw [← h', ← map_mul, ← map_mul]
  exact congrArg (proj P.T) (inv_mul_cancel_right _ _)

end Langlands.Stabilization.TwistedElliptic.Enlargement.Factorization
