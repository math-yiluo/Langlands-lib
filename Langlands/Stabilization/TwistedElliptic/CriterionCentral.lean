import Langlands.Stabilization.TwistedElliptic.CriterionStableLift
import Langlands.Stabilization.TwistedElliptic.StableGroupTransport
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.AlgebraicGeometry.SmoothReducedProof
import Langlands.GroupScheme.Torus.WeightBaseChange

/-! # Commutation with the geometric centre of the auxiliary group -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic Centralizer

universe u

variable {F : Type u} [Field F] [NumberField F]
  {L : QuasiSplitChart F} {q : Geom L.group} {M : StableModel L q}
  {R : TorusResolution M.i}

/-- A central element of `J` commutes with the entire geometric stable
centralizer by its decomposition into central and neutral factors. -/
theorem QuasiSplitChart.commute_I_of_centerJ {b c : Geom L.group}
    (hb : b ∈ L.centerJ q) (hc : c ∈ L.I q) : Commute b c := by
  obtain ⟨x, hx, rfl⟩ := hc
  obtain ⟨z, hz, d, hd, rfl⟩ := (StableGroupTransport.stable_points_product
    L.reductiveClosure L.twistClosure ((geomEquiv L.group).symm q) x).mp hx
  have hJ : geomEquiv L.group d ∈ L.J q :=
    (show L.connectedPoints q ≤ L.J q from le_sup_left) ⟨d, hd, rfl⟩
  change Commute b (geomEquiv L.group (z * d))
  rw [map_mul]
  refine Commute.mul_right ?_ (Commute.symm (hb.2 _ hJ))
  have he := (commute_of_mem_center hz.1 ((geomEquiv L.group).symm b)).symm
  simpa only [MulEquiv.apply_symm_apply] using he.map (geomEquiv L.group)

/-- Extend commutation on geometric points to geometric adelic points
of the stable model, by equality of morphisms over the algebraic closure. -/
theorem StableModel.commute_diagonal_centerJ (M : StableModel L q) {b : Geom L.group}
    (hb : b ∈ L.centerJ q) (v : WidePoints M.I) :
    Commute (diagonal L.group b) (wideMap M.i v) := by
  let K := AlgebraicClosure F
  let I := overClosure M.I
  let H := overClosure L.group
  let i : I ⟶ H := (GroupScheme.baseChange (toAlgebraicClosure F)).map M.i
  let c := (geomEquiv L.group).symm b
  have : Smooth I.X.hom := inferInstanceAs
    (Smooth (Limits.pullback.snd M.I.X.hom (toAlgebraicClosure F)))
  have : IsReduced I.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K I.X.left I.X.hom
  have : IsAffineHom H.X.hom := L.reductiveClosure.isAffineHom
  have he : H.constantPoint c I.X * i.hom.hom = i.hom.hom * H.constantPoint c I.X := by
    apply hom_ext_rationalPoints
    intro t
    simp only [MonObj.comp_mul, constantPoint_naturality, constantPoint_self]
    have ht : t ≫ i.hom.hom ∈ (SubgroupFunctor.range (L.stableInclusion q)).carrier _ := by
      rw [← M.geometric]
      exact SubgroupFunctor.mem_range.mpr ⟨t, rfl⟩
    have hI : geomEquiv L.group (t ≫ i.hom.hom) ∈ L.I q := ⟨_, ht, rfl⟩
    apply (geomEquiv L.group).injective
    rw [map_mul, map_mul, show geomEquiv L.group c = b from MulEquiv.apply_symm_apply _ _]
    exact (QuasiSplitChart.commute_I_of_centerJ hb hI).eq
  let e := Lie.affineBaseChangeEquiv F (AlgebraicClosure F) M.I (GeomAdeles F)
  let W := (algSpec (CommRingCat.of (AlgebraicClosure F))).obj
    (Opposite.op (CommAlgCat.of (AlgebraicClosure F) (GeomAdeles F)))
  let w : W ⟶ I.X := e.symm v
  have hw := congrArg (fun f => w ≫ f) he
  simp only [MonObj.comp_mul] at hw
  rw [H.constantPoint_naturality c w] at hw
  have hc : Lie.affineBaseChangeEquiv F (AlgebraicClosure F) L.group (GeomAdeles F)
      (H.constantPoint c W) = diagonal L.group b := affineBaseChangeEquiv_constantPoint _ _
  have hi : Lie.affineBaseChangeEquiv F (AlgebraicClosure F) L.group (GeomAdeles F)
      (w ≫ i.hom.hom) = wideMap M.i v := by
    refine (Lie.affineBaseChangeEquiv_target F (AlgebraicClosure F) M.i
      (A := GeomAdeles F) (e.symm v)).trans ?_
    exact congrArg (fun g => g ≫ M.i.hom.hom) (e.apply_symm_apply v)
  have h := congrArg (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) L.group (GeomAdeles F)) hw
  rw [map_mul, map_mul, hc, hi] at h
  exact h

/-- The image of `Z(J)` centralizes the stable cover in the enlargement. -/
theorem Enlargement.commute_stableCover (P : Enlargement M R) {b : Geom L.group}
    (hb : b ∈ L.centerJ q) (k : WidePoints R.CI) :
    Commute (P.constantPoint b) (wideMap P.stableCover k) := by
  simp only [P.stableCover_factor, wideMap_comp]
  exact (M.commute_diagonal_centerJ hb _).map (wideMap P.j)

end Langlands.Stabilization.TwistedElliptic
