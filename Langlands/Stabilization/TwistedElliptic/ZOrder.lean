import Langlands.Stabilization.TwistedElliptic.ZCentreOrder
import Langlands.Stabilization.TwistedElliptic.ShaRelative
import Langlands.Stabilization.TwistedElliptic.ConnectedShaFinitenessProof
import Langlands.GroupScheme.Rational.SimplyConnectedBorelTorusCocycles
import Langlands.GroupScheme.CentralIsogeny.CocycleCorrection

/-! # Invariance of the localization order under a z-extension -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme HasseFinite

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

section Cocycles

universe u

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} (z : ZExtension G)

local notation "S" => Spec (CommRingCat.of F)
local notation "U" => Over.mk (algebraBaseMap F (AlgebraicClosure F))

/-- Cocycles with equal projection differ by a cocycle of the induced central torus. -/
theorem cohomologous_of_equal_projection (ξ ζ : Cocycle z.H U)
    (he : ∀ {Y : Over S} (a b : Y ⟶ U), (ξ.map z.p).toFun a b = (ζ.map z.p).toFun a b) :
    ξ.Cohomologous ζ := by
  have hm {Y : Over S} (a b : Y ⟶ U) :
      ∃ k : Y ⟶ z.Z.toGrp.X, k ≫ z.i.hom.hom = ζ.toFun a b * (ξ.toFun a b)⁻¹ := by
    apply SubgroupFunctor.mem_range.mp
    rw [← z.isZExtension.quotient.2.2.2, mem_range_kernelι_iff,
      MonObj.mul_comp, GrpObj.inv_comp]
    have h : ξ.toFun a b ≫ z.p.hom.hom = ζ.toFun a b ≫ z.p.hom.hom := he a b
    rw [h, mul_inv_cancel]
  let δ : Cocycle z.H U := {
    toFun := fun a b => ζ.toFun a b * (ξ.toFun a b)⁻¹
    naturality := by
      intro Y Y' t a b
      simp only [ζ.naturality, ξ.naturality, MonObj.comp_mul, GrpObj.comp_inv]
    cocycle := by
      intro Y a b c
      obtain ⟨k, hk⟩ := hm b c
      have h := (commute_of_mem_center (z.isZExtension.central _ k) (ξ.toFun a b)⁻¹).eq
      rw [hk] at h
      rw [ζ.cocycle a b c, ξ.cocycle a b c, mul_inv_rev,
        mul_assoc (ζ.toFun a b) (ξ.toFun a b)⁻¹, ← h]
      simp only [mul_assoc] }
  have : Mono z.i.hom.hom := z.isZExtension.closed.mono_overHom
  let d := δ.lift z.i (fun a b => hm a b)
  obtain ⟨f, hf⟩ := d.isTrivial_of_isInducedTorus z.isZExtension.induced
  refine ⟨(f ≫ z.i.hom.hom)⁻¹, fun {Y} a b => ?_⟩
  have h : d.toFun a b ≫ z.i.hom.hom = ζ.toFun a b * (ξ.toFun a b)⁻¹ :=
    δ.lift_toFun z.i (fun a b => hm a b) a b
  have hab : d.toFun a b = (a ≫ f) * (b ≫ f)⁻¹ := hf a b
  rw [hab, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, Category.assoc] at h
  have hc := (commute_of_mem_center (z.isZExtension.central _ (b ≫ f)) (ξ.toFun a b)).inv_left.eq
  rw [Category.assoc] at hc
  simp only [Cocycle.twist, GrpObj.comp_inv, inv_inv]
  rw [mul_assoc, ← hc, ← mul_assoc, h, inv_mul_cancel_right]

/-- Projection reflects cohomology already over the algebraic closure cover. -/
theorem cohomologous_of_zExtension (ξ ζ : Cocycle z.H U)
    (he : (ξ.map z.p).Cohomologous (ζ.map z.p)) : ξ.Cohomologous ζ := by
  obtain ⟨f, hf⟩ := he
  let : LocallyOfFinitePresentation z.p.hom.hom.left := z.isZExtension.quotient.2.2.1
  let : Surjective z.p.hom.hom.left := z.isZExtension.quotient.2.1
  obtain ⟨g, hg⟩ := exists_rationalPoint_lift_of_mem_range (k := AlgebraicClosure F)
    z.p.hom.hom.left f.left (z.p.hom.hom.left.surjective _)
  let t : U ⟶ z.H.X := Over.homMk g (by
    rw [← Over.w z.p.hom.hom, ← Category.assoc, hg, Over.w])
  have ht : t ≫ z.p.hom.hom = f := Over.OverMorphism.ext hg
  refine (ξ.cohomologous_twist t).trans (cohomologous_of_equal_projection z _ _ ?_)
  intro Y a b
  rw [hf a b]
  simp only [Cocycle.twist, Cocycle.map, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, ht]

variable [NumberField F]

theorem bijective_hasse_zExtension :
    Function.Bijective (NumberFieldHasseKernel.map (F := F) z.p) := by
  obtain ⟨A, m, r, hm, hr⟩ := zExtensionFactorization z
  refine ⟨?_, surjective_zExtension z hm r hr⟩
  intro x y h
  obtain ⟨⟨ξ, _⟩, rfl⟩ := Quotient.exists_rep x
  obtain ⟨⟨ζ, _⟩, rfl⟩ := Quotient.exists_rep y
  exact Quotient.sound (cohomologous_of_zExtension z ξ ζ (Quotient.exact h))

/-- The bijection on torsor classes is induced by the original projection. -/
def zExtensionHasseEquiv : NumberFieldHasseKernel F z.H ≃ NumberFieldHasseKernel F G :=
  Equiv.ofBijective _ (bijective_hasse_zExtension z)

end Cocycles

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (z : ZExtension G)

/-- The induced equivalence on adelically trivial Galois classes. -/
def zExtensionShaEquiv : ShaOne z.H ≃ ShaOne G := by
  letI := z.isZExtension.source_reductive.smooth
  letI := z.isZExtension.source_reductive.isAffineHom
  letI := z.isZExtension.source_reductive.connectedSpace
  letI := z.isZExtension.target_reductive.smooth
  letI := z.isZExtension.target_reductive.isAffineHom
  letI := z.isZExtension.target_reductive.connectedSpace
  exact ShaOne.hasseEquiv.trans ((zExtensionHasseEquiv z).trans ShaOne.hasseEquiv.symm)

theorem zExtensionShaEquiv_apply (x : ShaOne z.H) :
    zExtensionShaEquiv z x = ShaOne.map z.p x := by
  let := z.isZExtension.source_reductive.smooth
  let := z.isZExtension.source_reductive.isAffineHom
  let := z.isZExtension.source_reductive.connectedSpace
  let := z.isZExtension.target_reductive.smooth
  let := z.isZExtension.target_reductive.isAffineHom
  let := z.isZExtension.target_reductive.connectedSpace
  apply ShaOne.hasseEquiv.injective
  rw [zExtensionShaEquiv, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact (ShaOne.toHasse_map z.p x).symm

theorem shaOrder_iff_zExtension (hG : IsConnectedReductive G) :
    HasShaOrder hG ↔ HasShaOrder z.isZExtension.source_reductive := by
  unfold HasShaOrder
  rw [← Nat.card_congr (zExtensionShaEquiv z), card_dualCentreSha_zExtension z]

end Langlands.Stabilization.TwistedElliptic
