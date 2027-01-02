import Langlands.Stabilization.TwistedElliptic.CorrectedLiftGeometry
import Langlands.Stabilization.TwistedElliptic.EndoscopicTorusGeometricProof

/-! # Removing the inner twist from a marked ambient cocycle -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.Corrected.Marking

open GroupScheme Global Adelic Centralizer GaloisH1 TorusResolution HasseChart

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {hG : IsConnectedReductive G}
  {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}
  {p : EllipticPoint hG θ} {R : Kappa.Resolution p}
  {T : EndoscopicTorus L} (a : Marking D p R T)

local notation "π" => T.R.πG ≫ T.R.dG
local notation "ρ" => R.πG ≫ R.dG

/-- Conjugation on the cover of the quasi-split group, independently of the stabilizer. -/
theorem torus_lifted_action (T : EndoscopicTorus L) :
    LiftedConjugation.IsAction (T.R.πG ≫ T.R.dG) (center L.group) ⊤ := by
  have hi : IsClosedSubgroup (𝟙 L.group) := by
    change IsClosedImmersion (𝟙 L.group.X.left)
    infer_instance
  have h := liftedConjugation.1 (𝟙 L.group) T.R.dG T.R.πG hi T.R.coverG
  have hc : (SubgroupFunctor.range (𝟙 L.group)).centralizer = center L.group := by
    apply le_antisymm
    · intro U z hz
      exact mem_center.mpr fun V p g => hz V p g ⟨g, Category.comp_id g⟩
    · intro U z hz V p g _
      exact mem_center.mp hz V p g
  have ht : (wideMap (𝟙 L.group)).range = ⊤ :=
    top_unique fun x _ => ⟨x, Category.comp_id x⟩
  rw [Category.comp_id, hc, ht] at h
  exact h

/-- A point projecting into the ambient torus lies in the covering torus.
Every lifted action of a torus point fixes it. -/
private theorem fixed (s : WidePoints T.R.T.toGrp) (v : Geom T.R.CG)
    (hv : onPoints (π) v ∈ T.incl.range) :
    LiftedConjugation (π) (center L.group) (wideMap T.R.t s)
      (diagonal T.R.CG v) (diagonal T.R.CG v) := by
  obtain ⟨b, hb⟩ := hv
  have hm : v ∈ (SubgroupFunctor.range T.R.tsc).carrier _ := by
    rw [T.R.preimage]
    exact ⟨b, hb⟩
  obtain ⟨l, hl⟩ := SubgroupFunctor.mem_range.mp hm
  have he : onPoints T.R.tsc l = v := hl
  rw [← he, diagonal_onPoints]
  obtain ⟨_, U, f, k, hf, hs, hl', hk, _⟩ :=
    ((torus_lifted_action T).1 (wideMap T.R.t s) (Subgroup.mem_top _) (wideMap T.R.tsc (diagonal _ l))).exists
  refine ⟨U, f, k, hf, hs, hl', hk, ?_⟩
  have h₁ : (f ≫ wideMap T.R.t s) * (k ≫ (π).hom.hom)⁻¹ ∈
      (SubgroupFunctor.range T.R.t).carrier U := by
    rw [T.R.centralizes]
    exact TransporterConcrete.center_mem_centralizer _ hk
  have h₂ : f ≫ wideMap T.R.t s ∈ (SubgroupFunctor.range T.R.t).carrier U :=
    SubgroupFunctor.mem_range.mpr ⟨f ≫ s, Category.assoc f s T.R.t.hom.hom⟩
  have hk' : k ∈ (SubgroupFunctor.range T.R.tsc).carrier U := by
    rw [T.R.preimage]
    change k ≫ (π).hom.hom ∈ (SubgroupFunctor.range T.R.t).carrier U
    simpa only [inv_mul_cancel_left, inv_inv] using
      ((SubgroupFunctor.range T.R.t).carrier U).inv_mem
        (((SubgroupFunctor.range T.R.t).carrier U).mul_mem (inv_mem h₂) h₁)
  obtain ⟨m, rfl⟩ := SubgroupFunctor.mem_range.mp hk'
  rw [wideMap, affinePointsTarget_apply, ← Category.assoc, TransporterConcrete.toral_conj]

variable {P : Geom T.R.CG} (hP : IsCentralPoint (a.x * (onPoints (T.R.πG ≫ T.R.dG) P)⁻¹))

include hP in
private theorem discrepancy (σ : Gal F) (U : Geom T.R.CG)
    (hU : IsCentralPoint (D.u σ * (onPoints (π) U)⁻¹)) :
    onPoints (π) (P * U * (σ • P)⁻¹) ∈ T.incl.range := by
  have hZ := (endoscopicTorusGeometric L T).2.1
  have hx : D.translatedCochain a.x σ ∈ T.incl.range := by rw [a.cochain]; exact a.toral σ
  have hs : IsCentralPoint (σ • (a.x * (onPoints (π) P)⁻¹)) :=
    (center L.group).comp_mem
      ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom σ.toAlgHom).op) hP
  have h := T.incl.range.mul_mem (T.incl.range.mul_mem
    (T.incl.range.inv_mem (T.incl.range.mul_mem (hZ _ hP) (hZ _ hU))) hx) (hZ _ hs)
  rw [TwistedInnerForm.translatedCochain, smul_mul', smul_inv',
    mul_assoc a.x ((onPoints (π) P)⁻¹),
    (InnerFormTransport.commute_of_isCentralPoint hU ((onPoints (π) P)⁻¹)).symm.eq] at h
  rw [map_mul, map_mul, map_inv, onPoints_smul]
  convert h using 1
  group

private theorem rearrange {A : Type*} [Group A] {P U Q X Y W sP sX sQ : A}
    (hy : X * Y = U * sX * W) (hk : W * (Q * Y) * W⁻¹ = P * U * sP⁻¹ * sQ) :
    X * Q⁻¹ * P = U * (sX * sQ⁻¹ * sP) * U⁻¹ * (P⁻¹ * W * P) := by
  calc
    _ = X * Y * W⁻¹ * (W * (Q * Y) * W⁻¹)⁻¹ * W * P := by group
    _ = _ := by rw [hk, hy]; group

include hP in
/-- The lifted torus action on `P` supplies the correction to the covering factor. -/
theorem corrected_twist {t : WidePoints T.R.T.toGrp} {X Q : WidePoints T.R.CG}
    (hQ : LiftedConjugation (π) (center L.group) (wideMap T.R.t t) (diagonal T.R.CG P) Q)
    (σ : Gal F) (U : Geom T.R.CG) (hU : IsCentralPoint (D.u σ * (onPoints (π) U)⁻¹))
    (w : WidePoints T.R.Tsc.toGrp) (hw : action T.R.T.toGrp σ t = wideMap T.R.r w * t)
    (hy : ∃ y, LiftedConjugation (π) (center L.group) (wideMap T.R.t t) (diagonal T.R.CG U) y ∧
      X * y = diagonal T.R.CG U * action T.R.CG σ X * wideMap T.R.tsc w) :
    X * Q⁻¹ * diagonal T.R.CG P = diagonal T.R.CG U *
      action T.R.CG σ (X * Q⁻¹ * diagonal T.R.CG P) * (diagonal T.R.CG U)⁻¹ *
      ((diagonal T.R.CG P)⁻¹ * wideMap T.R.tsc w * diagonal T.R.CG P) := by
  obtain ⟨Y, hY, hXY⟩ := hy
  obtain ⟨hex, hmul, hcomp, hcov, hgal⟩ := torus_lifted_action T
  have ht : action L.group σ (wideMap T.R.t t) = wideMap (π) (wideMap T.R.tsc w) * wideMap T.R.t t := by
    rw [← Adelic.wideMap_action, hw, map_mul, wideMap_comp_apply, T.R.r_spec, wideMap_comp_apply]
  have hl := hcomp _ (Subgroup.mem_top _) _ (Subgroup.mem_top _) _ _ _
    (hmul _ (Subgroup.mem_top _) _ _ _ _ hQ hY) (hcov (wideMap T.R.tsc w) _)
  rw [← ht] at hl
  have hk := fixed (action T.R.T.toGrp σ t) _ (a.discrepancy hP σ U hU)
  rw [Adelic.wideMap_action, map_mul, map_mul, map_inv, ← InnerAbCore.action_diagonal'] at hk
  have hr := hmul _ (Subgroup.mem_top _) _ _ _ _ hk (hgal σ _ (Subgroup.mem_top _) _ _ hQ)
  rw [inv_mul_cancel_right] at hr
  rw [map_mul, map_mul, map_inv]
  exact rearrange hXY ((hex _ (Subgroup.mem_top _) _).unique hl hr)

end Langlands.Stabilization.TwistedElliptic.Corrected.Marking
