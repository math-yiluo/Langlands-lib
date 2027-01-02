import Langlands.Stabilization.TwistedElliptic.CorrectedLift
import Langlands.Stabilization.TwistedElliptic.InnerImageChart
import Langlands.Stabilization.TwistedElliptic.SpecialAmbientGeometry
import Langlands.Stabilization.TwistedElliptic.GeometricCoverSquare
import Langlands.Stabilization.TwistedElliptic.EndoscopicRestrictionReduction

/-! # A marked rational torus in the geometric inner chart -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.Corrected.Marking

open GroupScheme Global Adelic Centralizer GaloisH1 TorusResolution HasseChart
open private cancel from Langlands.Stabilization.TwistedElliptic.GeometricCoverSquare
open private conj_eq from Langlands.Stabilization.TwistedElliptic.InnerImageChart

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {hG : IsConnectedReductive G}
  {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}
  {p : EllipticPoint hG θ} {R : Kappa.Resolution p}
  {T : EndoscopicTorus L} (a : Marking D p R T)

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)
local notation "π" => T.R.πG ≫ T.R.dG
local notation "ρ" => R.πG ≫ R.dG

/-- A conjugator for the marking on the simply connected cover. -/
theorem exists_conjugator : ∃ P : Geom T.R.CG, IsCentralPoint (a.x * (onPoints (π) P)⁻¹) := by
  obtain ⟨z, b, hz, he⟩ := L.quasiSplit.isConnectedReductive.exists_central_mul_derived
    T.R.coverG.isDerivedSubgroup (AlgebraicClosure F) a.x
  have hπ := T.R.coverG.isSimplyConnectedCover.isCentralIsogeny
  have := hπ.isFinite
  have := hπ.surjective
  obtain ⟨P, rfl⟩ := affinePointsTarget_surjective_of_isAlgClosed (AlgebraicClosure F) T.R.πG b
  refine ⟨P, ?_⟩
  change a.x = z * onPoints T.R.dG (onPoints T.R.πG P) at he
  rw [he, onPoints_comp_apply, mul_inv_cancel_right]
  exact hz

variable {P : Geom T.R.CG} (hP : IsCentralPoint (a.x * (onPoints (T.R.πG ≫ T.R.dG) P)⁻¹))
  {e : overClosure R.CG ≅ overClosure T.R.CG}
  (he : e.hom ≫ (GroupScheme.baseChange (toAlgebraicClosure F)).map (T.R.πG ≫ T.R.dG) = (GroupScheme.baseChange (toAlgebraicClosure F)).map (R.πG ≫ R.dG) ≫ D.groupIso.hom)

include he in
theorem cover_projection (X : WidePoints R.CG) :
    wideMap (π) (wideIso e X) = D.psiAdelic (wideMap (ρ) X) := by
  change wideMap _ (atWide e.hom X) = atWide D.groupIso.hom (wideMap _ X)
  rw [← atWide_baseChange, ← atWide_comp, he, atWide_comp, atWide_baseChange]

include he in
theorem cover_action (σ : Gal F) (U : Geom T.R.CG)
    (hU : IsCentralPoint (D.u σ * (onPoints (π) U)⁻¹)) (v : WidePoints R.CG) :
    wideIso e (action R.CG σ v) = diagonal T.R.CG U * action T.R.CG σ (wideIso e v) *
      (diagonal T.R.CG U)⁻¹ := by
  have : IsFinite T.R.πG.hom.hom.left := T.R.coverG.isSimplyConnectedCover.isCentralIsogeny.isFinite
  have : IsClosedImmersion T.R.dG.hom.hom.left := T.R.coverG.isDerivedSubgroup.1
  have : IsFinite (π).hom.hom.left := by
    change IsFinite (T.R.πG.hom.hom.left ≫ T.R.dG.hom.hom.left)
    infer_instance
  apply wideIso_action
  apply galConj_eq e R.coverG.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
    T.R.coverG.isConnectedReductive (π)
  intro x
  rw [onPoints_smul, InnerComparison.square he, InnerComparison.square he,
    onPoints_smul, D.group_descent]
  exact conj_eq (InnerFormTransport.commute_of_isCentralPoint hU) _

include hP

private theorem torus_square :
    (bc).map T.R.t = ((bc).map (a.torus.hom ≫ R.t) ≫ D.groupIso.hom) ≫
      ((overClosure L.group).innerIso ((geomEquiv L.group).symm (onPoints (π) P))).hom := by
  apply hom_ext_geom_reductive T.R.maxT.1.isConnectedReductive_of_fieldSplitting
    L.quasiSplit.isConnectedReductive
  intro z
  rw [atGeom_conj, WeylPoints.atGeom_comp', ← WeylPoints.onPoints_eq_atGeom,
    ← WeylPoints.onPoints_eq_atGeom, ← onPoints_comp_apply, ← WeylPoints.geomIso_eq_atGeom]
  exact (a.ambient z).trans (conj_eq (InnerFormTransport.commute_of_isCentralPoint hP) _)

theorem chart_torus (t : WidePoints T.R.T.toGrp) :
    D.psiAdelic (wideMap R.t (wideMap a.torus.hom t)) =
      (wideMap (π) (diagonal T.R.CG P))⁻¹ * wideMap T.R.t t * wideMap (π) (diagonal T.R.CG P) := by
  have h := congrArg (fun f => atWide f t) (a.torus_square hP)
  rw [atWide_conj, atWide_comp, atWide_baseChange, atWide_baseChange, InnerAbCore.wideMap_comp] at h
  rw [InnerAbCore.wideMap_diagonal, h]
  change atWide D.groupIso.hom _ = _
  group

include he in
theorem chart_sc (w : WidePoints T.R.Tsc.toGrp) :
    wideIso e (wideMap R.tsc (wideMap a.sc.hom w)) =
      (diagonal T.R.CG P)⁻¹ * wideMap T.R.tsc w * diagonal T.R.CG P := by
  have hs : (bc).map T.R.tsc = ((bc).map (a.sc.hom ≫ R.tsc) ≫ e.hom) ≫
      ((overClosure T.R.CG).innerIso ((geomEquiv T.R.CG).symm P)).hom := by
    apply cancel T.R.coverG
      T.R.maxTsc.1.isConnectedReductive_of_fieldSplitting.baseChange_toAlgebraicClosure
    apply hom_ext_geom_reductive T.R.maxTsc.1.isConnectedReductive_of_fieldSplitting
      L.quasiSplit.isConnectedReductive
    intro z
    have h := a.ambient (onPoints T.R.r z)
    rw [onPoints_comp_apply T.R.r, a.square, ← onPoints_comp_apply] at h
    rw [WeylPoints.atGeom_comp', WeylPoints.atGeom_comp', atGeom_conj, ← WeylPoints.onPoints_eq_atGeom,
      ← WeylPoints.onPoints_eq_atGeom, ← WeylPoints.onPoints_eq_atGeom, map_mul, map_mul, map_inv,
      WeylPoints.atGeom_comp', ← WeylPoints.onPoints_eq_atGeom, ← WeylPoints.geomIso_eq_atGeom,
      InnerComparison.square he, ← onPoints_comp_apply a.sc.hom, onPoints_comp_apply R.tsc,
      ← R.r_spec, ← onPoints_comp_apply R.r, onPoints_comp_apply T.R.tsc, ← T.R.r_spec,
      ← onPoints_comp_apply T.R.r]
    exact h.trans (conj_eq (InnerFormTransport.commute_of_isCentralPoint hP) _)
  have h := congrArg (fun f => atWide f w) hs
  rw [atWide_conj, atWide_comp, atWide_baseChange, atWide_baseChange, InnerAbCore.wideMap_comp] at h
  rw [h]
  change atWide e.hom _ = _
  group

end Langlands.Stabilization.TwistedElliptic.Corrected.Marking
