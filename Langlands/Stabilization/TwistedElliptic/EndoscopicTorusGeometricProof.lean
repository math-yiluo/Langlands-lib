import Langlands.Stabilization.TwistedElliptic.EndoscopicTorusGeometric
import Langlands.Endoscopy.Rigid.DerivedCentreStructure
import Langlands.Endoscopy.Rigid.IsocrystalFactorCocycle
import Langlands.Stabilization.TwistedElliptic.StableIndexCount
import Langlands.Stabilization.TwistedElliptic.InnerFormTransport
import Langlands.GroupScheme.Torus.RelativeReductive

/-! # Proof of the geometric conditions on an endoscopic torus model

Each conjunct of `EndoscopicTorus.Geometric` is proved from the fields of
`EndoscopicTorus` and of its `TorusResolution`: the closed immersion of the maximal
torus, the centralizer of a maximal torus, the restriction of the twist, the lifting of
points over an algebraically closed field along the two fppf quotients, and the
factorization `difference`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1

universe u

namespace EndoscopicTorus

variable {F : Type u} [Field F] {L : QuasiSplitChart F}

theorem incl_injective (Y : EndoscopicTorus L) : Function.Injective Y.incl := by
  have : IsClosedImmersion Y.R.t.hom.hom.left := Y.R.maxT.2.1
  have : Mono Y.R.t.hom.hom := Over.mono_of_mono_left _
  exact StableIndexCount.onPoints_injective Y.R.t

theorem mem_incl_range_of_central (Y : EndoscopicTorus L) (z : Geom L.group)
    (hz : IsCentralPoint z) : z ∈ Y.incl.range := by
  have hle : center L.group ≤ SubgroupFunctor.range Y.R.t := by
    rw [← maximalTorusCentralizer F L.group L.quasiSplit.isConnectedReductive Y.R.T Y.R.t
      Y.R.maxT]
    intro U g hg V a t
    exact hg V a (t ≫ Y.R.t.hom.hom)
  obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.1 (hle _ hz)
  exact ⟨y, hy⟩

theorem incl_twist (Y : EndoscopicTorus L) (x : Y.Points) :
    Y.incl (Y.twist x) = geomAut L.twist (Y.incl x) := by
  simp only [incl, twist, onPoints, InnerFormTransport.geomAut_apply, affinePointsTarget_apply]
  rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, Y.restricts]

theorem isAffine_of_isTorus {T : GroupScheme (Spec (CommRingCat.of F))} (hT : IsTorus T) :
    IsAffine T.X.left := by
  have := RelativeTorus.IsTorus.isAffineHom hT.isRelativeTorus
  exact isAffine_of_isAffineHom T.X.hom

theorem geometricExact (Y : EndoscopicTorus L) : Y.R.GeometricExact := by
  intro K _ _ _
  have hq := Y.R.quotient
  have : Surjective Y.R.v.hom.hom.left := hq.2.1
  have : LocallyOfFinitePresentation Y.R.v.hom.hom.left := hq.2.2.1
  have : IsAffine Y.R.T.toGrp.X.left := isAffine_of_isTorus Y.R.maxT.1
  have : IsAffine Y.R.V.toGrp.X.left := isAffine_of_isTorus Y.R.torusV
  refine ⟨fun y => exists_affinePoint_lift Y.R.v.hom.hom y, fun x => ?_⟩
  rw [← mem_range_kernelι_iff, hq.2.2.2, SubgroupFunctor.mem_comap]
  rfl

theorem conorm_surjective (Y : EndoscopicTorus L) : Function.Surjective Y.conorm := by
  have hq := Y.quotient
  have : Surjective Y.norm.hom.hom.left := hq.2.1
  have : LocallyOfFinitePresentation Y.norm.hom.hom.left := hq.2.2.1
  have : IsAffine Y.R.T.toGrp.X.left := isAffine_of_isTorus Y.R.maxT.1
  have : IsAffine Y.coinv.toGrp.X.left := isAffine_of_isTorus Y.torusCoinv
  intro y
  obtain ⟨x, hx⟩ := exists_affinePoint_lift (K := AlgebraicClosure F) Y.norm.hom.hom y
  exact ⟨x, hx⟩

theorem conorm_eq_one_iff (Y : EndoscopicTorus L) (x : Y.Points) :
    Y.conorm x = 1 ↔ x ∈ (onPoints Y.image).range := by
  have hq := Y.quotient
  change x ≫ Y.norm.hom.hom = 1 ↔ _
  rw [← mem_range_kernelι_iff, hq.2.2.2, SubgroupFunctor.mem_range]
  rfl

theorem image_v_onPoints (Y : EndoscopicTorus L) (x : Y.Points) :
    onPoints Y.image (onPoints Y.R.v x) = x * (Y.twist x)⁻¹ := by
  have h := Y.difference _ x
  simp only [twist, onPoints, InnerFormTransport.geomAut_apply, affinePointsTarget_apply]
  rw [Category.assoc]
  exact h

/-- Every endoscopic torus model satisfies the geometric conditions. -/
theorem geometric (Y : EndoscopicTorus L) : Y.Geometric :=
  ⟨Y.incl_injective, Y.mem_incl_range_of_central, Y.incl_twist, Y.geometricExact,
    Y.conorm_surjective, Y.conorm_eq_one_iff, Y.image_v_onPoints⟩

end EndoscopicTorus

/-- Proof of `EndoscopicTorusGeometricStatement`. -/
theorem endoscopicTorusGeometric : EndoscopicTorusGeometricStatement.{u} :=
  fun _ Y => Y.geometric

end Langlands.Stabilization.TwistedElliptic
