import Langlands.Stabilization.TwistedElliptic.RationalTransport
import Langlands.Stabilization.TwistedElliptic.StableIndexCount
import Langlands.Stabilization.TwistedElliptic.TorusResolutionExact
import Langlands.Stabilization.Elliptic.DualRealization.Pinning
import Langlands.GroupScheme.CentralIsogeny.KernelTorsion
import Langlands.Endoscopy.Weighted.DiagramRegularWeylProof

/-! # Galois discrepancy on the covering and quotient tori -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution

open GroupScheme Centralizer GaloisH1

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {F : Type u} [Field F] {G H I J : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
  {i : I ⟶ G} {j : J ⟶ H} {R : TorusResolution i} {S : TorusResolution j}

theorem pow_eq_one_of_r_eq_one (S : TorusResolution j) :
    ∃ n : ℕ, 0 < n ∧ ∀ x : Geom S.Tsc.toGrp, onPoints S.r x = 1 → x ^ n = 1 := by
  obtain ⟨n, hn, hk⟩ :=
    S.coverG.isSimplyConnectedCover.isCentralIsogeny.exists_pow_eq_one_kernel
  refine ⟨n, hn, fun x hx => ?_⟩
  have : Mono S.dG.hom.hom := S.coverG.isDerivedSubgroup.isRepresentedBy.1
  have : Mono S.tsc.hom.hom := S.maxTsc.2.1.mono_overHom
  have hp : onPoints S.πG (onPoints S.tsc x) = 1 := by
    apply StableIndexCount.onPoints_injective S.dG
    rw [map_one, ← StableIndexCount.onPoints_comp, ← StableIndexCount.onPoints_comp,
      ← S.r_spec, StableIndexCount.onPoints_comp, hx, map_one]
  obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp
    ((mem_range_kernelι_iff S.πG (onPoints S.tsc x)).mpr hp)
  apply StableIndexCount.onPoints_injective S.tsc
  rw [map_one, map_pow, ← hy, ← MonObj.pow_comp, hk, MonObj.one_comp]

theorem geom_divisible {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (hT : IsTorus T.toGrp) {n : ℕ} (hn : 0 < n) (x : Geom T.toGrp) :
    ∃ y : Geom T.toGrp, y ^ n = x := by
  have hs : IsSplitTorus (overClosure T.toGrp) :=
    Elliptic.DualRealization.isSplitTorus_algebraicClosure T hT
  obtain ⟨y, hy⟩ := Endoscopy.Weighted.DiagramRegularWeylProof.rationalPoints_divisible
    (K := AlgebraicClosure F) hs hn ((geomEquiv T.toGrp).symm x)
  exact ⟨geomEquiv T.toGrp y, by rw [← map_pow, hy, MulEquiv.apply_symm_apply]⟩

variable {e : Geom G → Geom H} {A : R.Alignment S e} (B : A.Correction)

namespace Alignment.Correction

include B

theorem actT (σ : Gal F) (x : Geom R.T.toGrp) :
    σ • geomIso A.t x = geomIso A.t (σ • x) *
      onPoints S.r (onPoints S.f (atGeom (B.Z σ) (σ • x)) *
        atGeom (B.V σ) (σ • onPoints R.v x)) :=
  (div_eq_iff_eq_mul'.mp (B.discrepancy σ x))

theorem actB (σ : Gal F) (x : Geom R.Tsc.toGrp) :
    σ • geomIso A.b x = geomIso A.b (σ • x) *
      (onPoints S.f (atGeom (B.Z σ) (onPoints R.r (σ • x))) *
        atGeom (B.V σ) (σ • onPoints R.v (onPoints R.r x))) := by
  obtain ⟨n, hn, hk⟩ := pow_eq_one_of_r_eq_one S
  obtain ⟨y, rfl⟩ := geom_divisible R.maxTsc.1 hn x
  have he : onPoints S.r (σ • geomIso A.b y /
      (geomIso A.b (σ • y) * (onPoints S.f (atGeom (B.Z σ) (onPoints R.r (σ • y))) *
        atGeom (B.V σ) (σ • onPoints R.v (onPoints R.r y))))) = 1 := by
    rw [map_div, div_eq_one, onPoints_smul, A.cover, map_mul, A.cover, onPoints_smul, B.actT]
  have h := hk _ he
  rw [div_pow, div_eq_one, mul_pow, mul_pow] at h
  simpa only [atGeom, map_pow, smul_pow'] using h

theorem actC (σ : Gal F) (x : Geom R.V.toGrp) :
    σ • geomIso A.c x = geomIso A.c (σ • x) *
      onPoints S.v (onPoints S.r (atGeom (B.V σ) (σ • x))) := by
  obtain ⟨y, hy⟩ := (R.geometricExact (AlgebraicClosure F)).1 x
  change onPoints R.v y = x at hy
  have hc : ∀ z : Geom S.Ssc.toGrp,
      onPoints S.v (onPoints S.r (onPoints S.f z)) = 1 := by
    intro z
    rw [← StableIndexCount.onPoints_comp, ← StableIndexCount.onPoints_comp]
    exact S.complex _ z
  rw [← hy, ← A.quotient, ← onPoints_smul, B.actT, map_mul, A.quotient,
    onPoints_smul, map_mul, map_mul, hc, one_mul]

end Alignment.Correction

end Langlands.Stabilization.TwistedElliptic.TorusResolution
