import Langlands.Stabilization.TwistedElliptic.CorrectionConjugates

/-! # The second Galois identity on the stable covering torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution

open GroupScheme GaloisH1

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {F : Type u} [Field F] {G H I J : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
  {i : I ⟶ G} {j : J ⟶ H} {R : TorusResolution i} {S : TorusResolution j}

/-- The kernel on the stable covering torus has bounded exponent, even
when the map to the ambient covering torus has nontrivial kernel. -/
theorem pow_eq_one_of_rf_eq_one (S : TorusResolution j) :
    ∃ n : ℕ, 0 < n ∧ ∀ x : Geom S.Ssc.toGrp,
      onPoints S.r (onPoints S.f x) = 1 → x ^ n = 1 := by
  obtain ⟨n, hn, hk⟩ :=
    S.coverI.isSimplyConnectedCover.isCentralIsogeny.exists_pow_eq_one_kernel
  refine ⟨n, hn, fun x hx => ?_⟩
  have : Mono S.dI.hom.hom := S.coverI.isDerivedSubgroup.isRepresentedBy.1
  have : Mono (identityComponentι J).hom.hom := Over.mono_of_mono_left _
  have : Mono j.hom.hom := S.closed.mono_overHom
  have : Mono S.s.hom.hom := S.maxSsc.2.1.mono_overHom
  have hp : onPoints S.πI (onPoints S.s x) = 1 := by
    apply StableIndexCount.onPoints_injective S.dI
    apply StableIndexCount.onPoints_injective (identityComponentι J)
    apply StableIndexCount.onPoints_injective j
    simp only [map_one, ← StableIndexCount.onPoints_comp, Category.assoc]
    rw [← S.square, ← Category.assoc, ← S.f_spec, Category.assoc, ← S.r_spec,
      StableIndexCount.onPoints_comp, StableIndexCount.onPoints_comp, hx, map_one]
  obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp
    ((mem_range_kernelι_iff S.πI (onPoints S.s x)).mpr hp)
  apply StableIndexCount.onPoints_injective S.s
  rw [map_one, map_pow, ← hy, ← MonObj.pow_comp, hk, MonObj.one_comp]

namespace Alignment.Correction

variable {e : Geom G → Geom H} {A : R.Alignment S e} (B : A.Correction)

include B

private theorem secondZ_aux (σ τ : Gal F) (x : Geom R.T.toGrp) :
    onPoints S.r (onPoints S.f ((σ • atGeom (B.Z τ) (τ • x)) /
      (atGeom (B.Z (σ * τ)) ((σ * τ) • x) /
        (atGeom (B.W σ τ) ((σ * τ) • onPoints R.v x) * atGeom (B.Z σ) ((σ * τ) • x))))) = 1 := by
  have h := B.actT (σ * τ) x
  rw [mul_smul, B.actT τ, smul_mul', B.actT σ] at h
  simp only [map_mul, ← onPoints_smul, smul_mul', ← mul_smul] at h
  rw [map_div (onPoints S.f), map_div (onPoints S.f), map_mul (onPoints S.f), B.second]
  simp only [map_mul, map_div, ← onPoints_smul]
  apply Additive.ofMul.injective
  replace h := congrArg Additive.ofMul h
  simp only [ofMul_mul, ofMul_div, ofMul_one] at h ⊢
  convert sub_eq_zero.mpr h using 1
  abel

theorem secondZ (σ τ : Gal F) (x : Geom R.T.toGrp) :
    σ • atGeom (B.Z τ) (τ • x) = atGeom (B.Z (σ * τ)) ((σ * τ) • x) /
      (atGeom (B.W σ τ) ((σ * τ) • onPoints R.v x) * atGeom (B.Z σ) ((σ * τ) • x)) := by
  obtain ⟨n, hn, hk⟩ := pow_eq_one_of_rf_eq_one S
  obtain ⟨y, rfl⟩ := geom_divisible R.maxT.1 hn x
  have h := hk _ (B.secondZ_aux σ τ y)
  rw [div_pow, div_eq_one, div_pow, mul_pow] at h
  simpa only [atGeom, map_pow, smul_pow'] using h

end Alignment.Correction
end Langlands.Stabilization.TwistedElliptic.TorusResolution
