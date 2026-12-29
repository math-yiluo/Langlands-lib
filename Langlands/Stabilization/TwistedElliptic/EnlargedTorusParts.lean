import Langlands.Stabilization.TwistedElliptic.GeometricTorusExtension
import Langlands.Stabilization.TwistedElliptic.AlignedSubgroups
import Langlands.Stabilization.TwistedElliptic.RationalGeometricFactors

/-! # Geometric points of the enlarged ambient torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.AdelicPair

open GroupScheme GaloisH1 TorusResolution

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {F : Type u} [Field F] {G I : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} {R : TorusResolution i}
  (P : AdelicPair R)

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

/-- Every geometric point of the enlarged torus has an original torus part. -/
theorem exists_torus_part (t : Geom P.T.toGrp) :
    ∃ x, P.HasPart (onPoints P.t t) (onPoints R.t x) := by
  obtain ⟨V, p, hf, hs, hl, g, hg⟩ := P.local_part (onPoints P.t t)
  obtain ⟨a, ha⟩ := RationalGeometric.geometric_lift (π := P.j) (Z := SubgroupFunctor.range P.z)
    (x := onPoints P.t t) ⟨V, p, g, hf, hs, hl, hg⟩
  change P.HasPart (onPoints P.t t) a at ha
  obtain ⟨x, hx⟩ := SubgroupFunctor.mem_range.mp (ha.toral_iff.mp ⟨t, rfl⟩)
  change onPoints R.t x = a at hx
  exact ⟨x, by rw [hx]; exact ha⟩

variable {P} {t : Geom P.T.toGrp} {x : Geom R.T.toGrp}

theorem HasPart.smul_torus (h : P.HasPart (onPoints P.t t) (onPoints R.t x)) (σ : Gal F) :
    P.HasPart (onPoints P.t (σ • t)) (onPoints R.t (σ • x)) := by
  obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.mp h
  change onPoints P.z z = onPoints P.t t * (onPoints P.j (onPoints R.t x))⁻¹ at hz
  apply SubgroupFunctor.mem_range.mpr
  refine ⟨σ • z, ?_⟩
  change onPoints P.z (σ • z) = onPoints P.t (σ • t) * (onPoints P.j (onPoints R.t (σ • x)))⁻¹
  rw [onPoints_smul, hz, smul_mul', smul_inv', onPoints_smul, onPoints_smul, onPoints_smul]

private theorem part_iff (z : P.Z.toGrp ⟶ P.T.toGrp) (hz : z ≫ P.t = P.z) :
    P.HasPart (onPoints P.t t) (onPoints R.t x) ↔
      ∃ y, onPoints P.incl x * onPoints z y = t := by
  have : Mono P.t.hom.hom := P.maxT.2.1.mono_overHom
  rw [HasPart, SubgroupFunctor.mem_range]
  change (∃ y, onPoints P.z y = onPoints P.t t * (onPoints P.j (onPoints R.t x))⁻¹) ↔ _
  apply exists_congr
  intro y
  rw [mul_comm (onPoints P.incl x), ← (StableIndexCount.onPoints_injective P.t).eq_iff,
    map_mul, ← StableIndexCount.onPoints_comp z, ← StableIndexCount.onPoints_comp P.incl,
    hz, P.incl_spec, StableIndexCount.onPoints_comp, eq_mul_inv_iff_mul_eq]

variable (P)

/-- Descent along the product with the auxiliary central torus. -/
theorem extend_torus [CharZero F] {V : CommGroupScheme (Spec (CommRingCat.of F))}
    (hV : IsTorus V.toGrp) (f : overClosure R.T.toGrp ⟶ overClosure V.toGrp)
    (hf : ∀ x, onPoints R.v x = 1 → IsCentralPoint (onPoints R.t x) → atGeom f x = 1) :
    ∃ g : overClosure P.T.toGrp ⟶ overClosure V.toGrp, (bc).map P.incl ≫ g = f ∧
      ∀ t x, P.HasPart (onPoints P.t t) (onPoints R.t x) → atGeom g t = atGeom f x := by
  let : Mono P.z.hom.hom := P.closedZ.mono_overHom
  let : Mono P.t.hom.hom := P.maxT.2.1.mono_overHom
  let z : P.Z.toGrp ⟶ P.T.toGrp := SubgroupFunctor.factorOfRangeLE P.z_le_t
  have hz : z ≫ P.t = P.z := SubgroupFunctor.factorOfRangeLE_comp P.z_le_t
  have onto : ∀ t : Geom P.T.toGrp, ∃ x y, onPoints P.incl x * onPoints z y = t := by
    intro t
    obtain ⟨x, hx⟩ := P.exists_torus_part t
    exact ⟨x, (part_iff z hz).mp hx⟩
  have ker : ∀ x y, onPoints P.incl x * onPoints z y = 1 → atGeom f x = 1 := by
    intro x y h
    have hx := (part_iff z hz).mpr ⟨y, h⟩
    apply hf
    · have he : onPoints P.v 1 = onPoints R.v x := hx.quotient
      rw [map_one] at he
      exact he.symm
    · have hc : onPoints R.t x ∈ ((SubgroupFunctor.range P.z).comap P.j).carrier _ := by
        rw [HasPart, map_one, one_mul, inv_mem_iff] at hx
        exact hx
      rw [P.overlap] at hc
      exact hc.1
  obtain ⟨g, hg, hg'⟩ := extend_of_point_kernel R.maxT.1 P.torus P.maxT.1 hV P.incl z f onto ker
  refine ⟨g, hg, ?_⟩
  intro t x h
  obtain ⟨y, rfl⟩ := (part_iff z hz).mp h
  have hmul : ∀ a b, atGeom g (a * b) = atGeom g a * atGeom g b := by
    simp [atGeom, map_mul]
  rw [hmul, WeylPoints.onPoints_eq_atGeom, WeylPoints.onPoints_eq_atGeom,
    ← WeylPoints.atGeom_comp', ← WeylPoints.atGeom_comp', hg, hg']
  rw [mul_eq_left, atGeom, rationalPoints.map_apply,
    Grp.zero_hom, Mon.zero_hom, ← Hom.one_def, MonObj.comp_one, map_one]

end Langlands.Stabilization.TwistedElliptic.AdelicPair
