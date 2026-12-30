import Langlands.Stabilization.TwistedElliptic.ProjectionOutsideSlice
import Langlands.Stabilization.TwistedElliptic.TraceDensityOutside

/-! # Transferring an outside slice through a commutative square -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Global Adelic AdelicGroupPoints

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {F : Type u} [Field F] [NumberField F]
  {K B H I J P Q : GroupScheme (Spec (CommRingCat.of F))}
  {S : Subgroup (AdelicGroupPoints F B)} {T : Subgroup (AdelicGroupPoints F H)}
  {s : Finset (Place F)}

theorem outside_adelicImage_lift (i : I ⟶ P) (hi : IsClosedSubgroup i)
    (g : outside (adelicImage i) s) :
    ∃ u : awayKernel F I s, AdelicGroupPoints.map F I P i u.val = g.val := by
  obtain ⟨⟨u, hu⟩, hs⟩ := (mem_outside (adelicImage i) s _).mp g.property
  change AdelicGroupPoints.map F I P i u = g.val at hu
  have : Mono i.hom.hom := hi.mono_overHom
  refine ⟨⟨u, fun p hp => ?_⟩, hu⟩
  have he := hs p hp
  rw [← hu, atPlace_map, ← map_one (I.affinePointsTarget i (placeCompletion F p))] at he
  exact (cancel_mono i.hom.hom).mp he

namespace OutsideEquiv

variable {i : I ⟶ P} {j : J ⟶ Q}

/-- Transfer the subgroup to the outside factor of the group presenting the image. -/
def pullSubgroup (e : OutsideEquiv S (adelicImage i) s) (C : Subgroup (outside S s)) :
    Subgroup (awayKernel F I s) :=
  (((C.map e.equiv.toMonoidHom).map (outside (adelicImage i) s).subtype).comap
    (awayKernel F P s).subtype).comap (awayKernelMap F s i)

theorem pullSubgroup_coe (e : OutsideEquiv S (adelicImage i) s) (C : Subgroup (outside S s)) :
    (e.pullSubgroup C : Set (awayKernel F I s)) =
      awayKernelMap F s i ⁻¹' awaySet (e.equiv '' (C : Set (outside S s))) := rfl

theorem mem_pullSubgroup (e : OutsideEquiv S (adelicImage i) s) (C : Subgroup (outside S s))
    (u : awayKernel F I s) :
    u ∈ e.pullSubgroup C ↔
      ∃ g ∈ C, (e.equiv g).val = AdelicGroupPoints.map F I P i u.val := by
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, he⟩
    exact ⟨g, hg, he⟩
  · rintro ⟨g, hg, he⟩
    exact ⟨_, ⟨g, hg, rfl⟩, he⟩

theorem pullSubgroup_image (e : OutsideEquiv S (adelicImage i) s)
    (d : OutsideEquiv T (adelicImage j) s) (hi : IsClosedSubgroup i) (hj : IsClosedSubgroup j)
    (p : outside S s →* outside T s) (π : I ⟶ J)
    (hsq : ∀ (g : outside S s) (u : awayKernel F I s),
      (e.equiv g).val = AdelicGroupPoints.map F I P i u.val →
      (d.equiv (p g)).val = AdelicGroupPoints.map F J Q j (awayKernelMap F s π u).val)
    (C : Subgroup (outside S s)) :
    (d.pullSubgroup (C.map p) : Set (awayKernel F J s)) =
      awayKernelMap F s π '' (e.pullSubgroup C : Set (awayKernel F I s)) := by
  ext v
  change v ∈ d.pullSubgroup (C.map p) ↔ _
  rw [mem_pullSubgroup]
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, hv⟩
    obtain ⟨u, hu⟩ := outside_adelicImage_lift i hi (e.equiv g)
    refine ⟨u, (e.mem_pullSubgroup C u).mpr ⟨g, hg, hu.symm⟩, Subtype.ext ?_⟩
    have : Mono j.hom.hom := hj.mono_overHom
    exact (cancel_mono j.hom.hom).mp ((hsq g u hu.symm).symm.trans hv)
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨g, hg, he⟩ := (e.mem_pullSubgroup C u).mp hu
    exact ⟨p g, ⟨g, hg, rfl⟩, hsq g u he⟩

theorem pullSubgroup_kernel (e : OutsideEquiv S (adelicImage i) s)
    (k : K ⟶ B) (l : K ⟶ I)
    (hk : ∀ a : awayKernel F K s, ∃ g : outside S s,
      g.val = (awayKernelMap F s k a).val ∧
      (e.equiv g).val = AdelicGroupPoints.map F I P i (awayKernelMap F s l a).val)
    (C : Subgroup (outside S s)) :
    awayKernelMap F s l ⁻¹' (e.pullSubgroup C : Set (awayKernel F I s)) =
      awayKernelMap F s k ⁻¹' awaySet (C : Set (outside S s)) := by
  ext a
  obtain ⟨g, hg, he⟩ := hk a
  change awayKernelMap F s l a ∈ e.pullSubgroup C ↔
    (awayKernelMap F s k a).val ∈ Subtype.val '' (C : Set (outside S s))
  rw [mem_pullSubgroup, ← he, ← hg]
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, congrArg Subtype.val (e.equiv.injective (Subtype.ext h))⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, congrArg (fun x => (e.equiv x).val) (Subtype.ext h)⟩

end OutsideEquiv

end Langlands.Stabilization.TwistedElliptic.TraceDensity
