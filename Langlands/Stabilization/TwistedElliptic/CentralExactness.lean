import Langlands.Stabilization.TwistedElliptic.CentralTamagawaIndex
import Langlands.GroupScheme.FppfQuotientComparison
import Langlands.GroupScheme.CentralIsogeny.CommutatorDescent
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.Global.AdelicGroupRationalTopology
import Langlands.Stabilization.TwistedElliptic.SpecialRationalBox

/-! # Exactness of a central sequence on characters and on points -/

open CategoryTheory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.TwistedElliptic.CentralSequence

open GroupScheme Global AdelicGroupPoints

universe u

variable {F : Type u} [Field F] {B H : GroupScheme (Spec (CommRingCat.of F))}
  {K : CommGroupScheme (Spec (CommRingCat.of F))}
  {k : K.toGrp ⟶ B} {π : B ⟶ H} (h : CentralSequence k π)

include h

theorem point_kernel {T : Over (Spec (CommRingCat.of F))} (x : T ⟶ B.X) :
    x ≫ π.hom.hom = 1 ↔ ∃ y : T ⟶ K.toGrp.X, y ≫ k.hom.hom = x := by
  rw [← mem_range_kernelι_iff, h.2.2.2.2.2, SubgroupFunctor.mem_range]

theorem character_injective : Function.Injective (characterRestrict π) := by
  intro χ ψ e
  exact congrArg Additive.ofMul (FppfQuotientComparison.hom_ext h.2.2
    (show π ≫ χ.toMul = π ≫ ψ.toMul from congrArg Additive.toMul e))

theorem character_exact [QuasiCompact π.hom.hom.left] :
    (characterRestrict π).range = (characterRestrict k).ker := by
  have := h.2.2.1
  have := h.2.2.2.1
  ext χ
  constructor
  · rintro ⟨ψ, rfl⟩
    have he : k.hom.hom ≫ π.hom.hom = 1 := (h.point_kernel _).mpr ⟨𝟙 _, Category.id_comp _⟩
    change Additive.ofMul (k ≫ π ≫ ψ.toMul) = Additive.ofMul 1
    apply congrArg Additive.ofMul
    apply Grp.hom_ext
    change k.hom.hom ≫ π.hom.hom ≫ ψ.toMul.hom.hom = 1
    rw [← Category.assoc, he, MonObj.one_comp]
  · intro he
    have hk : kernelι π ≫ χ.toMul = 0 := by
      apply Grp.hom_ext
      change (kernelι π).hom.hom ≫ χ.toMul.hom.hom = 1
      obtain ⟨y, hy⟩ := (h.point_kernel (kernelι π).hom.hom).mp
        (kernelPointsEquiv π _ (𝟙 _)).property
      have hc : k ≫ χ.toMul = 1 := congrArg Additive.toMul (show characterRestrict k χ = 0 from he)
      rw [← hy, Category.assoc, ← Grp.comp_hom_hom k, hc]
      exact MonObj.comp_one _
    exact ⟨Additive.ofMul (FpqcHomDescent.hom π χ.toMul hk),
      congrArg Additive.ofMul (FpqcHomDescent.fac π χ.toMul hk)⟩

variable [NumberField F]

local notation "j" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.map F (CommGroupScheme.toGrp K) B k)
local notation "p" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.map F B H π)

theorem adelic_injective : Function.Injective j := by
  have := h.1.mono_overHom
  intro x y e
  exact (cancel_mono k.hom.hom).mp e

theorem adelic_central (t : AdelicGroupPoints F K.toGrp) (b : AdelicGroupPoints F B) :
    j t * b = b * j t :=
  (commute_of_mem_center (h.2.1 _ (SubgroupFunctor.mem_range.mpr ⟨t, rfl⟩)) b).eq

theorem adelic_normal [QuasiCompact π.hom.hom.left] : (p).range.Normal := by
  have := h.2.2.1
  have := h.2.2.2.1
  have hc : IsCentral (kernelι π) := by
    intro T x
    apply h.2.1
    rw [← h.2.2.2.2.2]
    exact SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩
  constructor
  rintro _ ⟨x, rfl⟩ g
  let c : AdelicGroupPoints F B := lift g (p x) ≫ CommutatorDescent.hom π hc
  have e : p c = g * p x * g⁻¹ * (p x)⁻¹ := by
    change (lift g (p x) ≫ CommutatorDescent.hom π hc) ≫ π.hom.hom = _
    rw [Category.assoc, CommutatorDescent.hom_comp, commutatorMap_lift]
    simp only [Grp.id_hom_hom, Category.comp_id]
  exact ⟨c * x, by rw [map_mul, e, inv_mul_cancel_right]⟩

omit h in
private theorem rational_map (f : B ⟶ H) (x : RationalGroupPoints F B) :
    (AdelicGroupPoints.map F B H f).toMonoidHom (rational F B x) =
      rational F H (B.affinePointsTarget f _ x) :=
  (DFunLike.congr_fun (rational_naturality F B f) x).symm

omit h in
theorem rational_le (f : B ⟶ H) :
    (rationalSubgroup F B).map (AdelicGroupPoints.map F B H f).toMonoidHom ≤
      rationalSubgroup F H := by
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨_, (rational_map f x).symm⟩

theorem rational_exact [IsAffine H.X.left] :
    (rationalSubgroup F K.toGrp).map j = rationalSubgroup F B ⊓ (p).ker := by
  refine le_antisymm (le_inf (rational_le k) ?_) ?_
  · rw [← h.adelic_exact]
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  · rintro _ ⟨⟨x, rfl⟩, hx⟩
    have hy : B.affinePointsTarget π _ x = 1 := by
      apply rational_injective F H
      rw [← rational_map, map_one]
      exact hx
    obtain ⟨y, hy'⟩ := (h.point_kernel x).mp hy
    refine ⟨rational F K.toGrp y, ⟨y, rfl⟩, ?_⟩
    rw [rational_map]
    exact congrArg (rational F B) hy'

end Langlands.Stabilization.TwistedElliptic.CentralSequence
