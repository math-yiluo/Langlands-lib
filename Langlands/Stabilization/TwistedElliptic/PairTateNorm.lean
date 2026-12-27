import Langlands.Stabilization.TwistedElliptic.PairTateAmbient
import Langlands.Topology.ComplexCharacterExtension

/-! # Exactness at the geometric norm and its complex dual -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.EndoscopicTorus

open GroupScheme Elliptic Elliptic.GaloisTransfer TorusClass GeometricRoot

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

variable {F : Type} [Field F] {L : QuasiSplitChart F} (T : EndoscopicTorus L)

local notation "B" => GroupScheme.baseChange (toAlgebraicClosure F)

theorem mono_image_geom : Mono ((B).map T.image).hom.hom := by
  have : IsClosedImmersion ((B).map T.image).hom.hom.left := T.closedImage.baseChange _
  exact Over.mono_of_mono_left _

theorem cocharacterMap_image_injective : Function.Injective (cocharacterMap T.image) := by
  intro x y h
  have := T.mono_image_geom
  exact congrArg Additive.ofMul (grp_cancel_mono ((B).map T.image) _ _
    (congrArg CommGroupScheme.groupHom h))

/-- Exactness on integral cocharacters at the torus mapping to its coinvariant torus. -/
theorem cocharacterMap_norm_eq_zero (x : Adelic.X T.R.T) :
    cocharacterMap T.norm x = 0 ↔ ∃ y, cocharacterMap T.image y = x := by
  have hk : SubgroupFunctor.range (GroupScheme.kernelι ((B).map T.norm)) =
      SubgroupFunctor.range ((B).map T.image) := by
    rw [T.norm_geom_quotient.2.2.2, SubgroupFunctor.range_baseChangeHom]
  have := T.mono_image_geom
  constructor
  · intro hx
    have hx' : CommGroupScheme.groupHom x ≫ (B).map T.norm = 0 :=
      congrArg CommGroupScheme.groupHom hx
    obtain ⟨f, hf⟩ := exists_lift_of_range_le ((B).map T.image) (CommGroupScheme.groupHom x) (by
      rw [← hk]
      intro U y hy
      obtain ⟨w, rfl⟩ := SubgroupFunctor.mem_range.mp hy
      rw [mem_range_kernelι_iff, Category.assoc, ← Grp.comp_hom_hom, hx']
      exact comp_groupHom_zero (G := Gm _) (H := geometric T.coinv) w)
    exact ⟨Additive.ofMul f, congrArg Additive.ofMul hf⟩
  · rintro ⟨y, rfl⟩
    change (CommGroupScheme.groupHom y ≫ (B).map T.image) ≫ (B).map T.norm = 0
    apply Grp.hom_ext
    rw [Grp.comp_hom_hom, Grp.comp_hom_hom]
    apply (mem_range_kernelι_iff ((B).map T.norm) _).mp
    rw [hk]
    exact SubgroupFunctor.mem_range.mpr ⟨_, rfl⟩

/-- Pullback of a character on geometric cocharacters along the norm. -/
def dualNorm : (Multiplicative (Adelic.X T.coinv) →* ℂˣ) →* TorusDualPoints T.choice :=
  MonoidHom.compHom' (P := ℂˣ) (cocharacterMap T.norm).toLinearMap.toAddMonoidHom.toMultiplicative

/-- A dual torus point comes from the norm exactly when it annihilates the image torus. -/
theorem mem_dualNorm_range (z : TorusDualPoints T.choice) :
    z ∈ T.dualNorm.range ↔ ∀ y, z (ofAdd (cocharacterMap T.image y)) = 1 := by
  constructor
  · rintro ⟨χ, rfl⟩ y
    change χ (ofAdd (cocharacterMap T.norm (cocharacterMap T.image y))) = 1
    rw [(T.cocharacterMap_norm_eq_zero _).mpr ⟨y, rfl⟩, ofAdd_zero, map_one]
  · intro hz
    let n := (cocharacterMap T.norm).toLinearMap.toAddMonoidHom.toMultiplicative
    have hn : n.ker ≤ z.ker := by
      intro x hx
      have hx' : cocharacterMap T.norm x.toAdd = 0 := congrArg toAdd (MonoidHom.mem_ker.mp hx)
      obtain ⟨y, hy⟩ := (T.cocharacterMap_norm_eq_zero _).mp hx'
      rw [MonoidHom.mem_ker, ← ofAdd_toAdd x, ← hy]
      exact hz y
    obtain ⟨χ, hχ⟩ := Langlands.Topology.exists_complex_character_extension
      (QuotientGroup.kerLift n) (QuotientGroup.kerLift_injective n) (QuotientGroup.lift n.ker z hn)
    exact ⟨χ, MonoidHom.ext fun x => DFunLike.congr_fun hχ (QuotientGroup.mk x)⟩

end Langlands.Stabilization.TwistedElliptic.EndoscopicTorus
