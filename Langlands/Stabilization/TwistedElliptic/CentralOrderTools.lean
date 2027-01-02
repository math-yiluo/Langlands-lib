import Langlands.Stabilization.TwistedElliptic.CentralTamagawaIndex
import Langlands.Stabilization.TwistedElliptic.ConnectedTamagawaProof
import Langlands.Stabilization.TwistedElliptic.CocenterPoints
import Langlands.GroupScheme.HomDescent
import Langlands.GroupScheme.Derived.CocenterQuotientProof

/-! # Connected orders and descent of characters through the cocenter -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.CentralSequence

open GroupScheme

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] {B H D : GroupScheme (Spec (CommRingCat.of F))}
    {K : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : D ⟶ B} {q : B ⟶ H}

/-- A choice of positive connected order for an auxiliary group. -/
theorem exists_order [NumberField F] (hB : IsConnectedReductive B) :
    ∃ y : ℝ, 0 < y ∧ HasConnectedOrder hB y := by
  have := hB.smooth
  have := hB.isAffineHom
  obtain ⟨hf, ⟨R⟩, hr, -⟩ := connectedTamagawa hB
  have := (hr R).1
  have := shaOne_nonempty B
  refine ⟨_, ?_, R, rfl⟩
  apply div_pos <;> exact_mod_cast Nat.card_pos

/-- Descent of a character trivial on a presented kernel. -/
theorem character_lift (hB : IsConnectedReductive B) (hH : IsConnectedReductive H)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q)
    (χ : rationalCharacters B) (hχ : characterRestrict i χ = 0) :
    ∃ ψ, characterRestrict q ψ = χ := by
  have := hB.isAffineHom
  have := hH.isAffineHom
  have : IsAffine B.X.left := isAffine_of_isAffineHom B.X.hom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have : QuasiCompact q.hom.hom.left := inferInstance
  have := hq.1
  have := hq.2.1
  have hk : kernelι q ≫ χ.toMul = 0 := by
    apply Grp.hom_ext
    change (kernelι q).hom.hom ≫ χ.toMul.hom.hom = 1
    obtain ⟨y, hy⟩ := (CocenterIntegration.kernel_iff hq (kernelι q).hom.hom).mpr
      (kernelPointsEquiv q _ (𝟙 _)).property
    have hc : i ≫ χ.toMul = 1 := congrArg Additive.toMul hχ
    rw [← hy, Category.assoc, ← Grp.comp_hom_hom i, hc]
    exact MonObj.comp_one _
  exact ⟨Additive.ofMul (FpqcHomDescent.hom q χ.toMul hk),
    congrArg Additive.ofMul (FpqcHomDescent.fac q χ.toMul hk)⟩

/-- Restricting all characters of the cocenter gives the same index as
restricting all characters of the original group. -/
theorem characterIndex_cocenter (k : K.toGrp ⟶ B) (hB : IsConnectedReductive B)
    (hH : IsTorus H) (hi : IsDerivedSubgroup i)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q) :
    characterIndex (k ≫ q) = characterIndex k := by
  have hs : Function.Surjective (characterRestrict q) := by
    intro χ
    apply character_lift hB hH.isConnectedReductive_of_fieldSplitting hq χ
    exact congrArg Additive.ofMul (hi.comp_eq_one χ.toMul)
  unfold characterIndex
  rw [characterRestrict_comp, AddMonoidHom.range_comp, AddMonoidHom.range_eq_top.mpr hs,
    AddSubgroup.map_top]

end Langlands.Stabilization.TwistedElliptic.CentralSequence
