import Langlands.Stabilization.TwistedElliptic.CentralTamagawaIndex
import Langlands.Stabilization.TwistedElliptic.StripCovolume

/-! # The character index of a central extension -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Stabilization.TwistedElliptic.CentralSequence

open GroupScheme

/-- A central closed embedding induces a restriction of rational characters with finite index.
It suffices to measure both character groups on the split component of the kernel. -/
theorem characterIndex_pos {F : Type u} [Field F] [NumberField F]
    {B H : GroupScheme (Spec (CommRingCat.of F))}
    {K : CommGroupScheme (Spec (CommRingCat.of F))} {k : K.toGrp ⟶ B} {π : B ⟶ H}
    (h : CentralSequence k π) (hK : IsConnectedReductive K.toGrp) (hB : IsConnectedReductive B) :
    0 < characterIndex k := by
  have := hK.isAffineHom
  have := hK.smooth
  have := hB.isAffineHom
  have := hB.smooth
  have : IsAffine K.toGrp.X.left := isAffine_of_isAffineHom K.toGrp.X.hom
  obtain ⟨A, i, hs⟩ := exists_isSplitComponent K.toGrp
  have hi := characterRestrict_injective_of_centralSplitTorusCharacter centralSplitTorusCharacter
    hK hs
  have hc : IsCentral k := fun T x => h.2.1 T (SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩)
  have hs' : IsCentralSplitTorus (i ≫ k) := by
    refine ⟨⟨hs.1.1.1, ?_⟩, hc.comp i⟩
    have : IsClosedImmersion i.hom.hom.left := hs.1.1.2
    have : IsClosedImmersion k.hom.hom.left := h.1
    change IsClosedImmersion (i.hom.hom.left ≫ k.hom.hom.left)
    infer_instance
  have hn := (CharacterRestrictionFiniteIndex.finiteIndex_range_characterRestrict _ hs').index_ne_zero
  rw [characterRestrict_comp, AddMonoidHom.range_comp, AddSubgroup.index_map_of_injective _ hi] at hn
  exact Nat.pos_of_ne_zero (left_ne_zero_of_mul hn)

end Langlands.Stabilization.TwistedElliptic.CentralSequence
