import Langlands.GroupScheme.RelativeIdentityComponent.SmoothProof
import Langlands.GroupScheme.RelativeIdentityComponentMap
import Langlands.GroupScheme.IntegralModel.KernelCentralizer
import Langlands.GroupScheme.Descent.FppfReflection

/-! # Descent of smoothness and affineness of the relative identity component -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic.SpecialEndpoint

open GroupScheme

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S T : Scheme.{u}} {G G' : GroupScheme S}

/-- The geometric properties needed to spread out the neutral component. -/
def AffineNeutral (G : GroupScheme S) : Prop :=
  Smooth G.X.hom ∧ ∀ {N : GroupScheme S} {i : N ⟶ G},
    IsRelativeIdentityComponent G i → IsAffineHom N.X.hom

private theorem component_iso {N N' : GroupScheme S} {i : N ⟶ G} {j : N' ⟶ G'}
    (hi : IsRelativeIdentityComponent G i) (hj : IsRelativeIdentityComponent G' j)
    (e : G ≅ G') : Nonempty (N ≅ N') := by
  obtain ⟨f, hf⟩ := hi.exists_comp_eq hj e.hom
  obtain ⟨g, hg⟩ := hj.exists_comp_eq hi e.inv
  let : IsOpenImmersion i.hom.hom.left := hi.isOpenImmersion
  let : IsOpenImmersion j.hom.hom.left := hj.isOpenImmersion
  refine ⟨⟨f, g, IdentityComponent.hom_ext_of_isOpenImmersion i ?_,
    IdentityComponent.hom_ext_of_isOpenImmersion j ?_⟩⟩
  · rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc, e.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · rw [Category.assoc, hf, ← Category.assoc, hg, Category.assoc, e.inv_hom_id,
      Category.comp_id, Category.id_comp]

private theorem iso_square (e : G ≅ G') :
    IsPullback e.hom.hom.hom.left G.X.hom G'.X.hom (𝟙 S) := by
  let : IsIso e.hom.hom.hom.left := (Over.forget S).map_isIso ((Grp.forget _).map e.hom)
  exact IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact e.hom.hom.hom.w⟩

/-- A group isomorphic to a pullback of a smooth affine group over a field
has affine neutral component. -/
theorem affineNeutral_field_form {k : Type u} [Field k]
    {H : GroupScheme (Spec (CommRingCat.of k))} (b : S ⟶ Spec (CommRingCat.of k))
    (e : G ≅ (GroupScheme.baseChange b).obj H) (hs : Smooth H.X.hom)
    (ha : IsAffineHom H.X.hom) : AffineNeutral G := by
  obtain ⟨M, j, hj, -, _⟩ := RelativeIdentityComponent.smoothStructure.1 _ H hs
  have hc : IsClosedSubgroup j := hj.isClosedImmersion_of_field
  have hm : IsAffineHom M.X.hom := hc.isAffineHom
  refine ⟨MorphismProperty.of_isPullback (iso_square e)
    (MorphismProperty.pullback_snd (P := @Smooth) _ b hs), ?_⟩
  intro N i hi
  obtain ⟨f⟩ := component_iso hi (hj.baseChange b) e
  exact MorphismProperty.of_isPullback (iso_square f)
    (MorphismProperty.pullback_snd (P := @IsAffineHom) _ b hm)

/-- Both properties descend along a cover for which smoothness and affineness descend. -/
theorem AffineNeutral.descend (Q : MorphismProperty Scheme.{u})
    [MorphismProperty.DescendsAlong @Smooth Q] [MorphismProperty.DescendsAlong @IsAffineHom Q]
    (b : T ⟶ S) (hb : Q b) (h : AffineNeutral ((GroupScheme.baseChange b).obj G)) :
    AffineNeutral G := by
  have hs : Smooth G.X.hom := MorphismProperty.of_pullback_snd_of_descendsAlong
    (P := @Smooth) (f := G.X.hom) hb h.1
  refine ⟨hs, ?_⟩
  intro N i hi
  exact MorphismProperty.of_pullback_snd_of_descendsAlong (P := @IsAffineHom)
    (f := N.X.hom) hb (h.2 (RelativeIdentityComponent.smoothStructure.2.2 _ G hs N i hi _ b))

end Langlands.Stabilization.TwistedElliptic.SpecialEndpoint
