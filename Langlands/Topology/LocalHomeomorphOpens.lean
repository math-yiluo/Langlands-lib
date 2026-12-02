import Langlands.Topology.LocalHomeomorphSite
import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.Topology.Category.TopCat.Opens

/-! # The opens are a dense subsite of the local homeomorphisms -/

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite

namespace TopCat.LocalHomeomorphOver

variable (X : TopCat.{u})

/-- The opens of `X` as local homeomorphisms into `X`. -/
def opensInclusion : Opens X ⥤ X.LocalHomeomorphOver where
  obj U := MorphismProperty.Over.mk ⊤ U.inclusion' U.isOpenEmbedding.isLocalHomeomorph
  map i := MorphismProperty.Over.homMk ((Opens.toTopCat X).map i) (by ext x; rfl)
  map_id _ := MorphismProperty.Over.Hom.ext ((Opens.toTopCat X).map_id _)
  map_comp i j := MorphismProperty.Over.Hom.ext ((Opens.toTopCat X).map_comp i j)

instance : (opensInclusion X).Faithful where
  map_injective _ := Subsingleton.elim _ _

instance : (opensInclusion X).Full where
  map_surjective {U V} f := by
    have hw (x : U) : (show V from f.left x).val = x.val := by
      let y : ((opensInclusion X).obj U).left := x
      exact ConcreteCategory.congr_hom (MorphismProperty.Over.w f) y
    have hUV : U ≤ V := by
      intro x hx
      let y : V := f.left ⟨x, hx⟩
      have h : y.val = x := hw ⟨x, hx⟩
      rw [← h]
      exact y.property
    refine ⟨homOfLE hUV, MorphismProperty.Over.Hom.ext ?_⟩
    ext x
    exact Subtype.ext (hw x).symm

instance : (opensInclusion X).IsCoverDense (topology X) where
  is_cover U := by
    apply mem_topology_iff.mpr
    intro x
    have h : IsLocalHomeomorph U.hom := U.prop
    let e := h.localInverseAt x
    let B : Opens X := ⟨e.source, e.open_source⟩
    let f : (opensInclusion X).obj B ⟶ U := MorphismProperty.Over.homMk
      (TopCat.ofHom ⟨fun y : B => e y.val,
        continuousOn_iff_continuous_domRestrict.mp e.continuousOn⟩)
      (by ext y; exact h.apply_localInverseAt_of_mem (x := x) y.2)
    let y : B := ⟨U.hom x, h.apply_self_mem_localInverseAt_source⟩
    refine ⟨_, f, Presieve.in_coverByImage _ f, y, ?_⟩
    change e (U.hom x) = x
    exact h.localInverseAt_apply_self

instance : (opensInclusion X).IsDenseSubsite (Opens.grothendieckTopology X) (topology X) where
  functorPushforward_mem_iff {U S} := by
    rw [mem_topology_iff, Opens.mem_grothendieckTopology]
    constructor
    · intro h x hx
      obtain ⟨V, f, ⟨B, i, j, hi, rfl⟩, y, hy⟩ := h ⟨x, hx⟩
      have hx' : (show B from j.left y).val = x := congrArg (fun z : U => z.val) hy
      exact ⟨B, i, hi, hx' ▸ (show B from j.left y).2⟩
    · intro h x
      obtain ⟨B, i, hi, hx⟩ := h x.1 x.2
      exact ⟨_, (opensInclusion X).map i, Sieve.image_mem_functorPushforward _ _ hi,
        ⟨x.1, hx⟩, Subtype.ext rfl⟩

/-- Sheaves on the opens correspond to sheaves on local homeomorphisms over `X`. -/
def opensSheafEquiv (A : Type w) [Category.{v} A] [HasLimitsOfSize.{u, u} A] :
    Sheaf (Opens.grothendieckTopology X) A ≌ Sheaf (topology X) A :=
  Functor.IsDenseSubsite.sheafEquiv (Opens.grothendieckTopology X) (topology X)
    (opensInclusion X) A

end TopCat.LocalHomeomorphOver
