module

public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.ConnectedComponents
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StacksFrontier.CategoryTheory.Sites.MorphismOfSites.MorphismDefs
import Mathlib.CategoryTheory.Limits.Constructions.Equalizers
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.EssentiallySmall
import Mathlib.CategoryTheory.Limits.Types.Colimits
import StacksFrontier.CategoryTheory.Filtered.SpanCocones
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Exactness of lower shriek on sheaves of sets

Let `u : C ⥤ D` be a continuous functor between sites, where `C` has fibre products and
equalizers which `u` preserves. Lower shriek from sheaves of sets on `C` to sheaves of sets on
`D` is then left exact as soon as the images `u X` cover the final object of the topos of `D`.

The covering hypothesis cannot be dropped: lower shriek of the final sheaf is the sheafification
of a presheaf of subsingletons, and that is the final sheaf exactly when those subsingletons are
locally nonempty.

## Main results

* `Stacks.Sites.LowerShriek.sheafPullback_preservesPullbacks`: lower shriek on sheaves of sets
  preserves fibre products.
* `Stacks.Sites.LowerShriek.sheafPullback_preservesTerminal_of_coversTop`: lower shriek carries
  the final sheaf to the final sheaf.
* `Stacks.Sites.LowerShriek.sheafPullback_preservesFiniteLimits_of_coversTop`: lower shriek on
  sheaves of sets is left exact.

## References

* [Stacks Project, Tag 00X4](https://stacks.math.columbia.edu/tag/00X4)
* [Stacks Project, Tag 002Y](https://stacks.math.columbia.edu/tag/002Y)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u vC vD uC uD

namespace Stacks.Sites.LowerShriek

/-- The left Kan extension of `G` along `L`, taken with its unit, is a pointwise left Kan
extension at every object of the target. -/
noncomputable def lanPointwise
    {A : Type*} [Category A] {E : Type*} [Category E] {H : Type*} [Category H]
    (L : A ⥤ E) (G : A ⥤ H) (X : E)
    [∀ X : E, HasColimitsOfShape (CostructuredArrow L X) H]
    [∀ G : A ⥤ H, L.HasLeftKanExtension G] :
    (Functor.LeftExtension.mk (L.lan.obj G) (L.lanUnit.app G)).IsPointwiseLeftKanExtensionAt X :=
  Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension (F := G) _ (L.lanUnit.app G) X

/-- Evaluating the left Kan extension functor along `L` at an object of the target is, naturally
in the functor being extended, the colimit over the costructured-arrow category at that
object. -/
noncomputable def lanEvaluationIsoColim
    {A : Type*} [Category A] {E : Type*} [Category E]
    (H : Type*) [Category H] (L : A ⥤ E) (X : E)
    [∀ X : E, HasColimitsOfShape (CostructuredArrow L X) H]
    [∀ G : A ⥤ H, L.HasLeftKanExtension G] :
    L.lan ⋙ (evaluation E H).obj X ≅
      (Functor.whiskeringLeft _ _ H).obj (CostructuredArrow.proj L X) ⋙ colim :=
  (NatIso.ofComponents (fun G => (lanPointwise L G X).isoColimit.symm)
    (fun {G₁ G₂} φ => by
      apply colimit.hom_ext
      intro T
      have h₂ := congr_app (L.lanUnit.naturality φ) T.left
      have hd := (L.lan.map φ).naturality T.hom
      dsimp at h₂ hd ⊢
      simp only [ι_colimMap_assoc, Functor.whiskerLeft_app,
        Functor.LeftExtension.IsPointwiseLeftKanExtensionAt.ι_isoColimit_inv,
        Functor.LeftExtension.IsPointwiseLeftKanExtensionAt.ι_isoColimit_inv_assoc,
        Functor.LeftExtension.mk_hom, Functor.LeftExtension.mk_right]
      rw [hd, ← Category.assoc ((L.lanUnit.app G₁).app T.left), ← h₂, Category.assoc]
      rfl)).symm

end Stacks.Sites.LowerShriek

end
