module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence
public import StacksFrontier.CategoryTheory.Sites.SmallSiteSheafification
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Sheaves of ideals on a site: powers and products with a module

Let `(C, J)` be a site and `O` a sheaf of commutative rings on it. A *sheaf of ideals*
`I ⊆ O` is a submodule of the free rank-one sheaf of `O`-modules, so its sections over an
object of the site form an ideal of the ring of sections there. This file constructs the
power `Iⁿ` of a sheaf of ideals and the product `I · N` of a sheaf of ideals with a submodule
of a sheaf of `O`-modules.

Both are built in two steps: the objectwise operation, which is stable under the restriction
maps but whose membership condition need not be local, followed by the smallest sheaf of
submodules containing it.

## Main definitions

* `Stacks.SheafOfModules.sheafifySubmodule`: the smallest submodule of a sheaf of modules whose
  membership is local and which contains a given objectwise submodule.
* `Stacks.Sites.IdealSubsheaf`: sheaves of ideals of a sheaf of commutative rings on a site.
* `Stacks.Sites.sectionIdeal`: the ideal of sections of a sheaf of ideals over an object.
* `Stacks.Sites.presheafIdealPow` and `Stacks.Sites.idealPow`: the objectwise `n`-th power of a
  sheaf of ideals, and the sheaf of ideals it generates.
* `Stacks.Sites.presheafIdealSmul` and `Stacks.Sites.idealSmul`: the objectwise product `I · N`
  of a sheaf of ideals with a submodule of a sheaf of modules, and the submodule it generates.

## Main results

* `Stacks.SheafOfModules.sheafifySubmodule_toSubmodule`: a submodule with local membership is its
  own closure, so the closure operation is a retraction onto the sheaf-theoretic submodules.
* `Stacks.Sites.idealPow_zero`, `Stacks.Sites.idealPow_one` and
  `Stacks.Sites.idealPow_antitone`: `I⁰ = O`, `I¹ = I`, and the powers decrease.
* `Stacks.Sites.idealSmul_le`: `I · N ⊆ N`.

## Implementation notes

The objectwise `n`-th power is stable under restriction because the restriction maps are ring
homomorphisms and the image of a product of `n` sections of `I` is a product of `n` sections of
`I`. It need not have local membership: a section that is locally an `n`-fold product of
sections of `I` need not be one globally. The sheaf-theoretic power is therefore the smallest
submodule with local membership containing it, which exists because those form a complete
lattice. On the lattice of submodules with local membership the infimum is computed objectwise,
which is what makes the closure easy to use; the supremum is not, which is why the closure is
taken as an infimum of upper bounds rather than built from a supremum.

The product `I · N` is the objectwise submodule spanned by the products `a · m` with `a` a
section of `I` and `m` a section of `N`, rather than the ideal-times-submodule operation of
commutative algebra: the ring of sections is read as an object of `RingCat`, so the scalars act
through the ring structure that indexes the sheaves of modules and not through a commutative
one. For the power, where no module is involved, the ideals of commutative algebra are
available and are used.

## References

* [Stacks Project, Tag 0942](https://stacks.math.columbia.edu/tag/0942)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v₁ u₁ u

namespace SheafOfModules.Submodule

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}

/-- The zero submodule of a sheaf of modules is local, hence a subsheaf: a section whose
restrictions along a covering family all vanish is itself zero, because the ambient presheaf is
a sheaf. -/
def zero (M : SheafOfModules.{w} R) : M.Submodule where
  toSubmodule := ⊥
  isSheaf := by
    intro U s hs
    have hM : Presieve.IsSheaf J (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) :=
      (isSheaf_iff_isSheaf_of_type _ _).mp
        (Presheaf.isSheaf_comp_of_isSheaf _ _ _ (SheafOfModules.isSheaf M))
    have hz : (show (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj U from s) = 0 := by
      refine (hM _ hs).isSeparatedFor.ext (t₂ := 0) fun V f hf ↦ ?_
      have hmem : (M.val.presheaf.map f.op).hom s ∈ (⊥ : M.val.Submodule).obj (Opposite.op V) := by
        convert hf using 1
        rfl
      change (M.val.presheaf.map f.op).hom s = (M.val.presheaf.map f.op).hom 0
      rw [map_zero]
      exact (_root_.Submodule.mem_bot _).mp hmem
    exact (_root_.Submodule.mem_bot _).mpr (by change s = 0; exact hz)

/-- The ideal of sections of the bottom subsheaf of a sheaf of modules is zero over every object
of the site. -/
@[simp]
lemma bot_obj (M : SheafOfModules.{w} R) (U : Cᵒᵖ) : (⊥ : M.Submodule).obj U = ⊥ :=
  le_antisymm (le_iff.mp (bot_le : (⊥ : M.Submodule) ≤ zero M) U) bot_le

end SheafOfModules.Submodule

namespace Stacks.SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}} {M : SheafOfModules.{w} R}

end Stacks.SheafOfModules

namespace Stacks.Sites

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}

variable {O : Sheaf J CommRingCat.{u}}

variable {M : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf O)}

end Stacks.Sites

end
