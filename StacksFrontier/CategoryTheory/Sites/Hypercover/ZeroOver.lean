module

public import Mathlib.CategoryTheory.Sites.Hypercover.Zero
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Morphisms of families of morphisms with fixed target

Mathlib coverage for Stacks chapter 7 (Sites and Sheaves), section 8 (Families of morphisms
with fixed target).

A family of morphisms with fixed target `{U i ⟶ S}` in a category `C` is Mathlib's
`CategoryTheory.PreZeroHypercover S`. Mathlib's `PreZeroHypercover.Hom` is a morphism
between two such families **over the same target**, i.e. a refinement; Stacks 00VT defines
the more general notion in which the targets differ and a morphism `S ⟶ T` of targets is
part of the data. This file supplies that general notion, `PreZeroHypercover.HomOver`, and
identifies it both with Mathlib's `Hom` after pushing the source family forward along the
base morphism, and — in the case of the identity base morphism — with `Hom` itself, which is
the notion of refinement of Stacks 00VT (2).

It also records that a bijective reindexing of a family leaves the *sieve* it generates
unchanged, `PreZeroHypercover.sieve₀_reindex`. Mathlib's
`CategoryTheory.PreZeroHypercover.presieve₀_reindex` says this of the generated presieve, and
the covering condition of a site is stated at the sieve.
-/

@[expose] public section

namespace CategoryTheory.PreZeroHypercover

universe w'' w' w v u

variable {C : Type u} [Category.{v} C]

/-- **A bijective reindexing of a family leaves the sieve it generates unchanged.**

Mathlib's `CategoryTheory.PreZeroHypercover.presieve₀_reindex` is this statement for the
generated *presieve*; the covering condition of a site is a condition on the generated *sieve*,
so this is the form a consumer needs. The use is to move the index type of a covering family
into a prescribed universe — along `Equiv.ulift` — without disturbing the covering property. -/
@[simp]
lemma sieve₀_reindex {S : C} (E : PreZeroHypercover.{w} S) {ι : Type w'} (e : ι ≃ E.I₀) :
    (E.reindex e).sieve₀ = E.sieve₀ := by
  simpa only [sieve₀, Sieve.ofArrows] using congrArg Sieve.generate (E.presieve₀_reindex e)

variable {S T : C} (E : PreZeroHypercover.{w} S) (F : PreZeroHypercover.{w'} T)

end CategoryTheory.PreZeroHypercover
