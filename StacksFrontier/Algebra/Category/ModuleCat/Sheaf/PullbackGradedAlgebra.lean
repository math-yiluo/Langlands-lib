module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackMonoidalSheaf
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorCoherence
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorSheafWorldBridge
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The pullback of a sheaf of graded algebras is a sheaf of graded algebras

Let `f : X ⟶ Y` be a morphism of ringed spaces and let `A` be a sheaf of graded
`𝒪_Y`-algebras. This file equips the degreewise pullback `n ↦ f^*(A_n)` with a
`SheafOfModules.GradedAlgebra` structure.

The multiplication is forced: `f^*` is a monoidal functor, so its tensorator conjugates the
multiplication of `A` into `f^*(A_i) ⊗ f^*(A_j) ⟶ f^*(A_{i+j})`. The work is in the two levels
at which the algebra axioms live. `SheafOfModules.GradedAlgebra` states associativity and the
unit laws as `HEq`s between values of a bilinear map at *arbitrary local sections*, whereas a
monoidal functor transports **equalities of morphisms**. The file therefore does three things.

* It transports a morphism-level multiplication along an arbitrary lax monoidal functor
  (`Stacks.MonoidalGraded`). This is where monoidality is used, and it is used only through
  `CategoryTheory.Functor.LaxMonoidal.associativity`, `left_unitality` and `right_unitality`.
* It supplies the morphism-level **unit laws** for the multiplication
  `SheafOfModules.GradedAlgebra.mulSheaf` of a sheaf of graded algebras, which
  `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorSheafWorldBridge` left out: that file
  turns the `HEq` field `mul_assoc` into the morphism equality `mulSheaf_assoc`, and this one
  does the same for `one_mul` and `mul_one`.
* It descends morphism-level data back to a `GradedAlgebra`
  (`SheafOfModules.GradedAlgebra.ofMorphismData`), which is the converse of the previous two
  items and needs **no local-generation hypothesis**: the bilinear map read off a morphism
  `φ` out of the tensor product sheaf is `x, y ↦ φ(η(x ⊗ₜ y))` for the sheafification unit
  `η`, so evaluating a morphism identity at `η(η(x ⊗ₜ y) ⊗ₜ z)` yields the `HEq` field at
  arbitrary local sections directly.

The unit laws are *not* the monoidal unitors, and this is the one place where the shape of the
problem is easy to misjudge. `SheafOfModules.GradedAlgebra.one` is a global section of `A_0`,
not the unit object of the monoidal structure; the morphism it corresponds to is
`SheafOfModules.GradedAlgebra.oneHom`, and the morphism-level law
`mulSheaf_one_mul` relates `oneHom ▷ A_i ≫ mulSheaf A 0 i` to the left unitor, so the section
formula for the left unitor is an *ingredient* of it rather than the statement itself.

## Main definitions

* `Stacks.MonoidalGraded.mapMul` and `Stacks.MonoidalGraded.mapOne`: the image of a
  multiplication `X ⊗ Y ⟶ Z` and of a unit `𝟙_ ⟶ X` under a lax monoidal functor, conjugated
  by the tensorator and by the unit morphism.
* `SheafOfModules.GradedAlgebra.oneHom`: the global unit of a sheaf of graded algebras, read as
  a morphism `𝟙_ ⟶ A_0` of sheaves of modules.
* `SheafOfModules.GradedAlgebra.ofMorphismData`: a sheaf of graded algebras assembled from a
  degreewise family of sheaves of modules together with a multiplication and a unit given as
  **morphisms**, satisfying associativity and the two unit laws as equalities of morphisms.
* `Stacks.PullbackGradedAlgebra.pullbackFunctorLocalized` and
  `pullbackFunctorLocalizedMonoidal`: `Stacks.PullbackMonoidalSheaf.pullbackMonoidal` read at
  the type synonym `CategoryTheory.Monoidal.LocalizedMonoidal`.
* `Stacks.PullbackGradedAlgebra.pullbackStrictMonoidal`: **the pullback of sheaves of modules
  along a morphism of ringed spaces is a monoidal functor for the monoidal structure of Tag
  01CA**, whose tensor product is the tensor product sheaf on the nose.
* `Stacks.PullbackGradedAlgebra.pullbackMul` and `pullbackOne`: the conjugated multiplication
  `f^*(A_i) ⊗ f^*(A_j) ⟶ f^*(A_{i+j})` and the conjugated unit `𝟙_ ⟶ f^*(A_0)`.
* `Stacks.PullbackGradedAlgebra.pullbackGradedAlgebra`: **the sheaf of graded algebras `f^*A`.**

## Main results

* `Stacks.MonoidalGraded.mapMul_assoc`, `mapOne_mul` and `mapMul_one`: a lax monoidal functor
  transports morphism-level associativity and the morphism-level unit laws. Stated with the
  degree bookkeeping absorbed into two unconstrained morphisms `l` and `r`, so that the
  `eqToHom` of a graded algebra never enters the general statement.
* `SheafOfModules.GradedAlgebra.mulSheaf_one_mul` and `mulSheaf_mul_one`: **the morphism-level
  unit laws of a sheaf of graded algebras.**
* `SheafOfModules.GradedAlgebra.ofMorphismData_mul_app`,
  `ofMorphismData_piece` and `ofMorphismData_one`: the data of `ofMorphismData`, so that a
  consumer never has to unfold it.
* `Stacks.PullbackGradedAlgebra.pullbackMul_assoc`, `pullbackOne_mul` and `pullbackMul_one`:
  **the transported multiplication on `f^*A` is associative and unital as an equality of
  morphisms.**
* `Stacks.PullbackGradedAlgebra.pullbackGradedAlgebra_piece` and
  `pullbackGradedAlgebra_mul_app`: the pieces and the multiplication of `f^*A`.

## Implementation notes

**What is forced.** No mathematical choice is made. The monoidal structures are the existing
ones (`Stacks.SheafOfModules.Strict.monoidalCategory` at the sheaf level, named through
`Stacks.TensorSheafWorld.monoidalCategory`), the monoidal functor is
`Stacks.PullbackMonoidalSheaf.pullbackMonoidal`, and the multiplication of `f^*A` is the only
one the tensorator supplies. The one presentational choice is that
`Stacks.MonoidalGraded.mapMul_assoc` takes the two "outer" multiplications as unconstrained
morphisms `l : X₁₂ ⊗ X₃ ⟶ W` and `r : X₁ ⊗ X₂₃ ⟶ W` rather than as a graded family: the
transport is then a statement about a monoidal functor and nothing else, and the
degree-addition `eqToHom`s are supplied by the caller inside `r`.

**The strict and the localized monoidal structures, and the bridge between them.**
`Stacks.PullbackMonoidalSheaf.pullbackMonoidal` is monoidal for
`Stacks.SheafOfModules.monoidalCategory`, the localization of the objectwise structure on
presheaves of modules, whose tensor product is only *isomorphic* to the tensor product sheaf.
Every section formula available here — the associator, the unitors and the two whiskerings of
`...TensorSheafWorldBridge` — is stated for `Stacks.SheafOfModules.Strict.monoidalCategory`,
whose tensor product *is* `Stacks.SheafOfModules.Tensor.sheafTensor`. So the
  transport cannot consume
`pullbackMonoidal` directly. The bridge is
`Stacks.SheafOfModules.SliceRestriction.toLocalizedMonoidalMonoidal` and
`fromLocalizedMonoidalMonoidal`: the identity functor between the two spellings is monoidal in
both directions, the second direction by `CategoryTheory.Equivalence.inverseMonoidal`. Those
two declarations depend only on the ring presheaf and its sheaf condition, not on the slice
object, so they are reused verbatim here and nothing of that argument is repeated.

The implementation notes of `...PullbackMonoidalSheaf` record the inverse direction as "not
here" and the sectionwise associator formula as unavailable; both have since been supplied —
the first in `...SliceRestrictionMonoidal`, the second in `...TensorSheafWorldBridge` — and
this file is what those two unlock.

**Two spellings of one monoidal structure, both needed.**
`Stacks.TensorSheafWorld.monoidalCategory Osharp` and
`Stacks.SheafOfModules.Strict.monoidalCategory 𝒪 h𝒪` are equal by `rfl` when
`Osharp.obj = 𝒪`, but they are different discrimination-tree keys, so an instance named at one
is invisible at a goal written in the other. `pullbackStrictMonoidal` is therefore ascribed at
the `Stacks.TensorSheafWorld.monoidalCategory` spelling — the one the section formulas and
`SheafOfModules.GradedAlgebra.mulSheaf` use — while its body activates the
`Stacks.SheafOfModules.Strict.monoidalCategory` spelling, which the bridge declarations are
stated at. The two are crossed by the defeq check of `:=`, exactly as in
`Stacks.SheafOfModules.SliceRestriction.overFunctorMonoidal`; no limit is raised anywhere.

**No `rw` or `simp` crosses the tensor-product boundary.** `(F ⊗ G).val.obj U` and
`(((Stacks.SheafOfModules.Tensor.sheafTensor Osharp).obj F).obj G).val.obj U` are definitionally
equal and
not
syntactically so, and a rewrite in a goal mixing them is rejected as not type-correct at
`implicit` transparency. Every step of `ofMorphismData` and of the section-level lemmas is
therefore `Eq.trans`, `congrArg` or `exact`, and the extensionality principles are applied with
their sheaf arguments passed **explicitly**, since leaving them as metavariables makes the
`isDefEq` check cross that boundary.

**Universes.** The general transport is at two arbitrary monoidal categories. The
morphism-level unit laws and `ofMorphismData` keep the site `C : Type u` with `Category.{v} C`
arbitrary and put the ring sheaf and the modules in a single universe `w`; that is inherited
from Mathlib's monoidal structure on presheaves of modules, which exists only in that form, and
is the same constraint `Stacks.TensorSheafWorld.mulSheaf_assoc` carries. The ringed-space
section is at a single universe `u`, forced by
`RingedSpaceModuleAdjunction.modulePullback`. Nothing is narrowed relative to the imports.

**No new `@[stacks]` attribute.** Tag 01CI asserts `f^*⋀(F) = ⋀(f^*F)`, and nothing here
asserts that: a graded algebra structure on `f^*A` is one of the three inputs that statement
needs, not one of its conclusions. The two Tag 01CI declarations of
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackAlgebraIso` cover the tensor-algebra
case by a different route. Tags 0FQW and 01CA are already carried by
`SheafOfModules.GradedAlgebra` and by the monoidal structure this file consumes, so tagging
these statements would register one result twice.

## References

* [Stacks Project, Tag 01CI](https://stacks.math.columbia.edu/tag/01CI) — pullback and the
  tensor, exterior and symmetric algebras of a sheaf of modules.
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW) — sheaves of graded
  algebras.
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA) — the tensor product of
  sheaves of modules.
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD) — pullback commutes
  with the tensor product.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Localization AlgebraicGeometry TopologicalSpace
open CategoryTheory.Sheaf PresheafOfModules
open RingedSpaceModuleAdjunction Stacks.RingedSpace

open scoped TensorProduct

universe v₁ v₂ u₁ u₂ v u w

namespace Stacks.MonoidalGraded

/-! ### Transport of a multiplication along a lax monoidal functor -/

section Transport

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal]

end Transport

end Stacks.MonoidalGraded

namespace SheafOfModules.GradedAlgebra

/-! ### The global unit of a sheaf of graded algebras as a morphism -/

section One

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] Stacks.TensorSheafWorld.monoidalCategory

variable (A : GradedAlgebra.{w, w} (toRingCat J Osharp))

section Sections

variable (i : ℤ) (U : Cᵒᵖ) (r : (toRingCat J Osharp).obj.obj U) (x : (A.piece i).val.obj U)

end Sections

variable (hO : Presheaf.IsSheaf J (Stacks.SheafOfModules.TensorSheafification.structureRingPresheaf
  Osharp.obj)) (i : ℤ)

include hO

end One

/-! ### A sheaf of graded algebras from morphism-level data -/

section OfMorphismData

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] Stacks.TensorSheafWorld.monoidalCategory

variable (hO : Presheaf.IsSheaf J (Stacks.SheafOfModules.TensorSheafification.structureRingPresheaf
  Osharp.obj))
  (piece : ℤ → SheafOfModules.{w} (toRingCat J Osharp))
  (mul : ∀ i j : ℤ, piece i ⊗ piece j ⟶ piece (i + j))
  (one : 𝟙_ (SheafOfModules.{w} (toRingCat J Osharp)) ⟶ piece 0)

include hO

variable (hassoc : ∀ i j k : ℤ, mul i j ▷ piece k ≫ mul (i + j) k =
    (α_ (piece i) (piece j) (piece k)).hom ≫ piece i ◁ mul j k ≫ mul i (j + k) ≫
      eqToHom (congrArg piece (add_assoc i j k).symm))
  (hone : ∀ i : ℤ, one ▷ piece i ≫ mul 0 i =
    (λ_ (piece i)).hom ≫ eqToHom (congrArg piece (zero_add i).symm))
  (hone' : ∀ i : ℤ, piece i ◁ one ≫ mul i 0 =
    (ρ_ (piece i)).hom ≫ eqToHom (congrArg piece (add_zero i).symm))

end OfMorphismData

end SheafOfModules.GradedAlgebra

namespace Stacks.PullbackGradedAlgebra

/-! ### The pullback of sheaves of modules is monoidal for the strict structure of Tag 01CA -/

open Stacks.PullbackMonoidalSheaf
open SheafOfModules.GradedAlgebra

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The monoidal structure of Tag 01CA on sheaves of modules on a ringed space, named once at
the `Stacks.RingedSpace.structureRingSheaf` spelling of the ring sheaf, which is the spelling
the ringed-space pullback uses. Every argument is determined by the type, so unlike
`Stacks.TensorSheafWorld.monoidalCategory` applied by hand this is found by instance search. -/
@[instance_reducible]
noncomputable def monoidalCategory (Z : RingedSpace.{u, u}) :
    MonoidalCategory (SheafOfModules.{u} (structureRingSheaf Z)) :=
  Stacks.TensorSheafWorld.monoidalCategory
    (J := Opens.grothendieckTopology Z.carrier) Z.sheaf

attribute [local instance] monoidalCategory

/-! ### The pulled-back multiplication and unit -/

section Mul

variable (A : SheafOfModules.GradedAlgebra.{u, u}
  (toRingCat (Opens.grothendieckTopology Y.carrier) Y.sheaf))

variable (hY : Presheaf.IsSheaf (Opens.grothendieckTopology Y.carrier)
  (Stacks.SheafOfModules.TensorSheafification.structureRingPresheaf Y.sheaf.obj))

include hY

/-! ### The sheaf of graded algebras `f^*A` -/

end Mul

end Stacks.PullbackGradedAlgebra

end
