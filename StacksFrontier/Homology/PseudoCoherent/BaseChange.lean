module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import Mathlib.CategoryTheory.Shift.Opposite
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TensorProduct.Free
public import StacksFrontier.Algebra.Homology.DerivedCategory.DerivedFunctorsOnDerivedCategories
public import StacksFrontier.Homology.PseudoCoherent.Basic
public import StacksFrontier.Homology.Tor.DerivedExtensionScalars
import StacksFrontier.Homology.TorAmplitude.Comparison
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Pseudo-coherence under derived base change

Derived extension of scalars along a homomorphism `f : R → A` of commutative rings preserves
both `m`-pseudo-coherent and pseudo-coherent objects of the derived category (Stacks 0650). This
holds for the canonical functor `derivedExtensionScalars f`, with the source ring, the target
ring and the module carrier in three independent universes.

The same holds for any triangulated functor `baseChange : D(A) ⥤ D(B)` equipped with a
comparison map to termwise extension of scalars that makes it a total left derived functor of
extension of scalars.

## Main definitions

* `StacksDraft.PseudoCoherence.extendScalarsDerived`: the total left derived functor of
  extension of scalars, together with its counit `extendScalarsDerivedCounit` and its
  commutation with the shift `commShift_extendScalarsDerived`.
* `StacksDraft.PseudoCoherence.leftDerivedCommShift`: a total left derived functor commutes with
  the shift, and `StacksDraft.PseudoCoherence.leftDerivedCommShift_compatibility`: its counit is
  compatible with that commutation.
* `StacksDraft.PseudoCoherence.derivedExtensionScalars`: derived extension of scalars, for a
  source ring, a target ring and a module carrier in independent universes.

## Main results

* `StacksDraft.PseudoCoherence.isIso_baseChangeComparison_app_of_isKProjective`: the comparison
  map of a total left derived functor of extension of scalars is invertible at a K-projective
  complex.
* `StacksDraft.PseudoCoherence.isLE_baseChange_obj`: such a functor is right t-exact.
* `StacksDraft.PseudoCoherence.baseChange_preserves_pseudoCoherent`: such a functor, if it is
  triangulated, preserves pseudo-coherence.
* `StacksDraft.PseudoCoherence.extendScalarsDerived_preserves_pseudoCoherent`: the same for
  `extendScalarsDerived f`, assuming that it is triangulated.
* `StacksDraft.PseudoCoherence.ulift_preserves_pseudoCoherent`: raising the module universe
  preserves both forms of pseudo-coherence.
* `StacksDraft.PseudoCoherence.totalDerivedExtensionScalars_preserves_pseudoCoherent`:
  preservation by the unbounded derived extension-of-scalars functor of Stacks 064H, in the
  common module universe that the two rings force.
* `StacksDraft.PseudoCoherence.derivedExtensionScalars_preserves_pseudoCoherent`: preservation
  by `derivedExtensionScalars f`, for independent ring and carrier universes.

## Implementation notes

Both alternatives of the source's "respectively" statement are combined into a conjunction.

`derivedExtensionScalars f` is the exact universe lift followed by the unbounded derived
extension-of-scalars functor of Stacks 064H. Exact universe lifting preserves finite free
approximations, so no size hypothesis on the rings is needed.

Extension of scalars is only right exact, so `Functor.mapDerivedCategory`, which needs an exact
functor, does not apply, and a total left derived functor is used instead.

## References

* [Stacks Project, Tag 0650](https://stacks.math.columbia.edu/tag/0650)
* [Stacks Project, Tag 064H](https://stacks.math.columbia.edu/tag/064H)
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
  CategoryTheory.Pretriangulated HomologicalComplex

namespace StacksDraft.PseudoCoherence

universe u v w uR uA wR wA

-- This file is not yet migrated to `[HasDerivedCategory _]` arguments (pending a later batch of
-- that migration): its declarations about derived categories, among them `extendScalarsDerived`
-- with its counit and the statements about `IsPseudoCoherent` and `IsPseudoCoherentFrom`, are
-- made at the standard model that this local instance supplies. The exception is
-- `derivedExtensionScalars`, which takes its models as instance arguments.
attribute [local instance] HasDerivedCategory.standard

set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

/-! ### Passing a right Kan universal property to the opposite categories -/

section Op

variable {C D H : Type*} [Category* C] [Category* D] [Category* H]

end Op

/-! ### A total left derived functor commutes with the shift -/

section Shift

variable {C D H : Type*} [Category* C] [Category* D] [Category* H]
  (LF : H ⥤ D) {F : C ⥤ D} {L : C ⥤ H}
  (α : L ⋙ LF ⟶ F) (W : MorphismProperty C) [L.IsLocalization W]
  [LF.IsLeftDerivedFunctor α W]
  (M : Type*) [AddGroup M] [HasShift C M] [HasShift D M] [HasShift H M]
  [W.IsCompatibleWithShift M] [F.CommShift M] [L.CommShift M]

/-- The commutation with the shift of a total left derived functor, obtained from
`Functor.IsRightDerivedFunctor.commShift` in the opposite categories. -/
@[instance_reducible]
public noncomputable def leftDerivedCommShift : LF.CommShift M := by
  let Wo : MorphismProperty (OppositeShift C M) := W.op
  let Lo := OppositeShift.functor M L
  let Fo := OppositeShift.functor M F
  let LFo := OppositeShift.functor M LF
  let αo : Fo ⟶ Lo ⋙ LFo := NatTrans.op α
  have : Lo.IsLocalization Wo := inferInstanceAs (L.op.IsLocalization W.op)
  have : Wo.IsCompatibleWithShift M := ⟨fun b => by
    ext X Y f
    exact MorphismProperty.IsCompatibleWithShift.iff W f.unop b⟩
  have := Functor.IsLeftDerivedFunctor.isRightKanExtension LF α W
  have : LFo.IsRightDerivedFunctor αo Wo := ⟨isLeftKanExtension_op LF α⟩
  let : LFo.CommShift M := Functor.IsRightDerivedFunctor.commShift LFo αo Wo M
  exact Functor.commShiftUnop M LF

/-- The counit of a total left derived functor is compatible with `leftDerivedCommShift`. -/
public lemma leftDerivedCommShift_compatibility :
    let := leftDerivedCommShift LF α W M
    NatTrans.CommShift α M := by
  let Wo : MorphismProperty (OppositeShift C M) := W.op
  let Lo := OppositeShift.functor M L
  let Fo := OppositeShift.functor M F
  let LFo := OppositeShift.functor M LF
  let αo : Fo ⟶ Lo ⋙ LFo := NatTrans.op α
  have : Lo.IsLocalization Wo := inferInstanceAs (L.op.IsLocalization W.op)
  have : Wo.IsCompatibleWithShift M := ⟨fun b => by
    ext X Y f
    exact MorphismProperty.IsCompatibleWithShift.iff W f.unop b⟩
  have := Functor.IsLeftDerivedFunctor.isRightKanExtension LF α W
  have : LFo.IsRightDerivedFunctor αo Wo := ⟨isLeftKanExtension_op LF α⟩
  let : LFo.CommShift M := Functor.IsRightDerivedFunctor.commShift LFo αo Wo M
  let := leftDerivedCommShift LF α W M
  constructor
  intro b
  ext X
  have h : ((LF.commShiftIso b).inv.app (L.obj X) ≫
        LF.map ((L.commShiftIso b).inv.app X)) ≫ α.app (X⟦b⟧) =
      (α.app X)⟦b⟧' ≫ (F.commShiftIso b).inv.app X :=
    congrArg Quiver.Hom.unop
      (Functor.IsRightDerivedFunctor.comp_map_commShiftIso_hom_app LFo αo Wo M b
        (Opposite.op X))
  dsimp
  rw [Functor.commShiftIso_comp_hom_app]
  rw [← cancel_epi (LF.map ((L.commShiftIso b).inv.app X)),
    ← cancel_epi ((LF.commShiftIso b).inv.app (L.obj X))]
  simp only [Category.assoc, ← LF.map_comp_assoc, Iso.inv_hom_id_app,
    LF.map_id, Category.id_comp]
  simpa only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Functor.comp_obj,
    Category.comp_id] using
    (h =≫ (F.commShiftIso b).hom.app X).symm

end Shift

/-! ### Projective covers of modules -/

variable {A : Type u} [CommRing A]

/-! ### The total left derived functor of extension of scalars -/

variable {B : Type u} [CommRing B]

/-- Extension of scalars along a ring homomorphism is an additive functor. -/
public instance additive_extendScalars (f : A →+* B) :
    (ModuleCat.extendScalars.{u, u, u} f).Additive :=
  (ModuleCat.extendRestrictScalarsAdj.{u, u, u} f).left_adjoint_additive

/-! ### An arbitrary derived base change -/

variable {baseChange : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B)}

/-! ### The cone of an approximation -/

/-! ### Preservation of pseudo-coherence -/

/-! ### Stacks 0650 at the canonical derived extension of scalars -/

open CochainComplex.DerivedExtensionScalars in
/-- Derived extension of scalars along `f : R →+* A` for a source ring, a target ring and a
module carrier in three independent universes. The exact universe lift raising the carrier above
both ring universes is performed inside the construction, so no size hypothesis is needed.

The derived categories of `R`-modules and of `A`-modules are taken at arbitrary models, given as
instance arguments; the intermediate derived category `DerivedCategory (ModuleCat.{max uA uR v} R)`
of the universe lift uses the standard model. -/
@[expose] public noncomputable def derivedExtensionScalars
    {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)
    [HasDerivedCategory.{wR} (ModuleCat.{v} R)]
    [HasDerivedCategory.{wA} (ModuleCat.{max uA uR v} A)] :
    DerivedCategory (ModuleCat.{v} R) ⥤
      DerivedCategory (ModuleCat.{max uA uR v} A) :=
  letI : HasDerivedCategory (ModuleCat.{max uA uR v} R) := HasDerivedCategory.standard _
  -- The universes of the lift are pinned: with the intermediate model a local instance, instance
  -- search would otherwise solve the lift's source universe against it and lift the wrong side.
  (ModuleCat.uliftFunctor.{max uA uR, v, uR} R).mapDerivedCategory ⋙
    (totalDerivedExtensionScalars.{uR, uA, v} f).functor

end StacksDraft.PseudoCoherence
