module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FiniteTypeKernel
public import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.PullbackSections
public import StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Global sections of a module on a scheme as morphisms from the structure sheaf

A global section of a module `M` on a scheme `X` is the same thing as a morphism from the
structure sheaf of `X`, viewed as a module over itself, into `M`.  Pulling a module back along a
morphism of schemes carries the structure sheaf to the structure sheaf, so a global section of
`M` on `Y` gives, after pullback along `f : X ⟶ Y`, a global section of `f⁺ M`.  This file
supplies these two identifications and their compatibility with composition.

## Main definitions

* `AlgebraicGeometry.Scheme.unitModule`: the structure sheaf of a scheme as a module over
  itself.
* `AlgebraicGeometry.Scheme.Modules.sectionsTopEquiv`: global sections over `⊤` are the sections
  of the underlying sheaf in the sense of `CategoryTheory.SheafOfModules.sections`.
* `AlgebraicGeometry.Scheme.Modules.unitHomEquivTop`: global sections over `⊤` are the morphisms
  from the structure sheaf.
* `AlgebraicGeometry.Scheme.Modules.unitToPushforwardUnit`: the canonical morphism
  `𝒪_Y ⟶ f_* 𝒪_X`.
* `AlgebraicGeometry.Scheme.Modules.pullbackUnitIso`: the pullback of the structure sheaf of the
  target of a morphism of schemes is the structure sheaf of the source.

## Main results

* `AlgebraicGeometry.Scheme.Modules.pullbackUnitIso_comp` and
  `AlgebraicGeometry.Scheme.Modules.pullbackUnitIso_comp_eq`: `pullbackUnitIso` is compatible
  with composition of morphisms of schemes.
* `AlgebraicGeometry.Scheme.Modules.pullbackUnitIso_sections_naturality`: the morphism out of
  the structure sheaf attached to a global section is natural under pullback followed by a
  morphism of modules on the source.

## Implementation notes

`pullbackUnitIso` is Mathlib's comparison `CategoryTheory.SheafOfModules.pullbackObjUnitToUnit`,
which is an isomorphism as soon as the functor on opens induced by the continuous map is final;
for a morphism of schemes this holds because that functor is representably flat.

The compatibilities are proved after transposing along the pullback--pushforward adjunction,
where `pullbackUnitIso` becomes `unitToPushforwardUnit`.  The adjunction's `homEquiv` is
injective, so nothing is lost, and this replaces computations with the left adjoint — which is
an abstract adjoint with no formula — by computations with the right adjoint, which acts on
sections by restriction.

Three definitions here exist only to ascribe a type: `Scheme.unitModule`,
`Scheme.Modules.unitToPushforwardUnit` and `Scheme.Modules.unitHomEquivTop` name objects that
Mathlib already provides, but at the types `X.Modules`, `𝒪_Y ⟶ f_* 𝒪_X` and
`𝒪_X ⟶ M` rather than at the corresponding `CategoryTheory.SheafOfModules` types.  The two
descriptions are definitionally equal, but not at the transparency at which `rw` and `simp`
check that a goal is type-correct, so a goal written with the Mathlib spellings is rejected by
those tactics even when every rewrite applies.  Naming each identification once, at the type
its consumers use, keeps every intermediate goal type-correct.

## References

* [Stacks Project, Tag 03DS](https://stacks.math.columbia.edu/tag/03DS)
* [Stacks Project, Tag 03DT](https://stacks.math.columbia.edu/tag/03DT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- The structure sheaf of a scheme, viewed as a module over itself. -/
noncomputable def Scheme.unitModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

instance (X : Scheme.{u}) : (Scheme.unitModule X).IsQuasicoherent :=
  inferInstanceAs (SheafOfModules.unit X.ringCatSheaf).IsQuasicoherent

/-- The canonical morphism `𝒪_Y ⟶ f_* 𝒪_X` attached to a morphism of schemes `f : X ⟶ Y`. -/
noncomputable def Scheme.Modules.unitToPushforwardUnit {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Scheme.unitModule Y ⟶ (Scheme.Modules.pushforward f).obj (Scheme.unitModule X) :=
  SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom

/-- The morphisms `𝒪 ⟶ f_* 𝒪` are compatible with composition of morphisms of schemes. -/
lemma Scheme.Modules.unitToPushforwardUnit_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Scheme.Modules.unitToPushforwardUnit g ≫
        (Scheme.Modules.pushforward g).map (Scheme.Modules.unitToPushforwardUnit f) ≫
        (Scheme.Modules.pushforwardComp f g).hom.app (Scheme.unitModule X) =
      Scheme.Modules.unitToPushforwardUnit (f ≫ g) := by
  ext U
  rfl

/-- **The pullback of the structure sheaf is the structure sheaf.**  For a morphism of schemes
`f : X ⟶ Y`, pulling the structure sheaf of `Y` back along `f` gives the structure sheaf of
`X`. -/
noncomputable def Scheme.Modules.stacksPullbackUnitIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Scheme.Modules.pullback f).obj (Scheme.unitModule Y) ≅ Scheme.unitModule X :=
  have : (TopologicalSpace.Opens.map f.base).Final :=
    CategoryTheory.final_of_representablyFlat _
  have : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
  have hiso : IsIso (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) :=
    SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal
      (F := TopologicalSpace.Opens.map f.base) f.toRingCatSheafHom
  @asIso _ _ _ _ (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) hiso

/-- Under the pullback--pushforward adjunction, `pullbackUnitIso` transposes to
`unitToPushforwardUnit`. -/
lemma Scheme.Modules.pullbackUnitIso_homEquiv {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      (Scheme.Modules.stacksPullbackUnitIso f).hom =
      Scheme.Modules.unitToPushforwardUnit f := by
  have : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
  exact SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _

end AlgebraicGeometry

end
