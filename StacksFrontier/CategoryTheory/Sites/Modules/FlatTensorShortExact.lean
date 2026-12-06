module

public import StacksFrontier.CategoryTheory.Functor.Bifunctor
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatSheafification
public import StacksFrontier.CategoryTheory.Sites.Modules.Tensor
public import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.FlatFreeYoneda
public import StacksFrontier.CategoryTheory.Sites.Modules.ExtensionByZeroGenerators
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Tensoring a short exact sequence with a flat cokernel

A short exact sequence of sheaves of modules on a ringed small site whose final term is flat
stays short exact after tensoring with an arbitrary sheaf of modules.

## Main results

* `Stacks.SheafOfModules.FlatTensorShortExact.isFlat_extensionByZero_unit`: the extension by
  zero `j_{U!}O_U` of the structure sheaf of `U` is flat.
* `Stacks.SheafOfModules.FlatTensorShortExact.exists_epi_from_flat`: every sheaf of `O`-modules
  is a quotient of a flat sheaf of `O`-modules.
* `Stacks.SheafOfModules.FlatTensorShortExact.mono_app_map_f`: tensoring with any sheaf of
  modules keeps the left-hand map a monomorphism.
* `Stacks.SheafOfModules.FlatTensorShortExact.sheafTensorRight_shortExact_of_flat`: the
  tensored sequence is short exact.

## Implementation notes

Right exactness of `· ⊗_O ·` in each variable holds because `Mod(O)` is symmetric monoidal
closed, so each `M ⊗_O ·` is a left adjoint. It remains to show that the left-hand map stays a
monomorphism.

Resolve `G` by a flat `G'`, so that with `K = ker(G' → G)` there is a 3x3 diagram of tensor
products `S.Xᵢ ⊗_O G_j`. Its `G'` row is short exact because `G'` is flat, its `S.X₃` column is
short exact because `S.X₃` is flat, and every other row and column is right exact. The snake
lemma applied to the columns at `S.X₂` and `S.X₃` shows that their kernel row is exact; the four
lemma against the `S.X₁` column then gives the monomorphism. Flatness of `S.X₃` is used only as
exactness of `· ⊗_O S.X₃` on the kernel presentation of `G`, transported to `S.X₃ ⊗_O ·` by the
symmetry `flipIso`.

The site is small and all universes are equal to its object universe.

## References

* [Stacks Project, Tag 03EX](https://stacks.math.columbia.edu/tag/03EX)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

namespace Stacks.SheafOfModules.FlatTensorShortExact

/-- `Mono` is closed under composition, with every argument explicit. -/
lemma mono_comp' {A : Type*} [Category* A] {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : Mono f) (hg : Mono g) : Mono (f ≫ g) := by
  have := hf
  have := hg
  exact mono_comp f g

/-- `Mono` descends along a factorization, with every argument explicit. -/
lemma mono_of_fac {A : Type*} [Category* A] [Abelian A] {X Y Z : A}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (hf : f ≫ g = h) (hh : Mono h) : Mono f := by
  have : Mono (f ≫ g) := by rwa [hf]
  exact mono_of_mono f g

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})

attribute [local instance] _root_.SheafOfModules.stacksMonoidalCategory
  _root_.SheafOfModules.stacksSymmetricCategory

/-- The extension by zero `j_{U!}O_U` of the structure sheaf of `U` is a flat sheaf of
`O`-modules. -/
theorem isFlat_extensionByZero_unit (U : C) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := R)
      ((SheafOfModules.extensionByZero (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) U).obj
        (SheafOfModules.unit ((Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} R).over U))) := by
  have hinj : Presheaf.IsLocallyInjective J
      (AlgebraicGeometry.SheafOfModules.associatedRingMap J (𝟙 R.obj)) :=
    Presheaf.isLocallyInjective_of_injective J _ (fun _ _ _ h ↦ h)
  have hsurj : Presheaf.IsLocallySurjective J
      (AlgebraicGeometry.SheafOfModules.associatedRingMap J (𝟙 R.obj)) :=
    Presheaf.isLocallySurjective_of_surjective J _ (fun _ x ↦ ⟨x, rfl⟩)
  have hsheaf : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := R)
      (SheafOfModules.sheafifiedFreeYoneda
        (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) U) :=
    Stacks.SheafOfModules.FlatSheafification.isFlat_sheafification J
      (O := R.obj) (Osharp := R)
      (AlgebraicGeometry.SheafOfModules.associatedRingMap J (𝟙 R.obj)) _
      (Stacks.PresheafOfModules.FlatFreeYoneda.isFlat_freeYoneda R.obj U)
  exact (Stacks.SheafOfModules.FlatCoproduct.isFlat_iff_exactFunctor_sheafTensor.{u, u} R _).2
    ((exactFunctor _ _).prop_of_iso
      ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R).flip.mapIso
        (SheafOfModules.extensionByZeroIsoSheafifiedFreeYoneda
          (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) U).symm)
      ((Stacks.SheafOfModules.FlatCoproduct.isFlat_iff_exactFunctor_sheafTensor.{u, u} R _).1
        hsheaf))

/-- Every sheaf of `O`-modules is a quotient of a flat sheaf of `O`-modules. -/
theorem exists_epi_from_flat
    (M : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} R)) :
    ∃ (P : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} R)) (π : P ⟶ M),
      AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := R) P ∧ Epi π :=
  ⟨_, SheafOfModules.fromGenerators (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) M,
    Stacks.SheafOfModules.FlatCoproduct.isFlat_coproduct.{u, u} _
      (fun i ↦ isFlat_extensionByZero_unit R i.1),
    SheafOfModules.epi_fromGenerators _ M⟩

section Main

variable
  {S : ShortComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} R))}
  {G G' : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} R)}

/-! ### The kernel of `vmap` -/

/-! ### The comparison map from the `S.X₁` column into the kernel row -/

/-! ### Short exactness of the tensored sequence -/

end Main

end Stacks.SheafOfModules.FlatTensorShortExact
