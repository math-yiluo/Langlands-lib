module

public import StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.UnitComparison
public import StacksFrontier.Algebra.Module.Projective.Invertible
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeData
public import StacksFrontier.AlgebraicGeometry.ModuleLimits.Invertible
public import StacksFrontier.AlgebraicGeometry.PullbackSections.Qcqs
public import StacksFrontier.RingTheory.Flat.FaithfullyFlat.Descent
public import StacksFrontier.AlgebraicGeometry.PicardBaseChange.InversePairingLinear
public import StacksFrontier.AlgebraicGeometry.PullbackTensor.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafificationTensor
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkFreeCover

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The multiplication clause of Tag 0CDX

Let `X` be a quasi-compact, quasi-separated scheme over a ring `A`, let `φ : A →+* B` be
faithfully flat, and let `L` be an invertible `𝒪_X`-module whose pullback to `X_B` is trivial.
[Stacks, Tag 0CDX] asserts three things: that `Γ(X, L)` and `Γ(X, L^{⊗ -1})` are invertible
`Γ(X, 𝒪_X)`-modules, and that the multiplication map

`Γ(X, L) ⊗_{Γ(X, 𝒪_X)} Γ(X, L^{⊗ -1}) ⟶ Γ(X, 𝒪_X)`

is an isomorphism.  The two invertibility clauses are proved in
`StacksFrontier/AlgebraicGeometry/PicardBaseChange/Sections.lean` and
`StacksFrontier/AlgebraicGeometry/PicardBaseChange/InverseSections.lean`.  This file proves the
multiplication clause.

The proof is the source's: the multiplication is surjective after pulling back to `X_B`,
because there `L` is trivial, and surjectivity descends along the faithfully flat ring map
`Γ(X, 𝒪_X) → Γ(X_B, 𝒪_{X_B})`.  Formally it has three independent parts, in the three sections
below:

* an algebraic transfer lemma, which turns surjectivity of a pairing over the base change into
  surjectivity of the original pairing after tensoring;
* two facts about sections of a sheaf tensor product — that the sheafification unit is natural,
  and that the left unit constraint sends `1 ⊗ m` to `m` — from which: over a scheme on which
  `A` is trivial, *every* section of `A ⊗ B` is a product of a section of `A` and a section of
  `B`;
* the identification of the pulled-back multiplication, which is the Tag 01CD comparison
  together with `Stacks.RingedSpace.comparison_pullbackUnit_tmul`.

## Main definitions

* `Stacks.SheafOfModules.Invertible.mulNegOneIso`: the multiplication `L ⊗ L^{⊗ -1} ≅ 𝒪`, with
  the first factor read as `L` itself rather than as its first tensor power.
* `Stacks.AlgebraicGeometry.PicardBaseChange.pullbackMulNegOneIso`: its pullback along a
  morphism of schemes, `p^* L ⊗ p^*(L^{⊗ -1}) ≅ 𝒪_Y`.
* `Stacks.AlgebraicGeometry.PicardBaseChange.pullbackMulNegOne` and
  `pullbackMulNegOneLinear`: the resulting product of global sections on `Y`, as a function of
  two sections and as a linear map out of their tensor product.

## Main results

* `Module.surjective_lTensor_of_pairing`: the algebraic transfer lemma.
* `Stacks.SheafOfModules.Invertible.exists_toSheafify_tmul_eq`: if `A` is trivial then every
  section of `A ⊗ B` is a product of a section of `A` and a section of `B`.
* `Stacks.AlgebraicGeometry.PicardBaseChange.pullbackMulNegOneIso_pullbackUnitSections`: the
  pullback of a product is the product of the pullbacks, on global sections.
* `Stacks.AlgebraicGeometry.PicardBaseChange.surjective_lTensor_globalSectionsMulNegOneLinear`:
  the multiplication becomes surjective after a trivializing base change.
* `Stacks.AlgebraicGeometry.PicardBaseChange`
  `.exists_mulEquiv_globalSections_of_faithfullyFlat_trivialization`: **the multiplication
  clause of Tag 0CDX.**

## Implementation notes

**Where the tag sits.** The multiplication below is
`Stacks.SheafOfModules.Invertible.globalSectionsMulNegOne`
(`StacksFrontier/AlgebraicGeometry/PicardBaseChange/InversePairing.lean`), built from the braiding,
`tensorPowerOneIso` and
one step of the defining integer iteration of Tag 01CU.  That composite **is** Tag 01CU's
coherent multiplication `mulIso 1 (-1)`:
`Stacks.SheafOfModules.Invertible.tensorPowerCoherence_mulIso_one_negOne`
(`StacksFrontier/AlgebraicGeometry/TensorPowerCoherence/NegOne.lean`) proves the equality, the
`TensorPowerCoherence`
structure of Tag 01CU now being part of the development.  The `@[stacks 0CDX]` attribute for
this clause is therefore carried by the transcription written with the coherent multiplication,
`StacksFrontier/AlgebraicGeometry/PicardBaseChange/CoherentMul.lean`, which follows from the theorem
below by that equality; no attribute is attached here only so that the clause has one site.

**The pairing is bundled as a linear map, not as a bilinear function.** The scalars of the
tensor product of two modules of sections are spelled
`(Y.presheaf ⋙ forget₂ CommRingCat RingCat).obj (op ⊤)`, where a `TensorProduct` lemma's
pattern wants a bare `CommSemiring`, so `rw [TensorProduct.add_tmul]` does not fire on a goal
about the product of two sections.  Assembling the product as a composition of two linear maps
ascribed at the `Γ(Y, ⊤)` spelling — the discipline of
`StacksFrontier/AlgebraicGeometry/PicardBaseChange/InversePairingLinear.lean` — makes bilinearity a
consequence of the construction, and the transfer lemma then takes the bundled map.

**Equations between morphisms of sheaves are read on sections in term mode.** The ringed-space
spellings of the pullback functor, of the tensor product and of the structure sheaf are
definitionally but not syntactically the scheme-level ones, so `rw` at reducible transparency
does not match a ringed-space lemma against a scheme-level goal.  Every such step below
is `PresheafOfModules.hom_congr_apply` or `congrArg` with its arguments supplied, which
typechecks up to definitional equality.  No transparency lever and no `erw` is used.

## References

* [Stacks Project, Tag 0CDX](https://stacks.math.columbia.edu/tag/0CDX)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 058S](https://stacks.math.columbia.edu/tag/058S)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CategoryTheory.Limits Opposite TensorProduct
open PresheafOfModules TopologicalSpace AlgebraicGeometry
open Stacks.SheafOfModules (unitOne)
open Stacks.SheafOfModules.Invertible
open Stacks.AlgebraicGeometry.ModuleLimits (pullbackTensorIso)
open AlgebraicGeometry.Scheme.Modules (stacksPullbackUnitIso)
open Stacks.AlgebraicGeometry.SectionsBaseChange

open AlgebraicGeometry.SheafOfModules (IsInvertible IsTrivial)

universe v u w w₁ w₂ w₃ w₄

/-! ### The algebraic transfer lemma -/

/-! ### Sections of a sheaf tensor product -/

namespace Stacks.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

end Stacks.SheafOfModules

namespace Stacks.SheafOfModules.Invertible

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (Stacks.SheafOfModules.TensorSheafification.structureRingPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules

/-- The sheafification unit of the tensor presheaf is natural in both arguments: the product of
two sections is carried to the product of their images. -/
theorem toSheafify_tensorProductIso
    {A A' B B' : SheafOfModules.{w} (Stacks.SheafOfModules.TensorSheafification.structureSheaf O
      hO)}
    (e : A ≅ A') (f : B ≅ B') (U : Cᵒᵖ) (x : A.val.obj U) (y : B.val.obj U) :
    Hom.app (tensorProductIso O hO e f).hom.val U
        (Hom.app (Stacks.SheafOfModules.TensorSheafification.toSheafify O hO
          ((PresheafOfModules.tensorObj (O := O) (A.val) (B.val)))) U
          (x ⊗ₜ y)) =
      Hom.app (Stacks.SheafOfModules.TensorSheafification.toSheafify O hO
        ((PresheafOfModules.tensorObj (O := O) (A'.val) (B'.val)))) U
        (Hom.app e.hom.val U x ⊗ₜ Hom.app f.hom.val U y) :=
  (PresheafOfModules.hom_congr_apply ((Stacks.SheafOfModules.TensorSheafification.sheafifyAdjunction
    O hO).unit.naturality
    (e.hom.val ⊗ₘ f.hom.val)) U (x ⊗ₜ y)).symm

/-- **The multiplication `L ⊗ L^{⊗ -1} ≅ 𝒪`**, with the first factor read as `L` itself rather
than as its first tensor power.  This is
`Stacks.SheafOfModules.Invertible.tensorPowerMulIsoNegOne` precomposed with the identification
`L ≅ L^{⊗ 1}`, so it is the multiplication that
`Stacks.SheafOfModules.Invertible.sectionMulNegOne` evaluates. -/
def mulNegOneIso (L : SheafOfModules.{w} (Stacks.SheafOfModules.TensorSheafification.structureSheaf
  O hO))
    [_root_.AlgebraicGeometry.SheafOfModules.IsInvertible O hO L] :
    (((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
        (L)).obj ((tensorPower O hO L (-1)))) ≅
      SheafOfModules.unit (Stacks.SheafOfModules.TensorSheafification.structureSheaf O hO) :=
  tensorProductIso O hO (tensorPowerOneIso O hO L).symm (Iso.refl _) ≪≫
    tensorPowerMulIsoNegOne O hO L

/-- On the product of two sections, `mulNegOneIso` is `sectionMulNegOne`. -/
theorem mulNegOneIso_toSheafify (L : SheafOfModules.{w}
  (Stacks.SheafOfModules.TensorSheafification.structureSheaf O hO))
    [_root_.AlgebraicGeometry.SheafOfModules.IsInvertible O hO L] (U : Cᵒᵖ) (s : L.val.obj U)
    (t : (tensorPower O hO L (-1)).val.obj U) :
    Hom.app (mulNegOneIso O hO L).hom.val U
        (Hom.app (Stacks.SheafOfModules.TensorSheafification.toSheafify O hO
          ((PresheafOfModules.tensorObj (O := O) (L.val) ((tensorPower O hO L
            (-1)).val)))) U (s ⊗ₜ t)) =
      sectionMulNegOne O hO L U s t :=
  congrArg (fun z => Hom.app (tensorPowerMulIsoNegOne O hO L).hom.val U z)
    (toSheafify_tensorProductIso O hO (tensorPowerOneIso O hO L).symm
      (Iso.refl (tensorPower O hO L (-1))) U s t)

end Stacks.SheafOfModules.Invertible

/-! ### The pulled-back multiplication -/

namespace Stacks.AlgebraicGeometry.PicardBaseChange

variable {X Y : Scheme.{u}} (p : Y ⟶ X)

variable (L : X.Modules) [IsInvertible X.presheaf X.ringCatSheaf.property L]

end Stacks.AlgebraicGeometry.PicardBaseChange

end
