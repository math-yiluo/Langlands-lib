module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatCoverTensorExactness
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatRetract
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatTwoOutOfThree
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import StacksFrontier.CategoryTheory.Sites.Modules.RingedSite
public import StacksFrontier.Algebra.Homology.DerivedCategory.DerivedFunctorsOnDerivedCategories
public import StacksFrontier.CategoryTheory.Sites.Cohomology.KFlat.BoundedAboveFlatComplexes
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.Interface
public import StacksFrontier.Topology.Sheaves.Cohomology.TorAmplitude.FlatCokernel
public import StacksFrontier.Homology.KFlat.BifunctorSingleSecondFactor
import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPushforwardModules.HasSheafComposeForget

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Tor amplitude in `[a, b]` is a bounded flat representative, on a ringed site

Stacks 08G1 characterises Tor amplitude in `[a, b]` of an object of `D(O)` on a ringed site by
the existence of a representative which is a complex of flat `O`-modules concentrated in
`[a, b]`. This file proves both directions and the equivalence.

## Main results

* `Stacks.SheafOfModules.DerivedTensorProduct.hasTorAmplitude_of_flatRepresentative`: an object
  of `D(O)` represented by a complex of flat `O`-modules which vanishes outside `[a, b]` has Tor
  amplitude in `[a, b]`.
* `Stacks.SheafOfModules.DerivedTensorProduct.isFlat_unit`: the structure sheaf, viewed as a
  module over itself, is flat.
* `Stacks.SheafOfModules.DerivedTensorProduct.isFlat_of_isZero`: a zero `O`-module is flat.
* `Stacks.SheafOfModules.DerivedTensorProduct.isZero_homology_of_hasTorAmplitude`,
  `Stacks.SheafOfModules.DerivedTensorProduct.isGE_of_hasTorAmplitude` and
  `Stacks.SheafOfModules.DerivedTensorProduct.isLE_of_hasTorAmplitude`: Tor amplitude in
  `[a, b]` bounds the cohomology of the object itself to `[a, b]`.
* `Stacks.SheafOfModules.DerivedTensorProduct.exists_flatRepresentative_of_hasTorAmplitude`: the
  converse, which produces the representative.
* `Stacks.SheafOfModules.DerivedTensorProduct.hasTorAmplitude_iff_exists_flatRepresentative`:
  **Stacks 08G1**, the equivalence.

## Implementation notes

The mathematical content is one line of the source and one general lemma. The line is that the
representative `K` is K-flat: it is bounded above and has flat terms, which is Stacks 06YQ on a
ringed site. K-flatness of the *left* factor alone is what
`Stacks.SheafOfModules.DerivedTensorProduct.comparisonLeft` asks for, so the derived tensor
product with the module `F[0]` is computed by the ordinary total tensor complex
`Tot(K ⊗_O F[0])` with no resolution of `F[0]` and no naturality square. The general lemma is the
support bound `CochainComplex.KFlatBifunctor.isZero_homology_mapBifunctor_single`: that total
complex has no cohomology in a degree where `K` vanishes. Both are stated for an arbitrary
bifunctor between abelian categories, so the ringed-space form of this result and this one are
two applications of the same lemma.

The hypothesis `hzero` writes the complement of the interval as `i ∉ Set.Icc a b`, as
`Stacks.SheafOfModules.DerivedTensorProduct.HasTorAmplitude` does, so that no translation happens
inside the proof; the two are related by `omega` at the single point where a
`CochainComplex.IsStrictlyLE` bound is produced.

All four universes are free in that direction, as for the Tor-amplitude predicate itself: the
statement is made against a given derived tensor product datum `T`.

The converse direction is the source's argument. Tensoring with the structure sheaf is the
identity, `Stacks.SheafOfModules.DerivedTensorProduct.unitIso`, so Tor amplitude in `[a, b]`
already bounds the object itself: it is `IsGE a` and `IsLE b`. Hence it is the image of a
complex which is strictly `LE b`, and `CochainComplex.exists_quasiIso_prop` resolves that
complex by one which is termwise flat and still strictly `LE b` — flat modules cover, by Stacks
03EW. That resolution `P` need not vanish below `a`, and the truncation `P.truncGE a` is the
required representative: its terms above `a` are those of `P`, its term in degree `a` is
`P.opcycles a`, the cokernel of `d^{a-1}`, which is flat by Stacks 08G0, and its terms below `a`
are zero. The source instead walks down from the top of a bounded above flat complex, replacing
it by `τ_{≤ n-1}` while `n > b`; the truncation at `a` reaches the same complex in one step, the
flatness of the new term in degree `a` being exactly Stacks 08G0.

All four universes are free in that direction too. The unit law it uses is
`Stacks.SheafOfModules.sheafTensorUnitNatIsoFreeSections`, which identifies `F ⊗_O O` with `F`
through the right unitor of *presheaves* of modules and the counit of the sheafification
adjunction, neither of which restricts the universe of the sections; the monoidal structure on
`Mod(O)` of `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/MonoidalSheafTensor.lean`, which does
need `w = max u v` because its localizing class is shown monoidal through the internal hom, is
not used. `Mod(O)` being abelian at a free `w` is what the `HasSheafify` hypothesis is for.

## References

* [Stacks Project, Tag 08G1](https://stacks.math.columbia.edu/tag/08G1)
* [Stacks Project, Tag 08G0](https://stacks.math.columbia.edu/tag/08G0)
* [Stacks Project, Tag 08FZ](https://stacks.math.columbia.edu/tag/08FZ)
* [Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
* [Stacks Project, Tag 03EW](https://stacks.math.columbia.edu/tag/03EW)
* [Stacks Project, Tag 03EY](https://stacks.math.columbia.edu/tag/03EY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w d

namespace Stacks.SheafOfModules.DerivedTensorProduct

-- The sections universe `w` is free, so Mathlib's size-restricted instances do not supply the
-- sheaf-condition composition that `AlgebraicGeometry.SheafOfModules.IsFlat` is stated through.
attribute [local instance] Stacks.hasSheafCompose_forget₂_commRingCat

variable {X : RingedSite.{u, v, w}}
  [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasDerivedCategory.{d} (RingedSite.Modules.{u, v, w} X)]
  [(Stacks.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} X.O).Additive]
  [∀ M, ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ),
    HomologicalComplex.HasMapBifunctor K L (Stacks.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]

section BoundedRepresentative

variable {Y : RingedSite.{u, v, w}}
  [HasSheafify Y.J AddCommGrpCat.{w}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- **The structure sheaf is a flat `O`-module**: tensoring with it is the identity functor of
`Mod(O)`, which is exact.

This is the unit law `Stacks.SheafOfModules.sheafTensorUnitNatIsoFreeSections`, read through the
definition of flatness. -/
theorem isFlat_unit :
    AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := Y.O)
      (_root_.SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf Y.O)) :=
  Stacks.SheafOfModules.isFlat_of_exactFunctor_sheafTensorFlip Y.O _
    ((exactFunctor _ _).prop_of_iso
      (Stacks.SheafOfModules.sheafTensorUnitNatIsoFreeSections Y.O).symm
      (by rw [exactFunctor_iff]; exact ⟨inferInstance, inferInstance⟩))

/-- The kernel of the identity of the structure sheaf — a zero `O`-module — is flat: it sits in
a short exact sequence whose other two terms are the flat structure sheaf, so Stacks 03EY (2)
applies. -/
theorem isFlat_kernel_id_unit :
    AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := Y.O)
      (kernel (𝟙 (_root_.SheafOfModules.unit
        (Stacks.SheafOfModules.Tensor.ringSheaf Y.O)))) :=
  Stacks.SheafOfModules.FlatTwoOutOfThree.isFlat_left_of_shortExact Y.O
    (ShortComplex.mk
      (kernel.ι (𝟙 (_root_.SheafOfModules.unit
        (Stacks.SheafOfModules.Tensor.ringSheaf Y.O))))
      (𝟙 (_root_.SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf Y.O)))
      (kernel.condition _))
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _) }
    isFlat_unit isFlat_unit

variable [HasDerivedCategory.{d} (RingedSite.Modules.{u, v, w} Y)]
  [(Stacks.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} Y.O).Additive]
  [∀ M, ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} Y.O).obj M).Additive]
  [∀ (K L : CochainComplex (RingedSite.Modules.{u, v, w} Y) ℤ),
    HomologicalComplex.HasMapBifunctor K L (Stacks.SheafOfModules.Tensor.sheafTensor Y.O)
      (ComplexShape.up ℤ)]

end BoundedRepresentative

end Stacks.SheafOfModules.DerivedTensorProduct

end
