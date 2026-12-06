module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleCompare
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequence
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalInduced
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorComparisonIso
public import StacksFrontier.AlgebraicGeometry.Ample.AmpleCriteria
public import StacksFrontier.AlgebraicGeometry.InvertiblePullback.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectionFormulaMap.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorProductRightExact
import StacksFrontier.AlgebraicGeometry.ProjectionFormula.Basic
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The twisted exact sequence of a regular section

Let `L` be an invertible module on a scheme `X`, let `s` be a regular global section of `L`
([Stacks, Tag 01WY]) and let `i : Z(s) ⟶ X` be the inclusion of its zero scheme
([Stacks, Tag 02OQ]). For an invertible module `M` on `X`, tensoring the sequence of
[Stacks, Tag 0C6K] with `M` gives the short exact sequence

`0 ⟶ M ⟶ M ⊗ L ⟶ i_* i^* (M ⊗ L) ⟶ 0`,

whose first map is multiplication by `s` in the second factor and whose second map is the unit
of the pullback–pushforward adjunction. This is the twisted form of
`AlgebraicGeometry.shortExact_zeroScheme_of_isRegularSection`, and it is what computes the
cohomology of a twist by an effective Cartier divisor.

## Main results

* `AlgebraicGeometry.shortExact_zeroScheme_twist_of_isRegularSection`: **the twisted sequence
  is short exact**, in the shape of the untwisted statement.
* `AlgebraicGeometry.exists_cokernelIso_unit_zeroScheme_twist`: the unit realizes
  `i_* i^* (M ⊗ L)` as the cokernel of multiplication by `s`, compatibly with the cokernel
  projection. No regularity hypothesis is needed for this.
* `AlgebraicGeometry.tensorSection_comp_unit_zeroScheme_eq_zero`: the composite of the two maps
  of the twisted sequence vanishes.
* `AlgebraicGeometry.isEquivalence_tensorLeft`: tensoring by an invertible module is an
  equivalence, [Stacks, Tag 01CS] for the tensor product sheaf on a scheme.
* `AlgebraicGeometry.pullback_whiskerLeft_eq_zero`: pullback kills a morphism tensored with an
  invertible module as soon as it kills the morphism.
* `AlgebraicGeometry.pullback_eq_zero_of_comp_unit_eq_zero` and
  `AlgebraicGeometry.comp_unit_eq_zero_of_pullback_eq_zero`: for a closed immersion `i`, a
  morphism is killed by `i^*` exactly when its composite with the unit of `i^* ⊣ i_*` vanishes.
* `AlgebraicGeometry.essImage_tensor_pushforward`: a direct image along a morphism of schemes
  stays a direct image after tensoring with an invertible module.

The same three statements hold with the invertibility of `M` dropped — `M` an arbitrary
`𝒪_X`-module and only `L` invertible — which is the form [Stacks, Tag 08A0] needs, its `M` being
`ℱ(-1)` for a coherent `ℱ`:

* `AlgebraicGeometry.tensorSection_comp_unit_zeroScheme_eq_zero'`,
  `AlgebraicGeometry.isIso_unit_app_cokernel_tensorSection'` and
  `AlgebraicGeometry.exists_cokernelIso_unit_zeroScheme_twist'`;
* `AlgebraicGeometry.pullback_whiskerLeft_eq_zero'` and
  `AlgebraicGeometry.essImage_tensor_pushforward'`, the two inputs in their general form;
* `AlgebraicGeometry.preservesZeroMorphisms_tensorLeft` and
  `AlgebraicGeometry.preservesFiniteColimits_tensorLeft`: **tensoring by an arbitrary module is
  right exact**, [Stacks, Tag 05NB] for the tensor product sheaf on a scheme.

## Implementation notes

**The shape of the argument.** The twisted sequence is *not* obtained by transporting the
untwisted short exact sequence through the equivalence `M ⊗ -`: that would produce
`M ⊗ i_* i^* L` as its third term, and identifying that term with `i_* i^* (M ⊗ L)`
*compatibly with the unit* is extra work. Instead the cokernel criterion
`AlgebraicGeometry.exists_cokernelIso_of_isIso_unit_app` is applied directly to the twisted
map, and it produces the comparison with `i_* i^* (M ⊗ L)` together with its compatibility with
the unit. That criterion asks for two things, and the equivalence `M ⊗ -` is used for both:

* the composite of the twisted map with the unit vanishes. Equivalently, by the adjunction, the
  twisted map is killed by `i^*`; and by [Stacks, Tag 01CD], which is unconditional here
  (`Stacks.RingedSpace.comparisonNatTrans_app_isIso`), `i^*(M ⊗ -)` is `i^*M ⊗ i^*(-)`, while
  tensoring by the invertible `i^*M` ([Stacks, Tag 0B8L]) is an equivalence and hence additive.
  So the twisted map is killed because the untwisted one is.
* the unit is an isomorphism at the cokernel of the twisted map. That cokernel is
  `M ⊗ i_* i^* L`, because `M ⊗ -` is an equivalence and the untwisted cokernel is `i_* i^* L`
  ([Stacks, Tag 0C6K]); and `M ⊗ i_* i^* L` is a direct image along `i` by the projection
  formula for an invertible factor (`Stacks.ProjectionFormula.projectionFormulaIso`,
  [Stacks, Tag 0FZE] in that case), so the essential-image half of [Stacks, Tag 08KS] applies.
  Only an isomorphism of *objects* is needed here, which is why the projection formula is used
  with no compatibility clause.

**Where invertibility of `M` is actually used, and what replaces it.** Only two consequences of
the equivalence `M ⊗ -` enter: that it sends the zero morphism to the zero morphism, and that it
carries the untwisted cokernel to the twisted one. Both are consequences of right exactness of
`M ⊗ -`, which holds for an arbitrary `M` by [Stacks, Tag 05NB]
(`Stacks.SheafOfModules.TensorLocalProperties.preservesColimits_tensorSheafRight`, whose
endofunctor is the monoidal `MonoidalCategory.tensorLeft` of this file on the nose). The third
use, the projection formula, is replaced by
`Stacks.AffineProjectionFormula.closedImmersionProjectionFormulaIso`, which is general in both
module arguments at the cost of requiring `i` to be a closed immersion — which the inclusion of a
zero scheme is. Invertibility of `L` is *not* removable: it is what makes the untwisted sequence
of [Stacks, Tag 0C6K] exist.

**Which monoidal structure.** `Stacks.SheafOfModules.sheafTensorMonoidal`, whose
tensor product is the tensor product sheaf of [Stacks, Tag 01CA] on the nose: its data are those
of `Stacks.SheafOfModules.sheafTensorStruct`, so that `A ⊗ B` is computed by
`Stacks.SheafOfModules.Tensor.sheafTensor`, `M ◁ g` is `Stacks.SheafOfModules.sheafifyWhiskerLeft`
and `ρ_ M` is `Stacks.SheafOfModules.Invertible.tensorProductRightUnitor`, all by `rfl`. It is
also the tensor product that the pullback comparison of Tag 01CD and the projection formula are
stated for, so no comparison of tensor products intervenes below. The structure has the sheaf of
rings and its sheaf condition as explicit arguments, so `attribute [local instance]` does not fire
on it; it is re-exported here at a scheme as the local instance
`AlgebraicGeometry.schemeModulesMonoidal`, as `Stacks.Divisors.schemeModulesMonoidal` does for
the canonical section pairing.

**Spelling.** The scheme-level `AlgebraicGeometry.Scheme.Modules.pushforward` and the
ringed-space-level `Stacks.RingedSpace.pushforwardFunctor` the projection formula and Tag 01CD
are stated for are equal by `rfl`, as are the two pullbacks and the two tensor products — but
not *syntactically*, so `rw` cannot cross between them. Every step that does so is a `have`
whose type is written in the scheme-level spelling and whose proof is the ringed-space-level
lemma, which only has to be checked up to definitional equality. No transparency option is
involved.

**Why the tensor equivalence is applied as a term.**
`AlgebraicGeometry.SheafOfModules.tensorLeftFunctor_isEquivalence` is an instance, but instance
search does not find it at a scheme, because the sheaf-condition argument of the tensor functor
then has to be unified under the `AlgebraicGeometry.Scheme.ringCatSheaf` spelling. It is
therefore applied as a term, once, in `AlgebraicGeometry.isEquivalence_tensorLeft`.

## References

* [Stacks Project, Tag 0C6K](https://stacks.math.columbia.edu/tag/0C6K)
* [Stacks Project, Tag 02OQ](https://stacks.math.columbia.edu/tag/02OQ)
* [Stacks Project, Tag 01WY](https://stacks.math.columbia.edu/tag/01WY)
* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
* [Stacks Project, Tag 0FZE](https://stacks.math.columbia.edu/tag/0FZE)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open TopologicalSpace

universe u

namespace AlgebraicGeometry

open Stacks.SheafOfModules (sheafTensorMonoidal sheafTensorSymmetric)

/-- The tensor product sheaf of [Stacks, Tag 01CA] as a monoidal structure on the
`𝒪_X`-modules of a scheme. -/
local instance schemeModulesMonoidal (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- The symmetry of [Stacks, Tag 01CU] on the `𝒪_X`-modules of a scheme. -/
local instance schemeModulesSymmetric (X : Scheme.{u}) : SymmetricCategory X.Modules :=
  sheafTensorSymmetric X.sheaf.obj X.ringCatSheaf.property

/-- A morphism that is an isomorphism is a monomorphism. The hypothesis is an argument rather
than an instance, so that it can be supplied up to definitional equality. -/
private theorem mono_of_isIso' {C : Type*} [Category C] {A B : C} (f : A ⟶ B) (hf : IsIso f) :
    Mono f := by
  have := hf
  infer_instance

/-- Pullback kills `M ◁ g` when it kills `g`, as soon as tensoring by `h^* M` preserves zero
morphisms. -/
private theorem pullback_whiskerLeft_eq_zero_of_preservesZeroMorphisms {X Z : Scheme.{u}}
    (h : Z ⟶ X) (M : X.Modules)
    [(tensorLeft ((Scheme.Modules.pullback h).obj M)).PreservesZeroMorphisms]
    {A B : X.Modules} (g : A ⟶ B) (hg : (Scheme.Modules.pullback h).map g = 0) :
    (Scheme.Modules.pullback h).map (M ◁ g) = 0 := by
  have hzero : ((Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨Z.toRingedSpace.presheaf, Z.toRingedSpace.IsSheaf⟩))).map
      (((Scheme.Modules.pullback h).map (𝟙 M), (Scheme.Modules.pullback h).map g) :
        ((Scheme.Modules.pullback h).obj M, (Scheme.Modules.pullback h).obj A) ⟶
          ((Scheme.Modules.pullback h).obj M, (Scheme.Modules.pullback h).obj B)) = 0 := by
    rw [hg, CategoryTheory.Functor.map_id]
    exact (Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map _ _ _).trans
      (CategoryTheory.Functor.map_zero (tensorLeft ((Scheme.Modules.pullback h).obj M))
        ((Scheme.Modules.pullback h).obj A) ((Scheme.Modules.pullback h).obj B))
  have hwhisker : ((Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩))).map
        (((𝟙 M, g)) : ((M, A) : X.Modules × X.Modules) ⟶ ((M, B) : X.Modules × X.Modules)) =
      M ◁ g :=
    Stacks.SheafOfModules.Tensor.sheafTensor_uncurry_map _ (𝟙 M) g
  have hnat : (Scheme.Modules.pullback h).map (M ◁ g) ≫
        (Stacks.RingedSpace.comparisonNatTrans h.toLRSHom.toShHom).app
          ((M, B) : X.Modules × X.Modules) =
      (Stacks.RingedSpace.comparisonNatTrans h.toLRSHom.toShHom).app
          ((M, A) : X.Modules × X.Modules) ≫
        ((Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor
          ⟨Z.toRingedSpace.presheaf, Z.toRingedSpace.IsSheaf⟩))).map
          (((Scheme.Modules.pullback h).map (𝟙 M), (Scheme.Modules.pullback h).map g) :
            ((Scheme.Modules.pullback h).obj M, (Scheme.Modules.pullback h).obj A) ⟶
              ((Scheme.Modules.pullback h).obj M, (Scheme.Modules.pullback h).obj B)) := by
    rw [← hwhisker]
    exact (Stacks.RingedSpace.comparisonNatTrans h.toLRSHom.toShHom).naturality
      (X := ((M, A) : X.Modules × X.Modules)) (Y := ((M, B) : X.Modules × X.Modules)) (𝟙 M, g)
  have hiso : IsIso ((Stacks.RingedSpace.comparisonNatTrans h.toLRSHom.toShHom).app
      ((M, B) : X.Modules × X.Modules)) :=
    Stacks.RingedSpace.comparisonNatTrans_app_isIso h.toLRSHom.toShHom
      ((M, B) : X.Modules × X.Modules)
  exact (mono_of_isIso' _ hiso).right_cancellation _ _
    ((hnat.trans (((congrArg (fun k =>
      (Stacks.RingedSpace.comparisonNatTrans h.toLRSHom.toShHom).app
        ((M, A) : X.Modules × X.Modules) ≫ k) hzero).trans comp_zero))).trans zero_comp.symm)

/-- **A morphism killed by the unit of `i^* ⊣ i_*` is killed by `i^*`**, for `i` a closed
immersion: the unit is an epimorphism and `i_*` is faithful ([Stacks, Tag 08KS]). -/
theorem pullback_eq_zero_of_comp_unit_eq_zero {X Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] {A B : X.Modules} (g : A ⟶ B)
    (hg : g ≫ (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app B = 0) :
    (Scheme.Modules.pullback i).map g = 0 := by
  have hnat : (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app A ≫
      (Scheme.Modules.pushforward i).map ((Scheme.Modules.pullback i).map g) =
      g ≫ (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app B :=
    Adjunction.unit_naturality _ g
  have h1 : (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app A ≫
      (Scheme.Modules.pushforward i).map ((Scheme.Modules.pullback i).map g) =
      (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app A ≫ 0 := by
    rw [hnat, hg, comp_zero]
  have := Stacks.ClosedImmersion.epi_unit_app i A
  have := Stacks.ClosedImmersion.faithful_pushforward i
  exact ((Scheme.Modules.pushforward i).map_eq_zero_iff).mp ((cancel_epi _).mp h1)

/-- **A morphism killed by `i^*` is killed by the unit of `i^* ⊣ i_*`**: the composite with the
unit is the adjoint transpose of `i^*` of the morphism. -/
theorem comp_unit_eq_zero_of_pullback_eq_zero {X Z : Scheme.{u}} (i : Z ⟶ X) {A B : X.Modules}
    (g : A ⟶ B) (hg : (Scheme.Modules.pullback i).map g = 0) :
    g ≫ (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app B = 0 := by
  have hnat : g ≫ (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app B =
      (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app A ≫
        (Scheme.Modules.pushforward i).map ((Scheme.Modules.pullback i).map g) :=
    (Adjunction.unit_naturality _ g).symm
  rw [hnat, hg, CategoryTheory.Functor.map_zero, comp_zero]

/-! ### The twisted sequence for an arbitrary module factor -/

/-- **Tensoring by an arbitrary `𝒪_X`-module preserves zero morphisms.** No invertibility is
needed: the tensor product sheaf is the sheafification of the objectwise tensor product, which
is additive in each variable. -/
theorem preservesZeroMorphisms_tensorLeft (X : Scheme.{u}) (M : X.Modules) :
    (tensorLeft M).PreservesZeroMorphisms :=
  Stacks.SheafOfModules.TensorLocalProperties.preservesZeroMorphisms_tensorSheafRight
    (Opens.grothendieckTopology X) X.sheaf M

/-- **Tensoring by an arbitrary `𝒪_X`-module is right exact**, that is, preserves finite
colimits. This is [Stacks, Tag 05NB] for the tensor product sheaf of [Stacks, Tag 01CA] on a
scheme, and it is what replaces the equivalence `M ⊗ -` when `M` is not invertible. -/
theorem preservesFiniteColimits_tensorLeft (X : Scheme.{u}) (M : X.Modules) :
    PreservesFiniteColimits (tensorLeft M) := by
  have h : PreservesColimitsOfSize.{u, u} (tensorLeft M) :=
    Stacks.SheafOfModules.TensorLocalProperties.preservesColimits_tensorSheafRight
      (Opens.grothendieckTopology X) X.sheaf M
  have h0 : PreservesColimitsOfSize.{0, 0} (tensorLeft M) :=
    preservesColimitsOfSize_shrink.{0, u, 0, u} _
  exact PreservesColimitsOfSize.preservesFiniteColimits _

/-- **Tensoring with an arbitrary module preserves vanishing under pullback.** If `h^* g = 0`
then `h^*(M ⊗ g) = 0`: the comparison `h^*(M ⊗ -) ≅ h^*M ⊗ h^*(-)` of [Stacks, Tag 01CD] is
natural and an isomorphism unconditionally, and `h^*M ⊗ -` kills the zero morphism. This is
`AlgebraicGeometry.pullback_whiskerLeft_eq_zero` with the invertibility of `M` dropped. -/
theorem pullback_whiskerLeft_eq_zero' {X Z : Scheme.{u}} (h : Z ⟶ X) (M : X.Modules)
    {A B : X.Modules} (g : A ⟶ B) (hg : (Scheme.Modules.pullback h).map g = 0) :
    (Scheme.Modules.pullback h).map (M ◁ g) = 0 := by
  have := preservesZeroMorphisms_tensorLeft Z ((Scheme.Modules.pullback h).obj M)
  exact pullback_whiskerLeft_eq_zero_of_preservesZeroMorphisms h M g hg

/-- **A direct image along a closed immersion tensored with an arbitrary module is again a
direct image.** This is the projection formula [Stacks, Tag 0FZE] at a closed immersion, which
needs neither quasi-coherence nor invertibility of either factor, preceded by the symmetry of
the tensor product. -/
theorem essImage_tensor_pushforward' {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (N : Z.Modules) (M : X.Modules) :
    (Scheme.Modules.pushforward i).essImage (M ⊗ (Scheme.Modules.pushforward i).obj N) := by
  have pf : ((Scheme.Modules.pushforward i).obj N ⊗ M) ≅
      (Scheme.Modules.pushforward i).obj (N ⊗ (Scheme.Modules.pullback i).obj M) :=
    Stacks.AffineProjectionFormula.closedImmersionProjectionFormulaIso i N M
  exact ⟨_, ⟨(β_ M ((Scheme.Modules.pushforward i).obj N) ≪≫ pf).symm⟩⟩

end AlgebraicGeometry

end
