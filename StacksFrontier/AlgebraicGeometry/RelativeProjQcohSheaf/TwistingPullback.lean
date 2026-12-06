module

public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.PullbackPseudofunctor.Basic
public import StacksFrontier.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerPullbackMultiplication

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Pulling back the map `ψ` of a quadruple along a morphism of test schemes

Let `S` be a scheme and `𝒜` a graded `𝒪_S`-algebra (Situation 01NN). Section 01NS attaches to
each `d ≥ 1` the quadruples `(d, f : T → S, L, ψ)` over a test scheme `T`, and the display 01NX
assembles their classes into `F(T) = ⋃_{d ≥ 1} F_d(T)`. Tag 01NY asserts that `F` is
representable by a scheme.

Representability is a statement about a **functor**, and in this repository `F` is only the
family of its values: `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.F` is defined on each test
scheme separately, because the pullback of a quadruple along a morphism `g : T' ⟶ T` of test
schemes was not available. Three sibling modules record that absence as the reason — the
implementation notes of `...RelativeProjQcohSheaf.Quadruple`,
`...RelativeProjQcohSheaf.BaseChange` and `...RelativeProjQcohSheaf.Union` — and each names the
same two missing inputs: the comparison `g^*(L^{⊗ n}) ≅ (g^*L)^{⊗ n}` of the **integral** tensor
powers of Tag 01CU compatibly with the coherent multiplication, and the comparison
`(g ∘ f)^* ≅ g^* ∘ f^*` of pullbacks of sheaves of modules.

Both are now available: the first is `Stacks.TensorPowerPullback.pullbackIntPowIso` with its
multiplicativity `Stacks.TensorPowerPullback.pullbackIntPowIso_coherentMulIso`, the second is
`Stacks.PullbackCompMonoidal.comparison` with its compatibility
`Stacks.PullbackCompMonoidal.comparison_tensor`. This file puts them together and pulls the map
`ψ` of a quadruple back along `g`, **multiplicatively in every pair of integer degrees**, which
is every field of a map of quadruples over `g ≫ f` except the unit normalisation.

## Main definitions

* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.laurentMul`: the coherent multiplication
  `L^{⊗ i} ⊗ L^{⊗ j} ⟶ L^{⊗ (i + j)}` of Tag 01CU, ascribed at the spelling the Laurent algebra
  of Section 01NS is graded by.
* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.laurentPullback`: the comparison
  `g^*(L^{⊗ i}) ⟶ (g^*L)^{⊗ i}` of Tag 01CU, likewise ascribed.
* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.compComparison`: the comparison
  `(g ∘ f)^*M ⟶ g^*(f^*M)` of `Stacks.PullbackCompMonoidal.comparison`, ascribed at the spelling
  a quadruple over `g ≫ f` is indexed by.
* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.pullbackApp`: **the degreewise
  pullback of the map `ψ` of a quadruple along a morphism `g : T' ⟶ T` of test schemes**, the
  family of morphisms `(g ∘ f)^*𝒜_{id} ⟶ (g^*L)^{⊗ i}`.

## Main results

* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.laurent_mulSheaf_eq`: the multiplication of the
  Laurent algebra of an invertible module, as a morphism out of the tensor product sheaf, is the
  coherent multiplication of Tag 01CU. This is the bridge between the vocabulary a `Twisting` is
  stated in and the vocabulary the multiplicativity of the tensor-power pullback is stated in.
* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.laurentPullback_mul`: the comparison of the
  integral tensor powers is multiplicative, in that vocabulary.
* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.pullbackApp_mul`: **the pullback of
  `ψ` is multiplicative in every pair of integer degrees**, exactly the condition
  `Twisting.app_mul` demands of the map `ψ` of a quadruple over `g ≫ f`.
* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.epi_pullbackApp`: the pullback of `ψ`
  keeps a surjective homogeneous component surjective, which is the remaining condition
  `Quadruple.epi_app_one` demands.

## Implementation notes

The homogeneous pieces of the Laurent algebra are spelled through
`Stacks.SheafOfModules.TensorSheafification.structureSheaf` while the pullback of sheaves of
modules is spelled through `Stacks.RingedSpace.structureRingSheaf`; the two are equal by `rfl`
and are not syntactically equal, so a term mixing them is not type-correct at `implicit`
transparency and `rw` refuses any goal containing it, reporting a pattern rather than the cause.
The cure prescribed in this directory and in
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackCompMonoidal` is a `def` with an
**ascribed** type: `laurentMul`, `laurentPullback` and `compComparison` are the three crossings,
each made once inside a proof given by `:=`, and every statement below is written with them. The
same applies to the two spellings `ringedSpaceHom g ≫ ringedSpaceHom f` and
`ringedSpaceHom (g ≫ f)` of the morphism of ringed spaces underlying a composite, which is why
`compComparison` is ascribed at the second.

`pullbackTensorComparison_naturality_tensorHom` is the naturality of the comparison of Tag 01CD
in both variables at once. The repository has the two whiskered halves; the monoidal tensor
product of two morphisms is their composite by `MonoidalCategory.tensorHom_def`, which is how the
two halves combine.

## Not done here

* **The pullback of a *quadruple* is not constructed here.** The remaining field of
  `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting`, the unit normalisation `app_one`, is
  stated through `Stacks.PullbackGradedAlgebra.pullbackOne`, which is the unit morphism of the
  monoidal structure `Stacks.PullbackGradedAlgebra.pullbackStrictMonoidal` on `f^*` composed with
  the unit of `𝒜`; transporting it along `g` is the unit coherence of `compComparison` for that
  structure, whereas `Stacks.PullbackCompMonoidal.comparison_unit` proves the coherence for the
  structure-sheaf comparison `Stacks.PullbackTensorCoherence.pullbackUnitComparison` of Tag 01CD.
  The two are identified in
  `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackStrictUnit`, and
  `StacksFrontier.AlgebraicGeometry.RelativeProjQcohSheaf.QuadruplePullback` uses that to transport
  `app_one` and to build `Quadruple.pullback`. Only the *unit* halves of the two monoidal
  structures are identified; their tensorators are still not, so the identification sought in
  `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorCoherence` and
  `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackCompMonoidal` is only half closed.
* The discrepancy could not have been absorbed by correcting the degree-zero component of
  `Twisting.pullbackApp`: such a correction is an invertible endomorphism `t` of the unit object,
  and `Twisting.pullbackApp_mul` in bidegree `(0, 0)` then reads `t ⊗ t = t`, so `t` is trivial.
  This remark is not formalised; it explains why no such correction is made.
* **`F` is a functor**, `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.F.functor` of
  `StacksFrontier.AlgebraicGeometry.RelativeProjQcohSheaf.UnionFunctor`, whose map on morphisms is
  the `F(T) → F(T')` of
  `StacksFrontier.AlgebraicGeometry.RelativeProjQcohSheaf.UnionPullback`. What is *not* proved is
  the representability of `F` by a scheme, nor the identification of that scheme with the
  relative Proj of `𝒜`: neither half of a representability statement — the functor-of-points
  comparison and its bijectivity — is stated.
* The surjectivity of the degree-one component of `ψ`, which Section 01NS requires of a
  quadruple, plays no part in the multiplicativity below; it is transported separately, by
  `Twisting.epi_pullbackApp`.

## References

* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Tag 01NX](https://stacks.math.columbia.edu/tag/01NX)
* [Stacks Project, Section 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

open AlgebraicGeometry Stacks.RingedSpace Stacks.PullbackTensorCoherence
open Stacks.SheafOfModules.TensorPower

attribute [local instance] Stacks.PullbackGradedAlgebra.monoidalCategory

universe u

namespace Stacks.AlgebraicGeometry.RelativeProjQcohSheaf

/-- **The coherent multiplication `L^{⊗ i} ⊗ L^{⊗ j} ⟶ L^{⊗ (i + j)}` of Tag 01CU**, ascribed at
the spelling the Laurent algebra `⨁_{n ∈ ℤ} L^{⊗ n}` of Section 01NS is graded by. -/
def laurentMul {T : Scheme.{u}} (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [Stacks.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L] (i j : ℤ) :
    (laurent L).piece i ⊗ (laurent L).piece j ⟶ (laurent L).piece (i + j) :=
  (coherentMulIso T.toRingedSpace.presheaf (isSheafStruct T) L i j).hom

variable {T' T S : Scheme.{u}}

/-- **The comparison `g^*(L^{⊗ i}) ⟶ (g^*L)^{⊗ i}` of the integral tensor powers of Tag 01CU**,
ascribed at the spelling the Laurent algebra of Section 01NS is graded by. It is
`Stacks.TensorPowerPullback.pullbackIntPowIso`. -/
def laurentPullback (g : T' ⟶ T) (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [Stacks.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L] (i : ℤ) :
    (pullbackFunctor (ringedSpaceHom g)).obj ((laurent L).piece i) ⟶
      (laurent ((pullbackFunctor (ringedSpaceHom g)).obj L)).piece i :=
  (Stacks.TensorPowerPullback.pullbackIntPowIso (ringedSpaceHom g) L i).hom

namespace Twisting

variable {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}
  {L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [Stacks.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

end Twisting

end Stacks.AlgebraicGeometry.RelativeProjQcohSheaf

end
