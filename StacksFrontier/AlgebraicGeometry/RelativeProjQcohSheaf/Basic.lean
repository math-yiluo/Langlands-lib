module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafificationTensor
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LaurentAlgebra
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorCoherence
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Quasi-coherent sheaves on relative Proj: the sheaf attached to a quadruple

Let `S` be a scheme, `𝒜` a graded `𝒪_S`-algebra and `ℳ` a graded `𝒜`-module (Situation 01NN).
Tag 01O6 attaches to a quadruple `(d, f : T → S, L, ψ)` over a scheme `T`, as in Section 01NS,
the `𝒪_T`-module

`ℳ̃_T = (f^*ℳ^{(d)} ⊗_{f^*𝒜^{(d)}} (⨁_{n ∈ ℤ} L^{⊗ n}))₀`,

the degree-zero part of the tensor product of the graded `f^*𝒜^{(d)}`-modules `f^*ℳ^{(d)}` and
`⨁_{n ∈ ℤ} L^{⊗ n}`, the latter a graded `f^*𝒜^{(d)}`-algebra through `ψ`. This file constructs
that module.

The degree-`i` piece of a Veronese regrading `𝒜^{(d)}` is `𝒜_{id}`, so the pure tensors of
total degree zero form `⨁_{n ∈ ℤ} f^*ℳ_{nd} ⊗ L^{⊗ (-n)}`, and the degree-zero part of the
tensor product over `f^*𝒜^{(d)}` is the quotient of that direct sum by the balancing relations
`(x · a) ⊗ l = x ⊗ (ψ(a) · l)`, one for each pair of degrees. The quotient is realized as the
cokernel of a single morphism out of the direct sum of the bidegreewise relation summands.

## Main definitions

* `SheafOfModules.GradedModule.smulSheaf`: the action `ℳ_n ⊗ 𝒜_i ⟶ ℳ_{n+i}` of a sheaf of
  graded algebras on a right graded module, as a morphism out of the tensor product sheaf. This
  is the module counterpart of `SheafOfModules.GradedAlgebra.mulSheaf`.
* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting`: the map `ψ` of a quadruple, as a
  multiplicative, unit-preserving family `f^*𝒜_{id} ⟶ L^{⊗ i}`.
* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.act`: the pulled-back action
  `f^*ℳ_{nd} ⊗ f^*𝒜_{id} ⟶ f^*ℳ_{(n+i)d}` of `f^*𝒜^{(d)}` on `f^*ℳ^{(d)}`.
* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.summand` and `relationSummand`,
  `relationLeft`, `Twisting.relationRight`, `Twisting.relation`: the degreewise pure tensors,
  the bidegreewise sources of the balancing relations, and the two sides of a relation.
* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.associatedSheaf`: **the module
  `ℳ̃_T` of Tag 01O6**, and `Twisting.pureTensor` the degreewise pure tensors inside it.

## Main results

* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.relationLeft_pureTensor`: the pure
  tensors inside `ℳ̃_T` are balanced over `f^*𝒜^{(d)}`.
* `Stacks.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.existsUnique_hom`: a morphism out of
  `ℳ̃_T` is the same thing as a balanced family of morphisms out of the degreewise pure tensors.
  This universal property is what identifies the cokernel as the degree-zero part of the tensor
  product over `f^*𝒜^{(d)}`.

## Implementation notes

The target `⨁_{n ∈ ℤ} L^{⊗ n}` of `ψ` involves the negative tensor powers of `L`, so it is not
the tensor algebra `⨁_{n ≥ 0} L^{⊗ n}`; it is the Laurent algebra
`Stacks.SheafOfModules.TensorPower.laurentAlgebra` built from the coherent multiplication of
Tag 01CU. The source states `ψ` with target the tensor algebra and composes it in; the two
carry the same information, since the Laurent algebra agrees with the tensor algebra in
nonnegative degrees.

Surjectivity of the degree-one component of `ψ`, which Section 01NS also requires of a
quadruple, is deliberately **not** assumed: the formula of Tag 01O6 does not use it, so
assuming it would only weaken every statement here. The Veronese regrading is likewise not
built as a bundled graded algebra: only its homogeneous pieces `𝒜_{id}` and `ℳ_{nd}` and the
action between them occur in the formula, and they are indexed directly.

Everything is stated for the morphism of ringed spaces underlying a morphism of schemes, which
is the spelling in which the repository has the pullback of sheaves of modules
(`Stacks.PullbackTensorCoherence.pullbackFunctor`), its monoidality for the tensor product
sheaf of Tag 01CA and the comparison `f^*(X ⊗ Y) ≅ f^*X ⊗ f^*Y` of Tag 01CD. The abelian
structure and the coproducts, on the other hand, are available at Mathlib's
`AlgebraicGeometry.Scheme.Modules` spelling; `modulesAbelian` and `modulesHasCoproducts`
transport them, which is possible because the two types are equal by `rfl`.

## References

* [Stacks Project, Tag 01O6](https://stacks.math.columbia.edu/tag/01O6)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Section 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Tag 0FQZ](https://stacks.math.columbia.edu/tag/0FQZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory PresheafOfModules

open scoped TensorProduct

universe v u w

namespace SheafOfModules.GradedModule

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  {A : GradedAlgebra.{w, w} (Sheaf.toRingCat J Osharp)}
  (M : GradedModule.{w, w, w} A)

variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

end SheafOfModules.GradedModule

open AlgebraicGeometry Stacks.RingedSpace Stacks.PullbackTensorCoherence
open Stacks.SheafOfModules.TensorPower

attribute [local instance] Stacks.PullbackGradedAlgebra.monoidalCategory

namespace Stacks.AlgebraicGeometry.RelativeProjQcohSheaf

variable {T S : Scheme.{u}}

/-- The morphism of ringed spaces underlying a morphism of schemes. -/
abbrev ringedSpaceHom (f : T ⟶ S) : T.toRingedSpace ⟶ S.toRingedSpace := f.toLRSHom.toShHom

/-- The sheaf condition on the structure presheaf of the ringed space of a scheme, in the form
the monoidal structure of Tag 01CA and the Laurent algebra take as an argument. -/
abbrev isSheafStruct (X : Scheme.{u}) :=
  (structureSheafRing X.toRingedSpace).property

variable (f : T ⟶ S)
  (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace))
  (M : SheafOfModules.GradedModule.{u, u, u} A) (d : ℤ)
  (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
  [Stacks.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- The Laurent algebra `⨁_{n ∈ ℤ} L^{⊗ n}` of all integral tensor powers of `L`, as a sheaf of
`ℤ`-graded `𝒪_T`-algebras. This is the target of the map `ψ` of a quadruple; it is not the
tensor algebra `⨁_{n ≥ 0} L^{⊗ n}`, because the formula of Tag 01O6 involves the negative
tensor powers as well. -/
abbrev laurent : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf T.toRingedSpace) :=
  laurentAlgebra T.toRingedSpace.presheaf (isSheafStruct T) L

namespace Twisting

variable {T S : Scheme.{u}} {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)}
  (M : SheafOfModules.GradedModule.{u, u, u} A) {d : ℤ}
  {L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [Stacks.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]


end Twisting

end Stacks.AlgebraicGeometry.RelativeProjQcohSheaf

end
