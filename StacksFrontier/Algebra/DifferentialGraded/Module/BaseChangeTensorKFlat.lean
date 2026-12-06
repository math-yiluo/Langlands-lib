module

public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleComposition
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorLeftPropertyP
public import StacksFrontier.Homology.KFlat.QuasiIso

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Composition of derived tensor products over a K-flat algebra

Let `R` be a ring and let `(A, d)`, `(B, d)` and `(C, d)` be differential graded `R`-algebras.
Stacks Tag 09S4 says that when `C` is K-flat as a complex of `R`-modules the canonical map
`(A ⊗_R B)_B ⊗_B^𝐋 {}_B(B ⊗_R C)_C ⟶ (A ⊗_R B ⊗_R C)_C` of Tag 0BZ4 is an isomorphism in
`D(C, d)`, and that the conclusion of Tag 0BZ5 — the composite of two derived tensor functors is
a derived tensor functor — is therefore valid.

The content of the proof is the identification `M ⊗_B {}_B(B ⊗_R C)_C = M ⊗_R C` for a right
differential graded `B`-module `M`. Granting it, tensoring with the base-change bimodule is, on
underlying complexes, the total complex of the tensor product with `C` over `R`, which carries
quasi-isomorphisms to quasi-isomorphisms when `C` is K-flat (Tag 06Y0); so the plain tensor
functor already computes the derived one and the comparison of Tag 09LS is invertible, which at
`(A ⊗_R B)_B` is the map of Tag 0BZ4.

## Main definitions

* `DifferentialGradedModule.absoluteTensor`: the right differential graded `C`-module `M ⊗_R C`,
  with `C` acting on the second factor and with the signed tensor differential.
* `DifferentialGraded.absUnbalance`: the bilinear map `(x, b ⊗ c) ↦ (x · b) ⊗ c` underlying the
  identification, and `DifferentialGraded.absBalanceForward`,
  `DifferentialGraded.absBalanceInverse`: the two homomorphisms of differential graded
  `C`-modules it produces.
* `DifferentialGraded.absTensorComplex`: the total complex `Tot(M ⊗_R C)` of the tensor product
  double complex of the complexes underlying `M` and `C`.
* `DifferentialGraded.absRightTensorMap`: tensoring a homomorphism with `C` over `R`, on total
  complexes.

## Main results

* `DifferentialGraded.absBalanceIso`: the identification
  `M ⊗_B {}_B(B ⊗_R C)_C = M ⊗_R C` of right differential graded `C`-modules.
* `DifferentialGraded.absTotalIso` and `DifferentialGraded.absBalancedComplexIso`: the complex
  underlying `M ⊗_R C`, and hence the one underlying `M ⊗_B {}_B(B ⊗_R C)_C`, is the total
  complex `Tot(M ⊗_R C)`.
* `DifferentialGraded.tensorPreservesQuasiIso_baseChangeBimodule`: Tag 06Y0 for the base-change
  bimodule — tensoring with `{}_B(B ⊗_R C)_C` preserves quasi-isomorphisms when `C` is K-flat.
* `DifferentialGraded.Bimodule.isIso_derivedTensorBaseChangeComparison_of_kFlat`: **the first
  conclusion of Tag 09S4**, that the map of Tag 0BZ4 is an isomorphism.
* `DifferentialGraded.Bimodule.derivedTensorFunctorCompIsoOfKFlat`: the conclusion of Tag 0BZ5
  under K-flatness of `C`, with the inputs of Tag 0BZ5 itself still taken as hypotheses. The
  second conclusion of Tag 09S4 is obtained from it, with those hypotheses discharged, as
  `DifferentialGraded.Bimodule.derivedTensorFunctorCompIsoOfKFlatAlgebra` in
  `StacksFrontier/Algebra/DifferentialGraded/Module/DerivedTensorBaseChangeSecondVariable.lean`;
  the dévissage that discharges the last of them is proved there, which is why it cannot be
  stated in this file.

## Implementation notes

*Why `M ⊗_R C` has to be built by hand.* The relative tensor product with a bimodule is
characterized by its universal property (`DifferentialGraded.Bimodule.tensorDGFunctor`) and has
no presentation, so the only way to compute `M ⊗_B {}_B(B ⊗_R C)_C` is to exhibit a concrete
differential graded `C`-module with the same universal property. That module is
`DifferentialGradedModule.absoluteTensor`, on the underlying `R`-module `M ⊗_R C`; its grading
is spanned by the pure tensors of homogeneous elements and its direct-sum decomposition is the
regrouping of the bigraded pieces `M^p ⊗_R C^q` by total degree, which is also what identifies
its complex with the total complex.

*Two spellings of one module.* The right differential graded `B`-module underlying
`{}_B(B ⊗_R C)_C` is `B ⊗_R C` reached through the bimodule structure, and rewriting does not
see through that spelling. As in
`StacksFrontier/Algebra/DifferentialGraded/Module/DerivedTensorAlgebraComparison.lean`, the pure
tensors are therefore read once at the graded tensor product itself, as
`DifferentialGraded.absRelativePureBilinear`, and every statement below is given at that
spelling.

*The lifted monoidal structure.* `CochainComplex.KFlat` (Tag 06XZ) is stated against the
large-universe monoidal structure of
`StacksFrontier/Algebra/Category/ModuleCat/Monoidal/LargeUniverse.lean`, whose tensor unit is
`ULift R`; Mathlib's own instance on `ModuleCat.{u} R` has higher priority and would otherwise be
selected here, where the module universe equals the ring's. The two lifted instances are
therefore raised to local instances for this file, so that the total complexes formed below are
the ones K-flatness speaks about.

*Universes.* The differential graded algebras and their modules live in a single universe `u`,
following the encoding of Tag 09JJ used throughout this chapter; K-flatness is then taken at
`CochainComplex.KFlat.{u, u}`, where the module universe coincides with the ring's.

## References

* [Stacks Project, Tag 09S4](https://stacks.math.columbia.edu/tag/09S4); the map it is about is
  [Tag 0BZ4](https://stacks.math.columbia.edu/tag/0BZ4), the lemma whose conclusion it revalidates
  is [Tag 0BZ5](https://stacks.math.columbia.edu/tag/0BZ5), the input of its proof is
  [Tag 06Y0](https://stacks.math.columbia.edu/tag/06Y0), K-flatness is
  [Tag 06XZ](https://stacks.math.columbia.edu/tag/06XZ), the derived tensor product and its
  comparison with the plain one are [Tag 09LS](https://stacks.math.columbia.edu/tag/09LS) and
  [Tag 0BZ2](https://stacks.math.columbia.edu/tag/0BZ2), and the plain tensor functor is
  [Tag 09LM](https://stacks.math.columbia.edu/tag/09LM).
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct DirectSum

universe u

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {B : DifferentialGradedAlgebra.{u, u} R}
  (M : DifferentialGradedModule.{u, u, u} B) (C : DifferentialGradedAlgebra.{u, u} R)

/-- Multiplication by `(-1)^p` on the degree-`p` part of `M`. -/
def absKoszulSign : M.M →ₗ[R] M.M :=
  (DirectSum.toModule R ℤ M.M fun p ↦ (p.negOnePow : ℤ) • (M.grading p).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv M.grading).toLinearMap

/-- The Koszul sign acts on a homogeneous element of degree `p` by `(-1)^p`. -/
theorem absKoszulSign_apply_coe (p : ℤ) (a : M.grading p) :
    absKoszulSign M a = (p.negOnePow : ℤ) • (a : M.M) := by
  simp [absKoszulSign, DirectSum.toModule_lof]

/-! ### The direct sum decomposition -/

end DifferentialGradedModule

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {B : DifferentialGradedAlgebra.{u, u} R}

/-- The right action of `B` on a right differential graded `B`-module, as a bilinear map. -/
def rightActionBilinear (M : DifferentialGradedModule.{u, u, u} B) :
    M.M →ₗ[R] B.A →ₗ[R] M.M where
  toFun x :=
    { toFun := fun b => MulOpposite.op b • x
      map_add' := by intros; simp [add_smul]
      map_smul' := by intros; simp [smul_assoc] }
  map_add' := by intros; ext; simp [smul_add]
  map_smul' := by
    intro r x; ext b
    exact smul_comm (MulOpposite.op b) r x

/-- `rightActionBilinear M x b` is the right action `x · b`. -/
@[simp] theorem rightActionBilinear_apply (M : DifferentialGradedModule.{u, u, u} B)
    (x : M.M) (b : B.A) : rightActionBilinear M x b = MulOpposite.op b • x := rfl

end DifferentialGradedModule

namespace DifferentialGraded

open DifferentialGradedModule DifferentialGradedAlgebra

attribute [local instance 10000] ModuleCat.liftedModuleMonoidalStruct
  ModuleCat.liftedModuleMonoidal

attribute [local implicit_reducible] DifferentialGradedModule.toCochainComplex


variable {R : Type u} [CommRing R] (B C : DifferentialGradedAlgebra.{u, u} R)

/-! ### The identification of the relative with the absolute tensor product -/

/-! ### The identification of the underlying complexes -/

/-! ### Tensoring with the base-change bimodule is tensoring with `C` over `R` -/

end DifferentialGraded

namespace DifferentialGraded.Bimodule

open DifferentialGradedModule DifferentialGradedAlgebra

variable {R : Type u} [CommRing R] {A B C : DifferentialGradedAlgebra.{u, u} R}

end DifferentialGraded.Bimodule

end
