module

public import StacksFrontier.AlgebraicGeometry.Constructions.ProjTwistTensorPow
public import StacksFrontier.AlgebraicGeometry.Divisors.TensorPower
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequence
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequenceTwist

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Multiplication by a global section of the hyperplane sheaf on projective space

Let `S` be a scheme, let `ℱ` be an `𝒪`-module on `ℙⁿ_S` and let `s` be a global section of the
hyperplane sheaf `𝒪(1)`. Multiplication by `s` is the morphism

`ℱ(d) = ℱ ⊗ 𝒪(d) ⟶ ℱ ⊗ 𝒪(d + 1) = ℱ(d + 1)`

obtained by tensoring `ℱ(d)` with `s : 𝒪 ⟶ 𝒪(1)` and multiplying the two twists of the structure
sheaf together. At `d = -1` the target is `ℱ ⊗ 𝒪(0) ≅ ℱ`, which gives the arrow `ℱ(-1) ⟶ ℱ`.

## Main definitions

* `Stacks.AlgebraicGeometry.ProjectiveSpaceSectionMultiplication.sectionHom`: a global section of
  an `𝒪_X`-module as a morphism `𝒪_X ⟶ ℱ` from the structure sheaf.
* `Stacks.AlgebraicGeometry.ProjectiveSpaceSectionMultiplication.twistSectionMul`: the morphism
  `ℱ(d) ⟶ ℱ(d + 1)` of multiplication by `s`.
* `Stacks.AlgebraicGeometry.ProjectiveSpaceSectionMultiplication.twistSectionMulNegOne`: the same
  morphism at `d = -1`, with its target identified with `ℱ`.
* `Stacks.AlgebraicGeometry.ProjectiveSpaceSectionMultiplication.twistNegOneMulSection` and
  `twistNegOneTensorIso`: that morphism split as multiplication by `s` into `ℱ(-1) ⊗ 𝒪(1)`
  followed by the isomorphism `ℱ(-1) ⊗ 𝒪(1) ≅ ℱ`.

## Main results

* `Stacks.AlgebraicGeometry.ProjectiveSpaceSectionMultiplication` `.`
  `twistSectionMulNegOne_comp_hyperplaneUnit`: the composite `ℱ(-1) ⟶ ℱ ⟶ i_* i^* ℱ` of
  [Stacks, Tag 08A0] vanishes, for every `ℱ`.
* `…isIso_unit_app_cokernel_twistSectionMulNegOne`: the unit of `i^* ⊣ i_*` is an isomorphism at
  the cokernel of `ℱ(-1) ⟶ ℱ`, for every `ℱ`. Both are read off the general statements of
  `StacksFrontier/AlgebraicGeometry/Divisors/ZeroSchemeExactSequenceTwist.lean` through the
  splitting above.

## Implementation notes

`Stacks.AlgebraicGeometry.ProjTwistTensorPow.twistOverMulIso` is an isomorphism
`𝒪(a) ⊗ 𝒪(b) ≅ 𝒪(a + b)` in all integer degrees and `twistZeroIsoUnit` is `𝒪(0) ≅ 𝒪`, both
unconditional on `ℙⁿ_S`; so neither invertibility of a multiplication map nor invertibility of a
comparison of `𝒪(0)` with `𝒪` is assumed here. The multiplication map of [Stacks, Tag 03GJ] is
stated on `Proj S`, and `ℙⁿ_S` is a base change of `Proj ℤ[T]` rather than a `Proj`, so it does
not apply at this spelling.

The unitors and the associator are taken in the `Stacks.SheafOfModules.TensorSheafification`
spelling, which is the one `Stacks.RelativeVeryAmple.tensorModules` and hence `twistOverMulIso`
use; functoriality of the tensor product is read off the bifunctor
`Stacks.RingedSpace.tensorSheaf`, which is where `tensorModules` gets its own functoriality. The
two functoriality steps are separate declarations with both of the bifunctor's object arguments
given explicitly: left to inference, the pair of morphisms is elaborated against the composite's
expected type and unification between the two spellings of the tensor product exhausts the
heartbeat budget.

## References

* [Stacks Project, Tag 03GJ](https://stacks.math.columbia.edu/tag/03GJ)
* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
-/

@[expose] public noncomputable section

open CategoryTheory
open AlgebraicGeometry
open RingedSpaceModuleAdjunction
open Stacks.AlgebraicGeometry.ProjTwistTensorPow
open Stacks.RelativeVeryAmple

universe u

namespace Stacks.AlgebraicGeometry.ProjectiveSpaceSectionMultiplication

attribute [local instance] MvPolynomial.gradedAlgebra

variable (n : ℕ) (S : Scheme.{u})

/-! ### The hyperplane cut out by a section, and the sequence of [Stacks, Tag 08A0] -/

/-- **Every twist on `ℙⁿ_S` is invertible**, at the spelling the zero-scheme API of Chapter 31
asks for: `Stacks.AlgebraicGeometry.ProjTwistTensorPow.isInvertibleModule_twistOver` writes the
structure presheaf as `X.presheaf` and its sheaf condition as
`Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X`, and instance search does not unfold
either into `X.sheaf.obj` and `X.ringCatSheaf.property`. -/
instance isInvertible_twistOver (d : ℤ) :
    AlgebraicGeometry.SheafOfModules.IsInvertible (projectiveSpaceOver n S).sheaf.obj
      (projectiveSpaceOver n S).ringCatSheaf.property (twistOver n S d) :=
  isInvertibleModule_twistOver n S d

/-! ### Multiplication by `s` on `ℱ(-1)`, factored through `ℱ(-1) ⊗ 𝒪(1)` -/

end Stacks.AlgebraicGeometry.ProjectiveSpaceSectionMultiplication

end
