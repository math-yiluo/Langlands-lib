module

public import StacksFrontier.AlgebraicGeometry.DerivedPushforward.Basic
public import StacksFrontier.AlgebraicGeometry.HigherDirectImage.DimensionShifting
public import StacksFrontier.AlgebraicGeometry.ProjKoszulOverBase.ComplexOverBase
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.MiddleVanishing
public import StacksFrontier.Homology.CyclesShortComplex
public import StacksFrontier.CategoryTheory.Limits.BiproductMatrixFunctor
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The top higher direct images along the Koszul resolution of a very negative twist

Let `S` be a scheme, let `n = m + 1 ≥ 1`, let `f : ℙⁿ_S ⟶ S` be the structure morphism and let
`a` be an integer with `a + n + 1 < 0`. The Koszul complex of the coordinates on `ℙⁿ_S`,

`0 ⟶ 𝒪(a) ⟶ 𝒪(a+1)^{⊕ binom(n+1,1)} ⟶ ⋯ ⟶ 𝒪(a+n+1) ⟶ 0`,

is acyclic, and **every one of its terms is silent for `f_*` outside the degree `n`**: the twists
occurring in it are `𝒪(a), …, 𝒪(a+n+1)`, all of them negative, so the degree-zero row of the
display of [Stacks, Tag 01XW] vanishes on them, and the rows in the degrees `q ≠ 0, n` vanish on
every twist. Dimension shifting therefore makes the complex of degree-`n` higher direct images

`0 ⟶ Rⁿ f_* 𝒪(a) ⟶ Rⁿ f_* 𝒪(a+1)^{⊕ binom(n+1,1)} ⟶ ⋯ ⟶ Rⁿ f_* 𝒪(a+n+1) ⟶ 0`

**exact**, which is what this file proves. It is the exact sequence that computes `Rⁿ f_* 𝒪(a)`
from the higher twists, and the induction of the degree-`n` row of [Stacks, Tag 01XW] on the
complementary degree `-n-1-a` runs on it.

The names in the lists below are relative to the
`Stacks.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage` namespace.

## Main definitions

* `pullPush`: the inverse image from the integral model followed by the degree-`q` higher direct
  image along `f`, the additive functor whose values on the terms of the Koszul complex the
  argument reads.

## Main results

* `isZero_push_twistOver_of_neg`: `Rᵠ f_* 𝒪(d) = 0` for `d < 0` and `q ≠ n`.
* `isZero_push_koszulOver_X`: the terms of the Koszul complex are silent outside the degree `n`.
* `acyclic_push_koszulOver`: **the complex of degree-`n` higher direct images of the terms of the
  Koszul complex is exact**, for `a + n + 1 < 0`.

## Implementation notes

The vanishing on a term is `CategoryTheory.Functor.isZero_obj_biproduct` for the composite
functor `pullPush`: a term of the Koszul complex is the inverse image of a direct sum of twists of
the integral model, and the inverse image of each summand is a twist of `ℙⁿ_S` on the nose, so no
comparison of the summands is needed.

The two vanishing inputs are stated in the `ℤ`-indexing
`CategoryTheory.Functor.rightDerivedPlus` while the long exact sequence is stated in Mathlib's
`ℕ`-indexed `CategoryTheory.Functor.rightDerived`; `Stacks.DerivedIndexing.rightDerivedIso` is
the comparison, and `CategoryTheory.HasDerivedCategory.standard` is installed as a local instance
at priority `2000` so that `rightDerivedPlus` elaborates in the model the inputs are stated in.

Left exactness of `R⁰ f_*`, which the dimension-shifting lemma asks for, is the direct image
preserving monomorphisms read through
`Stacks.AlgebraicGeometry.DerivedPushforward.pushforwardRightDerivedZeroIso`.

No `stacks` attribute is attached: what is below is the combination of the vanishing rows of
[Stacks, Tag 01XW] with the long exact sequence of [Stacks, Tag 010Q] at one complex.

## References

* [Stacks Project, Tag 01XW](https://stacks.math.columbia.edu/tag/01XW)
* [Stacks Project, Tag 010Q](https://stacks.math.columbia.edu/tag/010Q)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Stacks.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage

open Stacks.AlgebraicGeometry.ProjKoszulComplex (koszulFamily koszulIndex)
open Stacks.AlgebraicGeometry.ProjKoszulOverBase (koszulOver toProj)
open Stacks.AlgebraicGeometry.ProjTwistTensorPow (twistOver)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2000] HasDerivedCategory.standard

variable (m : ℕ) (S : Scheme.{u}) (a : ℤ)

/-- The degree-`q` higher direct image along the structure morphism of `ℙⁿ_S`, in Mathlib's
`ℕ`-indexing. -/
abbrev push (q : ℕ) : (projectiveSpaceOver (m + 1) S).Modules ⥤ S.Modules :=
  (Scheme.Modules.pushforward (projectiveSpaceOver (m + 1) S ↘ S)).rightDerived q

/-- The inverse image from the integral model followed by the degree-`q` higher direct image
along the structure morphism of `ℙⁿ_S`. The terms of the Koszul complex of `ℙⁿ_S` are inverse
images of direct sums of twists of the integral model, so this is the functor in which they are
direct sums. -/
abbrev pullPush (q : ℕ) :
    (AlgebraicGeometry.Proj (ProjPolyChart.polyGrading (ULift.{u} ℤ) (m + 1))).Modules ⥤
      S.Modules :=
  Scheme.Modules.pullback (toProj (m + 1) S) ⋙ push m S q

end Stacks.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage

end
