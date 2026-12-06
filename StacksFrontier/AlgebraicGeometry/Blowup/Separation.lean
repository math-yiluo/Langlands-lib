module

public import StacksFrontier.AlgebraicGeometry.Blowup.AdmissibleDominating
public import StacksFrontier.AlgebraicGeometry.Blowup.AdmissibleSeparation
public import StacksFrontier.AlgebraicGeometry.Blowup.IsomorphismOffCenter.Bijective
public import StacksFrontier.AlgebraicGeometry.Blowup.Transform.InverseImageCentre
public import StacksFrontier.AlgebraicGeometry.Blowup.Transform.Product
public import StacksFrontier.AlgebraicGeometry.Flatness.BlowingUp.FiniteTypeIdealSheaf
public import StacksFrontier.AlgebraicGeometry.Properties.FiniteTypeIdealSheafOfOpen
public import StacksFrontier.AlgebraicGeometry.StrictTransform.Support
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Separating two closed subschemes by an admissible blowup

Let `X` be a quasi-compact and quasi-separated scheme and `U ⊆ X` a quasi-compact open.

* If `Z₁, Z₂ ⊆ X` are closed subschemes of finite presentation which do not meet inside `U`, then
  there is a `U`-admissible blowup of `X` on which the strict transforms of `Z₁` and `Z₂` are
  disjoint.
* If `T₁, T₂ ⊆ U` are disjoint constructible closed subsets, then there is a `U`-admissible
  blowup of `X` in which their closures are disjoint.

The construction follows the source. For the first statement, let `Z` be the closed subscheme cut
out by the product `ℐ₁ℐ₂` of the two ideal sheaves. Inside `Z` the two inverse images `ℐ₁·𝒪_Z`
and `ℐ₂·𝒪_Z` have complementary supports over `U`, so the complement of each is a quasi-compact
open of `Z`, and the two complements are disjoint and cover the part of `Z` over `U`. Blowing `Z`
up separates them (Stacks tag 080P): there is a blowup `Z' ⟶ Z` with centre `L` whose source
splits into two disjoint opens `W₁, W₂` containing the preimages of the two complements.
Enlarging the centre to `L·(ℐ₁·𝒪_Z + ℐ₂·𝒪_Z)` changes neither its support over `U` nor the
splitting, but makes its support contain the locus where `Z₁` and `Z₂` meet. Its image in `X` is
a centre of finite presentation disjoint from `U`, so the blowup of `X` in that image is a
`U`-admissible blowup, and the strict transform of `Zᵢ` in it lands in the part lying over `Wᵢ`.
That last step is Stacks tag 080E — the strict transform of a closed subscheme is the blowup of
that subscheme in the inverse image of the centre — together with Stacks tag 080A, which factors
the blowup in a product of ideals through the blowup in either factor.

The second statement is the first applied to the closed subschemes `V(𝒥ᵢ)` for ideal sheaves
`𝒥ᵢ` of finite type with `Supp 𝒥ᵢ = X ∖ (U ∖ Tᵢ)`, which exist by
`AlgebraicGeometry.exists_isFiniteType_support_eq_compl`; the complement of `Tᵢ` in `U` is
quasi-compact because `Tᵢ` is constructible. The closure of the preimage of `Tᵢ` is contained in
the strict transform of `V(𝒥ᵢ)`, which is closed, so the two closures are disjoint.

## Main definitions

* `AlgebraicGeometry.strictTransformToBlowUp`: the strict transform of a scheme over `X` under
  the blowup of `X` in an ideal sheaf, as a morphism to the blowup.

## Main results

* `AlgebraicGeometry.exists_isAdmissibleBlowup_disjoint_strictTransforms`: part (1) of Stacks tag
  0F3V.
* `AlgebraicGeometry.exists_isAdmissibleBlowup_disjoint_closures`: part (2) of Stacks tag 0F3V.
* `AlgebraicGeometry.preimage_subset_range_strictTransformToBlowUp`: a point of the blowup lying
  over a point of a closed subscheme and away from the centre lies on the strict transform of
  that subscheme. This is what makes a set-theoretic statement about the blowup follow from a
  statement about strict transforms.
* `AlgebraicGeometry.exists_isClosedImmersion_blowUp_of_comap_eq`: the blowup of a closed
  subscheme in the inverse image of a centre is a closed subscheme of the blowup of the ambient
  scheme in that centre.
* `AlgebraicGeometry.exists_hom_blowUp_mul`: the blowup in a product of ideals maps to the blowup
  in either factor, over the base.
* `AlgebraicGeometry.finitePresentation_map_subschemeι`: the image of an ideal sheaf under a
  closed immersion of finite presentation cuts out a closed subscheme of finite presentation.

## Implementation notes

Both statements are about `AlgebraicGeometry.blowUp`, the construction of the blowup whose
universal property (Stacks tag 0806) is `Stacks.Blowup.isTerminal_blowUp`, because tags 080E and
080A are stated for it. `Stacks.Blowup.IsAdmissibleBlowup` is phrased with the second
construction `Stacks.Blowup.blowUp`; `Stacks.Blowup.isAdmissibleBlowup_iff` says the two define
the same predicate, and it is used in both directions here — to read the output of tag 080P and
to produce the admissibility asserted below.

Part (1) does not need `U` to be quasi-compact: that hypothesis of the source is used only to
produce the ideal sheaves of part (2). It is therefore omitted from part (1), which is the same
statement for an arbitrary open.

The existential of part (1) also records that the centre is of finite presentation and misses
`U`, which admissibility only asserts of *some* centre. Every consumer needs it of *this* centre:
it is what says the blowup is an isomorphism over `U`, and part (2) below uses it that way.

## References

* [Stacks Project, Tag 0F3V](https://stacks.math.columbia.edu/tag/0F3V)
* [Stacks Project, Tag 080P](https://stacks.math.columbia.edu/tag/080P)
* [Stacks Project, Tag 080E](https://stacks.math.columbia.edu/tag/080E)
* [Stacks Project, Tag 080A](https://stacks.math.columbia.edu/tag/080A)
* [Stacks Project, Tag 01PH](https://stacks.math.columbia.edu/tag/01PH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-! ### Two complementary opens -/

/-! ### The strict transform inside the blowup -/

/-- The strict transform of a scheme `f : Y ⟶ X` under the blowup of `X` in `I`, as a morphism to
the blowup: the closed subscheme of `Y ×_X X'` cut out by the sections supported on the inverse
image of the exceptional divisor, followed by the projection to the blowup. -/
abbrev strictTransformToBlowUp {Y : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData) :
    Stacks.StrictTransform.scheme f (blowUpToBase I) (exceptionalIdeal I) ⟶ blowUp I :=
  (Stacks.StrictTransform.ideal f (blowUpToBase I) (exceptionalIdeal I)).subschemeι ≫
    pullback.snd f (blowUpToBase I)

/-! ### Two consequences of the universal property of the blowup -/

/-! ### Separating strict transforms -/

/-! ### Separating closures of constructible closed subsets -/

end AlgebraicGeometry

end
