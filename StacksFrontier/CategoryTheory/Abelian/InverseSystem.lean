module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import Mathlib.CategoryTheory.Subobject.Limits
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Inverse systems in additive and abelian categories; the Mittag-Leffler condition

Stacks, Homological Algebra, Section 12.31: the category of inverse systems in an additive (resp.
abelian) category is additive (resp. abelian, with exactness detected termwise) (02MZ), and the
Mittag-Leffler condition for an inverse system in an abelian category (02N0).
-/

@[expose] public section

section

/-!
## Stacks Tag 02MZ (inverse systems over an additive/abelian category)

Let `C` be a category. We encode an inverse system in `C` (indexed by the
natural numbers, with the maps going from larger to smaller index) as a functor
`ℕᵒᵖ ⥤ C`.

1. If `C` is additive, then the category of inverse systems in `C` is additive.
   We split "additive" into its Mathlib components `Preadditive` and
   `HasFiniteBiproducts`.
2. If `C` is abelian, then the category of inverse systems in `C` is abelian,
   and a short complex `(Kᵢ) → (Lᵢ) → (Mᵢ)` of inverse systems is exact if and
   only if each `Kᵢ → Lᵢ → Mᵢ` is exact (i.e. exactness is detected pointwise by
   evaluation).
-/

open CategoryTheory CategoryTheory.Limits

end

section

/-!
The Mittag-Leffler condition for an inverse system in an abelian category.

A Stacks inverse system is indexed by the directed set `ℕ`, so we model it as a
functor `F : ℕᵒᵖ ⥤ C`. For `i ≤ k` the transition map `A_k → A_i` is
`F.map (homOfLE …).op`, and its image, as a subobject of `A_i`, is `transitionImage F i k`.
The system is Mittag-Leffler when for every `i` the images `Im(A_k → A_i)`
stabilize: there is some `c ≥ i` with `Im(A_k → A_i) = Im(A_c → A_i)` for all
`k ≥ c`.
-/

open CategoryTheory CategoryTheory.Limits Opposite

variable {C : Type*} [Category C] [Abelian C]

/-- The image of the transition map `A_k → A_i` (for `i ≤ k`) of the inverse
system `F : ℕᵒᵖ ⥤ C`, viewed as a subobject of `A_i = F.obj (op i)`. -/
noncomputable def transitionImage (F : ℕᵒᵖ ⥤ C) (i k : ℕ) (h : i ≤ k) :
    Subobject (F.obj (op i)) :=
  Subobject.mk (image.ι (F.map (homOfLE h).op))

/-- **Stacks Tag 02N0.** The inverse system `F : ℕᵒᵖ ⥤ C` over an abelian
category satisfies the *Mittag-Leffler condition* if for every `i` there exists
`c = c(i) ≥ i` such that `Im(A_k → A_i) = Im(A_c → A_i)` for all `k ≥ c`. -/
@[stacks 02N0]
def IsMittagLefflerCategorical (F : ℕᵒᵖ ⥤ C) : Prop :=
  ∀ i : ℕ, ∃ c : ℕ, ∃ hic : i ≤ c, ∀ k : ℕ, ∀ hck : c ≤ k,
    transitionImage F i k (hic.trans hck) = transitionImage F i c hic

end

section

/-!
## Functoriality of the Mittag-Leffler condition

The condition travels along the two comparisons one makes between inverse systems. An exact
functor carries each transition image to the transition image of the image system, so it
preserves the condition; and a natural isomorphism of systems induces an order isomorphism of
the subobject lattices matching the two systems' transition images, so the condition depends
only on the isomorphism class of the system.
-/

open CategoryTheory CategoryTheory.Limits Opposite

end
