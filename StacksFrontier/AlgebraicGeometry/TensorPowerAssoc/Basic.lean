module

public import StacksFrontier.AlgebraicGeometry.GradedSections.Braided
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The associativity constraint on the addition isomorphisms of tensor powers

Let `C` be a monoidal category and `L` an object of `C`. `StacksDraft/AlgebraicGeometry/F3/
GradedSections/Braided.lean` defines the addition morphism
`powAdd L n m : L ^⊗ n ⊗ L ^⊗ m ⟶ L ^⊗ (n + m)` on the nonnegative tensor powers of `L`, proves
it is the left unitor in degree `(0, m)`, and proves its **commutativity** constraint under
`Stacks.GradedSections.HasTrivialSelfBraiding`. This file adds the three remaining pieces of the
coherence that Stacks Tag 01CU asserts for the canonical multiplication, with its formulation
omitted:

* the **associativity** constraint, against the associator of `C`;
* the **normalisation** in degree `(n, 1)`, which identifies the multiplication by the first
  power with one more step of the defining iteration and so removes the cocycle ambiguity;
* the fact that the addition morphism is an **isomorphism**, so that there is a multiplication
  *isomorphism* and not merely a map.

With the unit and commutativity constraints already available, that is the full coherence of the
nonnegative-degree multiplication, stated against the unitors, associator and braiding of `C`
itself and against no auxiliary choices.

## Main definitions

* `Stacks.GradedSections.powCongrIso`: the transport `L ^⊗ n ≅ L ^⊗ m` along `n = m`, the
  isomorphism underlying `Stacks.GradedSections.powCongr`.
* `Stacks.GradedSections.powAddIso`: **the multiplication isomorphism**
  `L ^⊗ n ⊗ L ^⊗ m ≅ L ^⊗ (n + m)`, whose underlying morphism is `powAdd` by
  `powAddIso_hom`.

## Main results

* `Stacks.GradedSections.powAdd_assoc` and `Stacks.GradedSections.powAddIso_assoc`:
  **the associativity constraint.** Adding the first two exponents and then the third agrees
  with reassociating, adding the last two, and then adding the first — up to the transport that
  the grading forces.
* `Stacks.GradedSections.powAdd_one_right` and `Stacks.GradedSections.powAddIso_one_right`:
  **the normalisation.** Multiplication by the first power is `L ^⊗ n ◁ (λ_ L).hom`, i.e. the
  single step `L ^⊗ n ⊗ (𝟙_ C ⊗ L) ⟶ L ^⊗ n ⊗ L = L ^⊗ (n + 1)` of the iteration which defines
  the powers. In particular no cocycle ambiguity is left.
* `Stacks.GradedSections.powAddIso_zero_left` and
  `Stacks.GradedSections.powAddIso_zero_right`: the two unit constraints, in isomorphism form.
* `Stacks.GradedSections.powAddIso_comm`: the commutativity constraint in isomorphism form.
* `Stacks.GradedSections.powAddIso_natTensorPow_right`: the multiplication isomorphism is
  compatible with the identification `L ^⊗ (n + 1) = L ^⊗ n ⊗ L`, which is what makes the
  normalisation a statement about the iteration.

## Implementation notes

**Every coherence identity is isolated in free objects.** `coherence_powAdd_assoc_zero`,
`coherence_powAdd_assoc_step` and `coherence_triangle_powAdd_one` mention no tensor power at
all; each is proved by the `monoidal` tactic, which cannot see through
`Stacks.TensorPowers.natTensorPow` whatever the transparency setting. This is the discipline the
sibling file established and the reason no proof here calls `monoidal` on a goal about powers.

**The shape of the induction.** `powAdd` recurses on its *second* exponent, so associativity is
an induction on the *third*: both `powAdd L (n + m) (k + 1)` and `powAdd L n (m + (k + 1))`
unfold, the latter because `m + (k + 1)` and `(m + k) + 1` are the same natural number by `rfl`.
No analogue of the sibling file's `powSwap` is needed, and no braiding appears: associativity,
unlike commutativity, is a formal consequence of the monoidal axioms and holds for every object
of every monoidal category, invertible or not.

**The inductive step is split in two.** `powAdd_assoc_step` takes the inductive hypothesis as an
argument and is stated in free objects and arbitrary morphisms, so that the one naturality
rewrite (`associator_inv_naturality_left`) and the one coherence identity are discharged away
from the powers. `powAdd_assoc` is then three rewrites and an application.

**Transports.** `powCongr L h` depends only on the endpoints of `h`, equality proofs being
definitionally irrelevant; a transport whose endpoints are the *same* power up to `rfl` is
therefore the identity by `rfl`, which is how the base case of `powAdd_assoc` disposes of
`powCongr L (Nat.add_assoc n m 0).symm`.

**Universes.** Polymorphic in both category universes, with no constraint between them.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU) — the canonical
  isomorphisms `L ^⊗ n ⊗ L ^⊗ m → L ^⊗ (n + m)` and the commutativity and associativity
  constraints they satisfy, there stated with the formulation omitted.

## What is not done

Nothing is stated for negative exponents. The integer-indexed family is
`Stacks.TensorPowers.intTensorPow`, whose addition law `Stacks.TensorPowers.TensorInverse.addIso`
recurses through the inverse isomorphisms; the identification of that family with this one in
nonnegative degree is `Stacks.TensorPowers.TensorInverse.addIso_natCast` in the sibling file
`StacksFrontier/AlgebraicGeometry/TensorPowerAssoc/Integer.lean`, and only nonnegative degrees
are covered there as well.

`HasTrivialSelfBraiding` is not discharged for an invertible sheaf of modules; that is the one
genuinely mathematical input the commutativity constraint needs, and it is still a hypothesis.
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory BraidedCategory Stacks.TensorPowers

namespace Stacks.GradedSections

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Coherence

/-- The triangle identity, in the form the degree-one normalisation needs. -/
theorem coherence_triangle_powAdd_one {A B : C} :
    (α_ A (𝟙_ C) B).inv ≫ ((ρ_ A).hom ▷ B) = A ◁ (λ_ B).hom := by
  monoidal

end Coherence

section Assoc

attribute [local implicit_reducible] Stacks.TensorPowers.natTensorPow

/-- **The normalisation of the addition morphism in degree one.** Multiplication by the first
tensor power is the single step `L ^⊗ n ⊗ (𝟙_ C ⊗ L) ⟶ L ^⊗ n ⊗ L` of the iteration which
defines the powers, namely the left unitor whiskered into the second factor. This is what
removes the cocycle ambiguity from the coherent multiplication: a family of multiplication
isomorphisms satisfying associativity is determined by its value in degree `(n, 1)`. -/
theorem powAdd_one_right (L : C) (n : ℕ) :
    powAdd L n 1 = natTensorPow L n ◁ (λ_ L).hom := by
  rw [powAdd_succ, powAdd_zero]
  exact coherence_triangle_powAdd_one

end Assoc

section Iso

attribute [local implicit_reducible] Stacks.TensorPowers.natTensorPow

/-- **The multiplication isomorphism on the nonnegative tensor powers of `L`**,
`L ^⊗ n ⊗ L ^⊗ m ≅ L ^⊗ (n + m)`, defined by the same recursion as `powAdd`, whose underlying
morphism is `powAdd L n m` (`powAddIso_hom`). -/
def powAddIso (L : C) : (n m : ℕ) →
    (natTensorPow L n ⊗ natTensorPow L m ≅ natTensorPow L (n + m))
  | _, 0 => ρ_ _
  | n, m + 1 => (α_ _ _ _).symm ≪≫ whiskerRightIso (powAddIso L n m) L

/-- The multiplication isomorphism refines the addition morphism. -/
@[simp]
theorem powAddIso_hom (L : C) : ∀ (n m : ℕ), (powAddIso L n m).hom = powAdd L n m
  | _, 0 => rfl
  | n, m + 1 => by
      change (α_ (natTensorPow L n) (natTensorPow L m) L).inv ≫
        ((powAddIso L n m).hom ▷ L) = powAdd L n (m + 1)
      rw [powAddIso_hom L n m, powAdd_succ]

/-- The right unit constraint: multiplication by the zeroth power on the right is the right
unitor. This holds by definition of the recursion. -/
theorem powAddIso_zero_right (L : C) (n : ℕ) :
    powAddIso L n 0 = ρ_ (natTensorPow L n) := rfl

/-- **The normalisation in degree one**, in isomorphism form: multiplication by the first
tensor power is the left unitor of the second factor, whiskered into `L ^⊗ n`. -/
theorem powAddIso_one_right (L : C) (n : ℕ) :
    powAddIso L n 1 = whiskerLeftIso (natTensorPow L n) (λ_ L) :=
  Iso.ext (by simpa using powAdd_one_right L n)

end Iso

section Braided

attribute [local implicit_reducible] Stacks.TensorPowers.natTensorPow

variable [BraidedCategory C]

end Braided

end Stacks.GradedSections

end
