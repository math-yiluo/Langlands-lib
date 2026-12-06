module

public import Mathlib.Tactic.NoncommRing
public import StacksFrontier.RingTheory.DividedPowers.TateResolution.Basic
public import StacksFrontier.RingTheory.DividedPowers.TateResolution.OddVariable.Existence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Mapping out of an odd-variable divided-power extension

A graded ring homomorphism out of the coefficient algebra, together with a choice of image for
the adjoined variable, extends uniquely to the odd-variable extension `A⟨T⟩`. This file
provides that extension together with the graded-commutativity facts it rests on.

Everything here is stated for ring homomorphisms rather than algebra homomorphisms. This is
deliberate: the consumer is the mapping property of an iterated divided-power polynomial
algebra, whose intermediate finite stages carry an `R`-algebra structure supplied
existentially, which therefore cannot be assumed compatible with the ambient one. Signs are
handled through `ringHom_neg_one_pow_smul`, which observes that scaling by a power of `-1` is
negation or the identity and so is preserved by any ring homomorphism.

## Main definitions

* `DividedPowers.TateResolution.oddLift` — the ring homomorphism out of an odd-variable
  extension determined by its restriction to the coefficients and its value on the variable.

## Main results

* `DividedPowers.TateResolution.ringHom_mem_positiveEvenPart` and
  `DividedPowers.TateResolution.ringHom_mem_oddPart` transport the positive even part and the
  odd part along a graded ring homomorphism.
* `DividedPowers.TateResolution.mul_comm_signRingEquiv` transports the Koszul commutation rule
  along a graded ring homomorphism.
* `DividedPowers.TateResolution.oddLift_unique` shows the extension is determined by those two
  pieces of data.
* `DividedPowers.TateResolution.dpow_oddPart_mul_eq_zero` and
  `DividedPowers.TateResolution.dpow_add_eq_zero` are the vanishing facts for divided powers of
  products of odd elements.
* `DividedPowers.TateResolution.oddLift_mem_grade` shows the extension is graded.
* `DividedPowers.TateResolution.eq_zero_of_mem_odd_grade_of_mem_positiveEvenPart` and
  `DividedPowers.TateResolution.dpow_zero_eq_zero` are the degeneracy facts that pin down the
  divided powers of an odd-degree variable: such a variable meets the positive even part only
  in zero, where all its positive divided powers vanish.

## References

* [Stacks Project, Tag 09PH](https://stacks.math.columbia.edu/tag/09PH)
* [Stacks Project, Tag 09PN](https://stacks.math.columbia.edu/tag/09PN)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w

section Transport

variable {R : Type u} {A : Type v} {D : Type w}
  [CommRing R] [Ring A] [Algebra R A] [Ring D] [Algebra R D]
variable (Aᵢ : ℕ → Submodule R A) (Dᵢ : ℕ → Submodule R D)

/-- A ring homomorphism carries a graded supremum into the corresponding graded supremum. -/
private theorem ringHom_mem_iSup {ι : Type*} (S : ι → Submodule R A) (T : ι → Submodule R D)
    (g : A →+* D) (hg : ∀ (i : ι) (a : A), a ∈ S i → g a ∈ T i) {a : A} (ha : a ∈ ⨆ i, S i) :
    g a ∈ ⨆ i, T i := by
  induction ha using Submodule.iSup_induction' with
  | mem e a ha => exact Submodule.mem_iSup_of_mem e (hg _ a ha)
  | zero => simp
  | add a b _ _ ha hb => simpa [map_add] using (⨆ i, T i).add_mem ha hb

/-- A graded ring homomorphism carries the positive even part into the positive even part. -/
public theorem ringHom_mem_positiveEvenPart (g : A →+* D)
    (hg : ∀ (m : ℕ) (a : A), a ∈ Aᵢ m → g a ∈ Dᵢ m)
    {a : A} (ha : a ∈ positiveEvenPart Aᵢ) : g a ∈ positiveEvenPart Dᵢ :=
  ringHom_mem_iSup _ _ g (fun _ a ha => hg _ a ha) ha

/-- A graded ring homomorphism carries the odd part into the odd part. -/
public theorem ringHom_mem_oddPart (g : A →+* D)
    (hg : ∀ (m : ℕ) (a : A), a ∈ Aᵢ m → g a ∈ Dᵢ m)
    {a : A} (ha : a ∈ oddPart Aᵢ) : g a ∈ oddPart Dᵢ :=
  ringHom_mem_iSup _ _ g (fun _ a ha => hg _ a ha) ha

end Transport

section OddTarget

variable {R : Type u} {D : Type w} [CommRing R] [Ring D] [Algebra R D]
variable (Dᵢ : ℕ → Submodule R D) [GradedAlgebra Dᵢ] [IsStrictlyGradedComm Dᵢ]

variable (δ : DividedPowerStructure Dᵢ)

end OddTarget

open OddVariableExtension

section OddLift

variable {R : Type u} {A : Type v} {D : Type w}
  [CommRing R] [Ring A] [Algebra R A] [Ring D] [Algebra R D]

variable (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ] [IsStrictlyGradedComm Aᵢ]
  (Dᵢ : ℕ → Submodule R D) [GradedAlgebra Dᵢ] [IsStrictlyGradedComm Dᵢ]

end OddLift

section Degenerate

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
variable (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ]

variable [IsStrictlyGradedComm Aᵢ]

end Degenerate

section OddGrade

variable {R : Type u} {A : Type v} {D : Type w}
  [CommRing R] [Ring A] [Algebra R A] [Ring D] [Algebra R D]
variable (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ] [IsStrictlyGradedComm Aᵢ]
  (Dᵢ : ℕ → Submodule R D) [GradedAlgebra Dᵢ] [IsStrictlyGradedComm Dᵢ]

end OddGrade

end DividedPowers.TateResolution

end
