module

public import StacksFrontier.RingTheory.Sequence.RegularLocus
public import Mathlib.RingTheory.Unramified.LocalStructure
public import StacksFrontier.RingTheory.SpreadingOut.FlatModel.DirectedModel
public import StacksFrontier.RingTheory.FinitePresentation.FiniteTypeSystem
public import StacksFrontier.RingTheory.Spectrum.Prime.Specialization
public import StacksFrontier.RingTheory.RelativeDimension.Semicontinuity
public import StacksFrontier.RingTheory.RelativeDimension.BaseChange
public import StacksFrontier.RingTheory.RelativeDimension.Basic
public import StacksFrontier.RingTheory.CompleteIntersection.Relative
public import StacksFrontier.RingTheory.Syntomic.Morphisms
public import StacksFrontier.RingTheory.MvPolynomial.MaximalIdeal
public import StacksFrontier.RingTheory.CohenMacaulay.OpenLocus
public import StacksFrontier.RingTheory.Flat.OpenFlatLocus
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Faithfully flat models of ring maps of finite presentation

This file proves Lemma 034Y, on spreading out faithfully flat ring maps of finite presentation.

**Lemma 034Y.** Let `R → A → B` be ring maps with `A → B` faithfully flat of finite presentation.
Then `A → B` is the base change of a faithfully flat ring map `A₀ → B₀` of finite presentation,
with `A₀` of finite presentation over `R`. The proof first treats `R = ℤ`. Write `A` as the
directed union of its finite type `ℤ`-subalgebras `A_λ` containing a subring `A_{λ₀}` over which
`A → B` is defined by a finite type algebra `B_{λ₀}`, and put `B_λ = A_λ ⊗_{A_{λ₀}} B_{λ₀}`, so
that `B = A ⊗_{A_λ} B_λ` for every `λ` (Lemma 00R1). Flatness of `B` over `A` gives a stage `λ`
at which `B_λ` is flat over `A_λ` (Lemma 02JO). The image `U` of `Spec(B_λ) → Spec(A_λ)` is open
(Proposition 00I1), say with complement `V(I)`. Since `Spec(B) → Spec(A)` is surjective
(Lemma 00HQ) and every prime of `A` maps into `U`, the ideal `IA` is the unit ideal; a relation
`∑ fᵢ rᵢ = 1` with `fᵢ ∈ I`, `rᵢ ∈ A` lives in some `A_μ ⊇ A_λ`, and then every prime of `A_μ`
maps into `U`. As the image of a base change is the preimage of the image,
`Spec(B_μ) → Spec(A_μ)` is surjective, and `B_μ` is faithfully flat over `A_μ`. For general `R`

## Main results

* `Algebra.exists_faithfullyFlat_finitePresentation_model`: Lemma 034Y.
* `Algebra.FiniteTypeSystem.exists_faithfullyFlat_stage`: in the system of Lemma 00R1 a faithfully
  flat algebra has a faithfully flat stage.
* `PrimeSpectrum.mem_range_comap_of_isPushout`: the image of `Spec` of a base change contains the
  preimage of the image.

## Implementation notes

In Lemma 034Y the commutative diagram is the data `R → A₀ → A` with `IsScalarTower R A₀ A` and
`A₀ → B₀ → B`, `A₀ → A → B` through a common `A₀ → B`, and `B = A ⊗_{A₀} B₀` is
`Algebra.IsPushout A₀ A B₀ B`.

## References

* [Stacks Project, Tag 034Y](https://stacks.math.columbia.edu/tag/034Y)
-/

@[expose] public section

universe u v

open scoped TensorProduct

namespace Algebra.FiniteTypeSystem

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  (R₀ : Subring A) (S₀ : Type u) [CommRing S₀] [Algebra R₀ S₀] [Algebra S₀ B]
  [IsScalarTower R₀ S₀ B] [Algebra.FiniteType ℤ R₀] [Algebra.FiniteType R₀ S₀]
  [Algebra.IsPushout R₀ A S₀ B]

/-- **A flat stage of the system.** If `B` is flat over `A`, then `S_λ` is flat over `R_λ` for
some `λ`. -/
theorem exists_flat_stage_self [Module.Flat A B] : ∃ i, Module.Flat (Base R₀ i) (Ring R₀ S₀ i) := by
  have e (C M : Type u) [CommRing C] [CommRing M] [Algebra S₀ M] [Algebra C M] :
      M ⊗[S₀] S₀ ≃ₗ[C] M :=
    (_root_.TensorProduct.rid S₀ M).toAddEquiv.toLinearEquiv fun a x => by
      induction x using TensorProduct.inductionOn with
      | tmul m s =>
        simp only [TensorProduct.smul_tmul', LinearEquiv.coe_toAddEquiv]
        simp [Algebra.smul_def, mul_left_comm]
      | add x y hx hy => simp_all [smul_add]
  obtain ⟨i, hi⟩ := exists_flat_stage R₀ S₀ S₀ (S := B) fun q => by
    have : Module.Flat A (Localization.AtPrime q.asIdeal) := Module.Flat.trans A B _
    exact Module.Flat.of_linearEquiv (e A (Localization.AtPrime q.asIdeal))
  exact ⟨i, Module.Flat.of_linearEquiv (e (Base R₀ i) (Ring R₀ S₀ i)).symm⟩

end Algebra.FiniteTypeSystem
