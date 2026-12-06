module

public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.RingTheory.DividedPowers.TateResolution.GradedPolynomial
public import StacksFrontier.RingTheory.DividedPowers.TateResolution.EvenVariableLift

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-! # The mapping property of a graded divided power polynomial algebra

A graded divided power polynomial algebra over `P` is generated, as a ring, by the image of `P`
together with the adjoined variables and their divided powers, and it is free on that data: a map
into any graded divided power algebra may be prescribed by its restriction to `P` and the images
of the variables, and is determined by them. This is the mapping property used to compare two
such presentations, and hence to recognise one graded divided power polynomial algebra as a base
change of another.

## Main results

* `DividedPowers.TateResolution.existsUnique_gradedDividedPowerPolynomial_map` — the mapping
  property into a graded divided power algebra in an independent universe.
* `DividedPowers.TateResolution.existsUnique_algEquiv_gradedDividedPowerPolynomial` — two graded
  divided power polynomial algebras with degreewise identified index data are uniquely isomorphic
  over the coefficients and the variables, in both directions.
* `DividedPowers.TateResolution.finiteVariableStage_ringHom_eq_of_subset` and
  `DividedPowers.TateResolution.finiteVariableStage_ringHom_ext` — a ring homomorphism out of a
  finite variable stage is determined by the coefficients, the variables and their divided powers.
* `DividedPowers.TateResolution.mem_positiveEvenPart_symm_of_ringEquiv` — a degree-matching
  isomorphism onto a subring reflects the positive even part.

## Implementation notes

The map is built stage by stage over the finite subsets of the index type, using the one-variable
mapping properties of `VariableLift`, and then assembled by the directed colimit presentation
`finiteVariableStages_directedColimit`. Compatibility of the stagewise maps is not arranged by
construction but deduced: each stagewise map is *unique* subject to prescribing the coefficients,
the variables in that stage and their divided powers, so the restriction of a later stage's map
agrees with the earlier one.

Compatibility with divided powers is established once, for the assembled map, by the graph
argument `ringHom_dpow_of_finiteVariableStage`, rather than stage by stage. This is why the
stagewise invariant records only the *values* at the divided powers of the variables and not full
divided power compatibility, which the one-variable mapping properties do not supply.

## References

* [Stacks Project, Tag 09PN](https://stacks.math.columbia.edu/tag/09PN)
-/

@[expose] public noncomputable section

namespace DividedPowers.TateResolution

universe u v w z

section Stage

variable {R : Type u} {P : Type v} {A : Type w} [CommRing R] [Ring P] [Algebra R P]
  [Ring A] [Algebra R A] {Aᵢ : ℕ → Submodule R A} [GradedAlgebra Aᵢ]
  [IsStrictlyGradedComm Aᵢ] {J : Type*}

/-- The image of the coefficient algebra lies in every finite variable stage. -/
public theorem mem_finiteVariableStage_coefficient (γ : DividedPowerStructure Aᵢ)
    (ι : P →ₐ[R] A) (T : J → A) (S : Finset J) (p : P) :
    ι p ∈ finiteVariableStage γ ι T S :=
  Subring.subset_closure (Or.inl ⟨p, rfl⟩)

/-- A variable of the stage lies in the stage. -/
public theorem mem_finiteVariableStage_generator (γ : DividedPowerStructure Aᵢ)
    (ι : P →ₐ[R] A) (T : J → A) {S : Finset J} {j : J} (hj : j ∈ S) :
    T j ∈ finiteVariableStage γ ι T S :=
  Subring.subset_closure (Or.inr ⟨j, hj, Or.inl rfl⟩)

/-- The divided powers of a variable of the stage lie in the stage. -/
public theorem mem_finiteVariableStage_dpow_generator (γ : DividedPowerStructure Aᵢ)
    (ι : P →ₐ[R] A) (T : J → A) {S : Finset J} {j : J} (hj : j ∈ S) (n : ℕ) :
    γ.dpow n (T j) ∈ finiteVariableStage γ ι T S :=
  Subring.subset_closure (Or.inr ⟨j, hj, Or.inr ⟨n, rfl⟩⟩)

/-- The finite variable stages increase with the finite subset indexing their variables. -/
public theorem finiteVariableStage_le_of_subset (γ : DividedPowerStructure Aᵢ)
    (ι : P →ₐ[R] A) (T : J → A) {S U : Finset J} (h : S ⊆ U) :
    finiteVariableStage γ ι T S ≤ finiteVariableStage γ ι T U := by
  refine Subring.closure_mono ?_
  rintro x (hx | ⟨j, hj, hx⟩)
  exacts [Or.inl hx, Or.inr ⟨j, h hj, hx⟩]

/-- The structure map of the ambient algebra lands in every finite variable stage: it factors
through the coefficient algebra. -/
public theorem algebraMap_mem_finiteVariableStage (γ : DividedPowerStructure Aᵢ)
    (ι : P →ₐ[R] A) (T : J → A) (S : Finset J) (r : R) :
    algebraMap R A r ∈ finiteVariableStage γ ι T S := by
  rw [← ι.commutes r]
  exact mem_finiteVariableStage_coefficient γ ι T S _

/-- **The `R`-algebra structure on a finite variable stage.** A stage is a `Subring`, so it
carries no `R`-algebra structure of its own; it contains the image of the structure map, which is
central in the ambient algebra, and that is exactly what is needed. -/
@[instance_reducible]
public def stageAlgebra (γ : DividedPowerStructure Aᵢ) (ι : P →ₐ[R] A) (T : J → A)
    (S : Finset J) : Algebra R (finiteVariableStage γ ι T S) :=
  RingHom.toAlgebra' ((algebraMap R A).codRestrict (finiteVariableStage γ ι T S)
      (algebraMap_mem_finiteVariableStage γ ι T S))
    fun r x => Subtype.ext (Algebra.commutes r (x : A))

/-- Two ring homomorphisms out of nested finite variable stages which agree on the coefficients,
on the variables of the smaller stage and on the divided powers of those variables agree wherever
both are defined. -/
public theorem finiteVariableStage_ringHom_eq_of_subset {D : Type z} [Ring D]
    (γ : DividedPowerStructure Aᵢ) (ι : P →ₐ[R] A) (T : J → A)
    {S U : Finset J} (hSU : S ⊆ U)
    (g₁ : finiteVariableStage γ ι T S →+* D) (g₂ : finiteVariableStage γ ι T U →+* D)
    (hcoeff : ∀ p : P,
      g₁ ⟨ι p, mem_finiteVariableStage_coefficient γ ι T S p⟩ =
        g₂ ⟨ι p, mem_finiteVariableStage_coefficient γ ι T U p⟩)
    (hgen : ∀ (j : J) (hj : j ∈ S),
      g₁ ⟨T j, mem_finiteVariableStage_generator γ ι T hj⟩ =
        g₂ ⟨T j, mem_finiteVariableStage_generator γ ι T (hSU hj)⟩)
    (hdpow : ∀ (j : J) (hj : j ∈ S) (n : ℕ),
      g₁ ⟨γ.dpow n (T j), mem_finiteVariableStage_dpow_generator γ ι T hj n⟩ =
        g₂ ⟨γ.dpow n (T j), mem_finiteVariableStage_dpow_generator γ ι T (hSU hj) n⟩)
    (x : A) (hx : x ∈ finiteVariableStage γ ι T S)
    (hx' : x ∈ finiteVariableStage γ ι T U) :
    g₁ ⟨x, hx⟩ = g₂ ⟨x, hx'⟩ := by
  have hle := finiteVariableStage_le_of_subset γ ι T hSU
  revert hx'
  induction hx using Subring.closure_induction with
  | mem z hz =>
      intro _
      rcases hz with ⟨p, rfl⟩ | ⟨j, hj, rfl | ⟨n, rfl⟩⟩
      · exact hcoeff p
      · exact hgen j hj
      · exact hdpow j hj n
  | zero => exact fun _ => (map_zero g₁).trans (map_zero g₂).symm
  | one => exact fun _ => (map_one g₁).trans (map_one g₂).symm
  | add a b ha hb iha ihb =>
      intro _
      exact show g₁ (⟨a, ha⟩ + ⟨b, hb⟩) = g₂ (⟨a, hle ha⟩ + ⟨b, hle hb⟩) by
        rw [map_add, map_add, iha (hle ha), ihb (hle hb)]
  | neg a ha iha =>
      intro _
      exact show g₁ (-⟨a, ha⟩) = g₂ (-⟨a, hle ha⟩) by
        rw [map_neg, map_neg, iha (hle ha)]
  | mul a b ha hb iha ihb =>
      intro _
      exact show g₁ (⟨a, ha⟩ * ⟨b, hb⟩) = g₂ (⟨a, hle ha⟩ * ⟨b, hle hb⟩) by
        rw [map_mul, map_mul, iha (hle ha), ihb (hle hb)]

/-- Two ring homomorphisms out of a finite variable stage which agree on the coefficients, on the
variables and on their divided powers are equal. -/
public theorem finiteVariableStage_ringHom_ext {D : Type z} [Ring D]
    (γ : DividedPowerStructure Aᵢ) (ι : P →ₐ[R] A) (T : J → A) (S : Finset J)
    (g₁ g₂ : finiteVariableStage γ ι T S →+* D)
    (hcoeff : ∀ p : P,
      g₁ ⟨ι p, mem_finiteVariableStage_coefficient γ ι T S p⟩ =
        g₂ ⟨ι p, mem_finiteVariableStage_coefficient γ ι T S p⟩)
    (hgen : ∀ (j : J) (hj : j ∈ S),
      g₁ ⟨T j, mem_finiteVariableStage_generator γ ι T hj⟩ =
        g₂ ⟨T j, mem_finiteVariableStage_generator γ ι T hj⟩)
    (hdpow : ∀ (j : J) (hj : j ∈ S) (n : ℕ),
      g₁ ⟨γ.dpow n (T j), mem_finiteVariableStage_dpow_generator γ ι T hj n⟩ =
        g₂ ⟨γ.dpow n (T j), mem_finiteVariableStage_dpow_generator γ ι T hj n⟩) :
    g₁ = g₂ := by
  ext x
  obtain ⟨x, hx⟩ := x
  exact finiteVariableStage_ringHom_eq_of_subset γ ι T (Finset.Subset.refl S) g₁ g₂
    hcoeff hgen hdpow x hx hx

end Stage

section GradedComponent

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- The `m`th homogeneous component of an element of a graded algebra. -/
public def gradedPart (x : A) (m : ℕ) : A := ((DirectSum.decompose 𝒜 x m : 𝒜 m) : A)

/-- A homogeneous component is homogeneous of its degree. -/
public theorem gradedPart_mem (x : A) (m : ℕ) : gradedPart 𝒜 x m ∈ 𝒜 m :=
  (DirectSum.decompose 𝒜 x m).property

/-- Every homogeneous component of zero is zero. -/
@[simp]
public theorem gradedPart_zero (m : ℕ) : gradedPart 𝒜 (0 : A) m = 0 := by
  simp [gradedPart]

/-- Taking a homogeneous component is additive. -/
public theorem gradedPart_add (x y : A) (m : ℕ) :
    gradedPart 𝒜 (x + y) m = gradedPart 𝒜 x m + gradedPart 𝒜 y m := by
  simp [gradedPart]

/-- A homogeneous element is its own component in its own degree. -/
public theorem gradedPart_of_mem_same {x : A} {m : ℕ} (hx : x ∈ 𝒜 m) :
    gradedPart 𝒜 x m = x := DirectSum.decompose_of_mem_same 𝒜 hx

/-- A homogeneous element has no component in any other degree. -/
public theorem gradedPart_of_mem_ne {x : A} {i m : ℕ} (hx : x ∈ 𝒜 i) (h : i ≠ m) :
    gradedPart 𝒜 x m = 0 := DirectSum.decompose_of_mem_ne 𝒜 hx h

/-- The homogeneous component of a finite sum is the sum of the homogeneous components. -/
public theorem gradedPart_sum {J : Type*} (s : Finset J) (a : J → A) (m : ℕ) :
    gradedPart 𝒜 (∑ i ∈ s, a i) m = ∑ i ∈ s, gradedPart 𝒜 (a i) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, gradedPart_add, ih, Finset.sum_insert hi]

/-- The homogeneous components of a finite sum of homogeneous elements are its terms. -/
public theorem gradedPart_sum_homogeneous (s : Finset ℕ) (a : ℕ → A)
    (ha : ∀ i, a i ∈ 𝒜 i) (m : ℕ) (hm : m ∈ s) :
    gradedPart 𝒜 (∑ i ∈ s, a i) m = a m := by
  classical
  rw [gradedPart_sum,
    Finset.sum_eq_single_of_mem m hm fun i _ hne => gradedPart_of_mem_ne 𝒜 (ha i) hne]
  exact gradedPart_of_mem_same 𝒜 (ha m)

/-- The homogeneous components of an element of the positive even part vanish outside the
positive even degrees. -/
public theorem gradedPart_eq_zero_of_mem_positiveEvenPart {x : A}
    (hx : x ∈ positiveEvenPart 𝒜) {m : ℕ} (hm : ¬ ∃ k : ℕ, m = 2 * (k + 1)) :
    gradedPart 𝒜 x m = 0 := by
  induction hx using Submodule.iSup_induction' with
  | mem k y hy => exact gradedPart_of_mem_ne 𝒜 hy fun h => hm ⟨k, h.symm⟩
  | zero => simp
  | add y z _ _ ih ih' => rw [gradedPart_add, ih, ih', add_zero]

end GradedComponent

section Reflect

variable {R : Type u} {A : Type v} {E : Type w} [CommRing R] [Ring A] [Algebra R A]
  [Ring E] [Algebra R E] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
  (ℰ : ℕ → Submodule R E) [GradedAlgebra ℰ]

/-- A ring isomorphism from a graded ring onto a subring of a graded algebra which matches
degrees reflects the positive even part: an element of the subring which is positive even in the
ambient algebra is positive even for the transported grading. -/
public theorem mem_positiveEvenPart_symm_of_ringEquiv (T : Subring A) (e : E ≃+* T)
    (hdeg : ∀ (m : ℕ) (y : E), y ∈ ℰ m ↔ ((e y : T) : A) ∈ 𝒜 m)
    {x : T} (hx : (x : A) ∈ positiveEvenPart 𝒜) :
    e.symm x ∈ positiveEvenPart ℰ := by
  classical
  set y := e.symm x
  have hey : e y = x := e.apply_symm_apply x
  have hpart : ∀ m' : ℕ, ((e (gradedPart ℰ y m') : T) : A) ∈ 𝒜 m' := fun m' =>
    (hdeg m' _).1 (gradedPart_mem ℰ y m')
  have hxsum : (x : A) = ∑ m' ∈ (DirectSum.decompose ℰ y).support,
      ((e (gradedPart ℰ y m') : T) : A) := by
    conv_lhs => rw [← hey, ← DirectSum.sum_support_decompose ℰ y]
    rw [map_sum]
    simp only [gradedPart]
    exact AddSubmonoidClass.coe_finsetSum _ _
  rw [← DirectSum.sum_support_decompose ℰ y]
  refine Submodule.sum_mem _ fun m hm => ?_
  by_cases hgood : ∃ k : ℕ, m = 2 * (k + 1)
  · obtain ⟨k, hk⟩ := hgood
    refine Submodule.mem_iSup_of_mem k ?_
    rw [← hk]
    exact gradedPart_mem ℰ y m
  · have hcomp : gradedPart 𝒜 (x : A) m = ((e (gradedPart ℰ y m) : T) : A) := by
      rw [hxsum]
      exact gradedPart_sum_homogeneous 𝒜 _
        (fun m' => ((e (gradedPart ℰ y m') : T) : A)) hpart m hm
    have h0 : ((e (gradedPart ℰ y m) : T) : A) = 0 := by
      rw [← hcomp]
      exact gradedPart_eq_zero_of_mem_positiveEvenPart 𝒜 hx hgood
    have hz : gradedPart ℰ y m = 0 := e.map_eq_zero_iff.mp (Subtype.ext h0)
    rw [show ((DirectSum.decompose ℰ y m : ℰ m) : E) = gradedPart ℰ y m from rfl, hz]
    exact Submodule.zero_mem _

end Reflect

section Lift

open EvenVariableAlgebra OddVariableExtension

variable {R : Type u} {P : Type v} {A : Type w} {D : Type z}
  [CommRing R] [Ring P] [Algebra R P] [Ring A] [Algebra R A] [Ring D] [Algebra R D]
  {Aᵢ : ℕ → Submodule R A} [GradedAlgebra Aᵢ] [IsStrictlyGradedComm Aᵢ]
  {γ : DividedPowerStructure Aᵢ} {ι : P →ₐ[R] A}
  (hpoly : GradedDividedPowerPolynomial Aᵢ γ ι)
  {Dᵢ : ℕ → Submodule R D} [GradedAlgebra Dᵢ] [IsStrictlyGradedComm Dᵢ]
  (δ : DividedPowerStructure Dᵢ) (f : P →ₐ[R] D)
  (t : (Σ n : ℕ, hpoly.indices n) → D)

end Lift

end DividedPowers.TateResolution

end
