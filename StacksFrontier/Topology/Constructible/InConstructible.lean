module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# A constructible subset of a constructible set is constructible

Let `X` be a topological space with a basis of quasi-compact opens. Let `E ⊆ X` be
constructible in `X`, and let `F ⊆ E` be constructible in the topological subspace `E`. Then
`F`, viewed as a subset of `X` via the inclusion `E ↪ X`, is constructible in `X`.

## Main definitions

* `IsConstructibleSet`: a finite union `⋃ i, U i ∩ (V i)ᶜ` of differences of retrocompact
  opens.

## Main results

* `isConstructibleSet_iff_isConstructible`: `IsConstructibleSet` agrees with Mathlib's
  `Topology.IsConstructible`.
* `isConstructible_preimage_inclusion`: for `S ⊆ E` with `S` constructible and `E`
  retrocompact in a prespectral space, the restriction to `↥S` of a constructible subset of
  `↥E` is constructible.
* `isConstructibleSet_of_isConstructibleSet_in_constructible`: the image in `X` of a
  constructible subset of a constructible subset `E ⊆ X` is constructible.
-/

@[expose] public section

open Set Topology TopologicalSpace

universe u

variable {X : Type u} [TopologicalSpace X]

/-- A subset `E ⊆ X` is *constructible* in the Stacks-Project sense if it is a
finite indexed union `⋃ i, U i ∩ (V i)ᶜ`, where each `U i, V i` is open and
retrocompact in `X`. -/
def IsConstructibleSet (E : Set X) : Prop :=
  ∃ (n : ℕ) (U V : Fin n → Set X),
    (∀ i, IsOpen (U i)) ∧ (∀ i, IsRetrocompact (U i)) ∧
    (∀ i, IsOpen (V i)) ∧ (∀ i, IsRetrocompact (V i)) ∧
    E = ⋃ i, U i ∩ (V i)ᶜ

/-! ### Equivalence with Mathlib's `Topology.IsConstructible` -/

/-- The difference `U ∩ Vᶜ` of two retrocompact open sets is constructible. -/
lemma isConstructible_inter_compl {U V : Set X} (hUopen : IsOpen U) (hUretro : IsRetrocompact U)
    (hVopen : IsOpen V) (hVretro : IsRetrocompact V) : IsConstructible (U ∩ Vᶜ) := by
  rw [← Set.sdiff_eq]
  exact (hUretro.isConstructible hUopen).sdiff (hVretro.isConstructible hVopen)

/-- A finite union of differences `U i ∩ (V i)ᶜ` of retrocompact open sets is constructible. -/
lemma isConstructible_iUnion_inter_compl {n : ℕ} {U V : Fin n → Set X}
    (hUopen : ∀ i, IsOpen (U i)) (hUretro : ∀ i, IsRetrocompact (U i))
    (hVopen : ∀ i, IsOpen (V i)) (hVretro : ∀ i, IsRetrocompact (V i)) :
    IsConstructible (⋃ i, U i ∩ (V i)ᶜ) :=
  IsConstructible.iUnion fun i =>
    isConstructible_inter_compl (hUopen i) (hUretro i) (hVopen i) (hVretro i)

/-- An `IsConstructibleSet` (finite union of open-retrocompact differences) is
a `Topology.IsConstructible` set. -/
lemma isConstructible_of_isConstructibleSet {E : Set X}
    (hE : IsConstructibleSet E) : IsConstructible E := by
  obtain ⟨n, U, V, hUo, hUr, hVo, hVr, hEeq⟩ := hE
  rw [hEeq]
  exact isConstructible_iUnion_inter_compl hUo hUr hVo hVr

/-- Union of two `IsConstructibleSet`s is `IsConstructibleSet`. -/
lemma IsConstructibleSet.union {A B : Set X}
    (hA : IsConstructibleSet A) (hB : IsConstructibleSet B) :
    IsConstructibleSet (A ∪ B) := by
  obtain ⟨nA, UA, VA, hUAo, hUAr, hVAo, hVAr, hAeq⟩ := hA
  obtain ⟨nB, UB, VB, hUBo, hUBr, hVBo, hVBr, hBeq⟩ := hB
  refine ⟨nA + nB, Fin.append UA UB, Fin.append VA VB, ?_, ?_, ?_, ?_, ?_⟩
  iterate 4 intro k; induction k using Fin.addCases <;> simp [*]
  · rw [hAeq, hBeq]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff]
    refine ⟨fun h => h.elim
      (fun ⟨i, hi⟩ => ⟨Fin.castAdd nB i, by simpa [Fin.append_left] using hi⟩)
      (fun ⟨j, hj⟩ => ⟨Fin.natAdd nA j, by simpa [Fin.append_right] using hj⟩), ?_⟩
    rintro ⟨k, hk⟩
    induction k using Fin.addCases with
    | left i => exact Or.inl ⟨i, by simpa [Fin.append_left] using hk⟩
    | right j => exact Or.inr ⟨j, by simpa [Fin.append_right] using hk⟩

/-! ### Constructible subsets of subspaces -/

/-! ### Images of constructible subsets -/

/-! ### Main theorem -/
