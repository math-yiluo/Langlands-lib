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
public import Std.Tactic.BVDecide.Normalize.Prop
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Finite unions of locally closed subsets meeting an irreducible set

For an irreducible subset `Z` of a topological space `X` and a subset `E` that is a finite
union of locally closed subsets, the intersection `E ∩ Z` contains an open dense subset of
`Z` exactly when it is dense in `Z`, and — if `Z` has a generic point `ξ` — exactly when
`ξ ∈ E`.

## Main definitions

* `IsFiniteUnionLocallyClosed`: a subset is a union of finitely many locally closed subsets.
* `IsOpenDenseSubsetOf`: a subset of `Z` that is open in the subspace topology of `Z` and
  dense in `Z`.

## Main results

* `irreducible_subset_finite_iUnion_closed`: an irreducible set contained in a finite union
  of closed sets is contained in one of them.
* `irreducible_subset_closure_open_inter`: for irreducible `Z` and open `U` with `U ∩ Z`
  nonempty, `Z ⊆ closure (U ∩ Z)`.
* `open_dense_iff_dense`: `E ∩ Z` contains an open dense subset of `Z` iff it is dense in `Z`.
* `tfae_with_generic_point`: for `Z` with generic point `ξ`, the two conditions above are
  also equivalent to `ξ ∈ E`.
-/

@[expose] public section

open Set Topology

variable {X : Type*} [TopologicalSpace X]

/-- An irreducible subset contained in a finite union of closed sets is
contained in one of them. -/
lemma irreducible_subset_finite_iUnion_closed
    {Y : Type*} [TopologicalSpace Y] {Z : Set Y} (hZ : IsIrreducible Z)
    {n : ℕ} (F : Fin n → Set Y) (hF : ∀ i, IsClosed (F i))
    (hsub : Z ⊆ ⋃ i, F i) :
    ∃ i, Z ⊆ F i := by
  classical
  let t : Finset (Set Y) := Finset.univ.image F
  obtain ⟨z, hz, hZz⟩ := isIrreducible_iff_sUnion_isClosed.mp hZ t
    (by
      intro z hz
      simp only [Finset.mem_image, Finset.mem_univ, true_and, t] at hz
      obtain ⟨i, rfl⟩ := hz
      exact hF i)
    (fun x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hsub hx)
      exact ⟨F i, by simp [t], hi⟩)
  simp only [Finset.mem_image, Finset.mem_univ, true_and, t] at hz
  obtain ⟨i, rfl⟩ := hz
  exact ⟨i, hZz⟩
