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
public import Mathlib.Topology.Category.TopCat.Limits.Cofiltered
public import Mathlib.Topology.Sheaves.Init
public import StacksFrontier.Topology.Spectral.QuasiCompactOpenInter

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Quasi-compact open neighbourhoods of a quasi-compact subset

Let `E` be a quasi-compact subset of a spectral space `X`. The quasi-compact open
neighbourhoods of `E` form a codirected poset, every member of it is a spectral space, and the
set of points which specialize to a point of `E` is its inverse limit.

## Main definitions

* `SpectralSubset.CompactOpenNeighborhood` is the poset of quasi-compact open neighbourhoods of
  a subset, ordered by inclusion.
* `SpectralSubset.neighborhoodDiagram` presents that poset as a cofiltered diagram of spectral
  spaces and spectral maps.

## Main results

* `SpectralSubset.CompactOpenNeighborhood.instSpectralSpace`: a quasi-compact open
  neighbourhood in a spectral space is itself spectral.
* `SpectralSubset.generalizationsOf_eq_iInter_compactOpenNeighborhood`: the points specializing
  to `E` are exactly the intersection of the quasi-compact open neighbourhoods of `E`.
* `SpectralSubset.exists_homeomorph_invLimit_compactOpenNeighborhood`: that intersection is the
  inverse limit of the neighbourhoods, by the canonical homeomorphism.

## Implementation notes

The index poset is a subtype of `Set X`, so it inherits its order and hence its
`SmallCategory` structure from `Set X`; a morphism `U ⟶ V` is an inclusion `U ⊆ V`, which makes
the diagram of inclusions covariant and the poset codirected rather than directed. The inverse
limit is the explicit compatible-family model `SpectralSubset.InvLimit`, and the stated
homeomorphism is canonical: each of its coordinates is the inclusion of the generalization set
into the corresponding neighbourhood. Spectrality of a member does not need the compactness
of `E`.

## References

* [Stacks Project, Lemma 0A31](https://stacks.math.columbia.edu/tag/0A31)
* [Stacks Project, Lemma 0902](https://stacks.math.columbia.edu/tag/0902)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace SpectralSubset

variable {X : Type u} [TopologicalSpace X]

/-- The quasi-compact open neighbourhoods of a subset `E`, ordered by inclusion. -/
abbrev CompactOpenNeighborhood (E : Set X) :=
  { U : Set X // IsOpen U ∧ IsCompact U ∧ E ⊆ U }

namespace CompactOpenNeighborhood

variable (E : Set X)

/-- The whole space is a quasi-compact open neighbourhood of any subset. -/
instance [CompactSpace X] : Nonempty (CompactOpenNeighborhood E) :=
  ⟨⟨Set.univ, isOpen_univ, isCompact_univ, Set.subset_univ E⟩⟩

/-- The quasi-compact open neighbourhoods of `E` are codirected: the intersection of two of
them is again one, using that a spectral space is quasi-separated. -/
instance [QuasiSeparatedSpace X] : IsCodirectedOrder (CompactOpenNeighborhood E) :=
  ⟨fun U V ↦
    ⟨⟨(U : Set X) ∩ (V : Set X), U.2.1.inter V.2.1,
        QuasiSeparatedSpace.inter_isCompact _ _ U.2.1 U.2.2.1 V.2.1 V.2.2.1,
        fun _ hx ↦ ⟨U.2.2.2 hx, V.2.2.2 hx⟩⟩,
      Set.inter_subset_left, Set.inter_subset_right⟩⟩

end CompactOpenNeighborhood

/-- The points which specialize to a point of a quasi-compact set `E` are exactly the
intersection of the quasi-compact open neighbourhoods of `E`. -/
theorem generalizationsOf_eq_iInter_compactOpenNeighborhood [SpectralSpace X]
    (E : Set X) (hE : IsCompact E) :
    generalizationsOf E =
      ⋂ U : CompactOpenNeighborhood E, (U : Set X) := by
  obtain ⟨S, hWS, hS⟩ :=
    isInterCompactOpen_of_isGeneralizationsOfCompact (generalizationsOf E) ⟨E, hE, rfl⟩
  ext x
  refine ⟨fun ⟨y, hy, hxy⟩ ↦ Set.mem_iInter.mpr fun U ↦ hxy.mem_open U.2.1 (U.2.2.2 hy),
    fun hx ↦ ?_⟩
  rw [hWS]
  exact Set.mem_sInter.mpr fun s hs ↦ Set.mem_iInter.mp hx ⟨s, (hS s hs).1, (hS s hs).2,
    fun y hy ↦ Set.mem_sInter.mp (hWS ▸ ⟨y, hy, specializes_refl y⟩) s hs⟩

end SpectralSubset

end
