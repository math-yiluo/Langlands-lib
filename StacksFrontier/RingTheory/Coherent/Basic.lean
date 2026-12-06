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
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Coherent modules and coherent rings

Let `R` be a ring. An `R`-module `M` is *coherent* if it is finitely generated and every finitely
generated submodule of `M` is finitely presented over `R`. A ring `R` is *coherent* if it is
coherent as a module over itself.

## Main definitions

* `Module.IsCoherent`: coherent modules.
* `IsCoherentRing`: coherent rings.

## Main results

* `isCoherent_of_fg_submodule`: a finitely generated submodule of a coherent module is coherent.
* `finite_ker_and_coherent_range_coker`: for `φ : N →ₗ[R] M` with `N` finite and `M` coherent,
  `ker φ` is finite while `range φ` and `M ⧸ range φ` are coherent.
* `coherent_ker_and_coker_of_coherent`: the kernel and cokernel of a map of coherent modules are
  coherent.
* `isCoherent_two_out_of_three`: in a short exact sequence `0 → M₁ → M₂ → M₃ → 0`, coherence of
  two of the three modules implies coherence of the third.
* `coherent_iff_finitePresentation_of_coherentRing`: over a coherent ring, a module is coherent if
  and only if it is finitely presented.
* `isCoherentRing_of_isNoetherianRing`: a Noetherian ring is a coherent ring.
* `isCoherentRing_iff_forall_fg_ideal_finitePresentation`: a ring is coherent if and only if every
  finitely generated ideal is finitely presented.
-/

@[expose] public section

@[expose] public section

/-- An `R`-module `M` is *coherent* if it is finitely generated and every
finitely generated submodule of `M` is finitely presented over `R`. -/
class Module.IsCoherent (R : Type*) (M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    Prop where
  /-- A coherent module is finitely generated. -/
  finite : Module.Finite R M
  /-- Every finitely generated submodule of a coherent module is finitely
  presented. -/
  fg_submodule_finitePresentation :
    ∀ (N : Submodule R M), N.FG → Module.FinitePresentation R N

/-- A ring `R` is a *coherent ring* if it is coherent as a module over itself. -/
class IsCoherentRing (R : Type*) [Ring R] : Prop where
  /-- A coherent ring is coherent as a module over itself. -/
  isCoherent : Module.IsCoherent R R

end
end

@[expose] public section

end

@[expose] public section

variable (R : Type*) [CommRing R]

end

@[expose] public section

/-- Every left Noetherian ring is a coherent ring. -/
@[stacks 05CY]
theorem isCoherentRing_of_isNoetherianRing (R : Type*) [Ring R] [IsNoetherianRing R] :
    IsCoherentRing R :=
  ⟨⟨inferInstance, fun N hN =>
    have := Module.Finite.iff_fg.mpr hN
    Module.finitePresentation_of_finite R N⟩⟩

end
