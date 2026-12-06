module

public import Mathlib.Tactic.CrossRefAttribute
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
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Length under restriction of scalars

Let `φ : R → S` be a ring map and let `M` be an `S`-module, regarded also as an `R`-module by
restriction of scalars along `φ`, so that `r • m = φ r • m` (`Module.compHom M φ`). Every
`S`-submodule of `M` is an `R`-submodule with the same carrier, so `length_S(M) ≤ length_R(M)`.
If `φ` is surjective the operators `r • -` are exactly the operators `s • -`, so the two
submodule lattices coincide and the two lengths are equal. Lengths are taken in `ℕ∞`.
-/

@[expose] public section

/-- If every submodule for one module structure on `M` is stable under the scalars of another,
the length for the first structure is at most that for the second. -/
private theorem length_le_of_smul_mem {R S : Type*} [CommRing R] [CommRing S]
    {M : Type*} [AddCommGroup M] [Module R M] [Module S M]
    (h : ∀ (N : Submodule S M) (r : R) (x : M), x ∈ N → r • x ∈ N) :
    Module.length S M ≤ Module.length R M :=
  WithBot.unbot_mono _ _ (Order.krullDim_le_of_strictMono
    (fun N : Submodule S M => { N.toAddSubmonoid with smul_mem' := fun r _ hm => h N r _ hm } :
      Submodule S M → Submodule R M)
    fun _ _ hab => ⟨fun _ hx => hab.le hx, fun h => hab.not_ge fun _ hx => h hx⟩)

/-- For a ring map `φ : R → S` and an `S`-module `M`, viewed as an `R`-module by restriction of
scalars along `φ`, the length over `R` is at least the length over `S`. -/
@[stacks 00IX "(1)"]
theorem Module.length_le_length_restrictScalars
    (R S : Type*) [CommRing R] [CommRing S] (φ : R →+* S)
    (M : Type*) [AddCommGroup M] [Module S M] :
    letI : Module R M := Module.compHom M φ
    Module.length S M ≤ Module.length R M := by
  let iR : Module R M := Module.compHom M φ
  exact length_le_of_smul_mem fun N r _ hm => N.smul_mem (φ r) hm

/-!
# Length equals dimension over the residue field

Let `R` be a commutative ring with maximal ideal `m`, and let `M` be an
`R`-module annihilated by `m`. Then the `R`-module length of `M` equals
the `R⧸m`-vector space dimension of `M`. Moreover, the length is finite
iff `M` is a finite `R`-module.
-/

@[expose] public section

/-!
# Length of a localization

For a multiplicative subset `S` of a commutative ring `R` and an `R`-module `M`, contraction
along the localization map embeds the lattice of `S⁻¹R`-submodules of `S⁻¹M` into the lattice
of `R`-submodules of `M`, so `length_{S⁻¹R}(S⁻¹M) ≤ length_R(M)`.
-/

@[expose] public section

open Submodule

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] (S : Submonoid R)
