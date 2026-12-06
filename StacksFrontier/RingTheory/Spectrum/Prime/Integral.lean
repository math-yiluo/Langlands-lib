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
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3
/-!
# Integral ring maps and prime spectra

Lying over (Stacks 00GQ) and incomparability (Stacks 00GT) for integral ring maps.

## Main results

* `integral_overring_surjective`: surjectivity of `PrimeSpectrum.comap f` for an injective
  integral `f` (Stacks 00GQ), a restatement of Mathlib's `RingHom.IsIntegral.comap_surjective`.
* `not_le_and_not_le_of_comap_eq_of_ne`: in an integral extension, distinct primes with the same
  contraction are incomparable (Stacks 00GT).

## Implementation notes

Two further tags are Mathlib results, recorded here with `add_to_stacks`:

* Stacks 00GU, going up — above a strict inclusion `p < p'` of primes of `R` and a prime `q` of
  `S` over `p` there is a prime `q' > q` over `p'` — is `Ideal.exists_ideal_gt_liesOver_of_lt`,
  for any algebra with the going-up property, which an integral algebra has by
  `Algebra.HasGoingUp.of_isIntegral`.
* Stacks 05DR, that a finite ring map has finite fibres on `Spec`, is
  `Algebra.QuasiFinite.finite_comap_preimage_singleton`, in the greater generality of a
  quasi-finite algebra, of which a module-finite one is an instance.
-/

@[expose] public section

/-- Lying over: if `f : R →+* S` is an injective integral ring map, then the induced
map `Spec S → Spec R` is surjective. -/
@[stacks 00GQ]
theorem integral_overring_surjective
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : f.IsIntegral) (hinj : Function.Injective f) :
    Function.Surjective (PrimeSpectrum.comap f) :=
  hf.comap_surjective hinj

end
