module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.ResidueField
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

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The size of a scheme (Stacks Section 000H)

The *size* of a scheme `S` is the cardinal
`max ℵ₀ (max #S.affineOpens (⨆ U : S.affineOpens, #Γ(S, U)))`, together with the three
inequalities `ℵ₀ ≤ size S`, `#S.affineOpens ≤ size S` and `#Γ(S, U) ≤ size S` that it
satisfies by construction.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Cardinal

namespace AlgebraicGeometry

/-- **The size of a scheme**, as defined in the opening text of Stacks Section 000H
(Section 3.9, before Lemma 3.9.1, Tag 000I).

The *size* of a scheme `S` is the maximum of `ℵ₀`, the cardinality of the set of
affine opens of `S`, and the supremum over affine opens `U ⊆ S` of the
cardinality of the ring of sections `Γ(S, U)`.

Every Section 3.9 size bound is stated in terms of this one cardinal, so the bounds
compose. -/
noncomputable def Scheme.size (S : Scheme.{u}) : Cardinal.{u} :=
  max Cardinal.aleph0
    (max (Cardinal.mk S.affineOpens)
      (⨆ U : S.affineOpens, Cardinal.mk Γ(S, U.1)))

/-- `ℵ₀ ≤ size S`. -/
theorem Scheme.aleph0_le_size (S : Scheme.{u}) : ℵ₀ ≤ S.size :=
  le_max_left _ _

/-- The number of affine opens of `S` is bounded by `size S`. -/
theorem Scheme.mk_affineOpens_le_size (S : Scheme.{u}) : #S.affineOpens ≤ S.size :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- The cardinality of the sections over any affine open is bounded by `size S`. -/
theorem Scheme.mk_sections_le_size (S : Scheme.{u}) (U : S.affineOpens) :
    #Γ(S, U.1) ≤ S.size :=
  (le_ciSup bddAbove_of_small U).trans ((le_max_right _ _).trans (le_max_right _ _))

end AlgebraicGeometry
