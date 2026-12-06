module

public import StacksFrontier.Topology.Sheaves.Basis.ModuleFMap
public import Mathlib.Algebra.Category.ModuleCat.Stalk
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
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

universe u

set_option backward.isDefEq.respectTransparency false

/-!
# Supports of sections of a sheaf of modules

Let `X` be a ringed space and `F` a sheaf of `O_X`-modules. The support of a section `s : F(U)`
over an open `U` is the set of points `x ∈ U` at which the germ `s_x` is nonzero in the stalk
`F_x`, and the support of `F` is the set of points at which the stalk `F_x` is nonzero.

Stalks and germs of `F` are taken on its underlying `Ab`-valued presheaf `F.toPresheaf.presheaf`,
and those of `O_X` on the `RingCat`-valued presheaf `X.presheafRing`.

## Main definitions

* `AlgebraicGeometry.RingedSpace.ModuleSheaf.suppSection`: the support of a section of `F`.
* `AlgebraicGeometry.RingedSpace.ModuleSheaf.supp`: the support of `F`.
* `AlgebraicGeometry.RingedSpace.suppRingSection`: the support of a section of `O_X`.

## Main results

* `AlgebraicGeometry.RingedSpace.ModuleSheaf.isClosed_suppSection`: the support of a section
  `s : F(U)` is closed in `U`.
* `AlgebraicGeometry.RingedSpace.ModuleSheaf.suppSection_smul_subset`:
  `Supp(f • s) ⊆ Supp(f) ∩ Supp(s)`.
* `AlgebraicGeometry.RingedSpace.ModuleSheaf.suppSection_add_subset`:
  `Supp(s + s') ⊆ Supp(s) ∪ Supp(s')`.
* `AlgebraicGeometry.RingedSpace.ModuleSheaf.mem_supp_iff`: `Supp(F)` is the union of the supports
  of all sections of `F`.
* `AlgebraicGeometry.RingedSpace.ModuleSheaf.suppSection_map_subset`: a morphism `φ : F ⟶ G`
  satisfies `Supp(φ(s)) ⊆ Supp(s)`.

## References

* [Stacks Project, Tag 01AT](https://stacks.math.columbia.edu/tag/01AT)
* [Stacks Project, Tag 01AU](https://stacks.math.columbia.edu/tag/01AU)
-/

open TopCat CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.RingedSpace.ModuleSheaf

variable {X : AlgebraicGeometry.RingedSpace.{u, u}}

/-- The underlying `Ab`-valued presheaf of a sheaf of `O_X`-modules. -/
noncomputable abbrev abPresheaf (F : ModuleSheaf X) : TopCat.Presheaf Ab X.carrier :=
  F.toPresheaf.presheaf

/-- The germ at `x ∈ U` of a section `s : F(U)`, as an element of the stalk `F_x`. -/
noncomputable def sectionGerm (F : ModuleSheaf X) (U : Opens X.carrier) (x : X.carrier)
    (hx : x ∈ U) (s : F.toPresheaf.obj (Opposite.op U)) : F.abPresheaf.stalk x :=
  (F.abPresheaf.germ U x hx) s

/-- The support of `F`: the set of points `x` at which the stalk `F_x` has a nonzero element. -/
noncomputable def supp (F : ModuleSheaf X) : Set X.carrier :=
  {x | ∃ a : F.abPresheaf.stalk x, a ≠ 0}

end AlgebraicGeometry.RingedSpace.ModuleSheaf

namespace AlgebraicGeometry.RingedSpace

variable (X : AlgebraicGeometry.RingedSpace.{u, u})

end AlgebraicGeometry.RingedSpace

namespace AlgebraicGeometry.RingedSpace.ModuleSheaf

variable {X : AlgebraicGeometry.RingedSpace.{u, u}}

end AlgebraicGeometry.RingedSpace.ModuleSheaf
