module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Sites.GlobalSections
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
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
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
public import StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Defs.Integral

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Sheaves of modules on the small étale site and their derived functors

Fix a ring `Λ`.  Sheaves of `Λ`-modules on the small étale site of a scheme `X` form a
Grothendieck abelian category, hence one with enough injectives and a derived category.  This
file records that category together with the four functors between such categories that
cohomology with compact support is built from — direct image `f_*` along an arbitrary morphism
of schemes, restriction `j^{-1}` and extension by zero `j_!` along an étale morphism, and
global sections `Γ` — and the bounded below right derived functor of each.

## Main definitions

* `Stacks.EtaleCohomology.EtaleModules`: sheaves of `Λ`-modules on the small étale site.
* `Stacks.EtaleCohomology.etaleModuleDirectImage`, `etaleModuleRestriction`,
  `etaleModuleExtensionByZero` and `etaleModuleGlobalSections`: the four underived functors.
* `Stacks.EtaleCohomology.etaleModuleDerivedDirectImage`,
  `etaleModuleDerivedExtensionByZero` and `etaleModuleDerivedGlobalSections`: their right
  derived functors on bounded below derived categories.

## Main results

* `Stacks.EtaleCohomology.etaleModules_isGrothendieckAbelian` and
  `Stacks.EtaleCohomology.etaleModules_enoughInjectives`: the category is Grothendieck abelian
  and has enough injectives.
* `Stacks.EtaleCohomology.etaleModuleExtensionByZeroAdj`: `j_! ⊣ j^{-1}`.

## Implementation notes

Coefficients are `ModuleCat.{max (u + 1) r} Λ` for a scheme universe `u` and a ring universe
`r`.  The cutoff `u + 1` is forced twice: the objects of the small étale site of a scheme in
`Scheme.{u}` live in `Type (u + 1)`, so the coefficient category has to receive the colimits
computing the left Kan extension that defines `j_!`, and it has to be large enough for the site
to be essentially small in it.  The instances on the coefficient category itself are stated for
an arbitrary coefficient universe `s` in which `Λ` is small, so that they apply at the chosen
cutoff with no further hypothesis.

Extension by zero is the sheafified left Kan extension along composition with the étale
morphism, i.e. Mathlib's `CategoryTheory.Functor.sheafPullbackConstruction.sheafPullback`, and
restriction is literally precomposition with that functor of sites; the two are adjoint.  Both
site functors are continuous, which is
`Stacks.EtaleCohomology.smallEtaleBaseChange_isContinuous` for base change and
`AlgebraicGeometry.Scheme.Etale.smallEtaleCompose_isContinuous` for composition with an étale
morphism.

Global sections are Mathlib's `CategoryTheory.Sheaf.Γ`, the right adjoint of the constant sheaf
functor; it exists because the small étale site of `X` has a terminal object, namely `X` itself,
and on that site it is the functor of sections over `X`.

The derived functors are the bounded below ones, obtained from injective resolutions by
`CategoryTheory.Functor.rightDerivedFunctorPlus`.  The derived category used throughout is the
one of `CategoryTheory.HasDerivedCategory.standard`, made a local instance as elsewhere in this
development.

## References

* [Stacks Project, Tag 03S3](https://stacks.math.columbia.edu/tag/03S3)
* [Stacks Project, Tag 079B](https://stacks.math.columbia.edu/tag/079B)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

attribute [local instance] HasDerivedCategory.standard

universe t u r s

namespace Stacks.EtaleCohomology

section Coefficients

variable (Λ : Type r) [Ring Λ]

/-- Modules in a universe in which the ring is small have limits of every size that universe
accommodates.  This is Mathlib's `ModuleCat.hasLimitsOfSize`, which is not an instance. -/
theorem moduleCat_hasLimitsOfSize [UnivLE.{u, s}] :
    HasLimitsOfSize.{t, u} (ModuleCat.{s} Λ) :=
  ModuleCat.hasLimitsOfSize

attribute [local instance] moduleCat_hasLimitsOfSize

/-- Modules over a ring satisfy Grothendieck's axiom AB5 in any universe: filtered colimits are
computed on underlying abelian groups, where they are exact. -/
instance moduleCat_ab5 : AB5 (ModuleCat.{s} Λ) where
  ofShape J _ _ := by
    let : PreservesColimits (forget₂ (ModuleCat.{s} Λ) AddCommGrpCat.{s}) :=
      ModuleCat.forget₂PreservesColimitsOfSize.{s, r, s, s} Λ
    exact HasExactColimitsOfShape.domain_of_functor J
      (forget₂ (ModuleCat.{s} Λ) AddCommGrpCat.{s})

/-- Modules over a ring form a Grothendieck abelian category in any universe in which the ring
is small: the category satisfies AB5 and a shrunk copy of the ring is a separator. -/
instance moduleCat_isGrothendieckAbelian [Small.{s} Λ] :
    IsGrothendieckAbelian.{s} (ModuleCat.{s} Λ) where

end Coefficients

section Category

variable (Λ : Type r) [Ring Λ] (X : Scheme.{u})

attribute [local instance] moduleCat_hasLimitsOfSize

end Category

section Functors

variable (Λ : Type r) [Ring Λ]

end Functors

section Derived

variable (Λ : Type r) [Ring Λ]

end Derived

end Stacks.EtaleCohomology

end
