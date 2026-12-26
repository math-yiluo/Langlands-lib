import Langlands.Stabilization.Spectral.SharpGlobal
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # The finite sharp quotient and character average of MW X.8.2 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical RestrictedProduct

namespace Langlands.Stabilization.Spectral

open Global GroupScheme

universe w

namespace Sharp

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- The sharp group over the displayed places. -/
abbrev Displayed (D : AdelicTwist F G) (V : Finset (Place F)) := ∀ u : V, Local D u

namespace GlobalAction

variable {D : AdelicTwist F G} (A : GlobalAction.{w} D) (V : Finset (Place F))

/-- Rational sharp points integral outside the displayed places. -/
def integralPoints : Subgroup (Points D.theta.asIso) where
  carrier := {d | ∀ u ∉ V, A.diagonal d u ∈ A.K u}
  one_mem' := by intro u _; rw [map_one]; exact (A.K u).one_mem
  mul_mem' := by
    intro _ _ hx hy u hu
    rw [map_mul]
    exact (A.K u).mul_mem (hx u hu) (hy u hu)
  inv_mem' := by intro _ hx u hu; rw [map_inv]; exact (A.K u).inv_mem (hx u hu)

def diagAt : A.integralPoints V →* Displayed D V where
  toFun d u := A.diagonal d.val u
  map_one' := by ext u : 1; change A.diagonal 1 u = _; rw [map_one]; rfl
  map_mul' x y := by
    funext u
    change A.diagonal (x.val * y.val) u = _
    rw [map_mul]
    rfl

/-- The printed quotient of X.8.2, reading `G(F_V)` by its image. -/
abbrev LocalQuotient := ∀ u : V, (A.action u).Q

def coordinates : Displayed D V →* A.LocalQuotient V where
  toFun x u := (A.action u).quotientMap (x u)
  map_one' := funext fun u => map_one (A.action u).quotientMap
  map_mul' x y := funext fun u => map_mul (A.action u).quotientMap (x u) (y u)

abbrev PrintedLifts :=
  {s : A.LocalQuotient V → Displayed D V // Function.RightInverse s (A.coordinates V)}

def printedMean (f : A.LocalQuotient V → ℂ) : ℂ :=
  (Fintype.card (A.LocalQuotient V) : ℂ)⁻¹ * ∑ q, f q

/-- Further divide the printed quotient by the residual diagonal. -/
abbrev HV := A.LocalQuotient V ⧸ ((A.coordinates V).comp (A.diagAt V)).range

def classOf : Displayed D V →* A.HV V :=
  (QuotientGroup.mk' _).comp (A.coordinates V)

abbrev Lifts := {s : A.HV V → Displayed D V // Function.RightInverse s (A.classOf V)}

/-- Normalized counting measure on the finite quotient. -/
def mean (f : A.HV V → ℂ) : ℂ :=
  letI := Fintype.ofFinite (A.HV V)
  (Fintype.card (A.HV V) : ℂ)⁻¹ * ∑ h, f h

variable {V}

def evalAt (χ : A.C V) : Displayed D V →* ℂˣ where
  toFun x := ∏ u : V, A.component χ u (x u)
  map_one' := by simp
  map_mul' x y := by simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]

end GlobalAction

end Sharp

open Sharp

/-- The quotient, its kernel, and the projection rule for characters
extending the same `ω`, for any choice of representatives. -/
def SharpQuotientStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} (A : GlobalAction.{w} D)
    (V : Finset (Place F)),
    Finite (A.HV V) ∧ Function.Surjective (A.classOf V) ∧
    (∀ x, A.classOf V x = 1 ↔ ∃ d : A.integralPoints V,
      ∀ u : V, x u * (A.diagAt V d u)⁻¹ ∈ (rational (D.localTwist u)).range) ∧
    (∀ χ : A.C V, ∀ d, A.evalAt χ (A.diagAt V d) = 1) ∧
    (∀ ξ χ : A.C V, ∀ x y, A.classOf V x = A.classOf V y →
      (A.evalAt ξ / A.evalAt χ) x = (A.evalAt ξ / A.evalAt χ) y) ∧
    (A.Large V → ∀ ξ χ : A.C V, ∀ s : A.Lifts V,
      A.mean V (fun h => ((A.evalAt ξ / A.evalAt χ) (s.val h) : ℂ)) =
        if χ = ξ then 1 else 0) ∧
    Function.Surjective (A.coordinates V) ∧
    (∀ x, A.coordinates V x = 1 ↔ ∀ u : V, x u ∈ (rational (D.localTwist u)).range) ∧
    ∀ f : Displayed D V → ℂ, (∀ x y, A.classOf V x = A.classOf V y → f x = f y) →
      ∀ (s : A.PrintedLifts V) (t : A.Lifts V),
        A.printedMean V (fun q => f (s.val q)) = A.mean V (fun h => f (t.val h))

end Langlands.Stabilization.Spectral

#check Langlands.Stabilization.Spectral.SharpQuotientStatement
