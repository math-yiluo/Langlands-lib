import Langlands.Topology.Polyhedral.Basic

/-! # Hyperplane subdivisions and the relative Euler formula -/

open Set
open scoped Classical
namespace Langlands.Topology.Polyhedral

universe u
variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K L : Complex V}

/-- Membership on one side or on the wall, including constant affine maps. -/
inductive Side
  | neg | wall | pos
  deriving DecidableEq

instance : Fintype Side := ⟨{.neg, .wall, .pos}, by intro s; cases s <;> simp⟩

/-- The open strata of the line cut at zero. -/
def Side.stratum : Side → Set ℝ
  | .neg => Iio 0
  | .wall => {0}
  | .pos => Ioi 0

/-- Two points have identical signs at every specified affine form. -/
def SameSigns (H : Finset (V →ᵃ[ℝ] ℝ)) (x y : V) : Prop :=
  ∀ f ∈ H, ∀ s : Side, f x ∈ s.stratum → f y ∈ s.stratum

/-- A subdivision whose regions are exactly the nonempty sign pieces of old regions. -/
def Refines.ByCuts (h : Refines L K) (H : Finset (V →ᵃ[ℝ] ℝ)) : Prop :=
  ∀ C : L.Face, ∀ x ∈ C.region,
    C.region = {y ∈ (h.carrier C).region | SameSigns H x y}

/-- Relative Euler identity on each open face. -/
def Refines.Balanced (h : Refines L K) : Prop :=
  ∀ F : K.Face, (∑ C : L.Face with h.carrier C = F, (-1 : ℤ) ^ C.dim) = (-1 : ℤ) ^ F.dim

/-- Arbitrary finite cuts, common cuts of two complexes, and the facewise
Euler formula for an arbitrary subdivision. -/
def SubdivisionStatement : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (K L : Complex V),
    (∀ H : Finset (V →ᵃ[ℝ] ℝ), ∃ M : Complex V, ∃ h : Refines M K, h.ByCuts H) ∧
    (K.support = L.support → ∃ (H : Finset (V →ᵃ[ℝ] ℝ)) (M : Complex V)
      (h : Refines M K) (g : Refines M L), h.ByCuts H ∧ g.ByCuts H) ∧
    (∀ h : Refines L K, h.Balanced)

end Langlands.Topology.Polyhedral
