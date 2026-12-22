import Langlands.TraceFormula.Ordinary.OutsideChamber

/-! # Adjoint partial products for a chamber of a Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Classical Langlands.GMFamily
open scoped CategoryTheory.MonObj Topology
open Langlands.Global Langlands.Stabilization.Global Langlands.LocalFactor
open Langlands.Stabilization.Local.WeightedCharacters

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.Satake
open OutsideSplitting OutsideEstimate

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {U : HeckeSpectrum F G} {V : Finset (FinitePlace F)} {p : U.Family V}

section Products
variable {J : Type*} {P S : Finset J} {D D' : P → Weight U} {f g : J → PartialL}

/-- Choose one of two opposite weights at every root of the reference chamber. -/
def weights (Q : Finset J) (D D' : P → Weight U) (β : P) : Weight U :=
  if β.val ∈ Q then D β else D' β

theorem Products.select (hf : Products D p f) (hg : Products D' p g) (Q : Finset J) :
    Products (weights Q D D') p (Chamber.select Q f g) := by
  intro β
  by_cases h : β.val ∈ Q
  · simpa only [weights, Chamber.select, ite_eq_left h] using hf β
  · simpa only [weights, Chamber.select, ite_eq_right h] using hg β

theorem Products.hasPartialL (hf : Products D p f) (hS : S ⊆ P) (t : J → ℝ) :
    HasPartialL (fun v : Outside V => Ideal.absNorm v.val.asIdeal)
      (fun v => Chamber.denominator S (blocks D p v.val) t) (Chamber.value S f t) := by
  refine Chamber.hasPartialL (B := fun v : Outside V => blocks D p v.val) ?_ ?_ ?_ t
  · intro β hβ v
    rw [blocks_of_mem v.val (hS hβ)]
    rfl
  · intro β hβ v
    rw [blocks_of_mem v.val (hS hβ)]
    exact (hf ⟨β, hS hβ⟩).1.symm
  · intro β hβ
    exact (hasEulerProduct_subtype (V : Set (FinitePlace F))ᶜ
      (fun v => blocks D p v β) (f β).value).mpr (hf.product (hS hβ))

/-- The adjoint test corresponding to a root retained in the subsystem. -/
def testAt (D : P → Weight U) (p : U.Family V) (hS : S ⊆ P) (v : Outside V) (β : S) :
    AdjointTest (U.L v.val) :=
  (D ⟨β.val, hS β.property⟩).test v.val (fun h => v.property (p.good h))

/-- Frobenius acting by the imaginary twist of the adjoint action on the finite
sum of weight spaces. -/
def twistedAction (D : P → Weight U) (p : U.Family V) (hS : S ⊆ P) (t : J → ℝ)
    (v : Outside V) (x : FrobeniusLift (U.L v.val).toMatrixLGroup) :
    Module.End ℂ (∀ β : S, (testAt D p hS v β).space) :=
  LinearMap.pi fun β : S =>
    ((block (D ⟨β.val, hS β.property⟩) p v.val).argument 0 (t β.val) •
      Adjoint.action (testAt D p hS v β) x.val x.property.1) ∘ₗ LinearMap.proj β

theorem denominator_eq_twisted (D : P → Weight U) (p : U.Family V) (hS : S ⊆ P)
    (t : J → ℝ) (v : Outside V) (x : FrobeniusLift (U.L v.val).toMatrixLGroup)
    (hx : Quotient.mk _ x = p.value v.val v.property) :
    Chamber.denominator S (blocks D p v.val) t = eulerPolynomial (twistedAction D p hS t v x) := by
  rw [Chamber.denominator_eq_euler S (blocks D p v.val) t
    (U := fun β => (testAt D p hS v β).space)
    (fun β => Adjoint.action (testAt D p hS v β) x.val x.property.1)]
  · unfold twistedAction
    apply congrArg eulerPolynomial
    apply congrArg LinearMap.pi
    funext β
    rw [blocks_of_mem v.val (hS β.property)]
  · intro β
    rw [blocks_of_mem v.val (hS β.property), block_poly _ _ v.property, ← hx]
    rfl

/-- A single partial product for the entire chamber, with arbitrary choices of
representatives of the unramified conjugacy classes. -/
theorem Products.chamber (hf : Products D p f) (hg : Products D' p g)
    (hS : S ⊆ P) (Q : Finset J) (t : J → ℝ)
    (x : ∀ v : Outside V, FrobeniusLift (U.L v.val).toMatrixLGroup)
    (hx : ∀ v, Quotient.mk _ (x v) = p.value v.val v.property) :
    HasPartialL (fun v : Outside V => Ideal.absNorm v.val.asIdeal)
      (fun v => eulerPolynomial (twistedAction (weights Q D D') p hS t v (x v)))
      (Chamber.value S (Chamber.select Q f g) t) := by
  have h := (hf.select hg Q).hasPartialL hS t
  simpa only [fun v => denominator_eq_twisted (weights Q D D') p hS t v (x v) (hx v)] using h

end Products

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {a L : Submodule ℝ E} {R P : Finset E}
  {D D' : P → Weight U} {f g : E → PartialL}

/-- The ratio of chamber products in (3.7) gives the regular limit (3.8). -/
theorem chamber_limit (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hp : FiniteOrder D p) (hL : L ∈ leviSpaces R a) (hf : Products D p f) (hg : Products D' p g)
    (ho : ∀ β : P, ∀ v ∉ V, (block (D β) p v).Opposite (block (D' β) p v))
    (hk : ∀ β : P, (D' β).scale = -(D β).scale)
    {x : ↥(a ⊓ Lᗮ)} (hx : x ∈ regularSet R a (jointDomain f g) L) :
    Tendsto (fun u : a => cM (subsystem R L) a
      (Chamber.halfShift a (P ∩ subsystem R L) f g x) (innerSL ℝ u))
      (approach (subsystem R L) a) (𝓝 (r R a D p hp L x)) := by
  rw [Chamber.halfShift_eq]
  exact limit hR ha hP hp hL hf hg ho hk hx

end Langlands.TraceFormula.Ordinary.OutsideRatios.Satake
