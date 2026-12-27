import Langlands.TraceFormula.Ordinary.OutsideDeterminantCoefficient

/-! # Enlarging the omitted set for the determinant coefficients -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Classical Langlands.GMFamily
open scoped CategoryTheory.MonObj Matrix.Norms.Operator
open Langlands.Global Langlands.Stabilization.Global
open Langlands.Stabilization.Local.WeightedCharacters

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.Satake
open OutsideSplitting OutsideEstimate Chamber

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {U : HeckeSpectrum F G} {V T : Finset (FinitePlace F)} {p : U.Family V}

section Local
variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  {W A Q P : Finset J} {D : W → Weight U}

/-- The place retained after enlarging `V` was already outside `V`. -/
def retained (h : V ⊆ T) (v : Outside T) : Outside V := ⟨v.val, fun hv => v.property (h hv)⟩

def restrictTwists (Z : ∀ v : Outside V, TwistMap D p v) (h : V ⊆ T) (v : Outside T) :
    TwistMap D (p.restrict h) v where
  twist := (Z (retained h v)).twist
  eval t w := by
    rw [block_restrict _ _ h v.property]
    exact (Z (retained h v)).eval t w

def restrictPair (N : ∀ v : Outside V, RadicalPair D p A Q P v) (h : V ⊆ T) (v : Outside T) :
    RadicalPair D (p.restrict h) A Q P v where
  first := (N (retained h v)).first
  second := (N (retained h v)).second
  closedFirst := (N (retained h v)).closedFirst
  closedSecond := (N (retained h v)).closedSecond
  lieFirst := (N (retained h v)).lieFirst
  lieSecond := (N (retained h v)).lieSecond

theorem pairPolynomial_restrict (Z : ∀ v : Outside V, TwistMap D p v)
    (hi : Function.Injective (signedVector D)) (N : ∀ v : Outside V, RadicalPair D p A Q P v)
    (h : V ⊆ T) (t : StrongDual ℝ J) (v : Outside T) :
    pairPolynomial (restrictTwists Z h) hi (restrictPair N h) t v =
      pairPolynomial Z hi N t (retained h v) := rfl

end Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a L : Submodule ℝ E} {R P : Finset E} {k : E → ℝ}

/-- Only the Levi spaces used in the splitting sum require subgroups. -/
abbrev LeviRadicals (R : Finset E) (k : E → ℝ) {W : Finset a} (D : W → Weight U)
    (p : U.Family V) := ∀ L ∈ leviSpaces R a, ChamberRadicals R k L D p

def restrictRadicals {W : Finset a} {D : W → Weight U} (N : LeviRadicals R k D p)
    (h : V ⊆ T) : LeviRadicals R k D (p.restrict h) :=
  fun L hL Q hQ => restrictPair (N L hL Q hQ) h

/-- The ordered determinant coefficients across the Levi spaces. -/
def determinants {W : Finset a} {D : W → Weight U} (Z : ∀ v : Outside V, TwistMap D p v)
    (hi : Function.Injective (signedVector D)) (N : LeviRadicals R k D p) : Coefficients a :=
  fun L => if hL : L ∈ leviSpaces R a then determinantCoefficient Z hi (N L hL) else 0

variable [MeasurableSpace E] [BorelSpace E] {D : ↥(P.image (scaledRoot a k)) → Weight U}
  (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
  (hk : ∀ β, 0 < k β) (hp : FiniteOrder D p) (hs : StarCompatible D p) (hu : Unitary p)
  (Z : ∀ v : Outside V, TwistMap D p v) (hi : Function.Injective (signedVector D))
  (N : LeviRadicals R k D p)

include hR ha hP hk hp hs hu in
theorem determinants_eq (hL : L ∈ leviSpaces R a) :
    determinants Z hi N L = distinct R hk D p hp L := by
  rw [determinants, dite_eq_left hL, determinantCoefficient_eq hR ha hP hk hp hL hs hu]

include hR ha hP hk hp hs hu in
theorem determinants_self : determinants Z hi N a = 1 := by
  rw [determinants_eq hR ha hP hk hp hs hu Z hi N (self_mem_leviSpaces hR ha)]
  exact r_self hR ha hP (hp.distinct hk)

include hR ha hP hk hp hs hu in
theorem determinants_change (hL : L ∈ leviSpaces R a) (h : V ⊆ T) :
    determinants Z hi N L = combine R a
      (determinants (restrictTwists Z h) hi (restrictRadicals N h))
      (finiteCoefficient (T \ V) (blocks (distinctWeights hk D) p) R a P) L := by
  rw [determinants_eq hR ha hP hk hp hs hu Z hi N hL, distinct_change hR ha hP hk hp hL h]
  funext x
  unfold combine convolution values
  refine Finset.sum_congr rfl fun M hM => ?_
  rw [determinants_eq hR ha hP hk (hp.restrict h) (hs.restrict h) (hu.restrict h)
    (restrictTwists Z h) hi (restrictRadicals N h) (subsystem_levi hR ha hL hM).1]

end Langlands.TraceFormula.Ordinary.OutsideRatios.Satake
