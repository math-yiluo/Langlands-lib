import Langlands.Stabilization.TwistedElliptic.SplitCentre
import Langlands.Global.AdelicGroupHaarMeasure
import Mathlib.GroupTheory.Torsion

/-! # The Tamagawa normalization of the positive split centre -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped ENNReal

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Global.AdelicGroupPoints Centralizer

universe u

variable {F : Type u} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))}

/-- The torsion subgroup of the group of rational algebraic characters. -/
abbrev characterTorsion (G : GroupScheme (Spec (CommRingCat.of F))) :=
  AddCommGroup.torsion (rationalCharacters G)

/-- Lifts of an integral basis of rational characters modulo torsion. -/
def IsCharacterBasis {n : ℕ} (χ : Fin n → rationalCharacters G) : Prop :=
  Function.Bijective (fun b : (Fin n → ℤ) × characterTorsion G =>
    (∑ j : Fin n, b.1 j • χ j) + b.2.val)

/-- Half-open parallelepiped in logarithmic coordinates. -/
def logBox {n : ℕ} (χ : Fin n → rationalCharacters G) : Set (positiveCentre G) :=
  {a | ∀ j, dualEval F G (χ j) (characterLog F G a.val) ∈ Set.Ico 0 1}

/-- Measures on the positive centre with its subspace Borel structure. -/
abbrev SplitMeasure (G : GroupScheme (Spec (CommRingCat.of F))) :=
  Measure (positiveCentre G)

/-- The Haar normalization of Labesse (2001), pp. 410–411, on `A_G`.
This definition also applies to a quasi-connected group. -/
def IsSplitHaar (μ : Measure (positiveCentre G)) : Prop :=
  μ.IsHaarMeasure ∧ Finite (characterTorsion G) ∧
  (∃ (n : ℕ) (χ : Fin n → rationalCharacters G), IsCharacterBasis χ) ∧
  ∀ (n : ℕ) (χ : Fin n → rationalCharacters G), IsCharacterBasis χ →
    μ (logBox χ) = (Nat.card (characterTorsion G) : ℝ≥0∞)⁻¹

/-- When the rational character group is torsion, the empty basis gives
the total mass of the positive centre. -/
theorem IsSplitHaar.mass_of_empty_basis {μ : Measure (positiveCentre G)}
    (h : IsSplitHaar μ) (χ : Fin 0 → rationalCharacters G) (hχ : IsCharacterBasis χ) :
    μ Set.univ = (Nat.card (characterTorsion G) : ℝ≥0∞)⁻¹ := by
  have empty : logBox χ = Set.univ := Set.eq_univ_of_forall fun _ j => Fin.elim0 j
  rw [← empty, h.2.2.2 0 χ hχ]

/-- `c(I,L) = 1` compares actual measures after embedding both positive
centres in the ambient adelic group. -/
def CompatibleSplitHaar (θ : G ≅ G) (i : I ⟶ G)
    (μ : Measure (positiveTwistedCentre θ)) (ν : Measure (positiveCentre I)) : Prop :=
  Measure.map (fun a : positiveCentre I => AdelicGroupPoints.map F I G i a.val) ν =
    Measure.map (fun a : positiveTwistedCentre θ => a.val) μ

/-- The common normalization on `A_L` in Labesse V.1.2. -/
def IsTwistedHaar (hG : IsConnectedReductive G) (θ : G ≅ G)
    (μ : Measure (positiveTwistedCentre θ)) : Prop :=
  μ.IsHaarMeasure ∧ ∀ p : rationalPoints G, IsElliptic hG θ p →
    ∀ ν : SplitMeasure (stable hG θ p), IsSplitHaar ν →
      CompatibleSplitHaar θ (stableι hG θ p) μ ν

/-- Lemma V.1.1 and the normalization in V.1.2, including the character
lattice convention on each quasi-connected centralizer. -/
def SplitMeasureStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G),
    (∃! μ : Measure (positiveCentre G), IsSplitHaar μ) ∧
    (∀ p : rationalPoints G, IsQuasiSemisimple θ p →
      ∃! ν : SplitMeasure (stable hG θ p), IsSplitHaar ν) ∧
    (∃ μ, IsTwistedHaar hG θ μ) ∧
    ((∃ p, IsElliptic hG θ p) → ∃! μ, IsTwistedHaar hG θ μ)

end Langlands.Stabilization.TwistedElliptic
