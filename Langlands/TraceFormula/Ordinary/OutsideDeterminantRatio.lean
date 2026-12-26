import Langlands.TraceFormula.Ordinary.OutsideTwistSeparation
import Langlands.Stabilization.Local.WeightedCharacters.AdjointLFactorProof

/-! # Recovering the normalizing ratio from the ordered determinants -/

noncomputable section
set_option autoImplicit false
open Classical CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology Matrix.Norms.Operator
open Langlands.Global Langlands.Stabilization.Global Langlands.LocalFactor
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Stabilization.Local.WeightedCharacters

namespace Langlands.TraceFormula.Ordinary.OutsideRatios

section Values
variable {I : Type*} {N : I → ℕ} {e : I → Polynomial ℂ}

/-- Use the punctured limit of a meromorphic continuation at a regular argument. -/
def determinantValue (N : I → ℕ) (e : I → Polynomial ℂ) (s : ℂ) : ℂ :=
  if h : ∃ g, HasPartialL N e g then limUnder (𝓝[≠] s) h.choose else 0

theorem determinantValue_eq {g : ℂ → ℂ} (hg : HasPartialL N e g) {s : ℂ}
    (hs : ContinuousAt g s) : determinantValue N e s = g s := by
  have h : ∃ f, HasPartialL N e f := ⟨g, hg⟩
  rw [determinantValue, dite_eq_left h]
  exact ((hs.tendsto.mono_left nhdsWithin_le_nhds).congr' (hg.unique h.choose_spec s)).limUnder_eq

/-- The ratio at zero and one, used when both continuation values are regular. -/
def determinantRatio (N : I → ℕ) (e : I → Polynomial ℂ) :=
  determinantValue N e 0 / determinantValue N e 1

end Values

namespace Chamber
variable {J : Type*} {W A Q P : Finset J} {f : J → PartialL} {t : J → ℝ}

theorem pairL_continuousAt (ht : ∀ w ∈ A, t w ∈ (f w).domain) {s : ℂ} (hs : s = 0 ∨ s = 1) :
    ContinuousAt (pairL W A Q P f t) s := by
  unfold ContinuousAt pairL value
  refine tendsto_finsetProd _ fun j hj => ?_
  have hj' : j.2 ∈ A := (Finset.mem_filter.mp hj).2.1.1
  have hd : t j.2 ∈ (signedL f j).domain := by
    unfold signedL
    split
    · exact ht _ hj'
    · exact (f _).mem_reflect_domain (ht _ hj')
  have hg : t j.2 ∈ (signedL f j).good s := by
    rcases hs with rfl | rfl
    · exact hd.1
    · exact hd.2
  exact hg.1.continuousAt.tendsto.comp (tendsto_id.add_const _)

end Chamber

namespace Satake
open Chamber
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {U : HeckeSpectrum F G} {V : Finset (FinitePlace F)} {p : U.Family V}
  {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  {W A Q P : Finset J} {D : W → Weight U} {f : J → PartialL}

/-- The Euler polynomial on the Lie algebra of the intersection, using a lift of the class. -/
def pairPolynomial (Z : ∀ v : Outside V, TwistMap D p v) (hi : Function.Injective (signedVector D))
    (N : ∀ v : Outside V, RadicalPair D p A Q P v) (t : StrongDual ℝ J) (v : Outside V) :
    Polynomial ℂ :=
  eulerPolynomial ((N v).rho ((Z v).separates hi) (p.value v.val v.property).out ((Z v).twist t))

theorem Products.pairPolynomial (hf : Products D p f) (hs : StarCompatible D p) (hu : Unitary p)
    (Z : ∀ v : Outside V, TwistMap D p v) (hi : Function.Injective (signedVector D))
    (N : ∀ v : Outside V, RadicalPair D p A Q P v) (t : StrongDual ℝ J) :
    HasPartialL (fun v : Outside V => Ideal.absNorm v.val.asIdeal)
      (Satake.pairPolynomial Z hi N t) (pairL W A Q P f t) :=
  hf.pair hs hu N (fun v => (Z v).separates hi) (fun v => (p.value v.val v.property).out)
    (fun _ => Quotient.out_eq _) t (fun v => (Z v).twist t) (fun v => (Z v).eval t)

/-- Normalizing factor formed just from the ordered determinants and residue norms. -/
def orderedRatio (Z : ∀ v : Outside V, TwistMap D p v) (hi : Function.Injective (signedVector D))
    (N : ∀ v : Outside V, RadicalPair D p A Q P v) (t : StrongDual ℝ J) : ℂ :=
  determinantRatio (fun v : Outside V => Ideal.absNorm v.val.asIdeal) (pairPolynomial Z hi N t)

theorem orderedRatio_eq (hf : Products D p f) (hs : StarCompatible D p) (hu : Unitary p)
    (Z : ∀ v : Outside V, TwistMap D p v) (hi : Function.Injective (signedVector D))
    (N : ∀ v : Outside V, RadicalPair D p A Q P v) {t : StrongDual ℝ J}
    (ht : ∀ w ∈ A, t w ∈ (f w).domain) :
    orderedRatio Z hi N t = pairRatio W A Q P f t := by
  have h := hf.pairPolynomial hs hu Z hi N t
  unfold orderedRatio determinantRatio pairRatio
  rw [determinantValue_eq h (pairL_continuousAt ht (Or.inl rfl)),
    determinantValue_eq h (pairL_continuousAt ht (Or.inr rfl))]

end Satake
end Langlands.TraceFormula.Ordinary.OutsideRatios
