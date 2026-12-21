import Langlands.TraceFormula.TwistedDiscrete.EllipticRows
import Langlands.TraceFormula.TwistedDiscrete.HeightTwistSmoothProof
import Langlands.Automorphic.GroupSchemeCentralCurveAction
import Langlands.Geometry.Manifold.SmoothGroupListDerivative
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Uniform eigenrows from differentiation in norm-one directions -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open CategoryTheory AlgebraicGeometry
open scoped Classical Topology CategoryTheory.MonObj Manifold ContDiff Matrix.Norms.Operator
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Geometry.Manifold Langlands.Global.InfiniteAdelicGroupPoints

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

universe u v w r

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
  (hs : SmoothOfRelativeDimension d G.X.hom)
local notation "H" => AdelicGroupPoints F G
local notation "H∞" => InfiniteAdelicGroupPoints F G
local notation "I∞" => 𝓘(ℝ, smoothModel F d)
local notation "IC" => 𝓘(ℝ, ℂ)

/-- A direction in the common kernel of the real logarithmic differentials. -/
def NormOneDirection (X : smoothModel F d) : Prop :=
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  ∀ χ, infiniteCharacterLogDifferential F G hs χ X = 0

/-- The height factor in the infinite variable. -/
def infiniteTwist (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    (p : RealCharacterDual F G →ₗ[ℝ] ℝ) (a : InfiniteAdelicGroupPoints F G) : ℂ :=
  (heightTwist F G p (ofInfinite F G a) : ℂ)

variable (p : RealCharacterDual F G →ₗ[ℝ] ℝ)

/-- The height factor is constant along every norm-one flow. -/
theorem orbitD_infiniteTwist {X : smoothModel F d} (hX : NormOneDirection hs X) (a : H∞) :
    orbitD hs X (infiniteTwist F G p) a = 0 := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  obtain ⟨N, π, hπ, -⟩ := InfinitePlaceGroupPoints.exists_closedMatrixRealization_of_finiteType G
    inferInstance inferInstance
  obtain ⟨c, hc, hc0, hadd, hcX, hnorm⟩ := normOneTangentFlow F G π hs hπ X hX
  have hsm : ContMDiff I∞ IC ∞ (infiniteTwist F G p) := canonicalHeightTwistSmooth F G d hs p
  have h := hasDerivAt_mul_smoothOneParameter c hc hc0 hadd _ hsm a 0
  have he : (fun t => infiniteTwist F G p (a * c t)) = fun _ => infiniteTwist F G p a := by
    funext t
    have h1 : heightTwist F G p (ofInfinite F G (c t)) = 1 :=
      heightTwist_eq_one_of_mem_normOneSubgroup F G p (hnorm t)
    rw [infiniteTwist, map_mul, map_mul, h1, mul_one]
    rfl
  have heX : (mfderiv 𝓘(ℝ, ℝ) I∞ c 0 (1 : ℝ) : GroupLieAlgebra I∞ H∞) = X := hcX
  rw [he, heX, hc0, mul_one] at h
  exact h.unique (hasDerivAt_const (0 : ℝ) _)

variable {n : ℕ} (X : Fin n → smoothModel F d)

/-- In norm-one directions the sum of squares does not see the height multiplier
when evaluated at the identity. -/
theorem ellipticValue_infiniteTwist (hX : ∀ i, NormOneDirection hs (X i)) (f : H∞ → ℂ)
    (hf : let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
          let := smoothChartedSpace F G hs
          ContMDiff I∞ IC ∞ f) :
    ellipticValue hs X (infiniteTwist F G p * f) = ellipticValue hs X f := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  have hsm : ContMDiff I∞ IC ∞ (infiniteTwist F G p) := canonicalHeightTwistSmooth F G d hs p
  have h1 : infiniteTwist F G p 1 = 1 := by rw [infiniteTwist, map_one, map_one, Circle.coe_one]
  have step (i : Fin n) (g : H∞ → ℂ) (hg : ContMDiff I∞ IC ∞ g) :
      orbitD hs (X i) (infiniteTwist F G p * g) = infiniteTwist F G p * orbitD hs (X i) g := by
    funext a
    have he := groupDirectionalValue_mul (X i) hsm hg a
    have hz : groupDirectionalValue I∞ (X i) (infiniteTwist F G p) a = 0 :=
      orbitD_infiniteTwist hs p (hX i) a
    rw [hz, zero_mul, zero_add] at he
    exact he
  rw [ellipticValue, ellipticValue, Pi.mul_apply, h1, one_mul]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hd : ContMDiff I∞ IC ∞ (orbitD hs (X i) f) := contMDiff_groupDirectionalValue I∞ (X i) hf
  rw [step i f hf, step i _ hd, Pi.mul_apply, h1, one_mul]

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Smooth coefficients and the eigenvalue identity at frequency zero. -/
def SmoothEigenrow (ρ : Representation ℂ H E) (y : E) (s : ℂ) : Prop :=
  (let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
   let := smoothChartedSpace F G hs
   ∀ v, ContMDiff I∞ IC ∞ (twistedOrbit ρ 1 y v)) ∧ Eigenrow hs X ρ 1 y s

/-- The eigenvalue of a smooth row at zero works for every frequency. -/
theorem SmoothEigenrow.twist {ρ : Representation ℂ H E} {y : E} {s : ℂ}
    (hX : ∀ i, NormOneDirection hs (X i)) (h : SmoothEigenrow hs X ρ y s) :
    Eigenrow hs X ρ (heightTwist F G p) y s := by
  intro v
  have he : twistedOrbit ρ (heightTwist F G p) y v =
      infiniteTwist F G p * twistedOrbit ρ 1 y v := by
    funext a
    simp only [twistedOrbit, Pi.mul_apply, infiniteTwist, MonoidHom.one_apply, Circle.coe_one,
      one_mul]
  rw [he, ellipticValue_infiniteTwist hs p X hX _ (h.1 v)]
  exact h.2 v

private theorem deriv_deriv_nonpos {f : ℝ → ℝ} (hc : ContinuousAt f 0)
    (hmax : ∀ t, f t ≤ f 0) : deriv (deriv f) 0 ≤ 0 := by
  by_contra! h
  have hm : IsLocalMax f 0 := Filter.Eventually.of_forall hmax
  have hmin := isLocalMin_of_deriv_deriv_pos h hm.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [show ∀ᶠ t in 𝓝 (0 : ℝ), f 0 ≤ f t from hmin] with t ht
    exact le_antisymm (hmax t) ht
  rw [he.deriv.deriv_eq] at h
  simp at h

/-- Maximum principle for the actual invariant second derivative at the identity. -/
theorem orbitD_twice_nonpos (Y : smoothModel F d) (f : H∞ → ℂ)
    (hf : let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
          let := smoothChartedSpace F G hs
          ContMDiff I∞ IC ∞ f)
    (hmax : ∀ a, (f a).re ≤ (f 1).re) : (orbitD hs Y (orbitD hs Y f) 1).re ≤ 0 := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  obtain ⟨N, π, hπ, -⟩ := InfinitePlaceGroupPoints.exists_closedMatrixRealization_of_finiteType G
    inferInstance inferInstance
  obtain ⟨c, hc, hc0, hadd, hcY⟩ := Langlands.LinearLieGroup.exists_smoothOneParameter
    (A := ArchimedeanMatrix F N)
    (isClosedLinearRealization_matrixRealization_of_smooth F G hs π hπ) Y
  have heY : (mfderiv 𝓘(ℝ, ℝ) I∞ c 0 (1 : ℝ) : GroupLieAlgebra I∞ H∞) = Y := hcY
  have step (g : H∞ → ℂ) (hg : ContMDiff I∞ IC ∞ g) (t : ℝ) :
      HasDerivAt (fun s => (g (c s)).re) (orbitD hs Y g (c t)).re t := by
    have h := hasDerivAt_mul_smoothOneParameter c hc hc0 hadd g hg 1 t
    simp only [one_mul, heY] at h
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  have hd : ContMDiff I∞ IC ∞ (orbitD hs Y f) := contMDiff_groupDirectionalValue I∞ Y hf
  have h := deriv_deriv_nonpos (step f hf 0).continuousAt
    (fun t => by rw [hc0]; exact hmax _)
  rw [funext (fun t => (step f hf t).deriv), (step _ hd 0).deriv, hc0] at h
  exact h

/-- The shift by the identity gives a lower bound of one for the real part of
the scalar on every smooth unit row, in any finite family of directions. -/
theorem SmoothEigenrow.one_le_re {ρ : Representation ℂ H E} (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)
    {y : E} (hy : ‖y‖ = 1) {s : ℂ} (h : SmoothEigenrow hs X ρ y s) : 1 ≤ s.re := by
  let f := twistedOrbit ρ 1 y y
  have he : f 1 = 1 := (twistedOrbit_one ρ 1 y y).trans (inner_self_eq_one_of_norm_eq_one hy)
  have hmax (a : H∞) : (f a).re ≤ (f 1).re := by
    rw [he, Complex.one_re]
    refine (Complex.re_le_norm _).trans ?_
    simp only [f, twistedOrbit, MonoidHom.one_apply, Circle.coe_one, one_mul]
    exact (norm_inner_le_norm _ _).trans (by rw [hρ, hy, one_mul])
  have hval : f 1 - ∑ i, orbitD hs (X i) (orbitD hs (X i) f) 1 = s := by
    simpa only [ellipticValue, f, inner_self_eq_one_of_norm_eq_one hy, mul_one] using h.2 y
  rw [← hval, Complex.sub_re, he, Complex.one_re, Complex.re_sum]
  apply le_sub_iff_add_le.mpr
  exact add_le_of_nonpos_right (Finset.sum_nonpos fun i _ =>
    orbitD_twice_nonpos hs (X i) f (h.1 y) hmax)

variable {hG : IsConnectedReductive G} {A : Type u} [NormedAddCommGroup A]
  [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] {J : Type w}

/-- Construct counted rows from the untwisted spectrum of the norm-one operator.
Zero is a marker for inactive rows. The count uses only the ordinary absolute
value of the eigenvalue, with multiplicity across all selected spaces. -/
def EllipticRows.of_normOne (B : Datum hG A) (ρ : Representation ℂ H E)
    (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖) (W : J → Submodule ℂ E) (K : Subgroup H)
    (hX : ∀ i, NormOneDirection hs (X i)) {Row : J → Type r}
    (e : ∀ j, HilbertBasis (Row j) ℂ (W j)) (s : (Σ j, Row j) → ℂ)
    (hoff : ∀ j i, s ⟨j, i⟩ = 0 → ∀ v : E, (∀ k ∈ K, ρ k v = v) → inner ℂ (e j i : E) v = 0)
    (hon : ∀ j i, s ⟨j, i⟩ ≠ 0 → SmoothEigenrow hs X ρ (e j i : E) (s ⟨j, i⟩))
    (C : ℝ) (hC : 0 ≤ C) (b : ℕ)
    (hcount : ∀ R : ℝ, 1 ≤ R → ∀ t : Finset (Σ j, Row j),
      (∀ a ∈ t, s a ≠ 0 ∧ ‖s a‖ ≤ R) → (t.card : ℝ) ≤ C * R ^ b) :
    EllipticRows hs B ρ W K where
  n := n
  X := X
  Row := Row
  basis := e
  height a := 1 + ‖s a‖
  mass a := if s a = 0 then 0 else 1
  constant := C
  exponent := b
  counting := by
    refine ⟨fun a => le_add_of_nonneg_right (norm_nonneg _), fun a => ?_, hC, ?_⟩
    · split <;> norm_num
    intro R hR t ht
    have h := hcount R hR (t.filter (fun a => s a ≠ 0)) (fun a ha => by
      obtain ⟨ha, hn⟩ := Finset.mem_filter.mp ha
      exact ⟨hn, (le_add_of_nonneg_left zero_le_one).trans (ht a ha)⟩)
    simpa only [← Finset.sum_boole, ne_eq, ite_not] using h
  spectral := by
    intro j i
    by_cases hi : s ⟨j, i⟩ = 0
    · exact Or.inl (hoff j i hi)
    have hy : ‖(e j i : E)‖ = 1 := (e j).orthonormal.norm_eq_one i
    have h := hon j i hi
    have hn := (h.one_le_re hs X hρ hy).trans (Complex.re_le_norm _)
    refine Or.inr ⟨by simp [hi], fun p => ⟨s ⟨j, i⟩, ?_, h.twist hs _ X hX⟩⟩
    nlinarith [sq_nonneg (‖s ⟨j, i⟩‖ - 1)]

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
