import Langlands.TraceFormula.TwistedDiscrete.RadialFamilyEquation
import Langlands.Analysis.PolynomialExponentialLimitLoose
import Langlands.Global.AdelicAutomorphicExponentDecompositionProof

/-! # Restriction of parabolic automorphic exponents to affine height lines -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Polynomial CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

/-- Coincident rates on a line can be collected without increasing the common degree. -/
theorem HasRadialFamily.of_sum {A Idx : Type*} [Fintype Idx] {V : Submodule ℂ (A → ℂ)}
    {u : ℝ → V} (z : Idx → ℂ) (m : ℕ)
    (h : ∀ g : A, ∃ p : Idx → ℂ[X], (∀ i, (p i).natDegree ≤ m) ∧
      ∀ t : ℝ, (u t).val g = expPolynomial Finset.univ z p t) :
    ∃ r : Finset ℂ, HasRadialFamily (fun i : r => i.val) m u := by
  classical
  let r := Finset.univ.image (-z)
  let a (i : Idx) : r := ⟨-z i, Finset.mem_image_of_mem (-z) (Finset.mem_univ i)⟩
  refine ⟨r, Subtype.val_injective, fun g => ?_⟩
  obtain ⟨p, hp, he⟩ := h g
  refine ⟨fun j => ∑ i ∈ Finset.univ.filter (fun i => a i = j), p i,
    fun j => natDegree_sum_le_of_forall_le _ _ (fun i _ => hp i), fun t => ?_⟩
  rw [he, expPolynomial, expPolynomial, ← Finset.sum_fiberwise Finset.univ a]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← (Finset.mem_filter.mp hi).2, Pi.neg_apply]
  simp [a]

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
local notation "P" => fam.P J
local notation "A" => AdelicGroupPoints F G
local notation "H" => RealCharacterDual F P
local notation "Lam" => ComplexCharacterParameter F P
local notation "pair" => complexParameterPairing F P
local notation "ρ" => halfModulusParameter F P

/-- One normalized exponent on any affine line of logarithms. The intercept can
vary with the adelic point without changing either the rate or the degree bound. -/
theorem exists_polynomial_of_splitExponent {lam : Lam} {φ : A → ℂ}
    (h : fam.HasExponent J lam φ) (v : H) :
    ∃ n : ℕ, ∀ (g : A) (b : H), ∃ p : ℂ[X], p.natDegree ≤ n ∧
      ∀ (t : ℝ) (x : AdelicGroupPoints F P), x ∈ fam.positiveSplitComponent J →
        characterLog F P x = b + t • v → fam.normalizedAction J x φ g =
          Complex.exp (t * pair lam v) * p.eval (t : ℂ) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun g b => ?_⟩
  obtain ⟨Q, hQ, he⟩ := hn g
  obtain ⟨p, hp, hline⟩ := PolyExpLimit.exists_line_poly hQ b v
  refine ⟨C (Complex.exp (pair lam b)) * p, (natDegree_C_mul_le _ _).trans hp, ?_⟩
  intro t x hx hlog
  have hact := he x hx
  rw [parameterPower, hlog, map_neg, LinearMap.neg_apply, Complex.exp_neg, hline] at hact
  rw [eval_mul, eval_C, ← hact, map_add, map_smul, Complex.real_smul, Complex.exp_add]
  field_simp [Complex.exp_ne_zero]

variable {V : Submodule ℂ (AdelicGroupPoints F G → ℂ)} {u : ℝ → V} {ψ : AdelicGroupPoints F G → ℂ}

/-- The direction is fixed, while the offset can depend on the argument. -/
def IsSplitHeightLine (ψ : A → ℂ) (v : H) (u : ℝ → V) : Prop :=
  ∀ g : A, ∃ b : H, ∀ t : ℝ, ∃ x ∈ fam.positiveSplitComponent J,
    characterLog F P x = b + t • v ∧ (u t).val g = fam.normalizedAction J x ψ g

/-- A finite decomposition into generalized unnormalized exponents suffices. -/
theorem IsSplitHeightLine.radialFamily {v : H} (h : IsSplitHeightLine fam J ψ v u)
    {s : Finset Lam} {c : Lam → A → ℂ} (he : ψ = ∑ l ∈ s, c l)
    (hc : ∀ l ∈ s, fam.HasUnnormalizedExponent J l (c l)) :
    ∃ (r : Finset ℂ) (m : ℕ), HasRadialFamily (fun i : r => i.val) m u := by
  classical
  have hnorm (i : s) : fam.HasExponent J (i.val - ρ) (c i.val) := by
    rw [fam.hasExponent_iff, sub_add_cancel]
    exact hc _ i.property
  choose n hn using fun i => exists_polynomial_of_splitExponent fam J (hnorm i) v
  let z (i : s) := pair (i.val - ρ) v
  let m := Finset.univ.sup n
  suffices ∃ r : Finset ℂ, HasRadialFamily (fun i : r => i.val) m u by
    obtain ⟨r, hr⟩ := this
    exact ⟨r, m, hr⟩
  apply HasRadialFamily.of_sum z
  intro g
  obtain ⟨b, hb⟩ := h g
  choose p hp hp' using fun i => hn i g b
  refine ⟨p, fun i => (hp i).trans (Finset.le_sup (f := n) (Finset.mem_univ i)), fun t => ?_⟩
  obtain ⟨x, hx, hlog, hu⟩ := hb t
  rw [hu, he, ← Finset.sum_coe_sort, StandardParabolicFamily.normalizedAction,
    Finset.sum_apply, Finset.mul_sum, expPolynomial]
  exact Finset.sum_congr rfl fun i _ => hp' i t x hx hlog

/-- Obtain the common finite set of rates and degree bound from automorphy on the
parabolic quotient under the hypotheses of the automorphic exponent theorem. -/
theorem IsSplitHeightLine.radialFamily_of_automorphic {v : H} (h : IsSplitHeightLine fam J ψ v u)
    {K : Subgroup A} (hK : IsMaximalCompactSubgroup F G K)
    (hI : IsIwasawaCompact (fam.p ⟨∅, Set.empty_subset _⟩) K)
    (hM : ∀ Q : StandardIndex F G fam.i fam.ν, IsMaximalCompactSubgroup F (fam.M Q)
      (K.comap (AdelicGroupPoints.map F (fam.M Q) G (fam.l Q ≫ fam.p Q)).toMonoidHom))
    {N d : ℕ} {rho : MatrixRepresentation G (Fin N)} (hs : SmoothOfRelativeDimension d G.X.hom)
    (hr : IsClosedSubgroup rho)
    (hψ : fam.IsAutomorphicOn hs (K.comap (ofInfinite F G).toMonoidHom) rho J ψ) :
    ∃ (r : Finset ℂ) (m : ℕ), HasRadialFamily (fun i : r => i.val) m u := by
  obtain ⟨s, c, he, hc⟩ := automorphicExponentDecomposition F G fam K hK hI hM rho hs hr J ψ hψ
  exact h.radialFamily fam J he (fun l hl => (hc l hl).2.1)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
