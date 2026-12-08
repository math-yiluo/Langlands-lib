import Langlands.BaseChange.UnramifiedBaseChangeAdjoint
import Mathlib.Algebra.Polynomial.Expand

/-! # Adjoint compatibility of induced spherical characters -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Polynomial
open scoped BigOperators ComplexConjugate

namespace Langlands.TraceFormula

open BaseChange Correspondence Unramified

universe uF uE uι

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {p : ℕ} [Fact p.Prime]

local instance (F : PadicField.{uF} p) (r : ℕ) : IsInvInvariant (sphericalHaar F r) :=
  sphericalHaar_isInvInvariant F r

local instance (F : PadicField.{uF} p) (r : ℕ) : IsMulRightInvariant (sphericalHaar F r) := by
  rw [sphericalHaar_eq_generalLinearHaar F r]
  exact RankinSelberg.generalLinearHaarRightInvariant F.Carrier r

private theorem standardHeckeLast_mul_star (F : PadicField.{uF} p) {r : ℕ}
    (i : Fin (r + 2)) :
    standardHeckeElement F r (Fin.last (r + 1)) * star (standardHeckeElement F r i) =
      standardHeckeElement F r i.rev := by
  let t := standardDiagonal F r (Fin.last (r + 1))
  have ht : t ∈ Subgroup.center (GeneralLinear (r + 1) F.Carrier) := by
    rw [Subgroup.mem_center_iff]
    intro x
    exact (PairedHecke.standardDiagonal_last_commute F x).symm
  have hn := Subgroup.center_le_normalizer (sphericalOpenSubgroup F r).toSubgroup ht
  apply Hecke.HeckeAlgebra.Corner.ext'
  intro x
  change (Hecke.HeckeAlgebra.Corner.doubleCoset (sphericalOpenSubgroup F r)
    (sphericalOpenSubgroup_isCompact F r) (sphericalHaar F r) t *
      star (standardHeckeElement F r i)) x = _
  rw [Hecke.HeckeAlgebra.Corner.doubleCoset_mul_apply_of_mem_normalizer _ _ _ hn,
    Hecke.HeckeAlgebra.Corner.star_apply, PairedHecke.conj_standardHeckeElement,
    PairedHecke.standardHeckeElement_inv]
  change standardHeckeElement F r i.rev (t * (t⁻¹ * x)) = _
  rw [mul_inv_cancel_left]

private def adjointCharacter (F : PadicField.{uF} p) (r : ℕ)
    (ω : SphericalHeckeAlgebra F r →ₐ[ℂ] ℂ) : SphericalHeckeAlgebra F r →ₐ[ℂ] ℂ where
  toFun h := conj (ω (star h))
  map_one' := by rw [star_one, map_one, map_one]
  map_mul' f g := by rw [star_mul, map_mul, map_mul, mul_comm]
  map_zero' := by rw [star_zero, map_zero, map_zero]
  map_add' f g := by rw [star_add, map_add, map_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, map_smul, map_one, smul_eq_mul,
      mul_one, Algebra.algebraMap_self_apply]
    exact star_star c

private theorem adjointCharacter_isSatake (F : PadicField.{uF} p) {r : ℕ}
    {s : Eigenvalues (r + 1)} {ω : SphericalHeckeAlgebra F r →ₐ[ℂ] ℂ}
    (hω : IsSatakeCharacter F r s ω) :
    IsSatakeCharacter F r (conjSpectrum (s.map Inv.inv)) (adjointCharacter F r ω) := by
  intro i
  change conj (ω (star (standardHeckeElement F r i))) =
    standardHeckeScalar F (conjSpectrum (s.map Inv.inv)) i
  rw [standardHeckeScalar_conjSpectrum]
  congr 1
  have h := congrArg ω (standardHeckeLast_mul_star F i)
  rw [map_mul, hω (Fin.last (r + 1)), hω i.rev] at h
  apply mul_left_cancel₀ (standardHeckeScalar_last_ne_zero F s)
  calc
    standardHeckeScalar F s (Fin.last (r + 1)) * ω (star (standardHeckeElement F r i)) =
        standardHeckeScalar F s i.rev := h
    _ = standardHeckeScalar F (s.map Inv.inv) i * standardHeckeScalar F s (Fin.last (r + 1)) :=
      (PairedHecke.standardHeckeScalar_map_inv_mul_last F s i).symm
    _ = _ := mul_comm _ _

/-- A spherical character preserves the adjoint exactly when its Satake spectrum
is fixed by the conjugate reciprocal. -/
theorem isSatakeCharacter_adjoint_iff {F : PadicField.{uF} p} {r : ℕ}
    {s : Eigenvalues (r + 1)} {ω : SphericalHeckeAlgebra F r →ₐ[ℂ] ℂ}
    (hω : IsSatakeCharacter F r s ω) :
    (∀ h, ω (star h) = starRingEnd ℂ (ω h)) ↔ conjSpectrum (s.map Inv.inv) = s := by
  constructor
  · intro hstar
    have hinv : s = (conjSpectrum s).map Inv.inv := by
      apply PairedHecke.eq_map_inv_of_standardHeckeScalar F (conjSpectrum s) s
      intro i
      have h := congrArg ω (standardHeckeLast_mul_star F i.rev)
      rw [map_mul, hω (Fin.last (r + 1)), hstar, hω i.rev, Fin.rev_rev, hω] at h
      rw [standardHeckeScalar_conjSpectrum]
      exact h.symm
    calc
      conjSpectrum (s.map Inv.inv) = (conjSpectrum s).map Inv.inv := by
        simp only [conjSpectrum, Sym.map_map, Function.comp_def, map_inv]
      _ = s := hinv.symm
  · intro hs h
    have hadj := adjointCharacter_isSatake F hω
    rw [hs] at hadj
    have hh := DFunLike.congr_fun (hadj.unique hω) h
    change conj (ω (star h)) = ω h at hh
    simpa only [starRingEnd_apply, star_star] using congrArg (starRingEnd ℂ) hh

private theorem reverse_expand {d : ℕ} (hd : 0 < d) (P : ℂ[X]) :
    (expand ℂ d P).reverse = expand ℂ d P.reverse := by
  ext k
  rw [coeff_reverse, natDegree_expand]
  by_cases hk : d ∣ k
  · obtain ⟨j, rfl⟩ := hk
    rw [coeff_expand_mul' hd, coeff_reverse]
    have hrev : revAt (P.natDegree * d) (d * j) = d * revAt P.natDegree j := by
      rw [mul_comm P.natDegree d]
      by_cases hj : j ≤ P.natDegree
      · rw [revAt_le (Nat.mul_le_mul_left d hj), revAt_le hj, Nat.mul_sub]
      · have hj' := Nat.lt_of_not_ge hj
        rw [revAt_eq_self_of_lt (Nat.mul_lt_mul_of_pos_left hj' hd), revAt_eq_self_of_lt hj']
    rw [hrev, coeff_expand_mul' hd]
  · rw [coeff_expand hd P.reverse, ite_eq_right hk, coeff_expand hd P]
    refine ite_eq_right ?_
    by_cases h : k ≤ P.natDegree * d
    · rw [revAt_le h]
      intro h'
      have hdvd := Nat.dvd_sub (dvd_mul_left d P.natDegree) h'
      exact hk (by simpa only [Nat.sub_sub_self h] using hdvd)
    · rwa [revAt_eq_self_of_lt (Nat.lt_of_not_ge h)]

private theorem eulerPolynomial_adjointSpectrum {n : ℕ} (s : Eigenvalues n) :
    C (conj s.eulerPolynomial.leadingCoeff) * (conjSpectrum (s.map Inv.inv)).eulerPolynomial =
      s.eulerPolynomial.reverse.map (starRingEnd ℂ) := by
  have h := PairedHecke.C_mul_eulerPolynomial_map_inv s
  have hc := congrArg (fun P : ℂ[X] => P.coeff 0) h
  rw [coeff_C_mul, coeff_zero_eq_eval_zero (Eigenvalues.eulerPolynomial (s.map Inv.inv)),
    Eigenvalues.eulerPolynomial_eval_zero, mul_one,
    coeff_zero_reverse] at hc
  rw [← hc, eulerPolynomial_conjSpectrum]
  simpa only [Polynomial.map_mul, Polynomial.map_C] using
    congrArg (Polynomial.map (starRingEnd ℂ)) h

private def HasConjugateReciprocalCoefficients (P : ℂ[X]) : Prop :=
  C (conj P.leadingCoeff) * P = P.reverse.map (starRingEnd ℂ)

private theorem HasConjugateReciprocalCoefficients.expand {P : ℂ[X]}
    (hP : HasConjugateReciprocalCoefficients P) {d : ℕ} (hd : 0 < d) :
    HasConjugateReciprocalCoefficients (Polynomial.expand ℂ d P) := by
  unfold HasConjugateReciprocalCoefficients at hP ⊢
  rw [leadingCoeff_expand hd, reverse_expand hd, map_expand]
  simpa only [map_mul, expand_C] using congrArg (Polynomial.expand ℂ d) hP

private theorem HasConjugateReciprocalCoefficients.mul {P Q : ℂ[X]}
    (hP : HasConjugateReciprocalCoefficients P) (hQ : HasConjugateReciprocalCoefficients Q) :
    HasConjugateReciprocalCoefficients (P * Q) := by
  unfold HasConjugateReciprocalCoefficients at hP hQ ⊢
  rw [leadingCoeff_mul, map_mul, map_mul, reverse_mul_of_domain, Polynomial.map_mul, ← hP, ← hQ]
  exact mul_mul_mul_comm _ _ _ _

/-- A product of positively expanded Euler polynomials of conjugate reciprocal
spectra determines a conjugate reciprocal spectrum. -/
theorem conjReciprocalSpectrum_of_expandedEulerPolynomials {ι : Type uι} [Fintype ι]
    {n k : ℕ} {s : Eigenvalues n} {t : ι → Eigenvalues k} {f : ι → ℕ}
    (hf : ∀ q, 0 < f q) (ht : ∀ q, conjSpectrum ((t q).map Inv.inv) = t q)
    (hs : s.eulerPolynomial = ∏ q, expand ℂ (f q) (t q).eulerPolynomial) :
    conjSpectrum (s.map Inv.inv) = s := by
  classical
  have hprod (S : Finset ι) :
      HasConjugateReciprocalCoefficients (∏ q ∈ S, expand ℂ (f q) (t q).eulerPolynomial) := by
    induction S using Finset.induction_on with
    | empty =>
      have h : (1 : ℂ[X]).reverse = 1 := by rw [← C_1, reverse_C]
      simp [HasConjugateReciprocalCoefficients, h]
    | @insert q S hq ih =>
      have h := eulerPolynomial_adjointSpectrum (t q)
      rw [ht q] at h
      have hq' : HasConjugateReciprocalCoefficients (t q).eulerPolynomial := h
      rw [Finset.prod_insert hq]
      exact (hq'.expand (hf q)).mul ih
  have hP : HasConjugateReciprocalCoefficients s.eulerPolynomial := hs ▸ hprod Finset.univ
  apply Eigenvalues.eulerPolynomial_injective
  apply mul_left_cancel₀ (a := C (conj s.eulerPolynomial.leadingCoeff))
  · apply C_ne_zero.mpr
    intro hc
    exact s.eulerPolynomial_ne_zero
      (leadingCoeff_eq_zero.mp ((starRingEnd ℂ).injective (hc.trans (map_zero _).symm)))
  · exact (eulerPolynomial_adjointSpectrum s).trans hP.symm

/-- Spherical induction preserves adjoint compatibility along a finite family
of positively expanded Euler factors. -/
def InducedSphericalCharactersStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {ι : Type uι} [Fintype ι] {r m : ℕ}
    (F : PadicField.{uF} p) (E : ι → PadicField.{uE} p)
    {s : Eigenvalues (r + 1)} {t : ι → Eigenvalues (m + 1)}
    {ω : SphericalHeckeAlgebra F r →ₐ[ℂ] ℂ}
    {χ : (q : ι) → SphericalHeckeAlgebra (E q) m →ₐ[ℂ] ℂ} {f : ι → ℕ},
    IsSatakeCharacter F r s ω →
    (∀ q, IsSatakeCharacter (E q) m (t q) (χ q)) →
    (∀ q h, χ q (star h) = starRingEnd ℂ (χ q h)) →
    (∀ q, 0 < f q) →
    s.eulerPolynomial = ∏ q, expand ℂ (f q) (t q).eulerPolynomial →
    ∀ h, ω (star h) = starRingEnd ℂ (ω h)

theorem inducedSphericalCharacters : InducedSphericalCharactersStatement.{uF, uE, uι} := by
  intro p _ ι _ r m F E s t ω χ f hω hχ hstar hf hs
  apply (isSatakeCharacter_adjoint_iff hω).2
  exact conjReciprocalSpectrum_of_expandedEulerPolynomials hf
    (fun q => (isSatakeCharacter_adjoint_iff (hχ q)).1 (hstar q)) hs

end Langlands.TraceFormula
