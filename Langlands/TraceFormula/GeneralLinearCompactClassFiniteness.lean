import Batteries.Tactic.OpenPrivate
import Langlands.TraceFormula.GeneralLinearEllipticClassFinitenessProof

/-! # Rational conjugacy classes meeting a compact adelic set -/

namespace Langlands.TraceFormula

open Langlands.Global Langlands.JacquetLanglands

universe u

open private charpoly_conjugate finite_polynomials_of_coefficients continuous_charpolyCoefficients
  rational_representatives from Langlands.TraceFormula.GeneralLinearEllipticClassFinitenessProof

variable (K : Type u) [Field K] [NumberField K] (n : ℕ)

/-- Regular ellipticity of one local component of an adelic conjugate descends
to the rational matrix. -/
theorem isRegularElliptic_of_local_conjugate (v : FinitePlace K)
    (γ : RationalGL K n) (x : AdelicGL K n)
    (h : IsRegularElliptic (FiniteAdelicGL.localProjection K n v
      (AdelicGL.finite K n (x⁻¹ * AdelicGL.rational K n γ * x)))) :
    IsRegularElliptic γ := by
  let localMap := (FiniteAdelicGL.localProjection K n v).toMonoidHom.comp
    (AdelicGL.finite K n).toMonoidHom
  let f := algebraMap K (FiniteCompletion K v)
  have hPoly : (localMap (x⁻¹ * AdelicGL.rational K n γ * x)).val.charpoly =
      γ.val.charpoly.map f := by
    rw [map_mul, map_mul, map_inv, charpoly_conjugate]
    exact Matrix.charpoly_map γ.val f
  change IsRegularElliptic (localMap (x⁻¹ * AdelicGL.rational K n γ * x)) at h
  unfold IsRegularElliptic IsRegularSemisimple at h
  rw [hPoly] at h
  exact ⟨(Polynomial.separable_map f).mp h.1,
    Polynomial.Monic.irreducible_of_irreducible_map f _ γ.val.charpoly_monic h.2⟩

/-- Only finitely many rational conjugacy classes have adelic conjugates in a
given compact set. -/
def GeneralLinearCompactClassFinitenessStatement (K : Type u) [Field K] [NumberField K]
    (n : ℕ) : Prop :=
  ∀ (Ω : Set (AdelicGL K n)), IsCompact Ω →
    ∃ R : Finset (RationalGL K n), ∀ γ : RationalGL K n,
      (∃ x : AdelicGL K n, x⁻¹ * AdelicGL.rational K n γ * x ∈ Ω) →
      ∃ r ∈ R, ∃ y : RationalGL K n, y⁻¹ * γ * y = r

theorem generalLinearCompactClassFiniteness : GeneralLinearCompactClassFinitenessStatement K n := by
  classical
  intro Ω hΩ
  have hPolynomials := finite_polynomials_of_coefficients K n
    (hΩ.image (continuous_charpolyCoefficients n))
  choose representatives hRepresentatives using rational_representatives K n
  refine ⟨hPolynomials.toFinset.biUnion representatives, ?_⟩
  intro γ
  rintro ⟨x, hx⟩
  have hPolynomial : γ.val.charpoly ∈ hPolynomials.toFinset := by
    apply hPolynomials.mem_toFinset.mpr
    refine ⟨by simp, ⟨_, hx, ?_⟩⟩
    funext i
    change (x⁻¹ * AdelicGL.rational K n γ * x).val.charpoly.coeff i =
      (γ.val.charpoly.map (algebraMap K (Adeles K))).coeff i
    rw [charpoly_conjugate]
    change (γ.val.map (algebraMap K (Adeles K))).charpoly.coeff i = _
    rw [Matrix.charpoly_map]
  obtain ⟨r, hr, y, hy⟩ := hRepresentatives γ.val.charpoly γ rfl
  exact ⟨r, Finset.mem_biUnion.mpr ⟨γ.val.charpoly, hPolynomial, hr⟩, y, hy⟩

end Langlands.TraceFormula
