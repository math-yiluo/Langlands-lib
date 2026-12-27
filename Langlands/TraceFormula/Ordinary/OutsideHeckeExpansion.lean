import Langlands.TraceFormula.Ordinary.OutsideSpherical
import Langlands.TraceFormula.Ordinary.OutsideContinuation
import Langlands.TraceFormula.Ordinary.OutsideHeckeWeights
import Mathlib.Analysis.Polynomial.CauchyBound

/-! # Bounds on Euler factors from the inverse Satake transform -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj Classical NNReal
open Langlands.Global Langlands.Stabilization.Global Langlands.LocalFactor
open Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.Satake

section Local

variable {B C : Type*} [Group B] {K : Subgroup B} {ev : C → B → ℂ} {f : C → ℂ} {b : ℝ}

/-- An inverse transform written as a sum of double cosets of total absolute
mass at most `b`, in the convention that the level has volume one. -/
def HeckeExpansion (K : Subgroup B) (ev : C → B → ℂ) (f : C → ℂ) (b : ℝ) : Prop :=
  ∃ (m : ℕ) (g : Fin m → B) (a : Fin m → ℂ) (t : Fin m → Finset B),
    (∀ i, IsDoubleCosetTransversal K (g i) (t i)) ∧
    (∑ i, ‖a i‖ * (t i).card) ≤ b ∧ ∀ c, f c = ∑ i, a i * ev c (g i)

theorem HeckeExpansion.single {g : B} {a : ℂ} {t : Finset B}
    (ht : IsDoubleCosetTransversal K g t) (hb : ‖a‖ * t.card ≤ b)
    (he : ∀ c, f c = a * ev c g) : HeckeExpansion K ev f b :=
  ⟨1, fun _ => g, fun _ => a, fun _ => t, fun _ => ht, by simpa using hb,
    fun c => by simpa using he c⟩

theorem HeckeExpansion.bound (he : HeckeExpansion K ev f b) {c : C}
    (hc : SphericalBounds K (ev c)) : ‖f c‖ ≤ b := by
  obtain ⟨m, g, a, t, ht, hb, hf⟩ := he
  rw [hf]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans hb)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hc _ _ (ht i)).1 (norm_nonneg _)

end Local

/-- A bound for the nonconstant coefficients of the Euler polynomial
controls all eigenvalues, including when the endomorphism is singular. -/
theorem norm_eigenvalue_of_coeff {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (A : Module.End ℂ E) {b : ℝ} (hb : 0 ≤ b)
    (hc : ∀ i, 0 < i → i ≤ Module.finrank ℂ E → ‖(eulerPolynomial A).coeff i‖ ≤ b)
    {z : ℂ} (hz : A.HasEigenvalue z) : ‖z‖ ≤ b + 1 := by
  have hr := (Module.End.hasEigenvalue_iff_isRoot_charpoly A z).mp hz
  have h := (hr.norm_lt_cauchyBound A.charpoly_monic.ne_zero).le
  let b' : ℝ≥0 := ⟨b, hb⟩
  have hm : A.charpoly.cauchyBound ≤ b' + 1 := by
    rw [cauchyBound, A.charpoly_monic.leadingCoeff, nnnorm_one, div_one]
    apply add_le_add_left
    refine Finset.sup_le fun i hi => ?_
    have hlt := Finset.mem_range.mp hi
    have he := hc (A.charpoly.natDegree - i) (Nat.sub_pos_of_lt hlt)
      ((Nat.sub_le _ _).trans_eq A.charpoly_natDegree)
    rw [eulerPolynomial, coeff_reverse, revAt_le (Nat.sub_le _ _),
      Nat.sub_sub_self hlt.le] at he
    exact he
  change (‖z‖₊ : ℝ) ≤ ((b' + 1 : ℝ≥0) : ℝ)
  exact NNReal.coe_le_coe.mpr (h.trans hm)

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {U : HeckeSpectrum F G} {V T : Finset (FinitePlace F)} {p : U.Family V}
  {D : Weight U} {n k : ℕ}

/-- Uniform dimension and polynomial mass bounds for inverse transforms of
the nonconstant Euler coefficients. These tests are independent of the label. -/
def Weight.CoefficientGrowth (D : Weight U) (V : Finset (FinitePlace F)) (n k : ℕ) : Prop :=
  ∀ v ∉ V, ∀ h : v ∉ U.bad, Module.finrank ℂ (D.test v h).space ≤ n ∧
    ∀ i, 0 < i → i ≤ Module.finrank ℂ (D.test v h).space →
      HeckeExpansion (U.K v).toSubgroup (U.eval v)
        (fun c => (polynomial (D.test v h) c).coeff i) ((Ideal.absNorm v.asIdeal : ℝ) ^ k)

theorem Weight.CoefficientGrowth.restrict (hd : D.CoefficientGrowth V n k) (h : V ⊆ T) :
    D.CoefficientGrowth T n k :=
  fun v hv => hd v (fun h' => hv (h h'))

theorem Weight.CoefficientGrowth.spectrum (hd : D.CoefficientGrowth V n k) (hp : Spherical p) :
    BoundedSpectrum (V : Set (FinitePlace F))ᶜ (block D p) n ((k : ℝ) + 1) := by
  intro v
  have hv : v.val ∉ V := v.property
  have hgood : v.val ∉ U.bad := fun h => hv (p.good h)
  obtain ⟨hn, he⟩ := hd v.val hv hgood
  let A := D.test v.val hgood
  let x := (p.value v.val hv).out
  have hx : Quotient.mk _ x = p.value v.val hv := Quotient.out_eq _
  refine ⟨rfl, ?_⟩
  rw [block_poly D p hv, ← hx]
  let q := (Ideal.absNorm v.val.asIdeal : ℝ)
  have hq : 2 ≤ q := by
    dsimp only [q]
    exact_mod_cast (show 2 ≤ Ideal.absNorm v.val.asIdeal from
      NumberField.HeightOneSpectrum.one_lt_absNorm v.val)
  have h1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  refine eulerPolynomial_factors (Adjoint.action A x.val x.property.1) hn
    (Real.rpow_nonneg hq0.le _) fun z hz => ?_
  refine (norm_eigenvalue_of_coeff _ (pow_nonneg hq0.le k) (fun i hi hi' => ?_) hz).trans ?_
  · change ‖(polynomial A (Quotient.mk _ x)).coeff i‖ ≤ _
    rw [hx]
    exact (he i hi hi').bound (hp v.val hv)
  · change q ^ k + 1 ≤ q ^ ((k : ℝ) + 1)
    rw [Real.rpow_add_one hq0.ne', Real.rpow_natCast]
    nlinarith [one_le_pow₀ h1 (n := k)]

theorem Spherical.finiteOrder {J : Type*} {S : Finset J} {W : S → Weight U}
    (hp : Spherical p) (hg : ∀ β, ∃ n k, (W β).CoefficientGrowth V n k)
    (hc : ∀ β, HasContinuation (product (W β) p)) : FiniteOrder W p := by
  apply finiteOrder_of_weights
  intro β
  obtain ⟨n, k, hd⟩ := hg β
  obtain ⟨L, hs, hprod, ho⟩ := (hc β).partialL (hd.spectrum hp).hasEulerProduct
    (W β).scale (W β).nonzero
  exact ⟨L, ⟨hs, hprod⟩, ho⟩

end Langlands.TraceFormula.Ordinary.OutsideRatios.Satake
