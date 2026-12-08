import Langlands.BaseChange.CyclicInductionAlgebraMatching
import Langlands.BaseChange.CyclicInductionGaloisConjugacy
import Langlands.BaseChange.SigmaLiftCharacterIdentity.Localization
import Langlands.TraceFormula.GeneralLinearOrdinaryOrbitIsolation

/-!
# Isolation of a rational Galois orbit by restriction of scalars

A compact set with an elliptic component at one place meets only finitely
many ordinary rational conjugacy classes. A clopen cutoff on the
characteristic coefficients after restriction of scalars retains only the
classes Galois-conjugate to the selected elliptic class. The same cutoff on
both sides of local weighted matching preserves the matching.
-/

noncomputable section

namespace Langlands.TraceFormula

open MeasureTheory HarmonicAnalysis Langlands.BaseChange Langlands.JacquetLanglands
open Langlands.Global Langlands.QuotientIntegration
open HarmonicAnalysis.Distribution (charpoly_eq_of_coeff_eq)
open BaseChange.SigmaLiftCharacterIdentity (coefficients coefficients_conj continuous_coefficients)

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v w

section Cutoff

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  {E : Type v} [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] {m d : ℕ}

open Classical in
private theorem weightedOrbitalIntegral_cutoff_coefficients
    (ω : GeneralLinear (m * d) F →* Circle) (δ : GeneralLinear (m * d) F)
    (hω : ∀ c ∈ glCentralizer δ, ω c = 1) (ν : Measure (LeftQuotient (glCentralizer δ)))
    (φ : SchwartzBruhat (GeneralLinear (m * d) F)) {B : Set (Fin (m * d) → F)} (hB : IsClopen B) :
    weightedOrbitalIntegral ω δ hω ν
        (ConcordanceLocalization.cutoff (hB.preimage continuous_coefficients) φ) =
      if coefficients δ ∈ B then weightedOrbitalIntegral ω δ hω ν ⇑φ else 0 := by
  have h : weightedOrbitFunction ω δ hω
        (ConcordanceLocalization.cutoff (hB.preimage continuous_coefficients) φ) =
      fun z => if coefficients δ ∈ B then weightedOrbitFunction ω δ hω ⇑φ z else 0 := by
    funext z
    induction z using Quotient.inductionOn with
    | h x =>
      rw [weightedOrbitFunction_mk, weightedOrbitFunction_mk, ConcordanceLocalization.cutoff_apply]
      simp only [Set.mem_preimage, coefficients_conj]
      split <;> simp_all
  rw [weightedOrbitalIntegral, h]
  by_cases hδ : coefficients δ ∈ B <;> simp [hδ, weightedOrbitalIntegral]

/-- Local weighted matching is preserved by cutting both tests on the same
characteristic coefficients in the lower group. -/
theorem areWeightedTransferMatching_cutoff_coefficients
    [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
    [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
    (ι : GeneralLinear m E →* GeneralLinear (m * d) F) (hι : Continuous ι)
    (ω : GeneralLinear (m * d) F →* Circle) (Δ : GeneralLinear m E → ℂ)
    (μG : Measure (GeneralLinear (m * d) F)) (μH : Measure (GeneralLinear m E))
    (φ : SchwartzBruhat (GeneralLinear (m * d) F)) (f : SchwartzBruhat (GeneralLinear m E))
    (hmatch : AreWeightedTransferMatching ι ω Δ μG μH ⇑φ ⇑f)
    {B : Set (Fin (m * d) → F)} (hB : IsClopen B) :
    AreWeightedTransferMatching ι ω Δ μG μH
      (ConcordanceLocalization.cutoff (hB.preimage continuous_coefficients) φ)
      (ConcordanceLocalization.cutoff (hB.preimage (continuous_coefficients.comp hι)) f) := by
  classical
  intro γ hreg μTH _ _ μTG _ _ νH νG hH hG hcent
  have h := hmatch γ hreg μTH μTG νH νG hH hG hcent
  have hinv (x g : GeneralLinear m E) :
      (coefficients ∘ ι) (x⁻¹ * g * MonoidHom.id _ x) = (coefficients ∘ ι) g := by
    simp only [Function.comp_apply, MonoidHom.id_apply, map_mul, map_inv, coefficients_conj]
  have horb := ConcordanceLocalization.orbital_cutoff (MonoidHom.id _) (coefficients ∘ ι)
    (continuous_coefficients.comp hι) hB hinv γ νH f
  simp only [Function.comp_apply] at horb
  change _ = twistedOrbitalIntegral (MonoidHom.id _) γ νH _
  rw [horb]
  by_cases hb : coefficients (ι γ) ∈ B
  · rw [ite_eq_left hb]
    split_ifs with hω
    · rw [weightedOrbitalIntegral_cutoff_coefficients ω (ι γ) hω νG φ hB, ite_eq_left hb]
      simpa only [dite_eq_left hω] using h
    · simpa only [dite_eq_right hω] using h
  · rw [ite_eq_right hb]
    split_ifs with hω
    · rw [weightedOrbitalIntegral_cutoff_coefficients ω (ι γ) hω νG φ hB, ite_eq_right hb, mul_zero]
    · rw [mul_zero]

end Cutoff

/-- For a compact adelic set with an elliptic component at a place above the cutoff
field, a clopen cutoff on restriction characteristic coefficients retains only
rational conjugates of the Galois orbit of the selected elliptic element.
The map on the local groups must agree with restriction of scalars on rational points. -/
def CyclicInductionRationalOrbitIsolationStatement : Prop :=
  ∀ (K : Type u) [Field K] (L : Type w) [Field L] [NumberField L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (d m : ℕ), IsCyclicAlgebra σ d → 0 < m →
    ∀ (b : Module.Basis (Fin d) K L)
      (F : Type v) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      (w₀ : FinitePlace L) (j : K →+* F)
      (ι : GeneralLinear m (FiniteCompletion L w₀) →* GeneralLinear (m * d) F),
    (∀ q : GeneralLinear m L, ι (Matrix.GeneralLinearGroup.map (algebraMap L (FiniteCompletion L w₀)) q) =
      Matrix.GeneralLinearGroup.map j (restrictionEmbedding b m q)) →
    ∀ (C : Set (AdelicGL L m)), IsCompact C →
      (∀ x ∈ C, IsRegularElliptic (FiniteAdelicGL.localProjection L m w₀ (AdelicGL.finite L m x))) →
    ∀ γ : GeneralLinear m L, IsRegularElliptic γ → IsRegularSemisimple (restrictionEmbedding b m γ) →
    ∀ V : Set (Fin (m * d) → F), IsOpen V →
      coefficients (Matrix.GeneralLinearGroup.map j (restrictionEmbedding b m γ)) ∈ V →
    ∃ B : Set (Fin (m * d) → F), IsCompact B ∧ IsClopen B ∧ B ⊆ V ∧
      coefficients (Matrix.GeneralLinearGroup.map j (restrictionEmbedding b m γ)) ∈ B ∧
      ∀ q : GeneralLinear m L,
        (∃ x : AdelicGL L m, let y := x⁻¹ * AdelicGL.rational L m q * x
          y ∈ C ∧ coefficients (ι (FiniteAdelicGL.localProjection L m w₀ (AdelicGL.finite L m y))) ∈ B) →
        ∃ (s : Fin d) (k : GeneralLinear m L), q = k⁻¹ * entrywiseAut (σ ^ (s : ℕ)) m γ * k

set_option maxHeartbeats 1500000 in
/-- Remove the finitely many restriction coefficients different from the chosen
ones. Equality of coefficients after localization implies equality over the
rational base field, which identifies the Galois orbit upstairs. -/
theorem cyclicInductionRationalOrbitIsolation :
    CyclicInductionRationalOrbitIsolationStatement.{u, v, w} := by
  intro K _ L _ _ _ σ d m hσ hm b F _ _ _ _ w₀ j ι hι C hC hEll γ hγ hreg V hV hγV
  classical
  let := LocalFieldTopology.t2Space F
  let := LocalFieldTopology.totallyDisconnectedSpace F
  obtain ⟨R, hR⟩ := generalLinearEllipticClassFiniteness L m w₀ C hC hEll
  let P := fun q : GeneralLinear m L =>
    coefficients (Matrix.GeneralLinearGroup.map j (restrictionEmbedding b m q))
  let bad := P '' (R : Set (GeneralLinear m L)) \ {P γ}
  have hbad : bad.Finite := (R.finite_toSet.image _).sdiff
  have hW : IsOpen (V ∩ badᶜ) := hV.inter hbad.isClosed.isOpen_compl
  have hγW : P γ ∈ V ∩ badᶜ := ⟨hγV, by simp [bad]⟩
  obtain ⟨B, hBc, hBcl, hγB, hBW⟩ := exists_isCompact_isClopen_subset hW hγW
  refine ⟨B, hBc, hBcl, hBW.trans Set.inter_subset_left, hγB, ?_⟩
  rintro q ⟨x, hx, hxB⟩
  obtain ⟨_, t, ht, a, ha⟩ := hR q ⟨x, hx⟩
  let p := (FiniteAdelicGL.localProjection L m w₀).comp (AdelicGL.finite L m)
  have hp (g : GeneralLinear m L) :
      p (AdelicGL.rational L m g) = Matrix.GeneralLinearGroup.map (algebraMap L (FiniteCompletion L w₀)) g :=
    localProjection_finite_rational L m w₀ g
  have hqB : P q ∈ B := by
    change coefficients (ι (p (x⁻¹ * AdelicGL.rational L m q * x))) ∈ B at hxB
    simpa only [map_mul, map_inv, hp, hι, coefficients_conj, P] using hxB
  have htq : P t = P q := by
    rw [← ha]
    simp only [P, map_mul, map_inv, coefficients_conj]
  have heq : P q = P γ := by
    by_contra hne
    exact (hBW hqB).2 ⟨⟨t, ht, htq⟩, hne⟩
  have hchar : (restrictionEmbedding b m q).val.charpoly = (restrictionEmbedding b m γ).val.charpoly := by
    apply charpoly_eq_of_coeff_eq
    intro i
    apply j.injective
    have hi := congrFun heq i
    change (((restrictionEmbedding b m q).val.map j).charpoly).coeff i =
      (((restrictionEmbedding b m γ).val.map j).charpoly).coeff i at hi
    simpa only [Matrix.charpoly_map, Polynomial.coeff_map] using hi
  obtain ⟨y, hy⟩ := exists_matrix_conj_of_charpoly_eq_of_separable
    (restrictionEmbedding b m γ).val (restrictionEmbedding b m q).val hreg hchar
  have hy' : y * restrictionEmbedding b m γ * y⁻¹ = restrictionEmbedding b m q := Units.ext hy
  apply exists_conj_entrywiseAut_of_restriction_conj hσ b hm hγ.2 hreg (x := y⁻¹)
  rw [inv_inv, hy']

end Langlands.TraceFormula
