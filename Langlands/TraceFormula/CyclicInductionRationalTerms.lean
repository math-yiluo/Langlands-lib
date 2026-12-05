import Langlands.TraceFormula.CyclicInductionNormOneCentralizer
import Langlands.TraceFormula.CyclicInductionRationalData
import Langlands.TraceFormula.WeightedOrbitalTermConjugation
import Langlands.TraceFormula.BaseChangeTermPairing

/-!
# Rational orbital terms for cyclic induction

An induced regular semisimple class and its rational conjugates have trivial twist on
their norm-one centralizers. Transport of centralizer measures preserves the rational
covolume. Rational conjugation then transfers orbital term matching to arbitrary
compatible measures on a conjugate of the induced class.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.QuotientIntegration Langlands.JacquetLanglands Langlands.BaseChange

namespace Langlands.TraceFormula

attribute [local instance] generalLinearInductionMatchingIsAffine generalLinearInductionMatchingSmooth
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency.types false

set_option hygiene false in
local notation "Hₘ" => GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of L)
set_option hygiene false in
local notation "Gₘₗ" => GroupScheme.GeneralLinear.groupScheme (Fin (m * l)) (CommRingCat.of K)
set_option hygiene false in
local notation "H₁" => normOneSubgroup L Hₘ
set_option hygiene false in
local notation "G₁" => normOneSubgroup K Gₘₗ
set_option hygiene false in
local notation "Q" => GeneralLinearGroupPoints.adelicHomeomorph K (m * l)
set_option hygiene false in
local notation "ωOne" => ω.comp (G₁).subtype

variable {K : Type u} [Field K] [NumberField K] {L : Type u} [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] {m l : ℕ} (b : Module.Basis (Fin l) K L)
  [(haar : Measure G₁).IsMulRightInvariant]

set_option maxHeartbeats 3200000 in
open Classical in
/-- Transport of the rational geometric term from an induced regular semisimple class to
one of its rational conjugates. Matching with transported centralizer measures suffices
to obtain matching for all compatible measures. -/
theorem inductionOrbitalTerm_matching
    (κ : HeckeCharacter K) (hκ : κ.HasNormKernel L)
    (ω : AdelicGroupPoints K Gₘₗ →* Circle)
    (hω : ∀ g, (ω g : ℂ) = (κ.adelicDeterminant (m * l) (Q g) : ℂ))
    (r' : GL (Fin m) L) (hr : IsRegularSemisimple (restrictionEmbedding b m r'))
    (r : H₁) (hr' : GeneralLinearGroupPoints.adelicHomeomorph L m r.val =
      AdelicGL.rational L m r')
    (q : G₁) (q' y : GL (Fin (m * l)) K)
    (hq : Q q.val = AdelicGL.rational K (m * l) q')
    (hy : restrictionEmbedding b m r' * y = y * q')
    (dH : TwistedGeometricMeasures (rationalNormOneSubgroup L Hₘ) (MonoidHom.id H₁) r haar)
    (dG : TwistedGeometricMeasures (rationalNormOneSubgroup K Gₘₗ) (MonoidHom.id G₁) q haar)
    (fOne : H₁ → ℂ) (φOne : G₁ → ℂ) (c : ℂ)
    (hmatch : ∀ (q₀ : G₁)
      (hq₀ : Q q₀.val = AdelicGL.rational K (m * l) (restrictionEmbedding b m r'))
      (d₀ : TwistedGeometricMeasures (rationalNormOneSubgroup K Gₘₗ) (MonoidHom.id G₁) q₀ haar),
      Measure.map (inductionNormOneCentralizerEquiv b r' hr r q₀ hr' hq₀) dH.centralizer =
        d₀.centralizer →
      ∀ hω₀ : ∀ z ∈ twistedCentralizer (MonoidHom.id G₁) q₀, ωOne z = 1,
        orbitalIntegral r dH.orbital fOne = c * weightedOrbitalIntegral ωOne q₀ hω₀ d₀.orbital φOne) :
    ((dH.rational Set.univ).toReal : ℂ) * orbitalIntegral r dH.orbital fOne =
      c * if hωq : ∀ z ∈ twistedCentralizer (MonoidHom.id G₁) q, ωOne z = 1 then
        ((dG.rational Set.univ).toReal : ℂ) * weightedOrbitalIntegral ωOne q hωq dG.orbital φOne
      else 0 := by
  classical
  obtain ⟨yr, hyr⟩ := exists_rationalNormOne_gl y
  obtain ⟨qr, hqr⟩ := exists_rationalNormOne_gl (restrictionEmbedding b m r')
  let q₀ : G₁ := qr
  let y₀ : G₁ := yr
  have hq₀ : Q q₀.val = AdelicGL.rational K (m * l) (restrictionEmbedding b m r') := hqr
  have hy₀ : ωOne y₀ = 1 := inductionCharacter_rational κ ω hω hyr
  have hconj : y₀⁻¹ * q₀ * y₀ = q := by
    apply Subtype.ext
    apply (Q).injective
    change Q (y₀.val⁻¹ * q₀.val * y₀.val) = Q q.val
    rw [map_mul, map_mul, map_inv, show Q y₀.val = AdelicGL.rational K (m * l) y from hyr, hq₀, hq]
    rw [← map_inv, ← map_mul, ← map_mul, mul_assoc, hy, ← mul_assoc, inv_mul_cancel, one_mul]
  let e := inductionNormOneCentralizerEquiv b r' hr r q₀ hr' hq₀
  have hω₀ : ∀ z ∈ twistedCentralizer (MonoidHom.id G₁) q₀, ωOne z = 1 := by
    intro z hz
    obtain ⟨x, hx⟩ := e.surjective ⟨z, hz⟩
    change ω (z.val) = 1
    rw [← show (e x).val.val = z.val from congrArg (fun t => t.val.val) hx]
    rw [inductionNormOneCentralizerEquiv_apply]
    exact inductionCharacter_adelicInduction b κ hκ ω hω x.val.val
  have hωq : ∀ z ∈ twistedCentralizer (MonoidHom.id G₁) q, ωOne z = 1 := by
    rw [← hconj]
    change ∀ z ∈ twistedCentralizer (MonoidHom.id G₁) (twistedConj (MonoidHom.id G₁) y₀ q₀),
      ωOne z = 1
    intro z hz
    let eC := twistedCentralizerConj (MonoidHom.id G₁) q₀ y₀
    obtain ⟨x, hx⟩ := eC.surjective ⟨z, hz⟩
    rw [← show (eC x).val = z from congrArg Subtype.val hx]
    simp only [eC, twistedCentralizerConj_apply_coe, map_mul, map_inv, hy₀, inv_one, one_mul, mul_one]
    exact hω₀ x.val x.property
  obtain ⟨d₀, hm, hv⟩ := exists_twistedGeometricMeasures_map (haar : Measure G₁)
    (show Continuous (MonoidHom.id G₁) from continuous_id) e
    (inductionNormOneCentralizerEquiv_mem_rational_iff b r' hr r q₀ hr' hq₀)
    (glNormOneCentralizer_comm_of_rational_regular K (m * l) q₀ _ hq₀ hr) dH
  have hterm := weightedOrbitalTerm_eq_of_rationalConj (rationalNormOneSubgroup K Gₘₗ) haar
    ωOne yr.property hy₀ hconj hω₀ hωq d₀ dG φOne
  rw [dite_eq_left hωq, hmatch q₀ hq₀ d₀ hm.symm hω₀, ← hv, ← hterm]
  ring

end Langlands.TraceFormula
