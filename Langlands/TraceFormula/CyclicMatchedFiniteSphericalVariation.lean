import Langlands.TraceFormula.UniformMatchedSmoothingAcrossLevels
import Langlands.TraceFormula.RegularMatchedFiniteTensor
import Langlands.TraceFormula.LocalUnramifiedSphericalTests

/-! # Hecke variation of matched finite adelic tests -/

noncomputable section

open MeasureTheory IsDedekindDomain
open Langlands.BaseChange Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Global.AdelicFunctoriality.FiniteExtension
open Langlands.HarmonicAnalysis Langlands.Unramified
open scoped NumberField BigOperators Langlands.TraceFormula.PlaceCompletion

namespace Langlands.TraceFormula

universe u

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _
private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

section Variation

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (r : ℕ)
  (σ : L ≃ₐ[K] L) (l : ℕ) (H : CyclicLocalHaarData K L (r + 1))
  {s t : Finset (FinitePlace K)}

/-- Fixed matched tests can be extended by arbitrary pure spherical tests at
unramified places, keeping the old cuspidal and elliptic factors. -/
def CyclicMatchedFiniteSphericalVariationStatement : Prop :=
  FundamentalLemmaStatement.{u, u} → IsCyclicAlgebra σ l →
  CyclicFiniteHaarNormalization K L r H →
  ∀ (hst : s ⊆ t) (P : CyclicMatchedFiniteTests K L r σ l H s),
    let V := {p : t // p.1 ∉ s}
    let F (p : V) := CompletionPadic.padicField p.1.1
    let E (p : V) (q : FinitePlacesAbove L p.1.1) := towerPadicField p.1.1 q.1
    letI : ∀ p : V, CommMonoid (SphericalHeckeAlgebra (F p) r) := fun p =>
      { toMonoid := inferInstance, mul_comm := sphericalHeckeAlgebra_mul_comm (F p) r }
    ∀ (b : (p : V) → (q : FinitePlacesAbove L p.1.1) →
      SphericalHeckeAlgebra (E p q) r →ₐ[ℂ] SphericalHeckeAlgebra (F p) r),
      (∀ p q, q.1.asIdeal.ramificationIdx (𝓞 K) = 1 ∧
        IsUnramifiedBaseChangeHom (F p) (E p q) (q.1.asIdeal.inertiaDeg (𝓞 K)) r (b p q)) →
      ∀ (ψ : (p : V) → (q : FinitePlacesAbove L p.1.1) → SphericalHeckeAlgebra (E p q) r),
      ∃ Q : CyclicMatchedFiniteTests K L r σ l H t,
        Q.ellipticPlace.1 = P.ellipticPlace.1 ∧
        Q.lowerCuspidalPlace.1 = P.lowerCuspidalPlace.1 ∧
        Q.upperCuspidalPlace.1 = P.upperCuspidalPlace.1 ∧
        (∀ p : s, Q.lower ⟨p.1, hst p.2⟩ = P.lower p ∧
          ∀ q : FinitePlacesAbove L p.1,
            Q.upper (finitePreimagePlace K L t ⟨p.1, hst p.2⟩ q) =
              P.upper (finitePreimagePlace K L s p q)) ∧
        ∀ p : V, Q.lower p.1 = finiteSphericalTest p.1.1 r (∏ q, b p q (ψ p q)) ∧
          ∀ q : FinitePlacesAbove L p.1.1,
            Q.upper (finitePreimagePlace K L t p.1 q) = finiteTowerSphericalTest q r (ψ p q)

set_option maxHeartbeats 2000000 in
/-- Use the specified upper spherical array and the product of its transfers
at each added place. The old factors and their support conditions are retained
pointwise. -/
theorem cyclicMatchedFiniteSphericalVariation :
    CyclicMatchedFiniteSphericalVariationStatement K L r σ l H (s := s) (t := t) := by
  classical
  intro hFL hσ hH hst P
  dsimp only
  intro b hb ψ
  let V := {p : t // p.1 ∉ s}
  let sphericalMonoid : ∀ p : V, CommMonoid (SphericalHeckeAlgebra (CompletionPadic.padicField p.1.1) r) :=
    fun p => { toMonoid := inferInstance, mul_comm := sphericalHeckeAlgebra_mul_comm _ r }
  let sphericalLower (p : V) : SchwartzBruhat (FiniteLocalGL K (r + 1) p.1.1) :=
    letI := sphericalMonoid p
    finiteSphericalTest p.1.1 r (∏ q, b p q (ψ p q))
  let lower (p : t) : SchwartzBruhat (FiniteLocalGL K (r + 1) p.1) :=
    if hp : p.1 ∈ s then P.lower ⟨p.1, hp⟩ else sphericalLower ⟨p, hp⟩
  let upperByBase (p : t) (q : FinitePlacesAbove L p.1) :
      SchwartzBruhat (FiniteLocalGL L (r + 1) q.1) :=
    if hp : p.1 ∈ s then P.upper (finitePreimagePlace K L s ⟨p.1, hp⟩ q) else
      finiteTowerSphericalTest q r (ψ ⟨p, hp⟩ q)
  let upper := upperFiniteTestFamily K L (r + 1) t upperByBase
  have hUpper (p : t) (q : FinitePlacesAbove L p.1) :
      upper (finitePreimagePlace K L t p q) = upperByBase p q :=
    upperFiniteTestFamily_apply K L (r + 1) t upperByBase p q
  have hUpperOld (p : t) (hp : p.1 ∈ s) (q : FinitePlacesAbove L p.1) :
      upper (finitePreimagePlace K L t p q) =
        P.upper (finitePreimagePlace K L s ⟨p.1, hp⟩ q) := by
    rw [hUpper]
    exact dite_eq_left hp
  have hUpperNew (p : t) (hp : p.1 ∉ s) (q : FinitePlacesAbove L p.1) :
      upper (finitePreimagePlace K L t p q) = finiteTowerSphericalTest q r (ψ ⟨p, hp⟩ q) := by
    rw [hUpper]
    exact dite_eq_right hp
  have hOldUpper (p : t) (hp : p.1 ∈ s) :
      finiteWeilLocalTensorTest K L (r + 1) t upper p =
        finiteWeilLocalTensorTest K L (r + 1) s P.upper ⟨p.1, hp⟩ := by
    apply Hecke.TestFunction.ext
    intro x
    change (∏ q, upper (finitePreimagePlace K L t p q)
      (finiteTensorGLCoordinates K L p.1 (r + 1) x q)) =
      ∏ q, P.upper (finitePreimagePlace K L s ⟨p.1, hp⟩ q)
        (finiteTensorGLCoordinates K L p.1 (r + 1) x q)
    apply Finset.prod_congr rfl
    intro q _
    rw [hUpperOld p hp q]
  let ep : t := ⟨P.ellipticPlace.1, hst P.ellipticPlace.2⟩
  let cp : t := ⟨P.lowerCuspidalPlace.1, hst P.lowerCuspidalPlace.2⟩
  let w₀ := P.upperCuspidalPlace.1
  let p₀ := w₀.under (𝓞 K)
  have hp₀ : p₀ ∈ s := (mem_numberFieldExceptionalPreimage s w₀).1 P.upperCuspidalPlace.2
  let q₀ : FinitePlacesAbove L p₀ := ⟨w₀, inferInstance⟩
  let cq := finitePreimagePlace K L t ⟨p₀, hst hp₀⟩ q₀
  have hcp : lower cp = P.lower P.lowerCuspidalPlace := by
    simp only [lower, cp, dite_eq_left P.lowerCuspidalPlace.2]
  have hep : lower ep = P.lower P.ellipticPlace := by
    simp only [lower, ep, dite_eq_left P.ellipticPlace.2]
  have hcq : upper cq = P.upper P.upperCuspidalPlace := by
    exact hUpperOld ⟨p₀, hst hp₀⟩ hp₀ q₀
  have hMatch (p : t) : AreConcordant (localGalois K L σ (.inr p.1)) l
      (H.base (.inr p.1)) (H.upper (.inr p.1))
      (finiteWeilLocalTensorTest K L (r + 1) t upper p) (lower p) := by
    by_cases hp : p.1 ∈ s
    · rw [hOldUpper p hp]
      simpa only [lower, dite_eq_left hp] using P.matching ⟨p.1, hp⟩
    · let p' : V := ⟨p, hp⟩
      let μF : Measure (FiniteLocalGL K (r + 1) p.1) := H.base (.inr p.1)
      let μE := H.upper (.inr p.1)
      let : μF.IsHaarMeasure := H.base_haar _
      let : μE.IsHaarMeasure := H.upper_haar _
      have hSpherical := localUnramifiedSphericalTests hFL K L p.1 σ l r hσ
        (fun q => (hb p' q).1) (b p') (fun q => (hb p' q).2) μF μE
        (hH p.1).1 (hH p.1).2 (ψ p')
      have heq : (finiteWeilLocalTensorTest K L (r + 1) t upper p : _ → ℂ) =
          fun x => ∏ q : FinitePlacesAbove L p.1,
            finiteTowerSphericalTest q r (ψ p' q) (tensorComponentMap (r + 1) p.1 q x) := by
        funext x
        change (∏ q, upper (finitePreimagePlace K L t p q)
          (finiteTensorGLCoordinates K L p.1 (r + 1) x q)) = _
        apply Finset.prod_congr rfl
        intro q _
        rw [hUpperNew p hp q, finiteWeilMatrixCoordinates_apply]
        rfl
      rw [heq]
      rw [show lower p = sphericalLower p' by exact dite_eq_right hp]
      exact hSpherical
  let Q : CyclicMatchedFiniteTests K L r σ l H t :=
    ⟨ep, cp, cq, lower, upper, hMatch, hcp ▸ P.lower_cuspidal,
      hcq ▸ P.upper_cuspidal, hep ▸ P.lower_elliptic,
      (hOldUpper ep P.ellipticPlace.2) ▸ P.upper_elliptic⟩
  refine ⟨Q, rfl, rfl, rfl, ?_, ?_⟩
  · intro p
    refine ⟨?_, fun q => ?_⟩
    · change lower _ = _
      simp only [lower, dite_eq_left p.2]
    · change upper _ = _
      exact hUpperOld ⟨p, hst p.2⟩ p.2 q
  · intro p
    refine ⟨?_, fun q => ?_⟩
    · change lower _ = _
      simp only [lower, dite_eq_right p.2, sphericalLower]
    · change upper _ = _
      exact hUpperNew p.1 p.2 q

end Variation

end Langlands.TraceFormula
