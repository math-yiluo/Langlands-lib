import Langlands.TraceFormula.CyclicInductionLocalAlgebras
import Langlands.TraceFormula.CyclicInductionNonsplitLevelTests
import Langlands.TraceFormula.CyclicInductionSplitOrbitTests
import Langlands.Representation.Character.SeparationProof

/-! # Fixed finite tests for the inducing orbit -/

noncomputable section

universe u w

open MeasureTheory
open Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.BaseChange
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.HarmonicAnalysis
open Langlands.JacquetLanglands
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)
open scoped Langlands.TraceFormula.PlaceCompletion Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000

private local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
private local instance {F : Type u} [Field F] [NumberField F] {n : ℕ} {p : FinitePlace F}
    (A : LocalRealization F n p) : AddCommGroup A.Space := Submodule.addCommGroup _
private local instance {A : Type u} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    MeasurableSpace (GeneralLinear n A) := borel _
private local instance {A : Type u} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    BorelSpace (GeneralLinear n A) := ⟨rfl⟩

variable {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [FiniteDimensional F E] [IsGalois F E] [CompactSpace (AdeleQuotient E)]
  {l m : ℕ} (σ : E ≃ₐ[F] E) (b : Module.Basis (Fin (l + 1)) F E)
  (χ : HeckeCharacter F) (hχ : χ.IsUnitary) (e₀ : E)
  {v₀ : FinitePlace F} (w₀ : FinitePlacesAbove E v₀) (T : CuspidalOperatorRealization E m)
  (P₀ : CuspidalSpectralPresentation.{u,w} T)
  (R : Fin (l + 1) → CuspidalOperatorRealization E m)
  (P : ∀ j, CuspidalSpectralPresentation.{u,w} (R j))
  (hIA : ∀ j, HasIrreducibleAdmissibleComponents (P j)) (p : FinitePlace F)

set_option hygiene false in local notation "Kp" => FiniteCompletion F p
set_option hygiene false in local notation "Ep" => LocalBaseChangeAlgebra F E (.inr p)
set_option hygiene false in local notation "n" => (m + 1)
set_option hygiene false in local notation "N" => ((m + 1) * l + m + 1)

private local instance : Algebra Kp Ep := LocalBaseChangeAlgebra.algebra F E (.inr p)
private local instance (q : FinitePlace E) : ValuativeRel (FiniteCompletion E q) :=
  FiniteCompletion.valuativeRel q
private local instance (q : FinitePlace E) : IsNonarchimedeanLocalField (FiniteCompletion E q) :=
  FiniteCompletion.isNonarchimedeanLocalField q
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace

set_option maxHeartbeats 4200000 in
/-- At each auxiliary finite place, a fixed matching pair has a decomposable
upper test. The traces on the inducing orbit are positive real multiples of a
common nonzero scalar, and both tests have vanishing constant terms at the
supercuspidal place. -/
def CyclicInductionFixedFiniteOrbitTestsStatement
    {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] [CompactSpace (AdeleQuotient E)] {l m : ℕ}
    (σ : E ≃ₐ[F] E) (b : Module.Basis (Fin (l + 1)) F E) (χ : HeckeCharacter F) (hχ : χ.IsUnitary)
    (e₀ : E) {v₀ : FinitePlace F} (w₀ : FinitePlacesAbove E v₀)
    (T : CuspidalOperatorRealization E m) (P₀ : CuspidalSpectralPresentation.{u,w} T)
    (R : Fin (l + 1) → CuspidalOperatorRealization E m)
    (P : ∀ j, CuspidalSpectralPresentation.{u,w} (R j))
    (hIA : ∀ j, HasIrreducibleAdmissibleComponents (P j)) (p : FinitePlace F) : Prop :=
  CyclicInductionSupercuspidalCuspFormMatchingStatement.{u,u,u} →
  CyclicInductionGenericUnitaryNonvanishingLiftStatement.{u,u,u,u} →
  (l + 1).Prime → IsCyclicAlgebra σ (l + 1) → χ.HasNormKernel E →
  e₀ ≠ 0 → σ e₀ = (-1) ^ (n * ((l + 1) - 1)) * e₀ →
  (∀ w : FinitePlacesAbove E v₀, w = w₀) →
  (P₀.localComponent w₀.1).IsSupercuspidal →
  (∀ i : ℕ, 0 < i → i < l + 1 →
    ∃ (U : CuspidalOperatorRealization E m) (Q : CuspidalSpectralPresentation.{u,w} U),
      T.isoClass.IsGaloisConjugate (σ ^ i) U.isoClass ∧ (Q.localComponent w₀.1).IsSupercuspidal ∧
      (Q.localComponent w₀.1).isoClass ≠ (P₀.localComponent w₀.1).isoClass) →
  HasUnitaryCentralCharacter T →
  (∃ Q : CuspidalSpectralPresentation.{u,w} T, HasIrreducibleAdmissibleComponents Q) →
  (∀ j : Fin (l + 1), T.isoClass.IsGaloisConjugate ((σ ^ (j : ℕ))⁻¹) (R j).isoClass) →
  ∃ (φ : SchwartzBruhat (GeneralLinear N Kp))
    (a : ∀ q : FinitePlacesAbove E p, SchwartzBruhat (FiniteLocalGL E n q.1)) (c : ℝ) (z : ℂ),
    0 < c ∧ z ≠ 0 ∧
    AreWeightedTransferMatching
      (algebraRestrictionEmbedding (show Module.Basis (Fin (l + 1)) Kp Ep from b.baseChange Kp) n)
      ((cyclicInductionPlaceCharacter χ hχ (.inr p)).comp GeneralLinear.determinant)
      (cyclicInductionPlaceFactor b χ hχ σ e₀ (.inr p)) (finiteIntegralHaar F N p)
      (finiteWeilProductHaar F E n p) φ (fun x => (c : ℂ) * finiteWeilProductTest F E n p a x) ∧
    (p = v₀ → HasVanishingConstantTerms (φ : GeneralLinear N Kp → ℂ) ∧
      ∀ q : FinitePlacesAbove E p, HasVanishingConstantTerms (a q : FiniteLocalGL E n q.1 → ℂ)) ∧
    ∀ q j, ∃ t : ℝ, 0 < t ∧ Character.distribution (finiteIntegralHaar E n q.1)
      ((P j).localComponent q.1).representation (hIA j q.1).2 (a q) = z * (t : ℂ)

set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 550000 in
theorem cyclicInductionFixedFiniteOrbitTests :
    CyclicInductionFixedFiniteOrbitTestsStatement σ b χ hχ e₀ w₀ T P₀ R P hIA p := by
  classical
  intro hSC hLift hPrime hcyc hNorm he₀ hSign hw₀ hP₀ hDistinct hU hPresent hOrbit
  by_cases hp : p = v₀
  · subst p
    have h := cyclicInductionCuspidalLevelTests w₀ σ b χ hχ e₀ T P₀ hw₀ hSC hcyc hNorm
      he₀ hSign hP₀ hDistinct
    obtain ⟨φ, a, z, hφ, ha, hMatch, hz, hTrace⟩ := h
    refine ⟨φ, a, 1, z, zero_lt_one, hz, ?_, ?_, ?_⟩
    · simpa only [Complex.ofReal_one, one_mul] using! hMatch
    · intro _
      exact ⟨hφ, fun q => by rw [hw₀ q]; exact ha⟩
    · intro q j
      rw [hw₀ q]
      refine ⟨1, zero_lt_one, ?_⟩
      simpa only [Complex.ofReal_one, mul_one] using
        hTrace j (R j) (P j) (hOrbit j) (hIA j w₀.1).1 (hIA j w₀.1).2
  · have hAlgebras := (cyclicInductionLocalAlgebras σ (l + 1) hPrime hcyc).1 p
    rcases hAlgebras with ⟨⟨split, hShift⟩, hDegree⟩ | ⟨q, hq, -⟩
    · let V (q : FinitePlacesAbove E p) (j : Fin (l + 1)) : Type u :=
        ↥((P j).localComponent q.1).Space
      let : ∀ q j, Nontrivial (V q j) := fun q j =>
        Langlands.CharacterSeparation.nontrivial_of_isIrreducible (hIA j q.1).1
      let ρ (q : FinitePlacesAbove E p) (j : Fin (l + 1)) :
          Representation ℂ (FiniteLocalGL E n q.1) (V q j) :=
        ((P j).localComponent q.1).representation
      have hρ (q : FinitePlacesAbove E p) (j : Fin (l + 1)) :
          IsAdmissible (ρ q j) := (hIA j q.1).2
      have h := cyclicInductionSplitOrbitTests (m := m) (I := Fin (l + 1)) p σ b e₀ χ hχ V ρ hρ split
        hcyc hNorm he₀ hSign hShift hDegree
      obtain ⟨φ, a, c, hc, hMatch, hTrace⟩ := h
      refine ⟨φ, a, c, 1, hc, one_ne_zero, hMatch, fun he => (hp he).elim, fun q j => ?_⟩
      simpa only [one_mul] using hTrace q j
    · obtain ⟨Q, hQ⟩ := hPresent
      have h := cyclicInductionNonsplitLevelTests q σ b χ hχ e₀ T Q hq hLift hcyc hNorm
        he₀ hSign hU (hQ q.1).1 (hQ q.1).2
      obtain ⟨φ, a, z, -, -, hMatch, hz, hTrace⟩ := h
      refine ⟨φ, a, 1, z, zero_lt_one, hz, ?_, fun he => (hp he).elim, ?_⟩
      · simpa only [Complex.ofReal_one, one_mul] using! hMatch
      · intro w j
        rw [hq w]
        refine ⟨1, zero_lt_one, ?_⟩
        simpa only [Complex.ofReal_one, mul_one] using
          hTrace j (R j) (P j) (hOrbit j) (hIA j q.1).1 (hIA j q.1).2

end Langlands.TraceFormula
