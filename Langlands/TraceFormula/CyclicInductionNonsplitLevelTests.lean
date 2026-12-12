import Langlands.BaseChange.CyclicInductionEllipticity
import Langlands.TraceFormula.CyclicInductionCuspidalPlaceTests
import Langlands.TraceFormula.CyclicInductionInertSphericalTensorMatching
import Langlands.TraceFormula.CyclicInductionNonsplitPlaceTests
import Langlands.TraceFormula.CyclicInductionSinglePlaceFiniteTests

/-! # Nonsplit finite tests with the adelic normalizations -/

noncomputable section

open MeasureTheory
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.BaseChange
open Langlands.GeneralLinear Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

universe u uW

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000

private local instance (E : Type u) [Field E] [NumberField E] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions E n) := Submodule.addCommGroup _
private local instance (E : Type u) [Field E] [NumberField E] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions E n) := Submodule.addCommGroup _
private local instance (E : Type u) [Field E] [NumberField E] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions E n) := Submodule.addCommGroup _
private local instance (E : Type u) [Field E] [NumberField E] (n : ℕ) :
    AddCommGroup (AutomorphicForms E n) := Submodule.addCommGroup _
private local instance {E : Type u} [Field E] [NumberField E] {n : ℕ} {w : FinitePlace E}
    (A : LocalRealization E n w) : AddCommGroup A.Space := Submodule.addCommGroup _
private local instance {A : Type u} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    MeasurableSpace (GeneralLinear n A) := borel _
private local instance {A : Type u} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    BorelSpace (GeneralLinear n A) := ⟨rfl⟩

variable {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
  {v : FinitePlace F} (w : FinitePlacesAbove E v) (hw : ∀ q, q = w)
  (σ : E ≃ₐ[F] E) {l m : ℕ}
  (b : Module.Basis (Fin l) F E) (χ : HeckeCharacter F) (hχ : χ.IsUnitary) (e₀ : E)

set_option hygiene false in local notation "K" => FiniteCompletion F v
set_option hygiene false in local notation "L" => FiniteCompletion E w.1
set_option hygiene false in local notation "Eᵥ" => LocalBaseChangeAlgebra F E (.inr v)
set_option hygiene false in local notation "G" => GeneralLinear ((m + 1) * l) K
set_option hygiene false in local notation "H" => GeneralLinear (m + 1) L
set_option hygiene false in local notation "θ" => uniquePlaceCompletionAutEquiv w hw σ
set_option hygiene false in local notation "bᵥ" => inductionBasisAtUniquePlace w hw b
set_option hygiene false in local notation "κ" => cyclicInductionPlaceCharacter χ hχ (.inr v)
set_option hygiene false in local notation "A" =>
  ∀ q : FinitePlacesAbove E v, SchwartzBruhat (FiniteLocalGL E (m + 1) q.1)
set_option hygiene false in local notation "tensorTest" => finiteWeilProductTest F E (m + 1) v
set_option hygiene false in local notation "emb" =>
  algebraRestrictionEmbedding (show Module.Basis (Fin l) K Eᵥ from b.baseChange K) (m + 1)
set_option hygiene false in local notation "μG" => finiteIntegralHaar F ((m + 1) * l) v
set_option hygiene false in local notation "μH" => finiteIntegralHaar E (m + 1) w.1
set_option hygiene false in local notation "matching" =>
  AreWeightedTransferMatching emb ((κ).comp GeneralLinear.determinant)
    (cyclicInductionPlaceFactor b χ hχ σ e₀ (.inr v)) μG (finiteWeilProductHaar F E (m + 1) v)

private local instance : Algebra K Eᵥ := LocalBaseChangeAlgebra.algebra F E (.inr v)
private local instance : w.1.asIdeal.LiesOver v.asIdeal := w.2
private local instance : ValuativeRel K := FiniteCompletion.valuativeRel v
private local instance : ValuativeRel L := FiniteCompletion.valuativeRel w.1
private local instance : IsNonarchimedeanLocalField K := FiniteCompletion.isNonarchimedeanLocalField v
private local instance : IsNonarchimedeanLocalField L := FiniteCompletion.isNonarchimedeanLocalField w.1
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable [CompactSpace (AdeleQuotient E)] (T : CuspidalOperatorRealization E m)
  (P : CuspidalSpectralPresentation.{u,uW} T)

set_option hygiene false in local notation "orbitTrace" =>
  fun (a : A) (z : ℂ) => ∀ (j : Fin l) (R : CuspidalOperatorRealization E m)
    (Q : CuspidalSpectralPresentation.{u,uW} R),
    T.isoClass.IsGaloisConjugate ((σ ^ (j : ℕ))⁻¹) R.isoClass →
    (Q.localComponent w.1).IsIrreducible → ∀ hA : (Q.localComponent w.1).IsAdmissible,
      Character.distribution μH (Q.localComponent w.1).representation hA (a w) = z

/-- The supercuspidal pair at the distinguished place has canonical Haar normalizations
and the upper factor has one common nonzero trace on the cuspidal Galois orbit. -/
def CyclicInductionCuspidalLevelTestsStatement
    {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] {v : FinitePlace F} (w : FinitePlacesAbove E v)
    (σ : E ≃ₐ[F] E) {l m : ℕ} (b : Module.Basis (Fin l) F E) (χ : HeckeCharacter F)
    (hχ : χ.IsUnitary) (e₀ : E) [CompactSpace (AdeleQuotient E)]
    (T : CuspidalOperatorRealization E m) (P : CuspidalSpectralPresentation.{u,uW} T) : Prop :=
  (∀ q : FinitePlacesAbove E v, q = w) →
  CyclicInductionSupercuspidalCuspFormMatchingStatement.{u,u,u} →
  IsCyclicAlgebra σ l → χ.HasNormKernel E →
  e₀ ≠ 0 → σ e₀ = (-1) ^ ((m + 1) * (l - 1)) * e₀ →
  (P.localComponent w.1).IsSupercuspidal →
  (∀ i : ℕ, 0 < i → i < l →
    ∃ (R : CuspidalOperatorRealization E m) (Q : CuspidalSpectralPresentation.{u,uW} R),
      T.isoClass.IsGaloisConjugate (σ ^ i) R.isoClass ∧ (Q.localComponent w.1).IsSupercuspidal ∧
      (Q.localComponent w.1).isoClass ≠ (P.localComponent w.1).isoClass) →
  ∃ (φ : SchwartzBruhat G) (a : A) (z : ℂ),
    HasVanishingConstantTerms (φ : G → ℂ) ∧ HasVanishingConstantTerms (a w : H → ℂ) ∧
    matching φ (tensorTest a) ∧ z ≠ 0 ∧ orbitTrace a z

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 300000 in
theorem cyclicInductionCuspidalLevelTests :
    CyclicInductionCuspidalLevelTestsStatement w σ b χ hχ e₀ T P := by
  intro hw hCusp hσ hNorm hNZ hSign hP hDistinct
  obtain ⟨hnz, hsign⟩ := uniquePlaceCompletion_transferScalar v w hw σ (m + 1) l e₀ hNZ hSign
  have hκ := continuous_cyclicInductionPlaceCharacter_finite v χ hχ
  let : IsCyclic (E ≃ₐ[F] E) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨σ, eq_top_iff.mpr (fun η _ => hσ.isGalois_and_zpowers.2 η)⟩
  have hker := cyclicInductionPlaceCharacter_ker_finite v w χ hχ hNorm
  have hTests : CyclicInductionCuspidalPlaceTestsStatement w hw σ l m T P :=
    cyclicInductionCuspidalPlaceTests w hw σ l m T P
  unfold CyclicInductionCuspidalPlaceTestsStatement at hTests
  let : (μG).IsHaarMeasure := finiteIntegralHaar_isHaar F ((m + 1) * l) v
  let : (μH).IsHaarMeasure := finiteIntegralHaar_isHaar E (m + 1) w.1
  obtain ⟨φ, f, z, hφ, hf, hm, hz, hTrace⟩ :=
    hTests hCusp hσ hP hDistinct κ bᵥ (algebraMap E L e₀) hκ hker hnz hsign μG μH
  obtain ⟨a, ha, _, hMatch⟩ := cyclicInductionSinglePlaceFiniteTests v w hw b σ χ hχ e₀ φ f hm
  refine ⟨φ, a, z, hφ, ?_, hMatch, hz, ?_⟩
  · rwa [ha]
  · intro j R Q hQ hI hA
    rw [ha]
    exact hTrace j R Q hQ hI hA

/-- At another unique upper place, the regular matched pair from local nonvanishing gives
an adelic finite-level test whose upper factor has nonzero trace on all conjugates. -/
def CyclicInductionNonsplitLevelTestsStatement
    {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] {v : FinitePlace F} (w : FinitePlacesAbove E v)
    (σ : E ≃ₐ[F] E) {l m : ℕ} (b : Module.Basis (Fin l) F E) (χ : HeckeCharacter F)
    (hχ : χ.IsUnitary) (e₀ : E) [CompactSpace (AdeleQuotient E)]
    (T : CuspidalOperatorRealization E m) (P : CuspidalSpectralPresentation.{u,uW} T) : Prop :=
  (∀ q : FinitePlacesAbove E v, q = w) →
  CyclicInductionGenericUnitaryNonvanishingLiftStatement.{u,u,u,u} →
  IsCyclicAlgebra σ l → χ.HasNormKernel E →
  e₀ ≠ 0 → σ e₀ = (-1) ^ ((m + 1) * (l - 1)) * e₀ →
  HasUnitaryCentralCharacter T → (P.localComponent w.1).IsIrreducible →
  (P.localComponent w.1).IsAdmissible →
  ∃ (φ : SchwartzBruhat G) (a : A) (z : ℂ),
    IsRegularSupported φ ∧ (∀ y : GeneralLinear (m + 1) Eᵥ,
      tensorTest a y ≠ 0 → IsRegularSemisimple (emb y)) ∧
    matching φ (tensorTest a) ∧ z ≠ 0 ∧ orbitTrace a z

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 300000 in
theorem cyclicInductionNonsplitLevelTests :
    CyclicInductionNonsplitLevelTestsStatement w σ b χ hχ e₀ T P := by
  intro hw hLift hσ hNorm hNZ hSign hU hI hA
  obtain ⟨hnz, hsign⟩ := uniquePlaceCompletion_transferScalar v w hw σ (m + 1) l e₀ hNZ hSign
  have hκ := continuous_cyclicInductionPlaceCharacter_finite v χ hχ
  let : IsCyclic (E ≃ₐ[F] E) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨σ, eq_top_iff.mpr (fun η _ => hσ.isGalois_and_zpowers.2 η)⟩
  have hker := cyclicInductionPlaceCharacter_ker_finite v w χ hχ hNorm
  have hTests : CyclicInductionNonsplitPlaceTestsStatement w hw σ l m T P :=
    cyclicInductionNonsplitPlaceTests w hw σ l m T P
  unfold CyclicInductionNonsplitPlaceTestsStatement at hTests
  let : (μG).IsHaarMeasure := finiteIntegralHaar_isHaar F ((m + 1) * l) v
  let : (μH).IsHaarMeasure := finiteIntegralHaar_isHaar E (m + 1) w.1
  obtain ⟨φ, f, z, hφ, hf, hm, hz, _, hTrace⟩ :=
    hTests hLift hσ hU hI hA κ bᵥ (algebraMap E L e₀) hκ hker hnz hsign μG μH
  obtain ⟨a, ha, hProduct, hMatch⟩ := cyclicInductionSinglePlaceFiniteTests v w hw b σ χ hχ e₀ φ f hm
  refine ⟨φ, a, z, hφ, ?_, hMatch, hz, ?_⟩
  · intro x hx
    rw [hProduct] at hx
    rw [← restrictionEmbedding_finiteTensorUniqueMatrixEquiv v w hw b x]
    exact hf _ hx
  · intro j R Q hQ hIr hAd
    rw [ha]
    exact hTrace j R Q hQ hIr hAd

omit [FiniteDimensional F E] [CompactSpace (AdeleQuotient E)] in
/-- At the comparison place, the original regular elliptic test retains its elliptic
support on the upper group after completing the restriction basis. -/
theorem isRegularElliptic_of_uniquePlaceRestriction (hσ : IsCyclicAlgebra σ l) {g : H}
    (hg : IsRegularElliptic (restrictionEmbedding bᵥ (m + 1) g)) : IsRegularElliptic g := by
  have hLocal : IsCyclicAlgebra θ l := hσ.2.1 ▸
    isCyclicAlgebra_uniquePlace w hw σ hσ.isGalois_and_zpowers.2
  exact (isRegularElliptic_restrictionEmbedding_iff hLocal bᵥ hg.isRegularSemisimple).mp hg

end Langlands.TraceFormula
