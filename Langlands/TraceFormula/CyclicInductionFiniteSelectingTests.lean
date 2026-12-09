import Langlands.TraceFormula.CyclicInductionFiniteTestCompletion
import Langlands.TraceFormula.CyclicInductionIntegralCosets
import Langlands.TraceFormula.CyclicInductionFullMatching
import Langlands.TraceFormula.CyclicInductionUniquePlaceTensorMatching
import Langlands.BaseChange.CyclicInductionAlgebraFactorProduct

/-! # The finite tests for a selecting rational point -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory IsDedekindDomain
open Langlands.BaseChange Langlands.JacquetLanglands Langlands.HarmonicAnalysis Langlands.Hecke
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality Langlands.GroupScheme
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped NumberField CategoryTheory.MonObj TensorProduct Langlands.TraceFormula.PlaceCompletion FiniteExtension

namespace Langlands.TraceFormula

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4600

attribute [local instance] generalLinearInductionMatchingIsAffine generalLinearInductionMatchingSmooth
  generalLinearInductionMatchingPlaceMeasurable generalLinearInductionMatchingPlaceBorel
  generalLinearInductionMatchingLocalMeasurable generalLinearInductionMatchingLocalBorel

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] {m d : ℕ} (b : Module.Basis (Fin d) K L)
  (σ : L ≃ₐ[K] L) (ε : L) (detChar : HeckeCharacter K) (hdetChar : detChar.IsUnitary)

set_option hygiene false in local notation "V" => Langlands.Global.FinitePlace K
set_option hygiene false in local notation "G" => cyclicBaseGroup K (m * d)
set_option hygiene false in local notation "W" => cyclicWeilGroup K L m
set_option hygiene false in local notation "EL" => GeneralLinearGroupPoints.adelicHomeomorph L m
set_option hygiene false in local notation "EK" => GeneralLinearGroupPoints.adelicHomeomorph K (m * d)
set_option hygiene false in local notation "P" => weilAdelicComparison K L m
set_option hygiene false in local notation "U" => localIntegralFamily K L m
set_option hygiene false in local notation "UG" => glIntegralFamily K (m * d)
set_option hygiene false in local notation "μG" => finiteIntegralHaar K (m * d)
set_option hygiene false in local notation "μH" => finiteWeilProductHaar K L m
set_option hygiene false in local notation "μL" => finiteIntegralHaar L m
set_option hygiene false in local notation "D[" p "]" => LocalBaseChangeAlgebra K L (.inr p)
set_option hygiene false in local notation "fTest[" p "]" => SchwartzBruhat (GeneralLinear m D[p])
set_option hygiene false in local notation "gTest[" p "]" => SchwartzBruhat (FiniteLocalGL K (m * d) p)
set_option hygiene false in local notation "emb[" p "]" =>
  algebraRestrictionEmbedding (localBasis K L b (.inr p)) m
set_option hygiene false in local notation "Δ" => cyclicInductionPlaceFactor (m := m) b detChar hdetChar σ ε
set_option hygiene false in local notation "rW[" x "]" => (P).symm ((EL).symm (AdelicGL.rational L m x))
set_option hygiene false in local notation "qG[" x "]" =>
  (EK).symm (AdelicGL.rational K (m * d) (restrictionEmbedding b m x))
set_option hygiene false in local notation "matchAt[" p "]" =>
  AreWeightedTransferMatching emb[p]
    ((cyclicInductionPlaceCharacter detChar hdetChar (.inr p)).comp GeneralLinear.determinant) (Δ (.inr p)) (μG p) (μH p)

set_option maxHeartbeats 2000000 in
private theorem rationalRestriction_elliptic_at_uniquePlace
    (p : V) (w : FinitePlacesAbove L p) (hw : ∀ q, q = w) (hσ : IsCyclicAlgebra σ d)
    (x : GeneralLinear m L) (hx : IsRegularSemisimple (restrictionEmbedding b m x))
    (hEll : IsRegularElliptic (Matrix.GeneralLinearGroup.map (algebraMap L (w.1.adicCompletion L)) x)) :
    IsRegularElliptic (emb[p] (localRational K L m (.inr p) x)) := by
  have hReg : IsRegularSemisimple (emb[p] (localRational K L m (.inr p) x)) :=
    (algebraRestrictionEmbedding_localRational K L b m (.inr p) x).symm ▸
      isRegularSemisimple_map_restrictionEmbedding b x hx (.inr p)
  have hEll' : IsRegularElliptic (uniquePlaceTensorGeneralLinearEquiv p w hw m
      (localRational K L m (.inr p) x)) :=
    (uniquePlaceTensorGeneralLinearEquiv_localRational p w hw x).symm ▸ hEll
  exact (isRegularElliptic_uniqueCompletion_iff_of_restriction_regular p w hw hσ b _ hReg).mpr hEll'

set_option maxHeartbeats 5400000 in
/-- Starting with the distinguished orbital window, choose two inert places,
a rational point meeting all three windows, and finite factors at an enlarged
level. Only the distinguished factor still needs a matching test. -/
def CyclicInductionFiniteSelectingTestsStatement : Prop :=
  0 < m → IsCyclicAlgebra σ d → ε ≠ 0 → σ ε = (-1) ^ (m * (d - 1)) * ε → detChar.HasNormKernel L →
  (∀ B : Finset V, ∃ p : V, p ∉ B ∧ (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) p.asIdeal).IsPrime) →
  ∀ (B : Finset V) (p₀ : V) (w₀ : FinitePlacesAbove L p₀) (hw₀ : ∀ q, q = w₀)
    (f₀ : SchwartzBruhat (FiniteLocalGL L m w₀.1)), HasOrdinaryOrbitalNonvanishingWindow f₀ →
  ∃ (s : Finset V) (p₁ p₂ : V) (w₁ : FinitePlacesAbove L p₁) (w₂ : FinitePlacesAbove L p₂)
    (hw₁ : ∀ q, q = w₁) (hw₂ : ∀ q, q = w₂)
    (x : GeneralLinear m L) (f : ∀ p : V, fTest[p]) (φ : ∀ p : V, gTest[p]),
    B ⊆ s ∧ p₀ ∈ s ∧ p₁ ∈ s ∧ p₂ ∈ s ∧ p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂ ∧
    IsRegularElliptic x ∧ IsRegularElliptic (restrictionEmbedding b m x) ∧
    IsRegularElliptic (emb[p₂] (localRational K L m (.inr p₂) x)) ∧
    IsRegularElliptic (Matrix.GeneralLinearGroup.map (algebraMap L (w₂.1.adicCompletion L)) x) ∧
    f p₀ = TestFunction.pullback (finiteTensorUniqueMatrixEquiv p₀ w₀ hw₀ m).toHomeomorph f₀ ∧
    HasVanishingConstantTerms (φ p₁ : FiniteLocalGL K (m * d) p₁ → ℂ) ∧
    HasVanishingConstantTerms (TestFunction.pullback
      (finiteTensorUniqueMatrixEquiv p₁ w₁ hw₁ m).symm.toHomeomorph (f p₁) : FiniteLocalGL L m w₁.1 → ℂ) ∧
    (∀ g, φ p₂ g ≠ 0 → IsRegularElliptic g) ∧
    (∀ g, f p₂ g ≠ 0 → IsRegularElliptic (finiteTensorUniqueMatrixEquiv p₂ w₂ hw₂ m g)) ∧
    (∀ i ∉ numberFieldLevelPlaces K s,
      (atPlace K W i rW[x] ∈ U i ∧ IsTwistedCosetCondition (MonoidHom.id _) (atPlace K W i rW[x]) (U i : Set _)) ∧
      (atPlace K G i qG[x] ∈ UG i ∧ IsTwistedCosetCondition (MonoidHom.id _) (atPlace K G i qG[x]) (UG i : Set _))) ∧
    (∀ p ∈ s, HasNonzeroRationalTensorOrbitalIntegral p x (μH p) (f p)) ∧
    ∀ p ∈ s, p ≠ p₀ → matchAt[p] (φ p) (f p)

set_option maxHeartbeats 26000000 in
set_option synthInstance.maxHeartbeats 460000 in
theorem cyclicInductionFiniteSelectingTests :
    CyclicInductionFiniteSelectingTestsStatement (m := m) b σ ε detChar hdetChar := by
  intro hm hσ hε hSign hNorm hInert B p₀ w₀ hw₀ f₀ hWindow
  classical
  let B₀ := insert p₀ B
  obtain ⟨p₁, hp₁, hp₁prime⟩ := hInert (B₀ ∪ ramifiedFinitePlaces K L)
  obtain ⟨p₂, hp₂, hp₂prime⟩ := hInert (insert p₁ B₀ ∪ ramifiedFinitePlaces K L)
  have hp₁B := fun h : p₁ ∈ B₀ => hp₁ (Finset.mem_union_left _ h)
  have hp₂B := fun h : p₂ ∈ insert p₁ B₀ => hp₂ (Finset.mem_union_left _ h)
  have h01 : p₀ ≠ p₁ := fun h => hp₁B (h ▸ Finset.mem_insert_self _ _)
  have h02 : p₀ ≠ p₂ := fun h => hp₂B (Finset.mem_insert_of_mem (h ▸ Finset.mem_insert_self _ _))
  have h12 : p₁ ≠ p₂ := fun h => hp₂B (h ▸ Finset.mem_insert_self _ _)
  let w₁ : FinitePlacesAbove L p₁ := placeAbove L p₁
  let w₂ : FinitePlacesAbove L p₂ := placeAbove L p₂
  have hw₁ := uniquePlaceAbove_of_prime p₁ hp₁prime w₁
  have hw₂ := uniquePlaceAbove_of_prime p₂ hp₂prime w₂
  have he₁ := ramificationIdx_eq_one_of_notMem_union_ramified K L B₀ p₁ hp₁ w₁
  have he₂ := ramificationIdx_eq_one_of_notMem_union_ramified K L (insert p₁ B₀) p₂ hp₂ w₂
  obtain ⟨x, f₁, f₂, hx, hx₂, hSupp₂, hAux₁, hAux₂, hOrb₀, hOrb₁, hOrb₂⟩ :=
    cyclicInductionRationalAuxiliaryPoint K L m d hm b detChar hdetChar hNorm σ hσ ε hε hSign
      p₀ p₁ p₂ h01 h02 h12 w₀ w₁ w₂ hw₀ hw₁ hw₂ he₁ he₂ μG μL f₀ hWindow
  have hxUp : IsRegularElliptic x := isRegularElliptic_of_map m _ _ hx₂
  have hxRes₂ := rationalRestriction_elliptic_at_uniquePlace b σ p₂ w₂ hw₂ hσ x hx.1 hx₂
  let small := insert p₂ (insert p₁ B₀)
  let S₀ := numberFieldLevelPlaces K small
  have hrLoc := weilLocalComponent_of_rational K L m ((EL).symm (AdelicGL.rational L m x)) x
    ((EL).apply_symm_apply _)
  have hqLoc := glLocalComponent_of_rational K (m * d) qG[x] (restrictionEmbedding b m x)
    ((EK).apply_symm_apply _)
  obtain ⟨hFin, hProd⟩ := cyclicInductionAlgebraFactorProduct K L d m b detChar hdetChar σ hσ ε hε hSign x hx.1
  obtain ⟨S, hS, _, _, _, hTail⟩ := induction_exists_goodPlaces b x hx.1 S₀ ∅
    (infinite_mem_numberFieldLevelPlaces K small) rW[x] qG[x] hrLoc hqLoc Δ hFin hProd
  let s := S.preimage (Sum.inr : V → Place K) Sum.inr_injective.injOn
  have hsmall : small ⊆ s := fun p hp => Finset.mem_preimage.mpr (hS ((finite_mem_numberFieldLevelPlaces K small p).mpr hp))
  let e₀ := finiteTensorUniqueMatrixEquiv p₀ w₀ hw₀ m
  let e₁ := finiteTensorUniqueMatrixEquiv p₁ w₁ hw₁ m
  let e₂ := finiteTensorUniqueMatrixEquiv p₂ w₂ hw₂ m
  obtain ⟨φ₁, f₁', hf₁, hCT₁, _, hCTu₁, _, _, hM₁⟩ := hAux₁
  obtain ⟨φ₂, f₂', hf₂, _, _, _, hEllφ₂, _, hM₂⟩ := hAux₂
  have hPull₁ : f₁' = TestFunction.pullback e₁.toHomeomorph f₁ := by
    ext x'
    have he := congrArg (fun t : SchwartzBruhat _ => t (e₁ x')) hf₁
    change f₁ (e₁ x') = f₁' (e₁.symm (e₁ x')) at he
    rw [e₁.symm_apply_apply] at he
    exact he.symm
  have hPull₂ : f₂' = TestFunction.pullback e₂.toHomeomorph f₂ := by
    ext x'
    have he := congrArg (fun t : SchwartzBruhat _ => t (e₂ x')) hf₂
    change f₂ (e₂ x') = f₂' (e₂.symm (e₂ x')) at he
    rw [e₂.symm_apply_apply] at he
    exact he.symm
  let R : Finset V := {p₀, p₁, p₂}
  let fPin := Function.update (Function.update (Function.update (fun p : V => (0 : fTest[p]))
    p₂ f₂') p₁ f₁') p₀ (TestFunction.pullback e₀.toHomeomorph f₀)
  let gPin := Function.update (Function.update (fun p : V => (0 : gTest[p])) p₂ φ₂) p₁ φ₁
  have hfPin₀ : fPin p₀ = TestFunction.pullback e₀.toHomeomorph f₀ := Function.update_self _ _ _
  have hfPin₁ : fPin p₁ = f₁' := by simp only [fPin, Function.update_of_ne h01.symm, Function.update_self]
  have hfPin₂ : fPin p₂ = f₂' := by
    simp only [fPin, Function.update_of_ne h02.symm, Function.update_of_ne h12.symm, Function.update_self]
  have hgPin₁ : gPin p₁ = φ₁ := Function.update_self _ _ _
  have hgPin₂ : gPin p₂ = φ₂ := by simp only [gPin, Function.update_of_ne h12.symm, Function.update_self]
  have hMatch₁ : matchAt[p₁] φ₁ f₁' :=
    finiteIntegralHaar_map_unique_symm p₁ w₁ hw₁ m ▸ hM₁
  have hMatch₂ : matchAt[p₂] φ₂ f₂' :=
    finiteIntegralHaar_map_unique_symm p₂ w₂ hw₂ m ▸ hM₂
  have hNonzero p (_ : p ∈ s) (hp : p ∈ R) : HasNonzeroRationalTensorOrbitalIntegral p x (μH p) (fPin p) := by
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with hp | hp | hp <;> subst p
    · rw [hfPin₀]
      exact hasNonzeroRationalTensorOrbitalIntegral_of_completion p₀ w₀ hw₀ x (μH p₀) f₀ hOrb₀
    · rw [hfPin₁, hPull₁]
      exact hasNonzeroRationalTensorOrbitalIntegral_of_completion p₁ w₁ hw₁ x (μH p₁) f₁ hOrb₁
    · rw [hfPin₂, hPull₂]
      exact hasNonzeroRationalTensorOrbitalIntegral_of_completion p₂ w₂ hw₂ x (μH p₂) f₂ hOrb₂
  have hMatch p (_ : p ∈ s) (hp : p ∈ R) (hne : p ≠ p₀) : matchAt[p] (gPin p) (fPin p) := by
    simp only [R, Finset.mem_insert, Finset.mem_singleton, hne, false_or] at hp
    rcases hp with hp | hp <;> subst p
    · rw [hgPin₁, hfPin₁]
      exact hMatch₁
    · rw [hgPin₂, hfPin₂]
      exact hMatch₂
  obtain ⟨F, Φ, hEq, hOrb, hM⟩ := cyclicInductionFiniteTestCompletion K L m d hm b detChar hdetChar hNorm σ hσ
    ε hε hSign x hx.1 p₀ s R μG μH (fun p _ => finiteWeilProductHaar_self K L m p)
    fPin gPin hNonzero hMatch
  have h0 := hEq p₀ (by simp [R])
  have h1 := hEq p₁ (by simp [R])
  have h2 := hEq p₂ (by simp [R])
  refine ⟨s, p₁, p₂, w₁, w₂, hw₁, hw₂, x, F, Φ, ?_, ?_, ?_, ?_, h01, h02, h12,
    hxUp, hx, hxRes₂, hx₂, h0.1.trans hfPin₀, ?_, ?_, ?_, ?_, ?_, hOrb, hM⟩
  · intro p hp
    exact hsmall (by simp [small, B₀, hp])
  · exact hsmall (by simp [small, B₀])
  · exact hsmall (by simp [small, B₀])
  · exact hsmall (Finset.mem_insert_self ..)
  · rw [h1.2, hgPin₁]
    exact hCT₁
  · rw [h1.1, hfPin₁]
    change HasVanishingConstantTerms
      (TestFunction.pullback (uniquePlaceTensorGeneralLinearEquiv p₁ w₁ hw₁ m).symm.toHomeomorph f₁' : _ → ℂ)
    rw [← hf₁]
    exact hCTu₁
  · rw [h2.2, hgPin₂]
    exact hEllφ₂
  · intro g hg
    rw [h2.1, hfPin₂, hPull₂] at hg
    exact hSupp₂ (e₂ g) hg
  · intro i hi
    apply hTail i
    cases i with
    | inl a => exact (hi (infinite_mem_numberFieldLevelPlaces K s a)).elim
    | inr p => exact fun hp => hi ((finite_mem_numberFieldLevelPlaces K s p).mpr (Finset.mem_preimage.mpr hp))

end Langlands.TraceFormula
