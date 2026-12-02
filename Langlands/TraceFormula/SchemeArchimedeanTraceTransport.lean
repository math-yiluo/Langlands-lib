import Langlands.TraceFormula.MatchedAdelicArchimedeanConvolution
import Langlands.TraceFormula.WeilAdelicFactorEquivalences
import Langlands.Global.InfiniteAdelicModularCharacter

/-! # Smooth archimedean traces in scheme and actual matrix coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open Langlands.Global hiding InfinitePlace
open Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGroupPoints
open Langlands.Global.ArchimedeanGL Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open Langlands.BaseChange
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.TraceFormula

universe u w

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 320000

private local instance schemeArchimedeanTraceLocalMeasurable {R : Type u} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance schemeArchimedeanTraceLocalBorel {R : Type u} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : BorelSpace (GeneralLinear n R) := ⟨rfl⟩
private local instance schemeArchimedeanTraceMatrixMeasurable (L : Type u) [Field L] [NumberField L]
    (n : ℕ) : MeasurableSpace (InfiniteAdelicGL L n) := borel _
private local instance schemeArchimedeanTraceMatrixBorel (L : Type u) [Field L] [NumberField L]
    (n : ℕ) : BorelSpace (InfiniteAdelicGL L n) := ⟨rfl⟩

section CoordinateChange

variable (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (L : Type u) [Field L] [NumberField L] (n : ℕ)
  (dInf : InfiniteAdelicGroupPoints F G ≃ₜ* InfiniteAdelicGL L n)

set_option hygiene false in
local notation "A∞" => InfiniteAdelicGroupPoints F G
set_option hygiene false in
local notation "M∞" => InfiniteAdelicGL L n

variable (m : Measure M∞)

set_option hygiene false in
local notation "ν" => m.map dInf.symm

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- Pulling matrix measure back through the infinite group equivalence gives
measure-preserving infinite matrix coordinates. -/
theorem measurePreserving_schemeArchimedeanCoordinates :
    MeasurePreserving dInf ν m := by
  let em := dInf.symm.toHomeomorph.toMeasurableEquiv
  have hem : MeasurePreserving em m ν := ⟨dInf.symm.continuous.measurable, rfl⟩
  exact MeasurePreserving.symm em hem

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (τ : A∞ →* (H →L[ℂ] H)) (hτn : ∀ g x, ‖τ g x‖ = ‖x‖)
  (hτm : ∀ x, AEStronglyMeasurable (fun g => τ g x) ν)

set_option hygiene false in
local notation "σ" => τ.comp dInf.symm.toMonoidHom

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- The two infinite integrated operators are equal for pullback of both the
representation and the test, with the measure on the scheme group pulled back from
the actual matrix group. -/
theorem schemeArchimedeanIntegratedAction_eq
    (hσm : ∀ x, AEStronglyMeasurable (fun g => σ g x) m)
    (a : M∞ → ℂ) (ha : Integrable a m) (ha' : Integrable (a ∘ dInf) ν) :
    integratedIsometricAction ν τ hτn hτm (a ∘ dInf) ha' =
      integratedIsometricAction m σ (fun g x => hτn (dInf.symm g) x) hσm a ha := by
  ext1 x
  simp only [integratedIsometricAction_apply]
  let em := dInf.toHomeomorph.toMeasurableEquiv
  have hem : MeasurePreserving em ν m := measurePreserving_schemeArchimedeanCoordinates F G L n dInf m
  have hf (g : A∞) : (a ∘ dInf) g • τ g x = a (em g) • σ (em g) x := by
    change a (dInf g) • τ g x = a (dInf g) • τ (dInf.symm (dInf g)) x
    rw [dInf.symm_apply_apply]
  simp only [hf]
  exact hem.integral_comp' (fun g => a g • σ g x)

end CoordinateChange

section Realized

variable (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive G)
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I) (hc : IsCentral i)
  [(Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant]
  (L : Type u) [Field L] [NumberField L] (n : ℕ)
  (d : AdelicGroupPoints F G ≃ₜ* AdelicGL L n)
  (dInf : InfiniteAdelicGroupPoints F G ≃ₜ* InfiniteAdelicGL L n)

set_option hygiene false in
local notation "A∞" => InfiniteAdelicGroupPoints F G
set_option hygiene false in
local notation "M∞" => InfiniteAdelicGL L n
set_option hygiene false in
local notation "S" => fullAEL2CuspidalSubmodule F G hPD hG T i hi I e hc
set_option hygiene false in
local notation "π" => fullAEL2CuspidalBoundedRightAction F G hPD hG T i hi I e hc

variable (m : Measure M∞) [m.IsHaarMeasure]
  {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (τ : A∞ →* (H →L[ℂ] H)) (hτn : ∀ g x, ‖τ g x‖ = ‖x‖)
  (hτm : ∀ x, AEStronglyMeasurable (fun g => τ g x) (m.map dInf.symm))

set_option hygiene false in
local notation "σ" => τ.comp dInf.symm.toMonoidHom

/-- For an embedded infinite factor of the cuspidal space, every smooth compact
matrix kernel gives a trace-class integrated operator in the scheme coordinates. -/
def SchemeArchimedeanTraceTransportStatement : Prop :=
  have := ‹m.IsHaarMeasure›;
  (∀ g, d (ofInfinite F G g) = AdelicGL.ofInfinite L n (dInf g)) →
    HasCuspidalArchimedeanTraceClass.{u, w} F G hPD hG T i hi I e hc L n d →
    IsTopologicallyIrreducible τ →
    (∃ j : H →ₗᵢ[ℂ] S, ∀ g x, j (τ g x) = π (ofInfinite F G g) (j x)) →
    ∀ (a : SmoothCompactKernel L n)
      (ha : Integrable (a.val.val ∘ dInf) (m.map dInf.symm)),
      IsTraceClass (integratedIsometricAction (m.map dInf.symm) τ hτn hτm (a.val.val ∘ dInf) ha)

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [(Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant]
  [NumberField L] [CompleteSpace H] in
private theorem matrixIrreducible (hτ : IsTopologicallyIrreducible τ) :
    IsTopologicallyIrreducible σ := by
  refine ⟨hτ.1, fun V hV hInv => hτ.2 V hV fun g x hx => ?_⟩
  have h := hInv (dInf g) x hx
  change τ (dInf.symm (dInf g)) x ∈ V at h
  simpa only [dInf.symm_apply_apply] using h

private theorem matrixTraceClass
    (hpoint : ∀ g, d (ofInfinite F G g) = AdelicGL.ofInfinite L n (dInf g))
    (hTC : HasCuspidalArchimedeanTraceClass.{u, w} F G hPD hG T i hi I e hc L n d)
    (hτ : IsTopologicallyIrreducible τ)
    (j : H →ₗᵢ[ℂ] S) (hj : ∀ g x, j (τ g x) = π (ofInfinite F G g) (j x))
    (hσm : ∀ x, AEStronglyMeasurable (fun g => σ g x) m) :
    HasSmoothKernelTraceClass L n m σ (fun g x => hτn (dInf.symm g) x) hσm := by
  refine hTC H m σ (fun g x => hτn (dInf.symm g) x) hσm
    (matrixIrreducible F G L n dInf τ hτ) ⟨j, ?_⟩
  intro g x
  have he : ofInfinite F G (dInf.symm g) = d.symm (AdelicGL.ofInfinite L n g) := by
    apply d.injective
    rw [hpoint, dInf.apply_symm_apply, d.apply_symm_apply]
  change j (τ (dInf.symm g) x) = _
  rw [hj, he]

theorem schemeArchimedeanTraceTransport :
    SchemeArchimedeanTraceTransportStatement F G hPD hG T i hi I e hc L n d dInf m τ hτn hτm := by
  intro hpoint hTC hτ ⟨j, hj⟩ a ha
  let em := dInf.symm.toHomeomorph.toMeasurableEquiv
  have hem : MeasurePreserving em m (m.map dInf.symm) := ⟨dInf.symm.continuous.measurable, rfl⟩
  have hσm (x : H) : AEStronglyMeasurable (fun g => σ g x) m :=
    (hτm x).comp_measurePreserving hem
  have hM : Integrable a.val.val m :=
    (kernelToContinuousMap L n a).continuous.integrable_of_hasCompactSupport a.property
  rw [schemeArchimedeanIntegratedAction_eq F G L n dInf m τ hτn hτm hσm a.val.val hM ha]
  exact matrixTraceClass F G hPD hG T i hi I e hc L n d dInf m τ hτn hpoint hTC hτ j hj hσm a hM

end Realized

section Matched

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (r : ℕ) (σ₀ : L ≃ₐ[K] L) (l : ℕ)

set_option hygiene false in
local notation "n" => (r + 1)
set_option hygiene false in
local notation "W" => cyclicWeilGroup K L n

variable [IsAffine (W).X.left] [LocallyOfFiniteType (W).X.hom]
  (hPD : ParabolicDynamicStatement.{u}) (hW : IsConnectedReductive W)
  (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ W)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
  [(Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant]
  (mK : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion))
  (mL : ∀ a : InfinitePlace L, Measure (GeneralLinear n a.Completion))
  [∀ a, (mL a).IsHaarMeasure]
  {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (τ : InfiniteAdelicGroupPoints K W →* (H →L[ℂ] H))
  (hτn : ∀ g x, ‖τ g x‖ = ‖x‖)

set_option hygiene false in
local notation "d" => cyclicWeilAdelicHomeomorph K L r
set_option hygiene false in
local notation "dInf" => cyclicWeilInfiniteHomeomorph K L r
set_option hygiene false in
local notation "m" => infiniteAdelicProductHaar L n mL
set_option hygiene false in
local notation "μ" => (m).map (dInf).symm
set_option hygiene false in
local notation "S" => fullAEL2CuspidalSubmodule K W hPD hW T i hi I e hc
set_option hygiene false in
local notation "π" => fullAEL2CuspidalBoundedRightAction K W hPD hW T i hi I e hc

variable (hτm : ∀ x, AEStronglyMeasurable (fun g => τ g x) μ)

/-- An irreducible Weil infinite factor realized in the cuspidal space admits a
matched adelic convolution pair whose upper trace against a supplied surjective
bounded endomorphism is nonzero. -/
theorem exists_matchedWeilArchimedeanTraceDetection
    (hσ₀ : IsCyclicAlgebra σ₀ l) (hl : 2 ≤ l) (hun : IsUnramifiedAtInfinitePlaces K L)
    (hmK : ∀ a, (mK a).IsHaarMeasure) (hτc : IsContinuousRepresentation τ)
    (hτ : IsTopologicallyIrreducible τ)
    (j : H →ₗᵢ[ℂ] S) (hj : ∀ g x, j (τ g x) = π (ofInfinite K W g) (j x))
    (A : H →L[ℂ] H) (hA : Function.Surjective A) :
    ∃ M : MatchedAdelicArchimedeanConvolution K L n σ₀ l mK mL,
      let f := (archimedeanConvolutionValue L n mL M.upper : InfiniteAdelicGL L n → ℂ) ∘ dInf
      ∃ hf : Integrable f μ,
        let R := integratedIsometricAction μ τ hτn hτm f hf
        IsTraceClass R ∧ operatorTrace (R ∘L A) ≠ 0 := by
  let : (m).IsHaarMeasure := isHaarMeasure_infiniteAdelicProductHaar L n mL
  let σ := τ.comp (dInf).symm.toMonoidHom
  let em := (dInf).symm.toHomeomorph.toMeasurableEquiv
  have hem : MeasurePreserving em m μ := ⟨(dInf).symm.continuous.measurable, rfl⟩
  have hσm (x : H) : AEStronglyMeasurable (fun g => σ g x) m :=
    (hτm x).comp_measurePreserving hem
  have hcont : Continuous (fun p : InfiniteAdelicGroupPoints K W × H => τ p.1 p.2) := hτc
  have hσc (x : H) : Continuous fun g => σ g x :=
    hcont.comp ((dInf).symm.continuous.prodMk continuous_const)
  have hσn (g : InfiniteAdelicGL L n) (x : H) : ‖σ g x‖ = ‖x‖ := hτn ((dInf).symm g) x
  have hTC := weilGeneralLinearCuspidalArchimedeanTraceClass.{u, w} K r L hPD hW T i hi I e hc
  have hpoint := cyclicWeilAdelicHomeomorph_ofInfinite K L r
  have hTrace := matrixTraceClass K W hPD hW T i hi I e hc L n d dInf m τ hτn hpoint hTC hτ j hj hσm
  obtain ⟨b, c, a, ha, hint, hclass, hne⟩ :=
    archimedeanTensorTraceDetection L n mL σ hσn hσm hσc
      (matrixIrreducible K W L n dInf τ hτ) hTrace A hA
  let U (p : InfinitePlace L) : SmoothInfiniteLocalConvolution p n (mL p) :=
    ⟨b p, c p, a p, (ha p).1, (ha p).2.1, (ha p).2.2.1, (ha p).2.2.2⟩
  obtain ⟨M, hM⟩ := matchedAdelicArchimedeanConvolution K L n σ₀ l mK mL hun hl hσ₀ hmK U
  have hf : Integrable ((archimedeanTensorTest L n a : InfiniteAdelicGL L n → ℂ) ∘ dInf) μ :=
    ((measurePreserving_schemeArchimedeanCoordinates K W L n dInf m).integrable_comp_emb
      (dInf).toHomeomorph.measurableEmbedding).2 hint
  refine ⟨M, ?_⟩
  have hweight : (archimedeanConvolutionValue L n mL M.upper : InfiniteAdelicGL L n → ℂ) =
      archimedeanTensorTest L n a := by rw [hM]; rfl
  simp only [hweight]
  refine ⟨hf, ?_⟩
  rw [schemeArchimedeanIntegratedAction_eq K W L n dInf m τ hτn hτm hσm _ hint hf]
  exact ⟨hclass, hne⟩

end Matched

end Langlands.TraceFormula
