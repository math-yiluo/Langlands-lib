import Langlands.Analysis.TraceClassIdealProof
import Langlands.Representation.Unitary.IntegratedFactorHilbertSchmidt
import Langlands.Representation.Unitary.IntegratedConvolutionProof
import Langlands.TraceFormula.BaseChangeTensorTraceInputs
import Langlands.Global.ArchimedeanGLDixmierMalliavin

/-! # Trace class of smooth integrated operators on realized archimedean factors -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis
open Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

universe u v w

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 250000

private local instance matrixInfiniteMeasurable (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    MeasurableSpace (InfiniteAdelicGL F n) := borel _
private local instance matrixInfiniteBorel (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    BorelSpace (InfiniteAdelicGL F n) := ⟨rfl⟩
private local instance matrixFiniteMeasurable (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    MeasurableSpace (FiniteAdelicGL F n) := borel _
private local instance matrixFiniteBorel (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    BorelSpace (FiniteAdelicGL F n) := ⟨rfl⟩

private local instance matrixGLAffine (F : Type u) [Field F] (n : ℕ) :
    IsAffine (cyclicBaseGroup F n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)
private local instance matrixGLSmooth (F : Type u) [Field F] (n : ℕ) :
    Smooth (cyclicBaseGroup F n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

section Matrix

variable (F : Type u) [Field F] [NumberField F] (n : ℕ)

local notation "G∞" => InfiniteAdelicGL F n
local notation "Gf" => FiniteAdelicGL F n
local notation "𝒟" => SmoothCompactKernel F n

private theorem integral_smoothKernel (mInf : Measure G∞) [mInf.IsHaarMeasure] (a : 𝒟) :
    Integrable a.val.val mInf :=
  (kernelToContinuousMap F n a).continuous.integrable_of_hasCompactSupport a.property

/-- Every smooth compactly supported kernel has trace-class integrated action
in the indicated representation and Haar normalization. -/
def HasSmoothKernelTraceClass {H : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (mInf : Measure G∞) [mInf.IsHaarMeasure] (σ : G∞ →* (H →L[ℂ] H))
    (hσn : ∀ g x, ‖σ g x‖ = ‖x‖)
    (hσm : ∀ x, AEStronglyMeasurable (fun g => σ g x) mInf) : Prop :=
  ∀ (a : 𝒟) (ha : Integrable a.val.val mInf),
    IsTraceClass (integratedIsometricAction mInf σ hσn hσm a.val.val ha)

variable {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
  {S : Type v} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]
  {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Adelically realized irreducible archimedean factors have trace-class
smooth kernels when the original smooth adelic tensors act by
Hilbert–Schmidt operators. -/
def EmbeddedArchimedeanTraceClassStatement (e : A ≃ₜ* AdelicGL F n)
    (ν : Measure A) [ν.IsHaarMeasure]
    (π : A →* (S →L[ℂ] S)) (hπn : ∀ g x, ‖π g x‖ = ‖x‖)
    (hπc : ∀ x, Continuous fun g => π g x)
    (mInf : Measure G∞) [mInf.IsHaarMeasure]
    (σ : G∞ →* (H →L[ℂ] H)) (hσn : ∀ g x, ‖σ g x‖ = ‖x‖)
    (hσm : ∀ x, AEStronglyMeasurable (fun g => σ g x) mInf) : Prop :=
  have := ‹IsTopologicalGroup A›;
  IsTopologicallyIrreducible σ →
    (∃ j : H →L[ℂ] S, j ≠ 0 ∧
      ∀ g x, j (σ g x) = π (e.symm (AdelicGL.ofInfinite F n g)) (j x)) →
    (∀ (a : 𝒟) (b : CompactFiniteGLTest F n),
      let f : A → ℂ := fun g => adelicTestTensor F n a b (e g)
      ∀ hf : Integrable f ν, IsHilbertSchmidt
        (integratedIsometricAction ν π hπn (fun x => (hπc x).aestronglyMeasurable) f hf)) →
    HasSmoothKernelTraceClass F n mInf σ hσn hσm

theorem embeddedArchimedeanTraceClass (e : A ≃ₜ* AdelicGL F n)
    (ν : Measure A) [ν.IsHaarMeasure]
    (π : A →* (S →L[ℂ] S)) (hπn : ∀ g x, ‖π g x‖ = ‖x‖)
    (hπc : ∀ x, Continuous fun g => π g x)
    (mInf : Measure G∞) [mInf.IsHaarMeasure]
    (σ : G∞ →* (H →L[ℂ] H)) (hσn : ∀ g x, ‖σ g x‖ = ‖x‖)
    (hσm : ∀ x, AEStronglyMeasurable (fun g => σ g x) mInf) :
    EmbeddedArchimedeanTraceClassStatement F n e ν π hπn hπc mInf σ hσn hσm := by
  intro hirr ⟨j, hj, hjCov⟩ hHS a ha
  let : SecondCountableTopology G∞ := ArchimedeanUnitary.infiniteGL_secondCountableTopology F n
  let eD := (GeneralLinearGroupPoints.finiteHomeomorph F n).symm.toHomeomorph
  let : LocallyCompactSpace Gf := eD.isOpenEmbedding.locallyCompactSpace
  let : SecondCountableTopology Gf := eD.secondCountableTopology
  let : T2Space Gf := finiteAdelicGL_t2Space F n
  let : TotallyDisconnectedSpace Gf := finiteAdelicGL_totallyDisconnectedSpace' F n
  let E := e.trans (AdelicGL.split F n)
  obtain ⟨mFin, hmFin, hν⟩ := exists_second_factor_haar E mInf ν
  let : mFin.IsHaarMeasure := hmFin
  have hJ (g : G∞) (x : H) : j (σ g x) = π (E.symm (g, 1)) (j x) := hjCov g x
  have hSchmidt (b : 𝒟) (hb : Integrable b.val.val mInf) :
      IsHilbertSchmidt (integratedIsometricAction mInf σ hσn hσm b.val.val hb) := by
    refine integratedFactorHilbertSchmidt E π hπn hπc σ hσn j mInf mFin ν hσm b.val.val hb
      hirr hj hJ hν ?_
    intro K hK w hw
    exact hHS b (CompactFiniteGLTest.subgroupIndicator F n K hK) hw
  obtain ⟨m, b, c, -, hsum⟩ := a.exists_eq_sum_convolution F n mInf
    (U := Set.univ) Filter.univ_mem
  let T (b : 𝒟) := integratedIsometricAction mInf σ hσn hσm b.val.val (integral_smoothKernel F n mInf b)
  let κ (i : Fin m) (g : G∞) := ∫ y, (b i).val.val y * (c i).val.val (y⁻¹ * g) ∂mInf
  have hConv (i : Fin m) : ∃ hi : Integrable (κ i) mInf,
      integratedIsometricAction mInf σ hσn hσm (κ i) hi = T (b i) ∘L T (c i) :=
    integratedActionConvolution G∞ H mInf σ hσn hσm (b i).val.val (c i).val.val
      (integral_smoothKernel F n mInf (b i)) (integral_smoothKernel F n mInf (c i))
  choose hi hOper using hConv
  have hop : integratedIsometricAction mInf σ hσn hσm a.val.val ha =
      ∑ i, T (b i) ∘L T (c i) := by
    ext1 x
    simp only [sum_apply, ← hOper, integratedIsometricAction_apply]
    simp_rw [hsum, Finset.sum_smul]
    exact integral_finsetSum _ fun i _ =>
      isometricActionIntegrand_integrable mInf σ hσn hσm (κ i) (hi i) x
  rw [hop]
  have hterm (i : Fin m) : IsTraceClass (T (b i) ∘L T (c i)) :=
    hilbertSchmidtProductTraceClass H H _ _ (hSchmidt (c i) _) (hSchmidt (b i) _)
  classical
  generalize (Finset.univ : Finset (Fin m)) = s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (isTraceClass_zero (E := H))
  | insert i s his ih =>
    rw [Finset.sum_insert his]
    exact isTraceClass_add _ _ (hterm i) ih

end Matrix

section Cuspidal

open GlobalizationTensor

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive G)
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I) (hc : IsCentral i)
  [(Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant]
  (L : Type u) [Field L] [NumberField L] (n : ℕ)

local notation "A" => AdelicGroupPoints F G
local notation "S" => fullAEL2CuspidalSubmodule F G hPD hG T i hi I e hc
local notation "π" => fullAEL2CuspidalBoundedRightAction F G hPD hG T i hi I e hc
local notation "R" => fullAEL2CuspidalIntegratedAction F G hPD hG T i hi I e hc Measure.haar

/-- Trace class of smooth kernels on irreducible infinite representations
realized isometrically in the full cuspidal space. -/
def HasCuspidalArchimedeanTraceClass (d : A ≃ₜ* AdelicGL L n) : Prop :=
  ∀ (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (mInf : Measure (InfiniteAdelicGL L n)) [mInf.IsHaarMeasure]
    (σ : InfiniteAdelicGL L n →* (H →L[ℂ] H))
    (hσn : ∀ g x, ‖σ g x‖ = ‖x‖)
    (hσm : ∀ x, AEStronglyMeasurable (fun g => σ g x) mInf),
    IsTopologicallyIrreducible σ →
    (∃ j : H →ₗᵢ[ℂ] S, ∀ g x, j (σ g x) = π (d.symm (AdelicGL.ofInfinite L n g)) (j x)) →
    HasSmoothKernelTraceClass L n mInf σ hσn hσm

/-- The adelic Hilbert–Schmidt estimate gives trace class on the realized
archimedean factors in the indicated matrix model. -/
def CuspidalArchimedeanTraceClassStatement (d : A ≃ₜ* AdelicGL L n) : Prop :=
  (∀ (a : SmoothCompactKernel L n) (b : CompactFiniteGLTest L n),
    let f : A → ℂ := fun x => adelicTestTensor L n a b (d x)
    ∀ hf : Integrable f Measure.haar, IsHilbertSchmidt (R f hf)) →
    HasCuspidalArchimedeanTraceClass.{u, w} F G hPD hG T i hi I e hc L n d

theorem cuspidalArchimedeanTraceClass (d : A ≃ₜ* AdelicGL L n) :
    CuspidalArchimedeanTraceClassStatement.{u, w} F G hPD hG T i hi I e hc L n d := by
  intro hHS H _ _ _ mInf _ σ hσn hσm hirr ⟨j, hjCov⟩
  let : Nontrivial H := hirr.1
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hj : j.toContinuousLinearMap ≠ 0 := by
    intro hz
    apply hx
    apply j.injective
    change j.toContinuousLinearMap x = j 0
    rw [hz, zero_apply, map_zero]
  exact embeddedArchimedeanTraceClass L n d Measure.haar π
    (norm_fullAEL2CuspidalBoundedRightAction F G hPD hG T i hi I e hc)
    (fun x => (fullAEL2CuspidalOrbitMap F G hPD hG T i hi I e hc x).continuous)
    mInf σ hσn hσm hirr ⟨j.toContinuousLinearMap, hj, hjCov⟩ hHS

end Cuspidal

section GeneralLinear

variable (K : Type u) [Field K] [NumberField K] (r : ℕ)

local notation "B" => cyclicBaseGroup K (r + 1)

/-- On the ordinary full cuspidal space the positive-rank tensor estimate
provides trace class for every embedded irreducible archimedean factor. -/
theorem generalLinearCuspidalArchimedeanTraceClass
    (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive B)
    (Z : CommGroupScheme (Spec (CommRingCat.of K))) (z : Z.toGrp ⟶ B)
    (hz : Function.Injective (characterRestrict z)) [(characterRestrict z).range.FiniteIndex]
    (I : Type u) [Fintype I] (e : Z.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
    (hc : IsCentral z) [(Measure.haar : Measure (normOneSubgroup K B)).IsMulRightInvariant] :
    HasCuspidalArchimedeanTraceClass.{u, w} K B hPD hG Z z hz I e hc K (r + 1)
      (GeneralLinearGroupPoints.adelicHomeomorph K (r + 1)) :=
  cuspidalArchimedeanTraceClass.{u, w} K B hPD hG Z z hz I e hc K (r + 1) _
    (generalLinearTensorCuspidalHilbertSchmidt_of_pos K (r + 1) (Nat.succ_pos r)
      hPD hG Z z hz I e hc)

variable (L : Type u) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]

local notation "W" => cyclicWeilGroup K L (r + 1)

/-- On the Weil-restricted full cuspidal space, the same conclusion holds in
the actual upper infinite adelic matrix coordinates. -/
theorem weilGeneralLinearCuspidalArchimedeanTraceClass
    [IsAffine (W).X.left] [LocallyOfFiniteType (W).X.hom]
    (hPD : ParabolicDynamicStatement.{u}) (hW : IsConnectedReductive W)
    (Z : CommGroupScheme (Spec (CommRingCat.of K))) (z : Z.toGrp ⟶ W)
    (hz : Function.Injective (characterRestrict z)) [(characterRestrict z).range.FiniteIndex]
    (I : Type u) [Fintype I] (e : Z.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
    (hc : IsCentral z) [(Measure.haar : Measure (normOneSubgroup K W)).IsMulRightInvariant] :
    HasCuspidalArchimedeanTraceClass.{u, w} K W hPD hW Z z hz I e hc L (r + 1)
      (cyclicWeilAdelicHomeomorph K L r) :=
  cuspidalArchimedeanTraceClass.{u, w} K W hPD hW Z z hz I e hc L (r + 1) _
    (weilGeneralLinearTensorHilbertSchmidt K L r hPD hW Z z hz I e hc)

end GeneralLinear

end Langlands.TraceFormula
