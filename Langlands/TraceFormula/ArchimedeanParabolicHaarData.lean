import Langlands.BaseChange.ArchimedeanParabolicOrbitalDescent
import Langlands.Group.GL.BlockUnipotentHaarProof
import Langlands.Analysis.Local.ProductModularCharacter
import Langlands.HarmonicAnalysis.Distribution.RenardHeckeCompactHaar
import Langlands.Representation.Archimedean.TransposeHaar

/-! # Compatible Haar choices for real and complex parabolic descent -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology
open scoped NNReal ENNReal

namespace Langlands.TraceFormula

open Langlands.Archimedean Langlands.BaseChange Langlands.GeneralLinear Langlands.Global.RankinSelbergGlobal
open Langlands.HarmonicAnalysis.Distribution.RenardHecke

universe u

set_option autoImplicit false
set_option maxRecDepth 4096

variable {F : Type u} [RCLike F] {n : ℕ} (B : BlockShape n)

set_option hygiene false in local notation "G" => GeneralLinear n F
set_option hygiene false in local notation "M" => B.Levi F
set_option hygiene false in local notation "U" => B.unipotentRadical F
set_option hygiene false in local notation "K" => unitaryCompact F n
set_option hygiene false in local notation "V" => B.RadicalCoordinates F
set_option hygiene false in local notation "ιM" => B.leviEmbedding F
set_option hygiene false in local notation "ιU" => (fun u : U => ((u : B.parabolic F) : G))

private local instance generalLinearBorelMeasurable (k : ℕ) :
    MeasurableSpace (GeneralLinear k F) := borel _
private local instance generalLinearBorel (k : ℕ) : BorelSpace (GeneralLinear k F) := ⟨rfl⟩

open scoped Matrix.Norms.Operator in
private local instance generalLinearLC (k : ℕ) : LocallyCompactSpace (GeneralLinear k F) := by
  let : LocallyCompactSpace (Matrix (Fin k) (Fin k) F) :=
    inferInstanceAs (LocallyCompactSpace (Fin k → Fin k → F))
  exact Units.isOpenEmbedding_val.locallyCompactSpace

open scoped Matrix.Norms.Operator in
private local instance generalLinearSC (k : ℕ) : SecondCountableTopology (GeneralLinear k F) := by
  let : SecondCountableTopology (Matrix (Fin k) (Fin k) F) :=
    inferInstanceAs (SecondCountableTopology (Fin k → Fin k → F))
  exact Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology

private local instance radicalLC : LocallyCompactSpace (B.unipotentRadical F) :=
  B.unipotentRadicalLocallyCompactSpace F
private local instance : SecondCountableTopology (B.parabolic F) :=
  TopologicalSpace.Subtype.secondCountableTopology _
private local instance : SecondCountableTopology (B.unipotentRadical F) :=
  TopologicalSpace.Subtype.secondCountableTopology _
private local instance : SecondCountableTopology (B.Levi F) := inferInstanceAs
  (SecondCountableTopology (∀ i, GeneralLinear (B.size i) F))
private local instance : LocallyCompactSpace (B.Levi F) := inferInstanceAs
  (LocallyCompactSpace (∀ i, GeneralLinear (B.size i) F))
private local instance : SecondCountableTopology (unitaryCompact F n) :=
  TopologicalSpace.Subtype.secondCountableTopology _
private local instance : MeasurableSpace F := borel _
private local instance : BorelSpace F := ⟨rfl⟩

private theorem rightCorrection_depends (u : U) (ij : B.UpperPair) (X Y : V)
    (h : ∀ kl : B.UpperPair, kl.1.2.val - kl.1.1.val < ij.1.2.val - ij.1.1.val → X kl = Y kl) :
    (B.radicalCoordinates F ((B.radicalCoordinates F).symm X * u) - X) ij =
      (B.radicalCoordinates F ((B.radicalCoordinates F).symm Y * u) - Y) ij := by
  simp only [Pi.sub_apply, B.radicalCoordinates_mul F, Equiv.apply_symm_apply]
  have he :
      (∑ k : {k : Fin B.length // ij.1.1 < k ∧ k < ij.1.2},
        X ⟨(ij.1.1, k), k.2.1⟩ * B.radicalCoordinates F u ⟨(k, ij.1.2), k.2.2⟩) =
      (∑ k : {k : Fin B.length // ij.1.1 < k ∧ k < ij.1.2},
        Y ⟨(ij.1.1, k), k.2.1⟩ * B.radicalCoordinates F u ⟨(k, ij.1.2), k.2.2⟩ :
          Matrix (Fin (B.size ij.1.1)) (Fin (B.size ij.1.2)) F) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [h ⟨(ij.1.1, k), k.2.1⟩]
    have hi : ij.1.1.val < k.val.val := k.2.1
    have hj : k.val.val < ij.1.2.val := k.2.2
    dsimp
    omega
  rw [he]
  abel

open scoped Matrix.Norms.Elementwise in
/-- The archimedean block unipotent radical is unimodular. -/
theorem archimedeanRadicalHaar_isInvInvariant (ν : Measure U) [ν.IsHaarMeasure] : ν.IsInvInvariant := by
  let Block (ij : B.UpperPair) := Matrix (Fin (B.size ij.1.1)) (Fin (B.size ij.1.2)) F
  let : ∀ ij : B.UpperPair, SecondCountableTopology (Block ij) := fun ij =>
    inferInstanceAs (SecondCountableTopology (Fin (B.size ij.1.1) → Fin (B.size ij.1.2) → F))
  let : ∀ ij : B.UpperPair, LocallyCompactSpace (Block ij) := fun ij =>
    inferInstanceAs (LocallyCompactSpace (Fin (B.size ij.1.1) → Fin (B.size ij.1.2) → F))
  let μ : ∀ ij : B.UpperPair, Measure (Block ij) := fun _ => addHaar
  let : ∀ ij, (μ ij).IsAddHaarMeasure := fun _ => inferInstance
  let : ∀ ij, SigmaFinite (μ ij) := fun _ => inferInstance
  let : BorelSpace V := Pi.borelSpace
  let e := B.radicalCoordinatesHomeomorph F
  let ρ := (Measure.pi μ).map e.symm
  let : ρ.IsHaarMeasure := B.coordinateHaar_of_triangular F
    Langlands.HarmonicAnalysis.finiteTriangularTranslation μ
  have hRight : ρ.IsMulRightInvariant := by
    constructor
    intro u
    let f : V → V := fun X => B.radicalCoordinates F ((B.radicalCoordinates F).symm X * u) - X
    have hf : Continuous f :=
      ((B.continuous_radicalCoordinates F).comp
        ((B.continuous_radicalCoordinates_symm F).mul continuous_const)).sub continuous_id
    have hp := Langlands.HarmonicAnalysis.finiteTriangularTranslation B.UpperPair Block μ
      (fun ij => ij.1.2.val - ij.1.1.val) f hf.measurable (rightCorrection_depends B u)
    have he : (fun x : U => x * u) ∘ e.symm = e.symm ∘ (fun X ij => f X ij + X ij) := by
      funext X
      apply e.injective
      simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
      funext ij
      exact (sub_add_cancel _ _).symm
    change ((Measure.pi μ).map e.symm).map (fun x : U => x * u) = (Measure.pi μ).map e.symm
    rw [Measure.map_map (measurable_mul_const u) e.symm.measurable, he,
      ← Measure.map_map e.symm.measurable hp.measurable, hp.map_eq]
  let : ν.IsMulRightInvariant := ⟨fun u => by
    rw [isMulLeftInvariant_eq_smul ν ρ, Measure.map_smul _ (measurable_mul_const u).aemeasurable,
      hRight.map_mul_right_eq_self u]⟩
  exact Langlands.isInvInvariant_of_isMulRightInvariant ν

private theorem archimedeanLevi_isMulRightInvariant (μM : Measure M) [μM.IsHaarMeasure] :
    μM.IsMulRightInvariant := by
  let : SigmaCompactSpace M := inferInstance
  let : TopologicalSpace.PseudoMetrizableSpace M := inferInstance
  have hMod (m : M) : Measure.modularCharacter m = 1 := by
    rw [Langlands.ProductMeasure.modularCharacter_pi]
    apply Finset.prod_eq_one
    intro i _
    let μ : Measure (GeneralLinear (B.size i) F) := Measure.haar
    let : μ.IsMulRightInvariant := isMulRightInvariant_archimedeanGL F (B.size i) μ
    change Measure.modularCharacterFun (m i) = 1
    rw [Measure.modularCharacterFun_eq_haarScalarFactor μ]
    have he (σ : Measure (GeneralLinear (B.size i) F)) [σ.IsHaarMeasure] (hσ : σ = μ) :
        σ.haarScalarFactor μ = 1 := by
      subst σ
      exact Measure.haarScalarFactor_self μ
    exact he _ (map_mul_right_eq_self _ _)
  exact ⟨fun m => by
    rw [Measure.map_right_mul_eq_modularCharacterFun_smul, show Measure.modularCharacterFun m = 1
      from hMod m, one_smul]⟩

set_option hygiene false in local notation "j" =>
  (fun p : (M × U) × K => (p.2 : G) * ιU p.1.2 * ιM p.1.1)

/-- One can choose the same radical and compact Haar measures in the
compact-radical-Levi decomposition and in the explicit orbital descent. -/
def ArchimedeanParabolicHaarDataStatement [CompactSpace K] (μG : Measure G) [μG.IsHaarMeasure]
    (μM : Measure M) [μM.IsHaarMeasure] : Prop :=
  μG.IsMulRightInvariant ∧ μG.IsInvInvariant ∧
  ∃ (ν : Measure U) (κ : Measure K) (c : ℝ≥0),
    ν.IsHaarMeasure ∧ κ.IsHaarMeasure ∧ 0 < c ∧ μG = c • Measure.map j ((μM.prod ν).prod κ) ∧
    ArchimedeanParabolicConstantTermDescentStatement B μG μM K (ν.prod κ)

set_option maxHeartbeats 3200000 in
private theorem archimedeanParabolicHaarData_of_decomposition [CompactSpace K] (μG : Measure G) [μG.IsHaarMeasure]
    (μM : Measure M) [μM.IsHaarMeasure]
    (hHaar : ∀ (ν : Measure U) (κ : Measure K), ν.IsHaarMeasure → κ.IsHaarMeasure →
      μG.IsInvInvariant → μM.IsInvInvariant → ν.IsInvInvariant → κ.IsInvInvariant →
      ∃ (c : ℝ≥0), 0 < c ∧ μG = c • Measure.map j ((μM.prod ν).prod κ))
    (hDescent : ∀ (ν : Measure U) [ν.IsHaarMeasure] (κ : Measure K) [κ.IsHaarMeasure],
      ArchimedeanParabolicConstantTermDescentStatement B μG μM K (ν.prod κ)) :
    ArchimedeanParabolicHaarDataStatement B μG μM := by
  let : μG.IsMulRightInvariant := isMulRightInvariant_archimedeanGL F n μG
  let : μG.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant μG
  let : μM.IsMulRightInvariant := archimedeanLevi_isMulRightInvariant B μM
  let : μM.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant μM
  let ν : Measure U := Measure.haar
  let : ν.IsHaarMeasure := inferInstanceAs Measure.haar.IsHaarMeasure
  let : ν.IsInvInvariant := archimedeanRadicalHaar_isInvInvariant B ν
  let κ : Measure K := Measure.haarMeasure ⊤
  let : κ.IsHaarMeasure := inferInstanceAs (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)).IsHaarMeasure
  let : IsProbabilityMeasure κ :=
    isProbabilityMeasure_haarMeasure_top (H := K)
  let : κ.IsInvInvariant := isInvInvariant_of_compact κ
  obtain ⟨c, hc, hcomp⟩ := hHaar ν κ inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance
  exact ⟨inferInstance, inferInstance, ν, κ, c, inferInstance, inferInstance, hc, hcomp, hDescent ν κ⟩

/-- Real block parabolics have the compatible Haar data. -/
theorem realArchimedeanParabolicHaarData {n : ℕ} (B : BlockShape n)
    (μG : Measure (GeneralLinear n ℝ)) [μG.IsHaarMeasure]
    (μM : Measure (B.Levi ℝ)) [μM.IsHaarMeasure] : ArchimedeanParabolicHaarDataStatement B μG μM := by
  apply archimedeanParabolicHaarData_of_decomposition
  · intro ν κ hν hκ hG hM hνI hκI
    obtain ⟨c, hc, _, hr⟩ := RealParabolicHaar.realParabolicHaar n B μG μM ν κ
      inferInstance inferInstance hν hκ
    exact ⟨c, hc, hr hG hM hνI hκI⟩
  · exact fun ν _ κ _ => realArchimedeanParabolicConstantTermDescent B μG μM ν κ

/-- Complex block parabolics have the compatible Haar data. -/
theorem complexArchimedeanParabolicHaarData {n : ℕ} (B : BlockShape n)
    (μG : Measure (GeneralLinear n ℂ)) [μG.IsHaarMeasure]
    (μM : Measure (B.Levi ℂ)) [μM.IsHaarMeasure] : ArchimedeanParabolicHaarDataStatement B μG μM := by
  apply archimedeanParabolicHaarData_of_decomposition
  · intro ν κ hν hκ hG hM hνI hκI
    obtain ⟨c, hc, _, hr⟩ := ComplexParabolicHaar.complexParabolicHaar n B μG μM ν κ
      inferInstance inferInstance hν hκ
    exact ⟨c, hc, hr hG hM hνI hκI⟩
  · exact fun ν _ κ _ => complexArchimedeanParabolicConstantTermDescent B μG μM ν κ

end Langlands.TraceFormula
