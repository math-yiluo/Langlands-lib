import Langlands.BaseChange.CyclicInductionFibreCompletionMatching
import Langlands.TraceFormula.CyclicInductionUniquePlaceTensorMatching

/-! # The prescribed matching tests in the adelic finite coordinates -/

noncomputable section

open MeasureTheory
open Langlands.BaseChange Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.JacquetLanglands
open Langlands.HarmonicAnalysis Langlands.Hecke
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension Langlands.TraceFormula.PlaceCompletion

namespace Langlands.TraceFormula

universe u v

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4400

private local instance {A : Type*} [CommRing A] [TopologicalSpace A] (rank : ℕ) :
    MeasurableSpace (GeneralLinear rank A) := borel _
private local instance {A : Type*} [CommRing A] [TopologicalSpace A] (rank : ℕ) :
    BorelSpace (GeneralLinear rank A) := ⟨rfl⟩

attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField

set_option maxHeartbeats 3500000 in
/-- The basis conjugation at the distinguished place transports given
matching tests to the finite tensor measures and the transfer factor
of the rational basis and sign eigenvector. -/
def CyclicInductionFibreLocalTestsStatement : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] (p : FinitePlace K) (q : FinitePlacesAbove L p) (hq : ∀ q', q' = q)
    (σ : L ≃ₐ[K] L) (ε : L) (η : HeckeCharacter K) (hη : η.IsUnitary),
    let A := p.adicCompletion K
    let D := A ⊗[K] L
    let _ : TopologicalSpace D := moduleTopology A D
    let _ : IsModuleTopology A D := ⟨rfl⟩
    let _ : IsTopologicalRing D := IsModuleTopology.isTopologicalRing A D
    ∀ (F : Type u) (E : Type v) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
      [IsNonarchimedeanLocalField E] [Algebra F E] [IsModuleTopology F E]
      (φ : A ≃+* F) (ψ : D ≃+* E)
      (hφ : Continuous φ) (hφ' : Continuous φ.symm) (hψ : Continuous ψ) (hψ' : Continuous ψ.symm)
      (σ₀ : E ≃ₐ[F] E),
      (∀ a : A, ψ (a ⊗ₜ[K] (1 : L)) = algebraMap F E (φ a)) →
      (∀ y : D, ψ (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[K] A) σ y) = σ₀ (ψ y)) →
    ∀ (r l : ℕ) (b : Module.Basis (Fin (l + 1)) K L) (b₀ : Module.Basis (Fin (l + 1)) F E)
      (κ : Fˣ →* Circle),
      (∀ a : Aˣ, η.finiteComponent p a = Circle.toUnits (κ (Units.map φ.toMonoidHom a))) →
    let ε₀ := ψ (Algebra.TensorProduct.includeRight ε)
    let θ := ψ.symm.trans (tensorUniqueCompletion p q hq).toRingEquiv
    let hθ := fibreUpperCompletion_bicontinuous p q hq ψ ⟨hψ, hψ'⟩
    let eH := (generalLinearRingEquiv (n := r + 1) θ hθ.1 hθ.2).symm
    let eT := finiteTensorUniqueMatrixEquiv p q hq (r + 1)
    let N := (r + 1) * (l + 1)
    let μp := finiteIntegralHaar K N p
    let μw := finiteIntegralHaar L (r + 1) q.1
    let μD := finiteWeilProductHaar K L (r + 1) p
    let emb := algebraRestrictionEmbedding (show Module.Basis (Fin (l + 1)) A D from b.baseChange A) (r + 1)
    ∃ x : GeneralLinear N F,
      let eG := (fibreReindexedGroupEquiv (n := (r + 1) * l + r) p φ hφ hφ' (N := N) rfl).symm.trans
        (continuousInnerEquiv x)
      (∀ γ, eG (emb γ) = restrictionEmbedding b₀ (r + 1) (eH (eT γ))) ∧
      (∀ g, IsRegularSemisimple (eG g) ↔ IsRegularSemisimple g) ∧
      ∀ (Φ : GeneralLinear N F → ℂ) (f : GeneralLinear (r + 1) E → ℂ),
        AreKappaMatching b₀ κ σ₀ ε₀ (μp.map eG) (μw.map eH) Φ f →
        AreWeightedTransferMatching emb
          ((cyclicInductionPlaceCharacter η hη (.inr p)).comp GeneralLinear.determinant)
          (cyclicInductionPlaceFactor b η hη σ ε (.inr p)) μp μD (Φ ∘ eG) ((f ∘ eH) ∘ eT)

set_option maxHeartbeats 4500000 in
set_option synthInstance.maxHeartbeats 300000 in
theorem cyclicInductionFibreLocalTests : CyclicInductionFibreLocalTestsStatement.{u, v} := by
  intro K L _ _ _ _ _ _ p q hq σ ε η hη A D _ _ _ F E _ _ _ _ _ _ _ _ _ _ φ ψ hφ hφ' hψ hψ' σ₀ hψbase hψaut
    r l b b₀ κ hηκ ε₀ θ hθ eH eT N μp μw μD emb
  let : Algebra A D := inferInstanceAs (Algebra A (A ⊗[K] L))
  let : Field D := IsField.toField (ψ.toMulEquiv.isField (Field.toIsField E))
  let hn : (r + 1) * l + r + 1 = N := rfl
  let bD : Module.Basis (Fin (l + 1)) A D := b.baseChange A
  obtain ⟨x, hComm, hReg, hMatch⟩ := cyclicInductionFibreCompletionMatching K L p q hq σ F E
    φ ψ hφ hφ' hψ hψ' σ₀ hψbase hψaut (r + 1) (l + 1) ((r + 1) * l + r) hn bD b₀ κ ε₀
  let re := GeneralLinear.reindexContinuous (R := A) (finCongr hn)
  have hre : (re : GeneralLinear N A → GeneralLinear N A) = id := by
    funext g
    apply Units.ext
    apply Matrix.ext
    intro i j
    rfl
  have hre' : (re.symm : GeneralLinear N A → GeneralLinear N A) = id := by
    funext g
    have h := re.apply_symm_apply g
    rw [show re (re.symm g) = id (re.symm g) from congrFun hre _] at h
    exact h
  have hμ : μp.map re = μp := by rw [hre, Measure.map_id]
  have hμ' : μw.map eT.symm = μD := finiteIntegralHaar_map_unique_symm p q hq (r + 1)
  let κp := κ.comp (Units.map φ.toMonoidHom)
  have hκp : cyclicInductionPlaceCharacter η hη (.inr p) = κp := by
    apply MonoidHom.ext
    intro a
    apply Circle.ext
    exact congrArg Units.val (hηκ a)
  let σD : D ≃ₐ[A] D := Algebra.TensorProduct.congr AlgEquiv.refl σ
  have hFactor : cyclicInductionPlaceFactor (m := r + 1) b η hη σ ε (.inr p) =
      inductionTransferFactor bD κp σD (ψ.symm ε₀) := by
    funext g
    have hε : ψ.symm ε₀ = Algebra.TensorProduct.includeRight ε := ψ.symm_apply_apply _
    unfold cyclicInductionPlaceFactor
    rw [cyclicInductionPlaceAbs_eq_finiteCompletionResidueAbs p, hκp, hε]
    exact algebraInductionTransferFactor_eq_inductionTransferFactor bD κp σD _ g
  refine ⟨x, ?_⟩
  intro eG
  have he (g : GeneralLinear N A) : eG (re.symm g) = eG g := congrArg eG (congrFun hre' g)
  refine ⟨fun γ => (he (emb γ)).symm.trans (hComm γ), fun g => (he g) ▸ hReg g, ?_⟩
  intro Φ f hf
  have h := hMatch μp μw Φ f hf
  change AreWeightedTransferMatching emb (κp.comp GeneralLinear.determinant)
    (inductionTransferFactor bD κp σD (ψ.symm ε₀)) (μp.map re) (μw.map eT.symm)
    ((Φ ∘ eG) ∘ re.symm) ((f ∘ eH) ∘ eT) at h
  rw [hμ, hμ', hre', Function.comp_id, ← hFactor, ← hκp] at h
  exact h

end Langlands.TraceFormula
