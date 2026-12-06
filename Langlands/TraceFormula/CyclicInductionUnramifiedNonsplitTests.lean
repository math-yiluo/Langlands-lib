import Langlands.Automorphic.Unramified.CyclicInductionSupercuspidalReduction
import Langlands.BaseChange.CyclicInductionFundamentalLemmaStatement
import Langlands.BaseChange.UnramifiedInductionHeckeHom
import Langlands.Global.AdelicFunctoriality.UniquePlaceTensor
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm
import Langlands.Global.Factors.RelativeWeilLocalEulerBridge
import Langlands.LocalField.PadicResidueNormalization

/-! # Spherical transfer at the unramified nonsplit places -/

noncomputable section

universe uF uE

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

open MeasureTheory IsDedekindDomain
open Langlands.Automorphic.Unramified Langlands.BaseChange Langlands.Correspondence
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Unramified
open Langlands.Global.AdelicFunctoriality.FiniteExtension
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois F E] {p : FinitePlace F} (w : FinitePlacesAbove E p) (hw : ∀ w', w' = w)
  (σ : E ≃ₐ[F] E) (l r m : ℕ) (hr : r + 1 = (m + 1) * l)

set_option hygiene false in
local notation "P" => CompletionPadic.padicField p
set_option hygiene false in
local notation "Q" => towerPadicField p w.1
set_option hygiene false in
local notation "K" => FiniteCompletion F p
set_option hygiene false in
local notation "L" => FiniteCompletion E w.1
set_option hygiene false in
local notation "θ" => uniquePlaceCompletionAutEquiv w hw σ
set_option hygiene false in
local notation "d" => (Units.mapEquiv (Matrix.reindexAlgEquiv K K (finCongr hr)).toMulEquiv)

private local instance : w.1.asIdeal.LiesOver p.asIdeal := w.2

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

private local instance {A : Type*} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    MeasurableSpace (GeneralLinear n A) := borel _
private local instance {A : Type*} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    BorelSpace (GeneralLinear n A) := ⟨rfl⟩

set_option maxHeartbeats 3200000 in
/-- The fundamental lemma and the induction Hecke homomorphism give matching spherical tests
in canonical p-adic coordinates for an unramified unique-place extension. -/
def CyclicInductionUnramifiedNonsplitTestsStatement : Prop :=
  CyclicInductionFundamentalLemmaStatement.{uF,uE} →
  IsCyclicAlgebra σ l → w.1.asIdeal.ramificationIdx (𝓞 F) = 1 →
  r + 1 < CompletionPadic.residuePrime p →
  ∀ (κ : Kˣ →* Circle) (b : Module.Basis (Fin l) K L) (e₀ : L),
    κ.ker = LocalClassField.normSubgroup K L →
    (∀ x : L, x ∈ w.1.adicCompletionIntegers E ↔ ∀ i, b.repr x i ∈ p.adicCompletionIntegers F) →
    e₀ ≠ 0 → e₀ ∈ w.1.adicCompletionIntegers E → e₀⁻¹ ∈ w.1.adicCompletionIntegers E →
    θ e₀ = (-1) ^ ((m + 1) * (l - 1)) * e₀ →
    letI : TopologicalSpace K := (P).canonicalTopologicalData.topology
    letI : ValuativeRel K := (P).canonicalTopologicalData.valuativeRel
    letI : IsNonarchimedeanLocalField K := (P).canonicalTopologicalData.localField
    letI : TopologicalSpace L := (Q).canonicalTopologicalData.topology
    letI : ValuativeRel L := (Q).canonicalTopologicalData.valuativeRel
    letI : IsNonarchimedeanLocalField L := (Q).canonicalTopologicalData.localField
    ∃ B : SphericalHeckeAlgebra P r →ₐ[ℂ] SphericalHeckeAlgebra Q m,
      IsUnramifiedInductionHeckeHom P Q l r m B ∧
      ∀ φ : SphericalHeckeAlgebra P r,
        AreKappaMatching b κ θ e₀ ((sphericalHaar P r).map (d)) (sphericalHaar Q m)
          (⇑φ ∘ (d).symm) (B φ)

set_option maxHeartbeats 9000000 in
set_option synthInstance.maxHeartbeats 420000 in
theorem cyclicInductionUnramifiedNonsplitTests :
    CyclicInductionUnramifiedNonsplitTestsStatement w hw σ l r m hr := by
  intro hFL hσ hRam hLarge κ b e₀ hκ hBasis hNZ hInt hIntInv hSign
  let : Module.Finite F E := hσ.1
  let : TopologicalSpace K := (P).canonicalTopologicalData.topology
  let : ValuativeRel K := (P).canonicalTopologicalData.valuativeRel
  let : IsNonarchimedeanLocalField K := (P).canonicalTopologicalData.localField
  let : TopologicalSpace L := (Q).canonicalTopologicalData.topology
  let : ValuativeRel L := (Q).canonicalTopologicalData.valuativeRel
  let : IsNonarchimedeanLocalField L := (Q).canonicalTopologicalData.localField
  let := (P).algebra
  let := (Q).algebra
  let : IsScalarTower (Padic (CompletionPadic.residuePrime p)) K L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hcyc : IsCyclicAlgebra θ l := hσ.2.1 ▸ isCyclicAlgebra_uniquePlace w hw σ
    hσ.isGalois_and_zpowers.2
  have hRamP : (Q).canonicalTopologicalData.ramificationIndex =
      (P).canonicalTopologicalData.ramificationIndex := by
    have hEq : towerTopologicalData p w.1 = (Q).canonicalTopologicalData :=
      LocalFactor.PadicAbelian.topologicalData_ext (tower_topology_eq p w.1) rfl
    simpa only [hEq, CompletionPadic.topologicalData_eq_canonicalTopologicalData p] using
      (ramificationIndex_eq_of_ramificationIdx_eq_one p w.1 hRam).symm
  have hOF (x : K) : LocalField.residueNormalizedAbsoluteValue K x ≤ 1 ↔
      x ∈ p.adicCompletionIntegers F := by
    rw [(P).canonicalTopologicalData.residueNormalizedAbsoluteValue_eq_normalizedAbs x,
      (P).canonicalTopologicalData.normalizedAbs_le_one_iff_mem_integers,
      ← (P).canonicalTopologicalData.canonicalNorm_le_one_iff_mem_integers]
    exact (CompletionPadic.mem_adicCompletionIntegers_iff p x).symm
  have hOE (x : L) : LocalField.residueNormalizedAbsoluteValue L x ≤ 1 ↔
      x ∈ w.1.adicCompletionIntegers E := by
    rw [(Q).canonicalTopologicalData.residueNormalizedAbsoluteValue_eq_normalizedAbs x,
      (Q).canonicalTopologicalData.normalizedAbs_le_one_iff_mem_integers,
      ← (Q).canonicalTopologicalData.canonicalNorm_le_one_iff_mem_integers,
      HeightOneSpectrum.mem_adicCompletionIntegers, ← PadicField.canonicalValuation_coe, NNReal.coe_le_one]
    exact (tower_valued_isEquiv p w.1).le_one_iff_le_one.symm
  have hOne : LocalField.residueNormalizedAbsoluteValue L e₀ = 1 := by
    refine le_antisymm ((hOE e₀).mpr hInt) ?_
    by_contra! hlt
    have hmul : LocalField.residueNormalizedAbsoluteValue L e₀ *
        LocalField.residueNormalizedAbsoluteValue L e₀⁻¹ < 1 :=
      lt_of_le_of_lt ((mul_le_mul_of_nonneg_left ((hOE e₀⁻¹).mpr hIntInv)
        (AbsoluteValue.nonneg _ _)).trans_eq (mul_one _)) hlt
    rw [← map_mul, mul_inv_cancel₀ hNZ, map_one] at hmul
    exact (lt_irrefl _) hmul
  obtain ⟨B, hB, _⟩ := unramifiedInductionHeckeHom (CompletionPadic.residuePrime p) P Q l r m hr
  exact ⟨B, hB, hFL (CompletionPadic.residuePrime p) P Q θ l r m hr hcyc hRamP hLarge
    κ hκ b (fun x => (hOE x).trans ((hBasis x).trans (forall_congr' fun i => (hOF _).symm)))
    e₀ hOne hSign B hB⟩

end Langlands.TraceFormula
