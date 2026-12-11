import Langlands.BaseChange.CyclicInductionPadicCompositeUnitMatching
import Langlands.TraceFormula.CyclicInductionSplitSphericalExpansion

/-! # Spherical matching in cyclic product coordinates -/

noncomputable section

open MeasureTheory
open Langlands.BaseChange Langlands.Correspondence Langlands.HarmonicAnalysis
open Langlands.RankinSelberg Langlands.Unramified Langlands.GeneralLinear
open Langlands.BaseChange.TwistedVanDijk

namespace Langlands.TraceFormula

universe u v w

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  unipotentSubgroup_secondCountable unipotentSubgroup_locallyCompact
  integralGL_compactSpace integralGL_secondCountable

variable {ℓ : ℕ} [Fact ℓ.Prime] (P : PadicField.{u} ℓ) (Q : PadicField.{v} ℓ)

private theorem reindexContinuous_comp_symm_apply {F : Type*} [CommRing F] [TopologicalSpace F]
    {a b c : ℕ} (h : a = b) (h' : a = c) (x : GeneralLinear c F) :
    GeneralLinear.reindexContinuous (R := F) (finCongr h)
        ((GeneralLinear.reindexContinuous (R := F) (finCongr h')).symm x) =
      GeneralLinear.reindexContinuous (R := F) (finCongr (h'.symm.trans h)) x := by
  subst b c
  apply Units.ext
  rfl

private theorem map_sphericalHaar_standardMaximalCompact {r n : ℕ} (hn : r + 1 = n) :
    (Measure.map (GeneralLinear.reindexContinuous (R := P.Carrier) (finCongr hn))
        (sphericalHaar P r))
      (standardMaximalCompact P.Carrier n : Set (GeneralLinear n P.Carrier)) = 1 := by
  let e := GeneralLinear.reindexContinuous (R := P.Carrier) (finCongr hn)
  have hpre : e ⁻¹' (standardMaximalCompact P.Carrier n : Set (GeneralLinear n P.Carrier)) =
      (sphericalOpenSubgroup P r : Set (GeneralLinear (r + 1) P.Carrier)) := by
    rw [coe_sphericalOpenSubgroup]
    ext g
    exact reindex_mem_integralSubgroup_iff _ (finCongr hn) g
  have he : Measurable (⇑e) := e.continuous.measurable
  change (Measure.map e (sphericalHaar P r)) _ = 1
  rw [Measure.map_apply he
    (isOpen_standardMaximalCompact P.Carrier n).measurableSet, hpre]
  exact sphericalHaar_self P r

variable [Algebra P.Carrier Q.Carrier] [IsScalarTower (Padic ℓ) P.Carrier Q.Carrier]
  [FiniteDimensional P.Carrier Q.Carrier] [IsModuleTopology P.Carrier Q.Carrier]
  {E : Type w} [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [Algebra P.Carrier E]
  (m p q r : ℕ) (hn : r + 1 = (m + 1) * ((p + 1) * q))

set_option hygiene false in local notation "FP" => P.Carrier
set_option hygiene false in local notation "FQ" => Q.Carrier
set_option hygiene false in local notation "t" => ((m + 1) * p + m)
set_option hygiene false in local notation "B" =>
  cyclicInductionSplitBlockShape (m + 1) (p + 1) (Nat.succ_pos m)
set_option hygiene false in local notation "ρ" =>
  GeneralLinear.reindexContinuous (R := P.Carrier) (finCongr hn)
set_option hygiene false in local notation "G" => GeneralLinear ((m + 1) * ((p + 1) * q)) P.Carrier
set_option hygiene false in local notation "G'" => GeneralLinear ((m + 1) * (p + 1) * q) P.Carrier
set_option hygiene false in local notation "H" => GeneralLinear (m + 1) E

variable [MeasurableSpace H] [BorelSpace H]

set_option maxHeartbeats 3200000 in
/-- The field fundamental lemma followed by a normalized constant term gives
spherical matching for a cyclic algebra presented as a product of an unramified
field. The intermediate Hecke homomorphism has the prescribed Satake evaluation. -/
def CyclicInductionPadicCompositeSphericalMatchingStatement
    {ℓ : ℕ} [Fact ℓ.Prime] (P : PadicField.{u} ℓ) (Q : PadicField.{v} ℓ)
    [Algebra P.Carrier Q.Carrier] [IsScalarTower (Padic ℓ) P.Carrier Q.Carrier]
    [FiniteDimensional P.Carrier Q.Carrier] [IsModuleTopology P.Carrier Q.Carrier] {E : Type w}
    [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [Algebra P.Carrier E] (m p q r : ℕ)
    (hn : r + 1 = (m + 1) * ((p + 1) * q)) [MeasurableSpace H] [BorelSpace H] : Prop :=
  CyclicInductionFundamentalLemmaStatement.{u, v} →
  ∀ (σ : E ≃ₐ[P.Carrier] E) (τ : Q.Carrier ≃ₐ[P.Carrier] Q.Carrier),
    IsCyclicAlgebra σ ((p + 1) * q) → IsCyclicAlgebra τ q →
    Q.canonicalTopologicalData.ramificationIndex = P.canonicalTopologicalData.ramificationIndex →
    r + 1 < ℓ →
  ∀ c : E ≃ₐ[P.Carrier] (Fin (p + 1) → Q.Carrier), Continuous c → Continuous c.symm →
    (∀ x (j : Fin p), c (σ x) j.castSucc = c x j.succ) →
    (∀ x, c (σ x) (Fin.last p) = τ (c x 0)) →
  ∀ (OE : Subring E),
    (∀ y : E, y ∈ OE ↔ ∀ k, LocalField.residueNormalizedAbsoluteValue Q.Carrier (c y k) ≤ 1) →
  ∀ b : Module.Basis (Fin ((p + 1) * q)) P.Carrier E,
    (∀ y : E, y ∈ OE ↔ ∀ i, LocalField.residueNormalizedAbsoluteValue P.Carrier (b.repr y i) ≤ 1) →
  ∀ b' : Module.Basis (Fin q) P.Carrier Q.Carrier,
    (∀ z : Q.Carrier, LocalField.residueNormalizedAbsoluteValue Q.Carrier z ≤ 1 ↔
      ∀ i, LocalField.residueNormalizedAbsoluteValue P.Carrier (b'.repr z i) ≤ 1) →
  ∀ κ : P.Carrierˣ →* Circle, κ.ker = LocalClassField.normSubgroup P.Carrier Q.Carrier →
  ∀ e₀ : E, σ e₀ = (-1) ^ ((m + 1) * ((p + 1) * q - 1)) * e₀ →
    LocalField.residueNormalizedAbsoluteValue Q.Carrier (c e₀ 0) = 1 →
  ∀ (μH : Measure H), μH.IsHaarMeasure →
    μH (GeneralLinearGroup.integralSubgroup (Fin (m + 1)) OE : Set H) = 1 →
    ∃ C : SphericalHeckeAlgebra P r →ₐ[ℂ] SphericalHeckeAlgebra Q t,
      IsUnramifiedInductionHeckeHom P Q q r t C ∧
      ∀ φ : SphericalHeckeAlgebra P r,
        AreWeightedTransferMatching (algebraRestrictionEmbedding b (m + 1))
          (κ.comp GeneralLinear.determinant)
          (algebraInductionTransferFactor
            (LocalField.residueNormalizedAbsoluteValue P.Carrier).toMonoidHom b κ σ e₀)
          (Measure.map ρ (sphericalHaar P r)) μH (⇑φ ∘ (ρ).symm)
          (sphericalBlockConstantTermTest Q B (C φ) ∘ compositeBlockEquiv (Nat.succ_pos m) c)

set_option maxHeartbeats 3800000 in
theorem cyclicInductionPadicCompositeSphericalMatching :
    CyclicInductionPadicCompositeSphericalMatchingStatement P Q (E := E) m p q r hn := by
  intro hFL σ τ hσ hτ hRam hLarge c hc hc' hshift hwrap OE hOE b hb b' hb' κ hκ e₀ hEig he₀
    μH hHaar hμH
  let hm := Nat.succ_pos m
  let ha : (m + 1) * (p + 1) * q = (m + 1) * ((p + 1) * q) := Nat.mul_assoc _ _ _
  let hn' : r + 1 = (t + 1) * q := hn.trans ha.symm
  let ρ' := GeneralLinear.reindexContinuous (R := FP) (finCongr hn')
  have hOE' (y : E) : y ∈ OE ↔ ∀ k, c y k ∈ (ValuativeRel.valuation FQ).integer := by
    simp only [hOE, mem_integer_iff_residueNormalizedAbsoluteValue_le_one]
  obtain ⟨x, hxK, hxEmbedding⟩ := exists_integral_conj_algebraRestrictionEmbedding_composite hm
    (ValuativeRel.valuation FP).integer (ValuativeRel.valuation FQ).integer c b b' ha
    (fun y => by simp only [mem_integer_iff_residueNormalizedAbsoluteValue_le_one, ← hb, hOE'])
    (fun z => by simp only [mem_integer_iff_residueNormalizedAbsoluteValue_le_one, hb'])
  let cx : G ≃ₜ* G :=
    { toFun := fun g => x * g * x⁻¹
      invFun := fun g => x⁻¹ * g * x
      left_inv := fun _ => by group
      right_inv := fun _ => by group
      map_mul' := fun _ _ => by group
      continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
      continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
  let Ψ := (GeneralLinear.reindexContinuous (R := FP) (finCongr ha)).trans cx
  have hΨ (g : G') : Ψ g = x * GeneralLinear.reindex (finCongr ha) g * x⁻¹ := rfl
  have hReindex (g : G') : ρ (ρ'.symm g) = GeneralLinear.reindex (finCongr ha) g :=
    reindexContinuous_comp_symm_apply hn hn' g
  let μG := Measure.map ρ (sphericalHaar P r)
  let μG' := Measure.map ρ' (sphericalHaar P r)
  let : μG.IsHaarMeasure := (ρ).toMulEquiv.isHaarMeasure_map _ (ρ).continuous (ρ).symm.continuous
  let : μG'.IsHaarMeasure := ρ'.toMulEquiv.isHaarMeasure_map _ ρ'.continuous ρ'.symm.continuous
  let : (μG'.map Ψ).IsHaarMeasure := Ψ.toMulEquiv.isHaarMeasure_map _ Ψ.continuous Ψ.symm.continuous
  have hMeasure : μG = μG'.map Ψ := by
    apply haar_eq_of_standardMaximalCompact
    · exact map_sphericalHaar_standardMaximalCompact P hn
    · have hΨm : Measurable (⇑Ψ) := Ψ.continuous.measurable
      rw [Measure.map_apply hΨm
        (isOpen_standardMaximalCompact FP _).measurableSet]
      have hpre : Ψ ⁻¹' (standardMaximalCompact FP ((m + 1) * ((p + 1) * q)) : Set G) =
          (standardMaximalCompact FP ((m + 1) * (p + 1) * q) : Set G') := by
        ext g
        change Ψ g ∈ standardMaximalCompact FP _ ↔ g ∈ standardMaximalCompact FP _
        rw [hΨ, conj_mem_iff_of_mem _ hxK]
        exact reindex_mem_integralSubgroup_iff _ (finCongr ha) g
      rw [hpre]
      exact map_sphericalHaar_standardMaximalCompact P hn'
  let eH := compositeBlockEquiv hm c
  let : (μH.map eH).IsHaarMeasure := eH.isHaarMeasure_map μH
    (continuous_compositeBlockEquiv hm c hc hc') (continuous_compositeBlockEquiv_symm hm c hc hc')
  have hLevi : μH.map eH = orbitalDescentLeviHaar FQ B := by
    refine ((Measure.haarMeasure_eq_iff (leviIntegralCompacts FQ B) (μH.map eH)).mpr ?_).symm
    rw [Measure.map_apply (continuous_compositeBlockEquiv hm c hc hc').measurable
      (leviIntegralCompacts FQ B).isCompact.isClosed.measurableSet]
    exact (congrArg μH (compositeBlockEquiv_preimage_leviIntegralCompacts hm c OE hOE')).trans hμH
  obtain ⟨C, hC, -⟩ := unramifiedInductionHeckeHom ℓ P Q q r t hn'
  refine ⟨C, hC, fun φ => ?_⟩
  let K := sphericalOpenSubgroup P r
  have hx : (ρ).symm x ∈ K := by
    change (ρ).symm x ∈ (sphericalOpenSubgroup P r).toSubgroup
    rw [sphericalOpenSubgroup_eq_integralGL P r]
    apply (reindex_mem_integralSubgroup_iff (ValuativeRel.valuation FP).integer
      (finCongr hn) ((ρ).symm x)).mp
    change ρ ((ρ).symm x) ∈ standardMaximalCompact FP _
    rwa [ContinuousMulEquiv.apply_symm_apply]
  have hφ (g : G') : (⇑φ ∘ ρ'.symm) g = φ ((ρ).symm (Ψ g)) := by
    simp only [Function.comp_apply, hΨ, map_mul, map_inv, ← hReindex,
      ContinuousMulEquiv.symm_apply_apply]
    exact ((Hecke.HeckeAlgebra.Corner.rightInvariant _ _ _ φ ⟨_, K.inv_mem hx⟩ _).trans
      (Hecke.HeckeAlgebra.Corner.leftInvariant _ _ _ φ ⟨_, hx⟩ _)).symm
  have hω (g : G') : (κ.comp GeneralLinear.determinant) g = (κ.comp GeneralLinear.determinant) (Ψ g) := by
    simp only [hΨ, MonoidHom.comp_apply, map_mul, map_inv]
    rw [mul_comm (κ (GeneralLinear.determinant x)), mul_inv_cancel_right]
    congr 1
    apply Units.ext
    simp [GeneralLinear.reindex, Matrix.GeneralLinearGroup.val_det_apply]
  let ψ := Hecke.HeckeAlgebra.Corner.toBiInvariant (sphericalHaar Q t) (sphericalOpenSubgroup Q t)
    (sphericalOpenSubgroup_isCompact Q t) (C φ)
  have hEig' := compositeCoordinate_eigen (Module.finrank_pos.trans_eq hτ.2.1) c hshift hwrap e₀ hEig
  have hField := hFL ℓ P Q τ q r t hn' hτ hRam hLarge κ hκ b' hb' (c e₀ 0) he₀ hEig' C hC φ
  have hMatch : AreWeightedTransferMatching (algebraRestrictionEmbedding b' (t + 1))
      (κ.comp GeneralLinear.determinant)
      (algebraInductionTransferFactor
        (LocalField.residueNormalizedAbsoluteValue FP).toMonoidHom b' κ τ (c e₀ 0))
      μG' (sphericalHaar Q t) (⇑φ ∘ ρ'.symm) ψ.val := by
    have hFactor : algebraInductionTransferFactor
        (LocalField.residueNormalizedAbsoluteValue FP).toMonoidHom b' κ τ (c e₀ 0) =
        inductionTransferFactor (m := t + 1) b' κ τ (c e₀ 0) :=
      funext fun γ => algebraInductionTransferFactor_eq_inductionTransferFactor b' κ τ (c e₀ 0) γ
    rw [algebraRestrictionEmbedding_eq_restrictionEmbedding, hFactor]
    exact (areWeightedTransferMatching_iff_areKappaMatching _ _ _ _ _ _ _ _).mpr hField
  have hMass : sphericalHaar Q t
      (TwistedVanDijk.integralGL FQ (t + 1) : Set (GeneralLinear (t + 1) FQ)) = 1 := by
    rw [← sphericalOpenSubgroup_eq_integralGL Q t]
    exact sphericalHaar_self Q t
  exact areWeightedTransferMatching_compositeConstantTerm hm hσ hτ c hc hc' hshift hwrap b b'
    κ (map_eq_one_of_ker_eq_normSubgroup κ hκ) e₀ hEig x hxEmbedding
    (κ.comp GeneralLinear.determinant) (κ.comp GeneralLinear.determinant) hω μG μG' hMeasure
    μH hLevi (sphericalHaar Q t) hMass _ _ hφ ψ.val hMatch

end Langlands.TraceFormula
