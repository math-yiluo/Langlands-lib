import Langlands.TraceFormula.CyclicEllipticDetection
import Langlands.TraceFormula.CyclicFieldGlobalizationProof
import Langlands.LocalField.FiniteExtensionModuleTopology

/-! # Tempered twisted traces detect σ-elliptic orbital integrals

See `SigmaEllipticTemperedOrbitalVanishing.md`.
-/

noncomputable section

open MeasureTheory

namespace Langlands.TraceFormula

open BaseChange Global HarmonicAnalysis JacquetLanglands Langlands.QuotientIntegration

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

universe uF uE uW

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Let `E/F` be a cyclic extension of nonarchimedean local fields of characteristic zero with
generator `σ` of order `l`. If a Schwartz–Bruhat function `φ` on `GL_{r+1}(E)` kills the
twisted traces of all irreducible admissible tempered representations for every intertwiner
with the `σ`-conjugate, then its σ-orbital integral vanishes at every σ-elliptic element, for
all compatible measures. The adelic localization statement is a hypothesis. -/
theorem sigmaEllipticOrbitalIntegral_eq_zero_of_tempered
    (hL : GeneralLinearWeilAdelicLocalizationStatement.{0})
    (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (E : Type uE) [Field E] [Algebra F E] [TopologicalSpace E]
    [IsTopologicalRing E] [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (l r : ℕ)
    (hE : IsCyclicAlgebra σ l) :
    haveI : Module.Finite F E := hE.1
    haveI := generalLinear_t2Space_of_finite F E (r + 1)
    haveI := generalLinear_locallyCompactSpace_of_finite F E (r + 1)
    haveI := generalLinear_totallyDisconnectedSpace_of_finite F E (r + 1)
    letI : MeasurableSpace (GeneralLinear (r + 1) E) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) E) := ⟨rfl⟩
    ∀ (μ : Measure (GeneralLinear (r + 1) E)) [μ.IsHaarMeasure]
      (φ : SchwartzBruhat (GeneralLinear (r + 1) E)),
      (∀ (W : Type uW) [AddCommGroup W] [Module ℂ W]
        (π : Representation ℂ (GeneralLinear (r + 1) E) W) (hπ : IsAdmissible π),
        π.IsIrreducible → IsTemperedRep π →
          ∀ A : SigmaIntertwiner σ (r + 1) π, twistedDistribution μ π hπ A.toLinearMap φ = 0) →
      ∀ δ : GeneralLinear (r + 1) E, IsSigmaElliptic σ l δ →
        ∀ (μδ : Measure (sigmaCentralizer σ (r + 1) δ)) [μδ.IsHaarMeasure]
          [μδ.IsMulRightInvariant] (νδ : Measure (LeftQuotient (sigmaCentralizer σ (r + 1) δ))),
          IsCompatible (sigmaCentralizer σ (r + 1) δ) μ μδ νδ →
            sigmaOrbitalIntegral σ (r + 1) δ νδ (φ : GeneralLinear (r + 1) E → ℂ) = 0 := by
  classical
  intro μ _ φ hzero δ hδ μδ _ _ νδ hν
  have : Module.Finite F E := hE.1
  let : MeasurableSpace (GeneralLinear (r + 1) E) := borel _
  have : BorelSpace (GeneralLinear (r + 1) E) := ⟨rfl⟩
  by_contra hne
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, (Nat.succ_pred_eq_of_pos hE.pos).symm⟩
  obtain ⟨K, L, fK, fL, nK, nL, aKL, σK, hσK, -,
    ⟨v₀, -, eEraw, -, -, -, hTwist, heEraw, heEraw'⟩, hSplit, -⟩ :=
    cyclicFieldGlobalization.{uF, uE} F E σ (m + 1) hE (Field.toIsField E)
  have : FiniteDimensional K L := hσK.1
  obtain ⟨p₁, hp₁, -, c₁, hc₁⟩ := hSplit {v₀} 0
  obtain ⟨p₂, hp₂, -, c₂, hc₂⟩ := hSplit {v₀, p₁} 0
  have h₀₁ : v₀ ≠ p₁ := fun h => hp₁ (by simp [h])
  have h₀₂ : v₀ ≠ p₂ := fun h => hp₂ (by simp [h])
  have h₁₂ : p₁ ≠ p₂ := fun h => hp₂ (by simp [h])
  let : ValuativeRel E := LocalField.FiniteExtension.valuativeRel F E
  have : IsNonarchimedeanLocalField E :=
    LocalField.FiniteExtension.isLocalField_of_isModuleTopology F E
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let eE : LocalBaseChangeAlgebra K L (.inr v₀) ≃+* E := eEraw
  have he : Continuous eE := heEraw
  have he' : Continuous eE.symm := heEraw'
  have heσ : ∀ z, eE (localGalois K L σK (.inr v₀) z) = σ (eE z) := hTwist
  exact cyclicEllipticDetection_false K L r m hL σK hσK v₀ p₁ p₂ h₀₁ h₀₂ h₁₂ σ hE eE he he' heσ
    c₁ (fun z => hc₁ z) c₂ (fun z => hc₂ z) μ φ hzero δ hδ μδ νδ hν hne

end Langlands.TraceFormula
