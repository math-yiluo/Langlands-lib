import Langlands.BaseChange.TwistedSupercuspidalCuspFormMatchingStatement
import Langlands.BaseChange.ConcordanceRingEquiv
import Langlands.TraceFormula.RegularMatchedFiniteTensor
import Langlands.TraceFormula.WeilSummandLocalFactor
import Langlands.VirtualRepresentation.Supercuspidal.FieldTransport

/-! # The auxiliary matched cusp forms in actual finite-place coordinates -/

noncomputable section

open MeasureTheory
open Langlands.BaseChange Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands Langlands.Hecke
open scoped NumberField FiniteExtension

universe u v w

namespace Langlands.BaseChange.HasVanishingConstantTerms

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- Pullback by an isomorphism of topological fields preserves vanishing constant terms. -/
theorem comp_fieldEquiv {F : Type u} {E : Type v} [Field F] [Field E]
    [TopologicalSpace F] [TopologicalSpace E] [IsTopologicalRing F] [IsTopologicalRing E]
    {n : ℕ} (e : F ≃+* E) (he : Continuous e) (he' : Continuous e.symm)
    {f : GeneralLinear n E → ℂ} (hf : HasVanishingConstantTerms f) :
    HasVanishingConstantTerms (f ∘ GeneralLinear.fieldEquiv n e he he') := by
  let : MeasurableSpace (GeneralLinear n F) := borel _
  let : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear n E) := borel _
  let : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
  intro B hB μ hμ
  let : μ.IsHaarMeasure := hμ
  let c := GeneralLinear.fieldEquiv n e he he'
  let d₀ := (c.toMulEquiv.subgroupMap (B.unipotentSubgroup F)).trans
    (MulEquiv.subgroupCongr (B.unipotentSubgroup_map_fieldEquiv e he he'))
  let d : B.unipotentSubgroup F ≃ₜ* B.unipotentSubgroup E :=
    { toMulEquiv := d₀
      continuous_toFun := (c.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (c.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  let dm := d.toHomeomorph.toMeasurableEquiv
  have hd : MeasurePreserving dm μ (μ.map d) :=
    ⟨d.continuous.measurable, rfl⟩
  obtain ⟨hi, hzero⟩ := hf B hB (μ.map d) (d.isHaarMeasure_map μ)
  have hcomp (x y : GeneralLinear n F) (z : B.unipotentSubgroup F) :
      f (c (x * z.1 * y)) = f (c x * (d z).1 * c y) := by rw [map_mul, map_mul]; rfl
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · refine ((hd.integrable_comp_emb dm.measurableEmbedding).2 (hi (c x) (c y))).congr ?_
    exact Filter.Eventually.of_forall fun z => (hcomp x y z).symm
  · change ∫ z : B.unipotentSubgroup F, f (c (x * z.1 * y)) ∂μ = 0
    simp only [hcomp]
    exact (hd.integral_comp' (fun z => f (c x * z.1 * c y))).trans (hzero (c x) (c y))

end Langlands.BaseChange.HasVanishingConstantTerms

namespace Langlands.TraceFormula

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

private local instance auxiliaryCuspBorelMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance auxiliaryCuspBorelSpace {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : BorelSpace (GeneralLinear n R) := ⟨rfl⟩

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (n : ℕ) (v : FinitePlace K)

local notation "Fv" => v.adicCompletion K
local notation "Ev" => LocalBaseChangeAlgebra K L (Sum.inr v)
local notation "Q" => FinitePlacesAbove L v
local notation "PF" => GeneralLinear n Fv
local notation "PE" => GeneralLinear n Ev

private local instance auxiliaryCuspAlgebra : Algebra Fv Ev :=
  LocalBaseChangeAlgebra.algebra K L (.inr v)
private local instance auxiliaryCuspModuleTopology : IsModuleTopology Fv Ev :=
  LocalBaseChangeAlgebra.isModuleTopology K L (.inr v)
private local instance auxiliaryCuspModuleFinite : Module.Finite Fv Ev :=
  LocalBaseChangeAlgebra.moduleFinite K L (.inr v)
private local instance auxiliaryCuspUpperT2 : T2Space PE := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact generalLinear_t2Space_of_finite Fv Ev n
private local instance auxiliaryCuspUpperLC : LocallyCompactSpace PE := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact generalLinear_locallyCompactSpace_of_finite Fv Ev n
private local instance auxiliaryCuspUpperTD : TotallyDisconnectedSpace PE := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact generalLinear_totallyDisconnectedSpace_of_finite Fv Ev n

/-- The equivalence from the completed algebra's matrix group to the single actual completion. -/
def uniqueFiniteLocalMatrixEquiv (q : Q) (hq : ∀ q' : Q, q' = q) :
    PE ≃ₜ* FiniteLocalGL L n q.1 :=
  generalLinearRingEquiv (localPlaceAboveEquiv K L v q hq).toRingEquiv
    (continuous_localPlaceAboveEquiv K L v q hq) (continuous_localPlaceAboveEquiv_symm K L v q hq)

theorem uniqueFiniteLocalMatrixEquiv_apply (q : Q) (hq : ∀ q' : Q, q' = q) (x : PE) :
    uniqueFiniteLocalMatrixEquiv K L n v q hq x = finiteTensorGLCoordinates K L v n x q := by
  rw [finiteWeilMatrixCoordinates_apply]
  apply Units.ext
  rfl

variable (σ : L ≃ₐ[K] L) (l : ℕ)

local notation "τv" => (localGalois K L σ (Sum.inr v) : Ev ≃ₐ[Fv] Ev)
local notation "c" => uniqueFiniteLocalMatrixEquiv K L n v

/-- Local matched cusp forms at the unique extension place, with the exact actual upper
factor and a nonzero twisted trace of its grouped test. -/
def AuxiliaryCuspFormTensorStatement : Prop :=
  TwistedSupercuspidalCuspFormMatchingStatement.{u, u, w} →
  IsCyclicAlgebra σ l → 0 < n →
  ∀ (q : Q) (hq : ∀ q' : Q, q' = q)
    {V : Type w} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (FiniteLocalGL L n q.1) V),
    GeneralLinear.IsSupercuspidal ρ → ρ.IsIrreducible →
    ∀ (A : SigmaIntertwiner τv n (ρ.comp (c q hq).toMonoidHom))
      (μF : Measure PF) [μF.IsHaarMeasure] (μE : Measure PE) [μE.IsHaarMeasure],
      ∃ (hρ : IsAdmissible (ρ.comp (c q hq).toMonoidHom))
        (a : ∀ q' : Q, SchwartzBruhat (FiniteLocalGL L n q'.1)) (f : SchwartzBruhat PF),
        HasVanishingConstantTerms (a q : FiniteLocalGL L n q.1 → ℂ) ∧
        HasVanishingConstantTerms (f : PF → ℂ) ∧
        AreConcordant (F := Fv) τv l μF μE (finiteWeilProductTest K L n v a) f ∧
        twistedDistribution μE (ρ.comp (c q hq).toMonoidHom) hρ A.toLinearMap
          (finiteWeilProductTest K L n v a) ≠ 0

theorem auxiliaryCuspFormTensor : AuxiliaryCuspFormTensorStatement.{u, w} K L n v σ l := by
  classical
  intro hCusp hcyc hn q hq V _ _ ρ hsc hi A μF hF μE hE
  let e := localPlaceAboveEquiv K L v q hq
  let hfield : IsField Ev := e.toRingEquiv.toMulEquiv.isField (Field.toIsField _)
  let ringEv : CommRing Ev := inferInstance
  let : Field Ev :=
    { ringEv, hfield.toSemifield with
      qsmul := _
      qsmul_def := fun _ _ => rfl }
  let : ValuativeRel Fv := FiniteCompletion.valuativeRel v
  let : IsNonarchimedeanLocalField Fv := FiniteCompletion.isNonarchimedeanLocalField v
  let : CharZero Fv := charZero_of_injective_algebraMap (algebraMap K Fv).injective
  let : μF.IsHaarMeasure := hF
  let : μE.IsHaarMeasure := hE
  let eTop := GeneralLinear.fieldEquiv n e.toRingEquiv
    (continuous_localPlaceAboveEquiv K L v q hq) (continuous_localPlaceAboveEquiv_symm K L v q hq)
  let τ : Representation ℂ PE V := ρ.comp (c q hq).toMonoidHom
  have hτ : GeneralLinear.IsSupercuspidal τ :=
    GeneralLinear.isSupercuspidal_comp_fieldEquiv n e.toRingEquiv
      (continuous_localPlaceAboveEquiv K L v q hq) (continuous_localPlaceAboveEquiv_symm K L v q hq)
      ρ hsc
  have hI : τ.IsIrreducible := CuspidalSupport.isIrreducible_comp_of_surjective ρ (hρ := hi)
    (c q hq).toMonoidHom (c q hq).surjective
  let σv : Ev ≃ₐ[Fv] Ev := τv
  have hcyc' : IsCyclicAlgebra σv l := isCyclicAlgebra_localGalois K L σ l (.inr v) hcyc
  obtain ⟨φ, f, hφ, hf, hmatch, hne⟩ := hCusp Fv Ev σv l n hcyc' hn τ hτ hI A μF μE
  let b := TestFunction.pullback eTop.symm.toHomeomorph φ
  let a (q' : Q) : SchwartzBruhat (FiniteLocalGL L n q'.1) := (hq q').symm ▸ b
  have ha : a q = b := by simp only [a]
  have hprod : finiteWeilProductTest K L n v a = φ := by
    let : Unique Q := ⟨⟨q⟩, hq⟩
    ext x
    change (∏ j, a j (finiteTensorGLCoordinates K L v n x j)) = φ x
    rw [Fintype.prod_unique]
    change a q (finiteTensorGLCoordinates K L v n x q) = φ x
    rw [ha, ← uniqueFiniteLocalMatrixEquiv_apply K L n v q hq]
    exact congrArg φ (eTop.symm_apply_apply x)
  refine ⟨hτ.1, a, f, ?_, hf, ?_, ?_⟩
  · rw [ha]
    exact hφ.comp_fieldEquiv e.toRingEquiv.symm
      (continuous_localPlaceAboveEquiv_symm K L v q hq) (continuous_localPlaceAboveEquiv K L v q hq)
  · rw [hprod]
    exact hmatch
  · rw [hprod]
    exact hne

end Langlands.TraceFormula
