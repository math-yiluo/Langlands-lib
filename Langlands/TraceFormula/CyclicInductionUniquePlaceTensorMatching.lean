import Langlands.BaseChange.CyclicInductionMatchingRingEquiv
import Langlands.BaseChange.RestrictionMatrixBaseChange
import Langlands.TraceFormula.CyclicInductionInertSphericalTensorMatching
import Langlands.TraceFormula.RegularMatchedFiniteTensor

/-! # Transport of local cyclic induction tests at a unique upper place -/

noncomputable section

open IsDedekindDomain MeasureTheory
open Langlands.BaseChange Langlands.GeneralLinear Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

private local instance {A : Type u} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    MeasurableSpace (GeneralLinear n A) := borel _
private local instance {A : Type u} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    BorelSpace (GeneralLinear n A) := ⟨rfl⟩

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] (v : Langlands.Global.FinitePlace K)
  (w : FinitePlacesAbove L v) (hw : ∀ q, q = w)

set_option hygiene false in local notation "Fᵥ" => v.adicCompletion K
set_option hygiene false in local notation "Eᵥ" => LocalBaseChangeAlgebra K L (.inr v)
set_option hygiene false in local notation "E𝓌" => w.1.adicCompletion L
set_option hygiene false in local notation "W" => FinitePlacesAbove L v
set_option hygiene false in local notation "e" => tensorUniqueCompletion v w hw

private local instance : Algebra Fᵥ Eᵥ := LocalBaseChangeAlgebra.algebra K L (.inr v)
private local instance : ValuativeRel Fᵥ := FiniteCompletion.valuativeRel v
private local instance : IsNonarchimedeanLocalField Fᵥ := FiniteCompletion.isNonarchimedeanLocalField v
private local instance : w.1.asIdeal.LiesOver v.asIdeal := w.2

/-- The matrix-group equivalence induced by identifying a tensor algebra
with its unique upper completion. -/
def finiteTensorUniqueMatrixEquiv (n : ℕ) : GeneralLinear n Eᵥ ≃ₜ* GeneralLinear n E𝓌 :=
  have h := tensorUniqueCompletion_bicontinuous v w hw
  generalLinearRingEquiv (e).toRingEquiv h.1 h.2

theorem finiteTensorUniqueMatrixEquiv_apply (n : ℕ) (g : GeneralLinear n Eᵥ) :
    finiteTensorUniqueMatrixEquiv v w hw n g = finiteTensorGLCoordinates K L v n g w := by
  rw [finiteWeilMatrixCoordinates_apply]
  rfl

set_option maxHeartbeats 1300000 in
/-- The product Haar measure at a place with one completion projects
to the mass-one Haar measure on that completion. -/
theorem finiteWeilProductHaar_map_unique (n : ℕ) :
    (finiteWeilProductHaar K L n v).map (finiteTensorUniqueMatrixEquiv v w hw n) =
      finiteIntegralHaar L n w.1 := by
  classical
  let c := finiteTensorGLCoordinates K L v n
  let ν : ∀ q : W, Measure (GeneralLinear n (q.1.adicCompletion L)) :=
    fun q => finiteIntegralHaar L n q.1
  let : ∀ q : W, SecondCountableTopology (GeneralLinear n (q.1.adicCompletion L)) := fun q => by
    let := FiniteCompletion.valuativeRel q.1
    let := FiniteCompletion.isNonarchimedeanLocalField q.1
    exact LocalFieldTopology.generalLinear_secondCountableTopology (q.1.adicCompletion L) n
  let : ∀ q : W, SigmaFinite (ν q) := fun q => by
    let := FiniteCompletion.valuativeRel q.1
    let := FiniteCompletion.isNonarchimedeanLocalField q.1
    let := LocalFieldTopology.generalLinear_sigmaCompactSpace (q.1.adicCompletion L) n
    infer_instance
  have hFn : ⇑(finiteTensorUniqueMatrixEquiv v w hw n) = Function.eval w ∘ c :=
    funext (finiteTensorUniqueMatrixEquiv_apply v w hw n)
  have hMap : (finiteWeilProductHaar K L n v).map c = Measure.pi ν :=
    finiteWeilProductHaar_map K L n v
  have hc : Measurable (c : GeneralLinear n Eᵥ → ∀ q : W, GeneralLinear n (q.1.adicCompletion L)) :=
    c.continuous.measurable
  have hEval : Measurable (Function.eval w :
      (∀ q : W, GeneralLinear n (q.1.adicCompletion L)) → GeneralLinear n E𝓌) :=
    measurable_pi_apply w
  rw [hFn, ← Measure.map_map hEval hc, hMap, Measure.pi_map_eval]
  have hErase : (Finset.univ : Finset W).erase w = ∅ := by
    ext q
    rw [hw q]
    simp
  rw [hErase, Finset.prod_empty, one_smul]

/-- The unique completion's normalized measure pulls back to the tensor measure. -/
theorem finiteIntegralHaar_map_unique_symm (n : ℕ) :
    (finiteIntegralHaar L n w.1).map (finiteTensorUniqueMatrixEquiv v w hw n).symm =
      finiteWeilProductHaar K L n v := by
  let g := finiteTensorUniqueMatrixEquiv v w hw n
  calc
    _ = ((finiteWeilProductHaar K L n v).map g).map g.symm :=
      congrArg (Measure.map g.symm) (finiteWeilProductHaar_map_unique v w hw n).symm
    _ = _ := MeasurableEquiv.map_map_symm g.symm.toHomeomorph.toMeasurableEquiv

variable {d n : ℕ} (b : Module.Basis (Fin d) K L)

omit [FiniteDimensional K L] in
private theorem transportedBasis_apply (j : Fin d) :
    (e) ((b.baseChange Fᵥ) j) = inductionBasisAtUniquePlace w hw b j := by
  change (e) ((b.baseChange Fᵥ) j) = uniquePlaceTensorEquiv w hw ((b.baseChange Fᵥ) j)
  rw [uniquePlaceTensorEquiv_apply]
  rfl

omit [FiniteDimensional K L] in
private theorem transportedBasis_repr (x : Eᵥ) (j : Fin d) :
    (inductionBasisAtUniquePlace w hw b).repr ((e) x) j = (b.baseChange Fᵥ).repr x j := by
  unfold inductionBasisAtUniquePlace
  rw [Module.Basis.map_repr]
  have he : (e) x = uniquePlaceTensorEquiv w hw x := by
    rw [uniquePlaceTensorEquiv_apply]
    rfl
  rw [he]
  change (b.baseChange Fᵥ).repr ((uniquePlaceTensorEquiv w hw).symm (uniquePlaceTensorEquiv w hw x)) j = _
  rw [AlgEquiv.symm_apply_apply]

omit [FiniteDimensional K L] in
/-- The rational restriction basis transported to the unique completion
gives the same restriction matrix as the tensor basis. -/
theorem restrictionEmbedding_finiteTensorUniqueMatrixEquiv (g : GeneralLinear n Eᵥ) :
    restrictionEmbedding (inductionBasisAtUniquePlace w hw b) n
        (finiteTensorUniqueMatrixEquiv v w hw n g) =
      algebraRestrictionEmbedding
        (show Module.Basis (Fin d) Fᵥ Eᵥ from b.baseChange Fᵥ) n g := by
  have h := restrictionOver_map
    (show Module.Basis (Fin d) Fᵥ Eᵥ from b.baseChange Fᵥ)
    (inductionBasisAtUniquePlace w hw b) (RingHom.id Fᵥ) (e).toRingHom
    (transportedBasis_apply v w hw b) (transportedBasis_repr v w hw b) g
  exact h.trans (by apply Units.ext; apply Matrix.ext; intro i j; rfl)

/-- The finite transfer factor uses the residue-normalized absolute value
for the valuation on the actual finite completion. -/
theorem cyclicInductionPlaceAbs_eq_finiteCompletionResidueAbs :
    cyclicInductionPlaceAbs (.inr v) =
      (LocalField.residueNormalizedAbsoluteValue Fᵥ : Fᵥ → ℝ) := by
  let P (V : ValuativeRel Fᵥ) : Prop :=
    ∀ h : @IsNonarchimedeanLocalField Fᵥ _ V inferInstance,
      cyclicInductionPlaceAbs (.inr v) =
        (@LocalField.residueNormalizedAbsoluteValue Fᵥ _ V inferInstance h : Fᵥ → ℝ)
  have hP : P (CompletionPadic.topologicalData v).valuativeRel :=
    fun _ => cyclicInductionPlaceAbs_finite_eq_residueNormalizedAbsoluteValue v
  exact (FiniteCompletion.topologicalData_valuativeRel_eq v ▸ hP) (FiniteCompletion.isNonarchimedeanLocalField v)

variable [IsGalois K L] (σ : L ≃ₐ[K] L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary) (e₀ : L)

/-- Field-level matching at a unique upper place gives weighted matching
in the tensor coordinates for the adelic normalization of the transfer factor. -/
def CyclicInductionUniquePlaceTensorMatchingStatement : Prop :=
  ∀ (νG : Measure (GeneralLinear (n * d) Fᵥ)) (νH : Measure (GeneralLinear n E𝓌))
    (φ : GeneralLinear (n * d) Fᵥ → ℂ) (f : GeneralLinear n E𝓌 → ℂ),
    AreKappaMatching (inductionBasisAtUniquePlace w hw b)
      (cyclicInductionPlaceCharacter χ hχ (.inr v)) (uniquePlaceCompletionAutEquiv w hw σ)
      (algebraMap L E𝓌 e₀) νG νH φ f →
    AreWeightedTransferMatching (algebraRestrictionEmbedding
      (show Module.Basis (Fin d) Fᵥ Eᵥ from b.baseChange Fᵥ) n)
      ((cyclicInductionPlaceCharacter χ hχ (.inr v)).comp GeneralLinear.determinant)
      (cyclicInductionPlaceFactor b χ hχ σ e₀ (.inr v)) νG
      (νH.map (finiteTensorUniqueMatrixEquiv v w hw n).symm) φ
      (f ∘ finiteTensorUniqueMatrixEquiv v w hw n)

set_option maxHeartbeats 2500000 in
theorem cyclicInductionUniquePlaceTensorMatching :
    CyclicInductionUniquePlaceTensorMatchingStatement (n := n) v w hw b σ χ hχ e₀ := by
  intro νG νH φ f hMatch
  let F := Fᵥ
  let D := Eᵥ
  let E := E𝓌
  let a : D ≃ₐ[F] E := e
  let : Field D := IsField.toField (a.toRingEquiv.toMulEquiv.isField (Field.toIsField E))
  let : IsModuleTopology F E := isModuleTopology_adicCompletion w
  have hCont := tensorUniqueCompletion_bicontinuous v w hw
  let ρ := generalLinearRingEquiv (n := n * d) (RingEquiv.refl F) continuous_id continuous_id
  let γ := finiteTensorUniqueMatrixEquiv v w hw n
  let μH := νH.map γ.symm
  let bD : Module.Basis (Fin d) F D := b.baseChange F
  let bE := inductionBasisAtUniquePlace w hw b
  let τ : D ≃ₐ[F] D := tensorFactorAut F σ
  let θ := uniquePlaceCompletionAutEquiv w hw σ
  let κ : Fˣ →* Circle := cyclicInductionPlaceCharacter χ hχ (.inr v)
  let eD : D := Algebra.TensorProduct.includeRight e₀
  have hρ : (ρ : GeneralLinear (n * d) F → GeneralLinear (n * d) F) = id := by
    funext g
    apply Units.ext
    apply Matrix.ext
    intro i j
    rfl
  have hG : νG.map ρ = νG := by rw [hρ, Measure.map_id]
  have hH : μH.map γ = νH :=
    MeasurableEquiv.map_map_symm γ.toHomeomorph.toMeasurableEquiv
  have hBasis : basisUnderRingEquiv (RingEquiv.refl F) a.toRingEquiv a.commutes bD = bE := by
    let c := basisUnderRingEquiv (RingEquiv.refl F) a.toRingEquiv a.commutes bD
    apply DFunLike.coe_injective
    funext i
    apply c.repr.injective
    apply Finsupp.ext
    intro j
    have hRepr : c.repr (a.toRingEquiv (bD i)) j = bD.repr (bD i) j :=
      basisUnderRingEquiv_repr_apply (RingEquiv.refl F) a.toRingEquiv a.commutes bD (bD i) j
    have ha : a.toRingEquiv (bD i) = bE i := transportedBasis_apply v w hw b i
    rw [← ha, hRepr, c.repr_self, bD.repr_self]
  have hScalar : a eD = algebraMap L E e₀ := by
    change (e) (1 ⊗ₜ[K] e₀) = _
    rw [tensorUniqueCompletion_tmul, map_one, one_mul]
  let Matches (b' : Module.Basis (Fin d) F E) (x : E)
      (μ : Measure (GeneralLinear (n * d) F)) (ν : Measure (GeneralLinear n E)) : Prop :=
    AreKappaMatching b' κ θ x μ ν φ f
  have hm : Matches bE (algebraMap L E e₀) νG νH := hMatch
  rw [← hG, ← hH, ← hBasis, ← hScalar] at hm
  have hp := cyclicInductionMatchingRingEquiv F D F E n d
    (RingEquiv.refl F) a.toRingEquiv continuous_id continuous_id hCont.1 hCont.2 a.commutes bD τ θ
    (tensorUniqueCompletion_congr v w hw σ) κ eD νG μH φ f hm
  have hκ : κ.comp (Units.map (RingEquiv.refl F).toMonoidHom) = κ := by
    ext g
    rfl
  change AreKappaMatching bD (κ.comp (Units.map (RingEquiv.refl F).toMonoidHom)) τ eD
    νG μH (φ ∘ ρ) (f ∘ γ) at hp
  rw [hκ, hρ, Function.comp_id, ← areWeightedTransferMatching_iff_areKappaMatching] at hp
  have hFactor : cyclicInductionPlaceFactor (m := n) b χ hχ σ e₀ (.inr v) =
      inductionTransferFactor bD κ τ eD := by
    funext x
    unfold cyclicInductionPlaceFactor
    rw [cyclicInductionPlaceAbs_eq_finiteCompletionResidueAbs v]
    exact algebraInductionTransferFactor_eq_inductionTransferFactor bD κ τ eD x
  rw [hFactor]
  exact hp

end Langlands.TraceFormula
