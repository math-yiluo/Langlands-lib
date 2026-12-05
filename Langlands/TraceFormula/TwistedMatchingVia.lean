import Langlands.TraceFormula.MatchingOrbitalProduct
import Langlands.TraceFormula.PiTwistedOrbitalProduct

/-!
# Matching of twisted orbital integrals through an isomorphism of centralizers

`TwistedMatchingVia θ θ' δ δ' Ψ μ μ' f f'` says that the twisted orbital integrals of `f` at
`δ` (for the twist `θ`) and of `f'` at `δ'` (for the twist `θ'`) converge and agree whenever the
measures on the two twisted centralizers correspond under the fixed isomorphism `Ψ`. It is the
twisted form of the Library's `OrbitalMatchingVia`, with convergence included. The module proves
that the relation is preserved by products of groups and transported by isomorphisms of the
ambient groups and by twisted conjugation. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory MeasureTheory.Measure Topology
open scoped NNReal ENNReal

namespace Langlands.TraceFormula

open Langlands.QuotientIntegration

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

section Definition

variable {G G' : Type*} [Group G] [Group G'] [TopologicalSpace G] [TopologicalSpace G']
  [IsTopologicalGroup G] [IsTopologicalGroup G']
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace G'] [BorelSpace G']

/-- Matching of the twisted orbital integrals of `f` at `δ` and of `f'` at `δ'` through a fixed
isomorphism `Ψ` of the twisted centralizers: for every right invariant Haar measure on the
twisted centralizer of `δ` and its image under `Ψ`, and all quotient measures compatible with
the ambient measures `μ` and `μ'`, both orbit functions are integrable and the two twisted
orbital integrals agree. -/
def TwistedMatchingVia (θ : G →* G) (θ' : G' →* G') (δ : G) (δ' : G')
    (Ψ : twistedCentralizer θ δ ≃ₜ* twistedCentralizer θ' δ')
    (μ : Measure G) (μ' : Measure G') (f : G → ℂ) (f' : G' → ℂ) : Prop :=
  ∀ (μC : Measure (twistedCentralizer θ δ)) [μC.IsHaarMeasure] [μC.IsMulRightInvariant]
    (μC' : Measure (twistedCentralizer θ' δ')) [μC'.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer θ δ)))
    (ν' : Measure (LeftQuotient (twistedCentralizer θ' δ'))),
    IsCompatible (twistedCentralizer θ δ) μ μC ν →
    IsCompatible (twistedCentralizer θ' δ') μ' μC' ν' → Measure.map Ψ μC = μC' →
    Integrable (twistedOrbitFunction θ δ f) ν ∧
      Integrable (twistedOrbitFunction θ' δ' f') ν' ∧
      twistedOrbitalIntegral θ δ ν f = twistedOrbitalIntegral θ' δ' ν' f'

end Definition

section Product

variable {G₁ G₂ G G₁' G₂' G' : Type*} [Group G₁] [Group G₂] [Group G]
  [Group G₁'] [Group G₂'] [Group G']
  [TopologicalSpace G₁] [TopologicalSpace G₂] [TopologicalSpace G]
  [TopologicalSpace G₁'] [TopologicalSpace G₂'] [TopologicalSpace G']
  [IsTopologicalGroup G₁] [IsTopologicalGroup G₂] [IsTopologicalGroup G]
  [IsTopologicalGroup G₁'] [IsTopologicalGroup G₂'] [IsTopologicalGroup G']

variable (D : G₁ × G₂ ≃ₜ* G) (D' : G₁' × G₂' ≃ₜ* G')
  (θ₁ : G₁ →* G₁) (θ₂ : G₂ →* G₂) (θ : G →* G)
  (θ₁' : G₁' →* G₁') (θ₂' : G₂' →* G₂') (θ' : G' →* G')
  (hθ : ∀ p, θ (D p) = D (θ₁ p.1, θ₂ p.2)) (hθ' : ∀ p, θ' (D' p) = D' (θ₁' p.1, θ₂' p.2))
  (δ : G) (δ' : G')
  (Ψ₁ : twistedCentralizer θ₁ (D.symm δ).1 ≃ₜ* twistedCentralizer θ₁' (D'.symm δ').1)
  (Ψ₂ : twistedCentralizer θ₂ (D.symm δ).2 ≃ₜ* twistedCentralizer θ₂' (D'.symm δ').2)

/-- The isomorphism of twisted centralizers assembled from isomorphisms of the twisted
centralizers of the two components in product decompositions of the ambient groups. -/
def productTwistedCentralizerEquiv : twistedCentralizer θ δ ≃ₜ* twistedCentralizer θ' δ' :=
  (twistedCentralizerProductEquiv D θ₁ θ₂ θ hθ δ).symm.trans
    ((prodSubgroupHomeomorph (twistedCentralizer θ₁ (D.symm δ).1)
        (twistedCentralizer θ₂ (D.symm δ).2)).trans
      ((Langlands.JacquetLanglands.continuousMulEquivProdCongr Ψ₁ Ψ₂).trans
        ((prodSubgroupHomeomorph (twistedCentralizer θ₁' (D'.symm δ').1)
            (twistedCentralizer θ₂' (D'.symm δ').2)).symm.trans
          (twistedCentralizerProductEquiv D' θ₁' θ₂' θ' hθ' δ'))))

omit [IsTopologicalGroup G₁] [IsTopologicalGroup G₂] [IsTopologicalGroup G]
  [IsTopologicalGroup G₁'] [IsTopologicalGroup G₂'] [IsTopologicalGroup G'] in
/-- The assembled isomorphism applies the two factor isomorphisms to the components. -/
theorem productTwistedCentralizerEquiv_apply (c : twistedCentralizer θ δ) :
    ∃ (h₁ : (D.symm c.val).1 ∈ twistedCentralizer θ₁ (D.symm δ).1)
      (h₂ : (D.symm c.val).2 ∈ twistedCentralizer θ₂ (D.symm δ).2),
      (productTwistedCentralizerEquiv D D' θ₁ θ₂ θ θ₁' θ₂' θ' hθ hθ' δ δ' Ψ₁ Ψ₂ c).val =
        D' ((Ψ₁ ⟨_, h₁⟩).val, (Ψ₂ ⟨_, h₂⟩).val) := by
  let q := (twistedCentralizerProductEquiv D θ₁ θ₂ θ hθ δ).symm c
  have hq := Subgroup.mem_prod.mp q.property
  exact ⟨hq.1, hq.2, rfl⟩

include hθ in
private theorem twistedConj_product_symm' (p : G₁ × G₂) :
    D.symm (twistedConj θ (D p) δ) =
      (twistedConj θ₁ p.1 (D.symm δ).1, twistedConj θ₂ p.2 (D.symm δ).2) := by
  apply D.injective
  rw [D.apply_symm_apply]
  change (D p)⁻¹ * δ * θ (D p) = D (p.1⁻¹ * (D.symm δ).1 * θ₁ p.1, p.2⁻¹ * (D.symm δ).2 * θ₂ p.2)
  rw [hθ]
  conv_lhs => rw [← D.apply_symm_apply δ]
  rw [← map_inv, ← map_mul, ← map_mul]
  rfl

omit [IsTopologicalGroup G₁'] [IsTopologicalGroup G₂'] [IsTopologicalGroup G'] in
include hθ in
/-- Under the product chart of the quotient, the orbit function of a tensor product is the
product of the factor orbit functions. -/
theorem twistedOrbitFunction_product_comp (f₁ : G₁ → ℂ) (f₂ : G₂ → ℂ)
    (z : LeftQuotient (twistedCentralizer θ₁ (D.symm δ).1) ×
      LeftQuotient (twistedCentralizer θ₂ (D.symm δ).2)) :
    twistedOrbitFunction θ δ (fun x => f₁ (D.symm x).1 * f₂ (D.symm x).2)
        (twistedOrbitProductHomeomorph D θ₁ θ₂ θ hθ δ z) =
      twistedOrbitFunction θ₁ (D.symm δ).1 f₁ z.1 *
        twistedOrbitFunction θ₂ (D.symm δ).2 f₂ z.2 := by
  obtain ⟨q, r⟩ := z
  induction q using Quotient.inductionOn with
  | h x =>
    induction r using Quotient.inductionOn with
    | h y =>
      rw [twistedOrbitProductHomeomorph_mk D θ₁ θ₂ θ hθ δ (x, y)]
      change f₁ (D.symm (twistedConj θ (D (x, y)) δ)).1 *
        f₂ (D.symm (twistedConj θ (D (x, y)) δ)).2 =
        f₁ (twistedConj θ₁ x (D.symm δ).1) * f₂ (twistedConj θ₂ y (D.symm δ).2)
      rw [twistedConj_product_symm' D θ₁ θ₂ θ hθ δ]

variable [T2Space G₁] [T2Space G₂] [T2Space G] [T2Space G₁'] [T2Space G₂'] [T2Space G']
  [LocallyCompactSpace G₁] [LocallyCompactSpace G₂] [LocallyCompactSpace G]
  [LocallyCompactSpace G₁'] [LocallyCompactSpace G₂'] [LocallyCompactSpace G']
  [SecondCountableTopology G₁] [SecondCountableTopology G₂] [SecondCountableTopology G]
  [SecondCountableTopology G₁'] [SecondCountableTopology G₂'] [SecondCountableTopology G']
  [MeasurableSpace G₁] [MeasurableSpace G₂] [MeasurableSpace G]
  [MeasurableSpace G₁'] [MeasurableSpace G₂'] [MeasurableSpace G']
  [BorelSpace G₁] [BorelSpace G₂] [BorelSpace G]
  [BorelSpace G₁'] [BorelSpace G₂'] [BorelSpace G']

local instance twistedMatchingSubgroupSecondCountable {X : Type*} [Group X] [TopologicalSpace X]
    [SecondCountableTopology X] (S : Subgroup X) : SecondCountableTopology S :=
  TopologicalSpace.Subtype.secondCountableTopology (S : Set X)

set_option maxHeartbeats 800000 in
/-- The product of the transported factor measures is the transport of the product measure by
the assembled isomorphism. -/
theorem map_productTwistedCentralizerEquiv
    (m₁ : Measure (twistedCentralizer θ₁ (D.symm δ).1))
    (m₂ : Measure (twistedCentralizer θ₂ (D.symm δ).2)) [SFinite m₂] :
    twistedCentralizerProductMeasure D' θ₁' θ₂' θ' hθ' δ' (Measure.map Ψ₁ m₁)
        (Measure.map Ψ₂ m₂) =
      Measure.map (productTwistedCentralizerEquiv D D' θ₁ θ₂ θ θ₁' θ₂' θ' hθ hθ' δ δ' Ψ₁ Ψ₂)
        (twistedCentralizerProductMeasure D θ₁ θ₂ θ hθ δ m₁ m₂) := by
  let E := twistedCentralizerProductEquiv D θ₁ θ₂ θ hθ δ
  let E' := twistedCentralizerProductEquiv D' θ₁' θ₂' θ' hθ' δ'
  let P := prodSubgroupHomeomorph (twistedCentralizer θ₁ (D.symm δ).1)
    (twistedCentralizer θ₂ (D.symm δ).2)
  let P' := prodSubgroupHomeomorph (twistedCentralizer θ₁' (D'.symm δ').1)
    (twistedCentralizer θ₂' (D'.symm δ').2)
  let Θ := productTwistedCentralizerEquiv D D' θ₁ θ₂ θ θ₁' θ₂' θ' hθ hθ' δ δ' Ψ₁ Ψ₂
  have hΨ₁ : Measurable (Ψ₁ : _ → _) := Ψ₁.continuous.measurable
  have hΨ₂ : Measurable (Ψ₂ : _ → _) := Ψ₂.continuous.measurable
  have hE : Measurable (E : _ → _) := E.continuous.measurable
  have hE' : Measurable (E' : _ → _) := E'.continuous.measurable
  have hP : Measurable (P.symm : _ → _) := P.symm.continuous.measurable
  have hP' : Measurable (P'.symm : _ → _) := P'.symm.continuous.measurable
  have hΘ : Measurable (Θ : _ → _) := Θ.continuous.measurable
  change Measure.map E' (Measure.map P'.symm ((Measure.map Ψ₁ m₁).prod (Measure.map Ψ₂ m₂))) =
    Measure.map Θ (Measure.map E (Measure.map P.symm (m₁.prod m₂)))
  rw [Measure.map_prod_map m₁ m₂ hΨ₁ hΨ₂, Measure.map_map hP' (hΨ₁.prodMap hΨ₂),
    Measure.map_map hE' (hP'.comp (hΨ₁.prodMap hΨ₂)), Measure.map_map hE hP,
    Measure.map_map hΘ (hE.comp hP)]
  congr 1
  funext x
  change E' (P'.symm (Ψ₁ x.1, Ψ₂ x.2)) =
    E' (P'.symm (Langlands.JacquetLanglands.continuousMulEquivProdCongr Ψ₁ Ψ₂
      (P (E.symm (E (P.symm x))))))
  rw [E.symm_apply_apply, P.apply_symm_apply]
  rfl

variable {D D' θ₁ θ₂ θ θ₁' θ₂' θ' hθ hθ' δ δ' Ψ₁ Ψ₂}

set_option maxHeartbeats 1600000 in
/-- Twisted matching through isomorphisms of twisted centralizers is preserved by products:
if the two components match through `Ψ₁` and `Ψ₂` and the component twisted centralizers on
the first side are commutative, the tensor products match through the assembled
isomorphism. -/
theorem TwistedMatchingVia.prod
    (hc₁ : Continuous θ₁) (hc₂ : Continuous θ₂) (hc : Continuous θ)
    (hc₁' : Continuous θ₁') (hc₂' : Continuous θ₂') (hc' : Continuous θ')
    {μ₁ : Measure G₁} {μ₂ : Measure G₂} {μ₁' : Measure G₁'} {μ₂' : Measure G₂'}
    [μ₁.IsHaarMeasure] [μ₁.IsMulRightInvariant] [μ₂.IsHaarMeasure] [μ₂.IsMulRightInvariant]
    [μ₁'.IsHaarMeasure] [μ₁'.IsMulRightInvariant] [μ₂'.IsHaarMeasure] [μ₂'.IsMulRightInvariant]
    {f₁ : G₁ → ℂ} {f₂ : G₂ → ℂ} {f₁' : G₁' → ℂ} {f₂' : G₂' → ℂ}
    (h₁ : TwistedMatchingVia θ₁ θ₁' (D.symm δ).1 (D'.symm δ').1 Ψ₁ μ₁ μ₁' f₁ f₁')
    (h₂ : TwistedMatchingVia θ₂ θ₂' (D.symm δ).2 (D'.symm δ').2 Ψ₂ μ₂ μ₂' f₂ f₂')
    (hcomm₁ : ∀ x y : twistedCentralizer θ₁ (D.symm δ).1, x * y = y * x)
    (hcomm₂ : ∀ x y : twistedCentralizer θ₂ (D.symm δ).2, x * y = y * x) :
    TwistedMatchingVia θ θ' δ δ'
      (productTwistedCentralizerEquiv D D' θ₁ θ₂ θ θ₁' θ₂' θ' hθ hθ' δ δ' Ψ₁ Ψ₂)
      (Measure.map D (μ₁.prod μ₂)) (Measure.map D' (μ₁'.prod μ₂'))
      (fun x => f₁ (D.symm x).1 * f₂ (D.symm x).2)
      (fun x => f₁' (D'.symm x).1 * f₂' (D'.symm x).2) := by
  intro μC _ _ μC' _ ν ν' hν hν' hmap
  have hC₁ : IsClosed (twistedCentralizer θ₁ (D.symm δ).1 : Set G₁) :=
    isClosed_twistedCentralizer θ₁ hc₁ _
  have hC₂ : IsClosed (twistedCentralizer θ₂ (D.symm δ).2 : Set G₂) :=
    isClosed_twistedCentralizer θ₂ hc₂ _
  have hC : IsClosed (twistedCentralizer θ δ : Set G) := isClosed_twistedCentralizer θ hc _
  have hC₁' : IsClosed (twistedCentralizer θ₁' (D'.symm δ').1 : Set G₁') :=
    isClosed_twistedCentralizer θ₁' hc₁' _
  have hC₂' : IsClosed (twistedCentralizer θ₂' (D'.symm δ').2 : Set G₂') :=
    isClosed_twistedCentralizer θ₂' hc₂' _
  have hC' : IsClosed (twistedCentralizer θ' δ' : Set G') := isClosed_twistedCentralizer θ' hc' _
  have : LocallyCompactSpace (twistedCentralizer θ₁ (D.symm δ).1) := hC₁.locallyCompactSpace
  have : LocallyCompactSpace (twistedCentralizer θ₂ (D.symm δ).2) := hC₂.locallyCompactSpace
  have : LocallyCompactSpace (twistedCentralizer θ δ) := hC.locallyCompactSpace
  have : LocallyCompactSpace (twistedCentralizer θ₁' (D'.symm δ').1) := hC₁'.locallyCompactSpace
  have : LocallyCompactSpace (twistedCentralizer θ₂' (D'.symm δ').2) := hC₂'.locallyCompactSpace
  let m₁ : Measure (twistedCentralizer θ₁ (D.symm δ).1) := Measure.haar
  let m₂ : Measure (twistedCentralizer θ₂ (D.symm δ).2) := Measure.haar
  have : m₁.IsMulRightInvariant := isMulRightInvariant_of_forall_mul_comm m₁ hcomm₁
  have : m₂.IsMulRightInvariant := isMulRightInvariant_of_forall_mul_comm m₂ hcomm₂
  obtain ⟨a, ha0, ha⟩ := exists_eq_smul_of_isMulRightInvariant
    (twistedCentralizerProductMeasure D θ₁ θ₂ θ hθ δ m₁ m₂) μC
  let n₁ : Measure (twistedCentralizer θ₁ (D.symm δ).1) := a • m₁
  have : n₁.IsHaarMeasure := IsHaarMeasure.nnreal_smul m₁ ha0
  have : n₁.IsMulRightInvariant := isMulRightInvariant_of_forall_mul_comm n₁ hcomm₁
  have hP : twistedCentralizerProductMeasure D θ₁ θ₂ θ hθ δ n₁ m₂ = μC := by
    rw [ha]
    unfold twistedCentralizerProductMeasure productSubgroupMeasure
    rw [Measure.prod_smul_left, Measure.map_smul, Measure.map_smul]
    · exact (map_continuous _).measurable.aemeasurable
    · exact (map_continuous _).measurable.aemeasurable
  obtain ⟨ν₁, hν₁⟩ := compatibleMeasureExists (twistedCentralizer θ₁ (D.symm δ).1) hC₁ μ₁ n₁
  obtain ⟨ν₂, hν₂⟩ := compatibleMeasureExists (twistedCentralizer θ₂ (D.symm δ).2) hC₂ μ₂ m₂
  obtain ⟨hcompat, hfactor⟩ := twistedOrbitalProduct D θ₁ θ₂ θ hθ δ μ₁ μ₂ n₁ m₂ ν₁ ν₂
    hC₁ hC₂ hν₁ hν₂
  clear ha
  subst hP
  have hνeq := hν.unique hC hcompat
  let n₁' : Measure (twistedCentralizer θ₁' (D'.symm δ').1) := Measure.map Ψ₁ n₁
  let m₂' : Measure (twistedCentralizer θ₂' (D'.symm δ').2) := Measure.map Ψ₂ m₂
  have : n₁'.IsHaarMeasure := Ψ₁.isHaarMeasure_map n₁
  have : m₂'.IsHaarMeasure := Ψ₂.isHaarMeasure_map m₂
  have : n₁'.IsMulRightInvariant := isMulRightInvariant_map Ψ₁ n₁
  have : m₂'.IsMulRightInvariant := isMulRightInvariant_map Ψ₂ m₂
  obtain ⟨ν₁', hν₁'⟩ := compatibleMeasureExists (twistedCentralizer θ₁' (D'.symm δ').1) hC₁' μ₁' n₁'
  obtain ⟨ν₂', hν₂'⟩ := compatibleMeasureExists (twistedCentralizer θ₂' (D'.symm δ').2) hC₂' μ₂' m₂'
  obtain ⟨hcompat', hfactor'⟩ := twistedOrbitalProduct D' θ₁' θ₂' θ' hθ' δ' μ₁' μ₂' n₁' m₂'
    ν₁' ν₂' hC₁' hC₂' hν₁' hν₂'
  have hP' : twistedCentralizerProductMeasure D' θ₁' θ₂' θ' hθ' δ' n₁' m₂' = μC' := by
    rw [← hmap]
    exact map_productTwistedCentralizerEquiv D D' θ₁ θ₂ θ θ₁' θ₂' θ' hθ hθ' δ δ' Ψ₁ Ψ₂ n₁ m₂
  clear hmap
  subst hP'
  have hνeq' := hν'.unique hC' hcompat'
  obtain ⟨hi₁, hi₁', he₁⟩ := h₁ n₁ n₁' ν₁ ν₁' hν₁ hν₁' rfl
  obtain ⟨hi₂, hi₂', he₂⟩ := h₂ m₂ m₂' ν₂ ν₂' hν₂ hν₂' rfl
  have := leftQuotient_locallyCompactSpace (twistedCentralizer θ₁ (D.symm δ).1)
  have := leftQuotient_locallyCompactSpace (twistedCentralizer θ₂ (D.symm δ).2)
  have := leftQuotient_locallyCompactSpace (twistedCentralizer θ₁' (D'.symm δ').1)
  have := leftQuotient_locallyCompactSpace (twistedCentralizer θ₂' (D'.symm δ').2)
  have := (leftQuotient_isOpenQuotientMap (twistedCentralizer θ₁ (D.symm δ).1)).secondCountableTopology
  have := (leftQuotient_isOpenQuotientMap (twistedCentralizer θ₂ (D.symm δ).2)).secondCountableTopology
  have := (leftQuotient_isOpenQuotientMap
    (twistedCentralizer θ₁' (D'.symm δ').1)).secondCountableTopology
  have := (leftQuotient_isOpenQuotientMap
    (twistedCentralizer θ₂' (D'.symm δ').2)).secondCountableTopology
  have := hν₁.regular
  have := hν₂.regular
  have := hν₁'.regular
  have := hν₂'.regular
  refine ⟨?_, ?_, ?_⟩
  · rw [hνeq]
    unfold twistedOrbitProductMeasure
    refine (integrable_map_equiv (twistedOrbitProductHomeomorph D θ₁ θ₂ θ hθ δ).toMeasurableEquiv
      _).mpr ?_
    refine (hi₁.mul_prod hi₂).congr (Filter.Eventually.of_forall fun z => ?_)
    exact (twistedOrbitFunction_product_comp D θ₁ θ₂ θ hθ δ f₁ f₂ z).symm
  · rw [hνeq']
    unfold twistedOrbitProductMeasure
    refine (integrable_map_equiv
      (twistedOrbitProductHomeomorph D' θ₁' θ₂' θ' hθ' δ').toMeasurableEquiv _).mpr ?_
    refine (hi₁'.mul_prod hi₂').congr (Filter.Eventually.of_forall fun z => ?_)
    exact (twistedOrbitFunction_product_comp D' θ₁' θ₂' θ' hθ' δ' f₁' f₂' z).symm
  · calc twistedOrbitalIntegral θ δ ν (fun x => f₁ (D.symm x).1 * f₂ (D.symm x).2)
        = twistedOrbitalIntegral θ₁ (D.symm δ).1 ν₁ f₁ *
            twistedOrbitalIntegral θ₂ (D.symm δ).2 ν₂ f₂ := by
          rw [hνeq]
          exact hfactor f₁ f₂
      _ = twistedOrbitalIntegral θ₁' (D'.symm δ').1 ν₁' f₁' *
            twistedOrbitalIntegral θ₂' (D'.symm δ').2 ν₂' f₂' := congrArg₂ (· * ·) he₁ he₂
      _ = twistedOrbitalIntegral θ' δ' ν' (fun x => f₁' (D'.symm x).1 * f₂' (D'.symm x).2) := by
          rw [hνeq']
          exact (hfactor' f₁' f₂').symm

end Product

section Congr

variable {G G' : Type*} [Group G] [Group G'] [TopologicalSpace G] [TopologicalSpace G']
  [IsTopologicalGroup G] [IsTopologicalGroup G']
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace G'] [BorelSpace G']

/-- Twisted matching depends on the isomorphism of centralizers only through its values. -/
theorem TwistedMatchingVia.congr {θ : G →* G} {θ' : G' →* G'} {δ : G} {δ' : G'}
    {Ψ Ψ₀ : twistedCentralizer θ δ ≃ₜ* twistedCentralizer θ' δ'} {μ : Measure G}
    {μ' : Measure G'} {f g : G → ℂ} {f' g' : G' → ℂ}
    (h : TwistedMatchingVia θ θ' δ δ' Ψ μ μ' f f') (hΨ : ∀ c, Ψ₀ c = Ψ c)
    (hf : ∀ x, f x = g x) (hf' : ∀ x, f' x = g' x) :
    TwistedMatchingVia θ θ' δ δ' Ψ₀ μ μ' g g' := by
  have hfg : f = g := funext hf
  have hfg' : f' = g' := funext hf'
  have hΨ' : (Ψ₀ : twistedCentralizer θ δ → twistedCentralizer θ' δ') = Ψ := funext hΨ
  subst hfg hfg'
  intro μC _ _ μC' _ ν ν' hν hν' hmap
  rw [hΨ'] at hmap
  exact h μC μC' ν ν' hν hν' hmap

end Congr

section Equiv

variable {G G' H H' : Type*} [Group G] [Group G'] [Group H] [Group H']
  [TopologicalSpace G] [TopologicalSpace G'] [TopologicalSpace H] [TopologicalSpace H']
  [IsTopologicalGroup G] [IsTopologicalGroup G'] [IsTopologicalGroup H] [IsTopologicalGroup H']
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace G'] [BorelSpace G']
  [MeasurableSpace H] [BorelSpace H] [MeasurableSpace H'] [BorelSpace H']

variable (ψ : G ≃ₜ* H) (ψ' : G' ≃ₜ* H') (θ : G →* G) (θ' : G' →* G') (η : H →* H)
  (η' : H' →* H') (hψ : ∀ x, ψ (θ x) = η (ψ x)) (hψ' : ∀ x, ψ' (θ' x) = η' (ψ' x))
  (δ : G) (δ' : G')

/-- An isomorphism of the twisted centralizers of `ψ δ` and `ψ' δ'`, pulled back along the
ambient isomorphisms `ψ` and `ψ'`. -/
def pullbackTwistedCentralizerEquiv
    (Ψ : twistedCentralizer η (ψ δ) ≃ₜ* twistedCentralizer η' (ψ' δ')) :
    twistedCentralizer θ δ ≃ₜ* twistedCentralizer θ' δ' :=
  (Langlands.BaseChange.twistedCentralizerEquiv ψ θ η hψ δ).trans
    (Ψ.trans (Langlands.BaseChange.twistedCentralizerEquiv ψ' θ' η' hψ' δ').symm)

theorem pullbackTwistedCentralizerEquiv_apply
    (Ψ : twistedCentralizer η (ψ δ) ≃ₜ* twistedCentralizer η' (ψ' δ'))
    (c : twistedCentralizer θ δ) :
    ψ' (pullbackTwistedCentralizerEquiv ψ ψ' θ θ' η η' hψ hψ' δ δ' Ψ c : G') =
      (Ψ ⟨ψ c, (Langlands.BaseChange.twistedCentralizerEquiv ψ θ η hψ δ c).2⟩ : H') := by
  change ((Langlands.BaseChange.twistedCentralizerEquiv ψ' θ' η' hψ' δ')
    ((Langlands.BaseChange.twistedCentralizerEquiv ψ' θ' η' hψ' δ').symm _) : H') = _
  rw [ContinuousMulEquiv.apply_symm_apply]
  rfl

variable {ψ ψ' θ θ' η η' hψ hψ' δ δ'}

/-- Twisted matching is transported back along isomorphisms of the ambient groups that
intertwine the twists. -/
theorem TwistedMatchingVia.of_equiv
    {Ψ : twistedCentralizer η (ψ δ) ≃ₜ* twistedCentralizer η' (ψ' δ')}
    {μ : Measure G} {μ' : Measure G'} {f : H → ℂ} {f' : H' → ℂ}
    (h : TwistedMatchingVia η η' (ψ δ) (ψ' δ') Ψ (Measure.map ψ μ) (Measure.map ψ' μ') f f') :
    TwistedMatchingVia θ θ' δ δ' (pullbackTwistedCentralizerEquiv ψ ψ' θ θ' η η' hψ hψ' δ δ' Ψ)
      μ μ' (f ∘ ψ) (f' ∘ ψ') := by
  intro μC _ _ μC' _ ν ν' hν hν' hmap
  let eH := Langlands.BaseChange.twistedCentralizerEquiv ψ θ η hψ δ
  let eH' := Langlands.BaseChange.twistedCentralizerEquiv ψ' θ' η' hψ' δ'
  have : (Measure.map eH μC).IsHaarMeasure := eH.isHaarMeasure_map μC
  have : (Measure.map eH μC).IsMulRightInvariant := isMulRightInvariant_map eH μC
  have : (Measure.map eH' μC').IsMulRightInvariant := isMulRightInvariant_map eH' μC'
  have hνH := Langlands.BaseChange.isCompatible_map_twistedOrbit ψ θ η hψ δ μ μC ν hν
  have hνH' := Langlands.BaseChange.isCompatible_map_twistedOrbit ψ' θ' η' hψ' δ' μ' μC' ν' hν'
  have hmapH : Measure.map Ψ (Measure.map eH μC) = Measure.map eH' μC' := by
    have h1 : Measurable (Ψ : _ → _) := (map_continuous Ψ).measurable
    have h2 : Measurable (eH : _ → _) := (map_continuous eH).measurable
    have h3 : Measurable (eH' : _ → _) := (map_continuous eH').measurable
    have h4 : Measurable (pullbackTwistedCentralizerEquiv ψ ψ' θ θ' η η' hψ hψ' δ δ' Ψ : _ → _) :=
      (map_continuous _).measurable
    rw [← hmap, Measure.map_map h1 h2, Measure.map_map h3 h4]
    congr 1
    funext c
    change Ψ (eH c) = eH' (eH'.symm (Ψ (eH c)))
    rw [ContinuousMulEquiv.apply_symm_apply]
  obtain ⟨hi, hi', he⟩ := h (Measure.map eH μC) (Measure.map eH' μC') _ _ hνH hνH' hmapH
  have hT := Langlands.BaseChange.integrable_and_twistedOrbitalIntegral_map_equiv ψ θ η hψ δ ν f
  have hT' := Langlands.BaseChange.integrable_and_twistedOrbitalIntegral_map_equiv ψ' θ' η' hψ'
    δ' ν' f'
  exact ⟨hT.1.mp hi, hT'.1.mp hi', hT.2.symm.trans (he.trans hT'.2)⟩

end Equiv

section Conj

variable {G G' : Type*} [Group G] [Group G'] [TopologicalSpace G] [TopologicalSpace G']
  [IsTopologicalGroup G] [IsTopologicalGroup G']
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace G'] [BorelSpace G'] [MeasurableMul G']

/-- Twisted matching at a twisted conjugate of `δ'` gives twisted matching at `δ'`, through the
composition with the conjugation of twisted centralizers, when the second ambient measure is
left invariant. -/
theorem TwistedMatchingVia.of_twistedConj_right {θ : G →* G} {θ' : G' →* G'} {δ : G} {δ' : G'}
    (x : G') {Ψ : twistedCentralizer θ δ ≃ₜ* twistedCentralizer θ' (twistedConj θ' x δ')}
    {μ : Measure G} {μ' : Measure G'} [μ'.IsMulLeftInvariant] {f : G → ℂ} {f' : G' → ℂ}
    (h : TwistedMatchingVia θ θ' δ (twistedConj θ' x δ') Ψ μ μ' f f') :
    TwistedMatchingVia θ θ' δ δ' (Ψ.trans (twistedCentralizerConj θ' x δ').symm) μ μ' f f' := by
  intro μC _ _ μC' _ ν ν' hν hν' hmap
  let c := twistedCentralizerConj θ' x δ'
  have : (Measure.map c μC').IsMulRightInvariant := isMulRightInvariant_map c μC'
  have hν₁ := isCompatible_twistedQuotientConj θ' x δ' μC' μ' ν' hν'
  have hmap₁ : Measure.map Ψ μC = Measure.map c μC' := by
    have h1 : Measurable (c : _ → _) := (map_continuous c).measurable
    have h2 : Measurable (Ψ.trans c.symm : _ → _) := (map_continuous _).measurable
    rw [← hmap, Measure.map_map h1 h2]
    congr 1
    funext z
    change Ψ z = c (c.symm (Ψ z))
    rw [ContinuousMulEquiv.apply_symm_apply]
  obtain ⟨hi, hi', he⟩ := h μC (Measure.map c μC') ν _ hν hν₁ hmap₁
  refine ⟨hi, ?_, he.trans (twistedOrbitalIntegral_twistedQuotientConj θ' x δ' ν' f')⟩
  have h2 := (integrable_map_equiv (twistedQuotientConj θ' x δ').toMeasurableEquiv _).mp hi'
  refine h2.congr (Filter.Eventually.of_forall fun q => ?_)
  induction q using Quotient.inductionOn with
  | h g =>
    change twistedOrbitFunction θ' (twistedConj θ' x δ') f'
      (twistedQuotientConj θ' x δ' (Quotient.mk _ g)) = twistedOrbitFunction θ' δ' f'
        (Quotient.mk _ g)
    simp only [twistedQuotientConj_mk, twistedOrbitFunction_mk]
    congr 1
    change (x⁻¹ * g)⁻¹ * (x⁻¹ * δ' * θ' x) * θ' (x⁻¹ * g) = g⁻¹ * δ' * θ' g
    rw [map_mul, map_inv]
    group

end Conj

section Pi

universe v v'

/-- The product over `Fin 1` as its only factor. -/
def finOnePiEquiv (G : Fin 1 → Type v) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] :
    (∀ i, G i) ≃ₜ* G 0 :=
  { MulEquiv.piUnique G with
    continuous_toFun := (Homeomorph.piUnique G).continuous
    continuous_invFun := (Homeomorph.piUnique G).symm.continuous }

@[simp] theorem finOnePiEquiv_apply (G : Fin 1 → Type v) [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] (x : ∀ i, G i) : finOnePiEquiv G x = x 0 :=
  rfl

private theorem piCentralizer_mul_comm {ι : Type*} {G : ι → Type v} [∀ i, Group (G i)]
    (θ : ∀ i, G i →* G i) (δ : ∀ i, G i)
    (hcomm : ∀ i, ∀ x y : twistedCentralizer (θ i) (δ i), x * y = y * x)
    (x y : twistedCentralizer (piTwist θ) δ) : x * y = y * x := by
  apply Subtype.ext
  funext i
  have h := hcomm i (piCentralizerEval θ δ x i) (piCentralizerEval θ δ y i)
  exact congrArg Subtype.val h

/-- Twisted matching is preserved by finite products: if for each `i : Fin (m + 1)` the
functions `f i` and `f' i` match through `Ψ i`, and the twisted centralizers on the first side
are commutative, then the products `x ↦ ∏ i, f i (x i)` and `x ↦ ∏ i, f' i (x i)` match for the
product measures, through an isomorphism of the twisted centralizers acting by `Ψ i` on the
`i`-th components. -/
theorem TwistedMatchingVia.pi : ∀ (m : ℕ) {G : Fin (m + 1) → Type v}
    {G' : Fin (m + 1) → Type v'} [∀ i, Group (G i)] [∀ i, Group (G' i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, TopologicalSpace (G' i)]
    [∀ i, IsTopologicalGroup (G i)] [∀ i, IsTopologicalGroup (G' i)]
    [∀ i, T2Space (G i)] [∀ i, T2Space (G' i)]
    [∀ i, LocallyCompactSpace (G i)] [∀ i, LocallyCompactSpace (G' i)]
    [∀ i, SecondCountableTopology (G i)] [∀ i, SecondCountableTopology (G' i)]
    [∀ i, MeasurableSpace (G i)] [∀ i, MeasurableSpace (G' i)]
    [∀ i, BorelSpace (G i)] [∀ i, BorelSpace (G' i)]
    (θ : ∀ i, G i →* G i) (θ' : ∀ i, G' i →* G' i) (δ : ∀ i, G i) (δ' : ∀ i, G' i)
    (Ψ : ∀ i, twistedCentralizer (θ i) (δ i) ≃ₜ* twistedCentralizer (θ' i) (δ' i))
    (μ : ∀ i, Measure (G i)) (μ' : ∀ i, Measure (G' i))
    [∀ i, (μ i).IsHaarMeasure] [∀ i, (μ i).IsMulRightInvariant]
    [∀ i, (μ' i).IsHaarMeasure] [∀ i, (μ' i).IsMulRightInvariant]
    (f : ∀ i, G i → ℂ) (f' : ∀ i, G' i → ℂ),
    (∀ i, Continuous (θ i)) → (∀ i, Continuous (θ' i)) →
    (∀ i, ∀ x y : twistedCentralizer (θ i) (δ i), x * y = y * x) →
    (∀ i, TwistedMatchingVia (θ i) (θ' i) (δ i) (δ' i) (Ψ i) (μ i) (μ' i) (f i) (f' i)) →
    ∃ Ψ' : twistedCentralizer (piTwist θ) δ ≃ₜ* twistedCentralizer (piTwist θ') δ',
      (∀ c i, (Ψ' c : ∀ i, G' i) i = (Ψ i (piCentralizerEval θ δ c i) : G' i)) ∧
      TwistedMatchingVia (piTwist θ) (piTwist θ') δ δ' Ψ' (Measure.pi μ) (Measure.pi μ')
        (fun x => ∏ i, f i (x i)) (fun x => ∏ i, f' i (x i))
  | 0, G, G', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, θ, θ', δ, δ', Ψ, μ, μ', _, _, _, _,
      f, f', hc, hc', hcomm, h => by
    let : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    let ψ := finOnePiEquiv G
    let ψ' := finOnePiEquiv G'
    have hψ : ∀ x, ψ (piTwist θ x) = θ 0 (ψ x) := fun _ => rfl
    have hψ' : ∀ x, ψ' (piTwist θ' x) = θ' 0 (ψ' x) := fun _ => rfl
    have hμ : Measure.map ψ (Measure.pi μ) = μ 0 := by
      have h := (measurePreserving_piUnique μ).map_eq
      rw [show (ψ : (∀ i, G i) → G 0) = MeasurableEquiv.piUnique G from rfl]
      exact h
    have hμ' : Measure.map ψ' (Measure.pi μ') = μ' 0 := by
      have h := (measurePreserving_piUnique μ').map_eq
      rw [show (ψ' : (∀ i, G' i) → G' 0) = MeasurableEquiv.piUnique G' from rfl]
      exact h
    have h0 := h 0
    rw [← hμ, ← hμ'] at h0
    have h1 := TwistedMatchingVia.of_equiv (ψ := ψ) (ψ' := ψ') (θ := piTwist θ)
      (θ' := piTwist θ') (η := θ 0) (η' := θ' 0) (hψ := hψ) (hψ' := hψ') (δ := δ) (δ' := δ') h0
    refine ⟨_, fun c i => ?_, h1.congr (fun _ => rfl) (fun x => ?_) (fun x => ?_)⟩
    · have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      exact pullbackTwistedCentralizerEquiv_apply ψ ψ' (piTwist θ) (piTwist θ') (θ 0) (θ' 0)
        hψ hψ' δ δ' (Ψ 0) c
    · rw [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
      rfl
    · rw [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
      rfl
  | m + 1, G, G', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, θ, θ', δ, δ', Ψ, μ, μ', _, _, _,
      _, f, f', hc, hc', hcomm, h => by
    obtain ⟨Ψt, hΨt, ht⟩ := TwistedMatchingVia.pi m (G := fun i : Fin (m + 1) => G i.succ)
      (G' := fun i : Fin (m + 1) => G' i.succ) (fun i : Fin (m + 1) => θ i.succ) (fun i : Fin (m + 1) => θ' i.succ) (fun i : Fin (m + 1) => δ i.succ)
      (fun i : Fin (m + 1) => δ' i.succ) (fun i : Fin (m + 1) => Ψ i.succ) (fun i : Fin (m + 1) => μ i.succ) (fun i : Fin (m + 1) => μ' i.succ)
      (fun i : Fin (m + 1) => f i.succ) (fun i : Fin (m + 1) => f' i.succ) (fun i : Fin (m + 1) => hc i.succ) (fun i : Fin (m + 1) => hc' i.succ)
      (fun i : Fin (m + 1) => hcomm i.succ) (fun i : Fin (m + 1) => h i.succ)
    let D := finSuccPiEquiv G
    let D' := finSuccPiEquiv G'
    have hθ : ∀ p, piTwist θ (D p) = D (θ 0 p.1, piTwist (fun i : Fin (m + 1) => θ i.succ) p.2) :=
      finSuccPiEquiv_piTwist θ
    have hθ' : ∀ p, piTwist θ' (D' p) = D' (θ' 0 p.1, piTwist (fun i : Fin (m + 1) => θ' i.succ) p.2) :=
      finSuccPiEquiv_piTwist θ'
    have hP := TwistedMatchingVia.prod (D := D) (D' := D') (θ₁ := θ 0)
      (θ₂ := piTwist fun i : Fin (m + 1) => θ i.succ) (θ := piTwist θ) (θ₁' := θ' 0)
      (θ₂' := piTwist fun i : Fin (m + 1) => θ' i.succ) (θ' := piTwist θ') (hθ := hθ) (hθ' := hθ')
      (δ := δ) (δ' := δ') (Ψ₁ := Ψ 0) (Ψ₂ := Ψt) (hc 0)
      (continuous_piTwist _ fun i : Fin (m + 1) => hc i.succ) (continuous_piTwist θ hc) (hc' 0)
      (continuous_piTwist _ fun i : Fin (m + 1) => hc' i.succ) (continuous_piTwist θ' hc')
      (μ₁ := μ 0) (μ₂ := Measure.pi fun i : Fin (m + 1) => μ i.succ) (μ₁' := μ' 0)
      (μ₂' := Measure.pi fun i : Fin (m + 1) => μ' i.succ) (h 0) ht (hcomm 0)
      (piCentralizer_mul_comm (fun i : Fin (m + 1) => θ i.succ) (fun i : Fin (m + 1) => δ i.succ) fun i : Fin (m + 1) => hcomm i.succ)
    rw [map_finSuccPiEquiv_prod_pi μ, map_finSuccPiEquiv_prod_pi μ'] at hP
    refine ⟨_, fun c i => ?_, hP.congr (fun _ => rfl) (fun x => ?_) (fun x => ?_)⟩
    · obtain ⟨h₁, h₂, hv⟩ := productTwistedCentralizerEquiv_apply D D' (θ 0)
        (piTwist fun i : Fin (m + 1) => θ i.succ) (piTwist θ) (θ' 0) (piTwist fun i : Fin (m + 1) => θ' i.succ) (piTwist θ')
        hθ hθ' δ δ' (Ψ 0) Ψt c
      rw [hv]
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rw [finSuccPiEquiv_apply_succ]
        exact hΨt ⟨_, h₂⟩ j
    · exact (Fin.prod_univ_succ (fun i => f i (x i))).symm
    · exact (Fin.prod_univ_succ (fun i => f' i (x i))).symm

end Pi

end Langlands.TraceFormula
