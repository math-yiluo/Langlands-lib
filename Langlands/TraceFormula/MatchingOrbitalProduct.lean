import Langlands.TraceFormula.TwistedOrbitalProduct
import Langlands.TraceFormula.TwistedOrbitalConjugation
import Langlands.Analysis.Local.EqualCovolumeHaarTransport
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.BaseChange.RegularTransferMeasures
import Langlands.JacquetLanglands.HarrisAwaySplitting
import Langlands.TraceFormula.GeneralLinearBaseChangeLocalMatching
import Langlands.BaseChange.TwistedLocalGroupTransport
import Langlands.BaseChange.TwistedOrbitalEquiv
import Langlands.BaseChange.TraceDistributionHaarScaling

/-!
# Matching of orbital integrals through product decompositions

`OrbitalMatchingVia δ δ' Ψ μ μ' f f'` says that the orbital integrals of `f` at `δ` and of `f'`
at `δ'` agree whenever the measures on the two centralizers correspond under the fixed
isomorphism `Ψ` of the centralizers. The module proves that this relation

* holds, up to the scalar of the ambient measures, for a pair of functions related by an
  isomorphism of the ambient groups (`orbitalMatchingVia_of_equiv`);
* is preserved by products of groups (`OrbitalMatchingVia.prod`);
* gives an equality of orbital integrals for all centralizer measures with equal finite
  covolumes of corresponding discrete subgroups
  (`OrbitalMatchingVia.orbitalIntegral_eq_of_covolume`).
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal

namespace Langlands.TraceFormula

open Langlands.QuotientIntegration

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

local notation "Z[" δ "]" => twistedCentralizer (MonoidHom.id _) δ

section Commutative

variable {H : Type*} [Group H] [MeasurableSpace H]

/-- On a commutative group a right invariant measure is left invariant. -/
theorem isMulLeftInvariant_of_mul_comm (hcomm : ∀ x y : H, x * y = y * x) (μ : Measure H)
    [μ.IsMulRightInvariant] : μ.IsMulLeftInvariant :=
  ⟨fun g => by
    have h : (fun x : H => g * x) = fun x => x * g := funext fun x => hcomm g x
    rw [h]
    exact map_mul_right_eq_self μ g⟩

end Commutative

section Definition

variable {G G' : Type*} [Group G] [Group G'] [TopologicalSpace G] [TopologicalSpace G']
  [IsTopologicalGroup G] [IsTopologicalGroup G']
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace G'] [BorelSpace G']

/-- Matching of the orbital integrals of `f` at `δ` and of `f'` at `δ'` through a fixed
isomorphism `Ψ` of the centralizers: for every Haar measure on the centralizer of `δ` and its
image under `Ψ` on the centralizer of `δ'`, and all quotient measures compatible with the
ambient measures `μ` and `μ'`, the two orbital integrals agree. -/
def OrbitalMatchingVia (δ : G) (δ' : G') (Ψ : Z[δ] ≃ₜ* Z[δ'])
    (μ : Measure G) (μ' : Measure G') (f : G → ℂ) (f' : G' → ℂ) : Prop :=
  ∀ (μC : Measure Z[δ]) [μC.IsHaarMeasure] [μC.IsMulRightInvariant]
    (μC' : Measure Z[δ']) [μC'.IsMulRightInvariant]
    (ν : Measure (LeftQuotient Z[δ])) (ν' : Measure (LeftQuotient Z[δ'])),
    IsCompatible Z[δ] μ μC ν → IsCompatible Z[δ'] μ' μC' ν' → Measure.map Ψ μC = μC' →
    orbitalIntegral δ ν f = orbitalIntegral δ' ν' f'

end Definition

section Covolume

variable {G G' : Type*} [Group G] [Group G'] [TopologicalSpace G] [TopologicalSpace G']
  [IsTopologicalGroup G] [IsTopologicalGroup G'] [T2Space G'] [LocallyCompactSpace G']
  [SecondCountableTopology G']
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace G'] [BorelSpace G']

/-- A matching through an isomorphism of centralizers that carries a subgroup of the first
centralizer onto a discrete subgroup of the second gives equal orbital integrals for all
centralizer measures with the same finite covolume, when the first centralizer is
commutative. -/
theorem OrbitalMatchingVia.orbitalIntegral_eq_of_covolume {δ : G} {δ' : G'}
    {Ψ : Z[δ] ≃ₜ* Z[δ']} {μ : Measure G} {μ' : Measure G'} {f : G → ℂ} {f' : G' → ℂ}
    (hM : OrbitalMatchingVia δ δ' Ψ μ μ' f f')
    (Γ : Subgroup G) (Γ' : Subgroup G') [DiscreteTopology Γ']
    (hΨ : (Γ.subgroupOf Z[δ]).map Ψ.toMonoidHom = Γ'.subgroupOf Z[δ'])
    (hcomm : ∀ x y : Z[δ], x * y = y * x)
    (μC : Measure Z[δ]) [μC.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μC]
    [μC.IsOpenPosMeasure]
    (μC' : Measure Z[δ']) [μC'.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μC']
    [μC'.IsOpenPosMeasure]
    (ν : Measure (LeftQuotient Z[δ])) (νR : Measure (LeftQuotient (Γ.subgroupOf Z[δ])))
    (ν' : Measure (LeftQuotient Z[δ'])) (νR' : Measure (LeftQuotient (Γ'.subgroupOf Z[δ'])))
    (hν : IsCompatible Z[δ] μ μC ν)
    (hνR : IsCompatible (Γ.subgroupOf Z[δ]) μC Measure.count νR)
    (hν' : IsCompatible Z[δ'] μ' μC' ν')
    (hνR' : IsCompatible (Γ'.subgroupOf Z[δ']) μC' Measure.count νR')
    (hfin : νR Set.univ ≠ ⊤) (hmass : νR Set.univ = νR' Set.univ) :
    orbitalIntegral δ ν f = orbitalIntegral δ' ν' f' := by
  have hZ' : IsClosed (Z[δ'] : Set G') :=
    isClosed_twistedCentralizer (MonoidHom.id G') continuous_id δ'
  have : LocallyCompactSpace Z[δ'] := hZ'.locallyCompactSpace
  have : SecondCountableTopology Z[δ'] :=
    TopologicalSpace.Subtype.secondCountableTopology (Z[δ'] : Set G')
  have : DiscreteTopology (Γ'.subgroupOf Z[δ']) := by
    let j : Γ'.subgroupOf Z[δ'] → Γ' := fun x => ⟨x.val.val, x.property⟩
    have hj : Continuous j :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    refine DiscreteTopology.of_continuous_injective hj (fun x y h => ?_)
    have h' : (j x).val = (j y).val := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h')
  have hmap : Measure.map Ψ μC = μC' :=
    map_eq_of_equal_count_covolumes (Γ.subgroupOf Z[δ]) (Γ'.subgroupOf Z[δ']) Ψ hΨ μC μC'
      νR νR' hνR hνR' hfin hmass
  have hleft : μC.IsMulLeftInvariant := isMulLeftInvariant_of_mul_comm hcomm μC
  have : μC.IsHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := inferInstance
      toIsMulLeftInvariant := hleft
      toIsOpenPosMeasure := inferInstance }
  exact hM μC μC' ν ν' hν hν' hmap

end Covolume

section Equiv

variable {G G' : Type*} [Group G] [Group G'] [TopologicalSpace G] [TopologicalSpace G']
  [IsTopologicalGroup G] [IsTopologicalGroup G'] [T2Space G'] [LocallyCompactSpace G']
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace G'] [BorelSpace G']

/-- An isomorphism of topological groups restricts to the centralizers of corresponding
elements. For `δ' = ψ δ` it is `Langlands.BaseChange.twistedCentralizerEquiv` at the identity
twists. -/
def centralizerContinuousMulEquiv (ψ : G ≃ₜ* G') {δ : G} {δ' : G'} (hδ : ψ δ = δ') :
    Z[δ] ≃ₜ* Z[δ'] :=
  subgroupContinuousMulEquiv ψ Z[δ] Z[δ'] fun x => by
    subst hδ
    exact Langlands.BaseChange.map_mem_twistedCentralizer_iff ψ (MonoidHom.id G)
      (MonoidHom.id G') (fun _ => rfl) δ x

omit [IsTopologicalGroup G] [IsTopologicalGroup G'] [T2Space G'] [LocallyCompactSpace G']
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace G'] [BorelSpace G'] in
@[simp] theorem coe_centralizerContinuousMulEquiv (ψ : G ≃ₜ* G') {δ : G} {δ' : G'}
    (hδ : ψ δ = δ') (x : Z[δ]) :
    (centralizerContinuousMulEquiv ψ hδ x).val = ψ x.val := rfl

/-- Functions related by an isomorphism of the ambient groups match through its restriction to
the centralizers, up to the scalar relating the ambient measures. -/
theorem orbitalMatchingVia_of_equiv (ψ : G ≃ₜ* G') {δ : G} {δ' : G'} (hδ : ψ δ = δ')
    (μ : Measure G) (μ' : Measure G') (c : ℝ≥0) (hμ : Measure.map ψ μ = c • μ') (f' : G' → ℂ) :
    OrbitalMatchingVia δ δ' (centralizerContinuousMulEquiv ψ hδ) μ μ'
      (fun x => f' (ψ x)) (fun y => ((c : ℝ) : ℂ) * f' y) := by
  subst hδ
  intro μC _ _ μC' _ ν ν' hν hν' hmap
  have hid : ∀ x : G, ψ (MonoidHom.id G x) = MonoidHom.id G' (ψ x) := fun _ => rfl
  let eQ := Langlands.BaseChange.twistedOrbitQuotientEquiv ψ (MonoidHom.id G)
    (MonoidHom.id G') hid δ
  have : μC'.IsHaarMeasure := by
    subst hmap
    exact (centralizerContinuousMulEquiv ψ rfl).isHaarMeasure_map μC
  have h : IsCompatible Z[ψ δ] (Measure.map ψ μ) μC' (Measure.map eQ ν) := by
    subst hmap
    exact Langlands.BaseChange.isCompatible_map_twistedOrbit ψ (MonoidHom.id G)
      (MonoidHom.id G') hid δ μ μC ν hν
  have hZ' : IsClosed (Z[ψ δ] : Set G') :=
    isClosed_twistedCentralizer (MonoidHom.id G') continuous_id (ψ δ)
  rw [hμ] at h
  have hs := hν'.smul_eq_smul hZ' h (a := c) (b := 1) rfl (one_smul _ _).symm
  rw [one_smul] at hs
  have hI := (Langlands.BaseChange.integrable_and_twistedOrbitalIntegral_map_equiv ψ
    (MonoidHom.id G) (MonoidHom.id G') hid δ ν f').2
  calc orbitalIntegral δ ν (fun x => f' (ψ x))
      = twistedOrbitalIntegral (MonoidHom.id G') (ψ δ) (Measure.map eQ ν) f' := hI.symm
    _ = twistedOrbitalIntegral (MonoidHom.id G') (ψ δ) (c • ν') f' := by rw [hs]
    _ = (c : ℝ) • twistedOrbitalIntegral (MonoidHom.id G') (ψ δ) ν' f' :=
        twistedOrbitalIntegral_smul_measure _ _ _ _ _
    _ = orbitalIntegral (ψ δ) ν' (fun y => ((c : ℝ) : ℂ) * f' y) := by
        rw [Complex.real_smul]
        exact (Langlands.BaseChange.twistedOrbitalIntegral_const_smul (MonoidHom.id G') (ψ δ)
          ν' ((c : ℝ) : ℂ) f').symm

omit [T2Space G'] [LocallyCompactSpace G'] in
/-- Matching at a conjugate of `δ` gives matching at `δ`, through the composition of the
conjugation of centralizers with the given isomorphism, when the ambient measure is left
invariant. -/
theorem OrbitalMatchingVia.of_conj {δ : G} {δ' : G'} (x : G)
    {Ψ : Z[twistedConj (MonoidHom.id G) x δ] ≃ₜ* Z[δ']} {μ : Measure G} {μ' : Measure G'}
    {f : G → ℂ} {f' : G' → ℂ} [μ.IsMulLeftInvariant]
    (h : OrbitalMatchingVia (twistedConj (MonoidHom.id G) x δ) δ' Ψ μ μ' f f') :
    OrbitalMatchingVia δ δ' ((twistedCentralizerConj (MonoidHom.id G) x δ).trans Ψ) μ μ' f f' := by
  intro μC _ _ μC' _ ν ν' hν hν' hmap
  let c := twistedCentralizerConj (MonoidHom.id G) x δ
  have : (Measure.map c μC).IsHaarMeasure := c.isHaarMeasure_map μC
  have hν₁ := isCompatible_twistedQuotientConj (MonoidHom.id G) x δ μC μ ν hν
  have hΨ : Measurable (Ψ : _ → _) := Ψ.continuous.measurable
  have hc : Measurable (c : _ → _) := c.continuous.measurable
  have hmap₁ : Measure.map Ψ (Measure.map c μC) = μC' := by
    rw [Measure.map_map hΨ hc]
    exact hmap
  have key := h (Measure.map c μC) μC'
    (Measure.map (twistedQuotientConj (MonoidHom.id G) x δ) ν) ν' hν₁ hν' hmap₁
  exact (twistedOrbitalIntegral_twistedQuotientConj (MonoidHom.id G) x δ ν f).symm.trans key

end Equiv

section Product

variable {G₁ G₂ G G₁' G₂' G' : Type*} [Group G₁] [Group G₂] [Group G]
  [Group G₁'] [Group G₂'] [Group G']
  [TopologicalSpace G₁] [TopologicalSpace G₂] [TopologicalSpace G]
  [TopologicalSpace G₁'] [TopologicalSpace G₂'] [TopologicalSpace G']
  [IsTopologicalGroup G₁] [IsTopologicalGroup G₂] [IsTopologicalGroup G]
  [IsTopologicalGroup G₁'] [IsTopologicalGroup G₂'] [IsTopologicalGroup G']

omit [IsTopologicalGroup G₁] [IsTopologicalGroup G₂] [IsTopologicalGroup G] in
/-- The trivial twists are compatible with every product decomposition. -/
theorem id_twist_decomposition (D : G₁ × G₂ ≃ₜ* G) (p : G₁ × G₂) :
    MonoidHom.id G (D p) = D (MonoidHom.id G₁ p.1, MonoidHom.id G₂ p.2) := rfl

variable (D : G₁ × G₂ ≃ₜ* G) (D' : G₁' × G₂' ≃ₜ* G') (δ : G) (δ' : G')
  (Ψ₁ : Z[(D.symm δ).1] ≃ₜ* Z[(D'.symm δ').1]) (Ψ₂ : Z[(D.symm δ).2] ≃ₜ* Z[(D'.symm δ').2])

/-- The isomorphism of centralizers assembled from isomorphisms of the centralizers of the
two components in product decompositions of the ambient groups. -/
def productCentralizerEquiv : Z[δ] ≃ₜ* Z[δ'] :=
  (twistedCentralizerProductEquiv D (MonoidHom.id G₁) (MonoidHom.id G₂) (MonoidHom.id G)
      (id_twist_decomposition D) δ).symm.trans
    ((prodSubgroupHomeomorph Z[(D.symm δ).1] Z[(D.symm δ).2]).trans
      ((Langlands.JacquetLanglands.continuousMulEquivProdCongr Ψ₁ Ψ₂).trans
        ((prodSubgroupHomeomorph Z[(D'.symm δ').1] Z[(D'.symm δ').2]).symm.trans
          (twistedCentralizerProductEquiv D' (MonoidHom.id G₁') (MonoidHom.id G₂')
            (MonoidHom.id G') (id_twist_decomposition D') δ'))))

omit [IsTopologicalGroup G₁] [IsTopologicalGroup G₂] [IsTopologicalGroup G]
  [IsTopologicalGroup G₁'] [IsTopologicalGroup G₂'] [IsTopologicalGroup G'] in
/-- The assembled isomorphism applies the two factor isomorphisms to the components. -/
theorem productCentralizerEquiv_apply (c : Z[δ]) :
    ∃ (h₁ : (D.symm c.val).1 ∈ Z[(D.symm δ).1]) (h₂ : (D.symm c.val).2 ∈ Z[(D.symm δ).2]),
      (productCentralizerEquiv D D' δ δ' Ψ₁ Ψ₂ c).val =
        D' ((Ψ₁ ⟨_, h₁⟩).val, (Ψ₂ ⟨_, h₂⟩).val) := by
  let p := (twistedCentralizerProductEquiv D (MonoidHom.id G₁) (MonoidHom.id G₂)
    (MonoidHom.id G) (id_twist_decomposition D) δ).symm c
  have hp := Subgroup.mem_prod.mp p.property
  exact ⟨hp.1, hp.2, rfl⟩

variable [T2Space G₁] [T2Space G₂] [T2Space G] [T2Space G₁'] [T2Space G₂'] [T2Space G']
  [LocallyCompactSpace G₁] [LocallyCompactSpace G₂] [LocallyCompactSpace G]
  [LocallyCompactSpace G₁'] [LocallyCompactSpace G₂'] [LocallyCompactSpace G']
  [SecondCountableTopology G₁] [SecondCountableTopology G₂] [SecondCountableTopology G]
  [SecondCountableTopology G₁'] [SecondCountableTopology G₂'] [SecondCountableTopology G']
  [MeasurableSpace G₁] [MeasurableSpace G₂] [MeasurableSpace G]
  [MeasurableSpace G₁'] [MeasurableSpace G₂'] [MeasurableSpace G']
  [BorelSpace G₁] [BorelSpace G₂] [BorelSpace G]
  [BorelSpace G₁'] [BorelSpace G₂'] [BorelSpace G']

local instance matchingSubgroupSecondCountable {X : Type*} [Group X] [TopologicalSpace X]
    [SecondCountableTopology X] (S : Subgroup X) : SecondCountableTopology S :=
  TopologicalSpace.Subtype.secondCountableTopology (S : Set X)

omit [IsTopologicalGroup G₁] [IsTopologicalGroup G₂] [IsTopologicalGroup G]
  [IsTopologicalGroup G₁'] [IsTopologicalGroup G₂'] [IsTopologicalGroup G']
  [T2Space G₁] [T2Space G₂] [T2Space G] [T2Space G₁'] [T2Space G₂'] [T2Space G']
  [LocallyCompactSpace G₁] [LocallyCompactSpace G₂] [LocallyCompactSpace G]
  [LocallyCompactSpace G₁'] [LocallyCompactSpace G₂'] [LocallyCompactSpace G']
  [SecondCountableTopology G₁] [SecondCountableTopology G] [SecondCountableTopology G₁']
  [SecondCountableTopology G'] in
set_option maxHeartbeats 800000 in
/-- The product of the transported factor measures is the transport of the product measure by
the assembled isomorphism. -/
theorem map_productCentralizerEquiv
    (m₁ : Measure Z[(D.symm δ).1]) (m₂ : Measure Z[(D.symm δ).2]) [SFinite m₂] :
    twistedCentralizerProductMeasure D' (MonoidHom.id G₁') (MonoidHom.id G₂') (MonoidHom.id G')
        (id_twist_decomposition D') δ' (Measure.map Ψ₁ m₁) (Measure.map Ψ₂ m₂) =
      Measure.map (productCentralizerEquiv D D' δ δ' Ψ₁ Ψ₂)
        (twistedCentralizerProductMeasure D (MonoidHom.id G₁) (MonoidHom.id G₂) (MonoidHom.id G)
          (id_twist_decomposition D) δ m₁ m₂) := by
  let E := twistedCentralizerProductEquiv D (MonoidHom.id G₁) (MonoidHom.id G₂) (MonoidHom.id G)
    (id_twist_decomposition D) δ
  let E' := twistedCentralizerProductEquiv D' (MonoidHom.id G₁') (MonoidHom.id G₂')
    (MonoidHom.id G') (id_twist_decomposition D') δ'
  let P := prodSubgroupHomeomorph Z[(D.symm δ).1] Z[(D.symm δ).2]
  let P' := prodSubgroupHomeomorph Z[(D'.symm δ').1] Z[(D'.symm δ').2]
  let Θ := productCentralizerEquiv D D' δ δ' Ψ₁ Ψ₂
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

variable {D D' δ δ' Ψ₁ Ψ₂}

omit [SecondCountableTopology G'] in
set_option maxHeartbeats 1600000 in
/-- Matching through isomorphisms of centralizers is preserved by products: if the two
components match through `Ψ₁` and `Ψ₂` and the component centralizers on the first side are
commutative, the tensor products match through the assembled isomorphism. -/
theorem OrbitalMatchingVia.prod
    {μ₁ : Measure G₁} {μ₂ : Measure G₂} {μ₁' : Measure G₁'} {μ₂' : Measure G₂'}
    [μ₁.IsHaarMeasure] [μ₁.IsMulRightInvariant] [μ₂.IsHaarMeasure] [μ₂.IsMulRightInvariant]
    [μ₁'.IsHaarMeasure] [μ₁'.IsMulRightInvariant] [μ₂'.IsHaarMeasure] [μ₂'.IsMulRightInvariant]
    {f₁ : G₁ → ℂ} {f₂ : G₂ → ℂ} {f₁' : G₁' → ℂ} {f₂' : G₂' → ℂ}
    (h₁ : OrbitalMatchingVia (D.symm δ).1 (D'.symm δ').1 Ψ₁ μ₁ μ₁' f₁ f₁')
    (h₂ : OrbitalMatchingVia (D.symm δ).2 (D'.symm δ').2 Ψ₂ μ₂ μ₂' f₂ f₂')
    (hcomm₁ : ∀ x y : Z[(D.symm δ).1], x * y = y * x)
    (hcomm₂ : ∀ x y : Z[(D.symm δ).2], x * y = y * x) :
    OrbitalMatchingVia δ δ' (productCentralizerEquiv D D' δ δ' Ψ₁ Ψ₂)
      (Measure.map D (μ₁.prod μ₂)) (Measure.map D' (μ₁'.prod μ₂'))
      (fun x => f₁ (D.symm x).1 * f₂ (D.symm x).2)
      (fun x => f₁' (D'.symm x).1 * f₂' (D'.symm x).2) := by
  intro μC _ _ μC' _ ν ν' hν hν' hmap
  have hC₁ : IsClosed (Z[(D.symm δ).1] : Set G₁) :=
    isClosed_twistedCentralizer (MonoidHom.id G₁) continuous_id _
  have hC₂ : IsClosed (Z[(D.symm δ).2] : Set G₂) :=
    isClosed_twistedCentralizer (MonoidHom.id G₂) continuous_id _
  have hC : IsClosed (Z[δ] : Set G) :=
    isClosed_twistedCentralizer (MonoidHom.id G) continuous_id _
  have hC₁' : IsClosed (Z[(D'.symm δ').1] : Set G₁') :=
    isClosed_twistedCentralizer (MonoidHom.id G₁') continuous_id _
  have hC₂' : IsClosed (Z[(D'.symm δ').2] : Set G₂') :=
    isClosed_twistedCentralizer (MonoidHom.id G₂') continuous_id _
  have hC' : IsClosed (Z[δ'] : Set G') :=
    isClosed_twistedCentralizer (MonoidHom.id G') continuous_id _
  have : LocallyCompactSpace Z[(D.symm δ).1] := hC₁.locallyCompactSpace
  have : LocallyCompactSpace Z[(D.symm δ).2] := hC₂.locallyCompactSpace
  have : LocallyCompactSpace Z[δ] := hC.locallyCompactSpace
  have : LocallyCompactSpace Z[(D'.symm δ').1] := hC₁'.locallyCompactSpace
  have : LocallyCompactSpace Z[(D'.symm δ').2] := hC₂'.locallyCompactSpace
  let m₁ : Measure Z[(D.symm δ).1] := Measure.haar
  let m₂ : Measure Z[(D.symm δ).2] := Measure.haar
  have : m₁.IsMulRightInvariant := isMulRightInvariant_of_forall_mul_comm m₁ hcomm₁
  have : m₂.IsMulRightInvariant := isMulRightInvariant_of_forall_mul_comm m₂ hcomm₂
  obtain ⟨a, ha0, ha⟩ := exists_eq_smul_of_isMulRightInvariant
    (twistedCentralizerProductMeasure D (MonoidHom.id G₁) (MonoidHom.id G₂) (MonoidHom.id G)
      (id_twist_decomposition D) δ m₁ m₂) μC
  let n₁ : Measure Z[(D.symm δ).1] := a • m₁
  have : n₁.IsHaarMeasure := IsHaarMeasure.nnreal_smul m₁ ha0
  have : n₁.IsMulRightInvariant := isMulRightInvariant_of_forall_mul_comm n₁ hcomm₁
  have hP : twistedCentralizerProductMeasure D (MonoidHom.id G₁) (MonoidHom.id G₂)
      (MonoidHom.id G) (id_twist_decomposition D) δ n₁ m₂ = μC := by
    rw [ha]
    unfold twistedCentralizerProductMeasure productSubgroupMeasure
    rw [Measure.prod_smul_left, Measure.map_smul, Measure.map_smul]
    · exact (map_continuous _).measurable.aemeasurable
    · exact (map_continuous _).measurable.aemeasurable
  obtain ⟨ν₁, hν₁⟩ := compatibleMeasureExists Z[(D.symm δ).1] hC₁ μ₁ n₁
  obtain ⟨ν₂, hν₂⟩ := compatibleMeasureExists Z[(D.symm δ).2] hC₂ μ₂ m₂
  obtain ⟨hcompat, hfactor⟩ := twistedOrbitalProduct D (MonoidHom.id G₁) (MonoidHom.id G₂)
    (MonoidHom.id G) (id_twist_decomposition D) δ μ₁ μ₂ n₁ m₂ ν₁ ν₂ hC₁ hC₂ hν₁ hν₂
  clear ha
  subst hP
  have hνeq := hν.unique hC hcompat
  let n₁' : Measure Z[(D'.symm δ').1] := Measure.map Ψ₁ n₁
  let m₂' : Measure Z[(D'.symm δ').2] := Measure.map Ψ₂ m₂
  have : n₁'.IsHaarMeasure := Ψ₁.isHaarMeasure_map n₁
  have : m₂'.IsHaarMeasure := Ψ₂.isHaarMeasure_map m₂
  have : n₁'.IsMulRightInvariant := isMulRightInvariant_map Ψ₁ n₁
  have : m₂'.IsMulRightInvariant := isMulRightInvariant_map Ψ₂ m₂
  obtain ⟨ν₁', hν₁'⟩ := compatibleMeasureExists Z[(D'.symm δ').1] hC₁' μ₁' n₁'
  obtain ⟨ν₂', hν₂'⟩ := compatibleMeasureExists Z[(D'.symm δ').2] hC₂' μ₂' m₂'
  obtain ⟨hcompat', hfactor'⟩ := twistedOrbitalProduct D' (MonoidHom.id G₁') (MonoidHom.id G₂')
    (MonoidHom.id G') (id_twist_decomposition D') δ' μ₁' μ₂' n₁' m₂' ν₁' ν₂' hC₁' hC₂' hν₁' hν₂'
  have hP' : twistedCentralizerProductMeasure D' (MonoidHom.id G₁') (MonoidHom.id G₂')
      (MonoidHom.id G') (id_twist_decomposition D') δ' n₁' m₂' = μC' := by
    rw [← hmap]
    exact map_productCentralizerEquiv D D' δ δ' Ψ₁ Ψ₂ n₁ m₂
  clear hmap
  subst hP'
  have hνeq' := hν'.unique hC' hcompat'
  calc orbitalIntegral δ ν (fun x => f₁ (D.symm x).1 * f₂ (D.symm x).2)
      = twistedOrbitalIntegral (MonoidHom.id G₁) (D.symm δ).1 ν₁ f₁ *
          twistedOrbitalIntegral (MonoidHom.id G₂) (D.symm δ).2 ν₂ f₂ := by
        rw [hνeq]
        exact hfactor f₁ f₂
    _ = twistedOrbitalIntegral (MonoidHom.id G₁') (D'.symm δ').1 ν₁' f₁' *
          twistedOrbitalIntegral (MonoidHom.id G₂') (D'.symm δ').2 ν₂' f₂' := by
        exact congrArg₂ (· * ·) (h₁ n₁ n₁' ν₁ ν₁' hν₁ hν₁' rfl) (h₂ m₂ m₂' ν₂ ν₂' hν₂ hν₂' rfl)
    _ = orbitalIntegral δ' ν' (fun x => f₁' (D'.symm x).1 * f₂' (D'.symm x).2) := by
        rw [hνeq']
        exact (hfactor' f₁' f₂').symm

end Product

section Triple

variable {L₁ L₂ J G L₁' L₂' J' G' : Type*} [Group L₁] [Group L₂] [Group J] [Group G]
  [Group L₁'] [Group L₂'] [Group J'] [Group G']
  [TopologicalSpace L₁] [TopologicalSpace L₂] [TopologicalSpace J] [TopologicalSpace G]
  [TopologicalSpace L₁'] [TopologicalSpace L₂'] [TopologicalSpace J'] [TopologicalSpace G']
  [IsTopologicalGroup L₁] [IsTopologicalGroup L₂] [IsTopologicalGroup J] [IsTopologicalGroup G]
  [IsTopologicalGroup L₁'] [IsTopologicalGroup L₂'] [IsTopologicalGroup J']
  [IsTopologicalGroup G']
  (D : (L₁ × L₂) × J ≃ₜ* G) (D' : (L₁' × L₂') × J' ≃ₜ* G') (δ : G) (δ' : G')
  (Ψ₁ : Z[(D.symm δ).1.1] ≃ₜ* Z[(D'.symm δ').1.1])
  (Ψ₂ : Z[(D.symm δ).1.2] ≃ₜ* Z[(D'.symm δ').1.2])
  (Ψ₃ : Z[(D.symm δ).2] ≃ₜ* Z[(D'.symm δ').2])

/-- The isomorphism of centralizers assembled from isomorphisms of the centralizers of the
three components in triple product decompositions. -/
def tripleCentralizerEquiv : Z[δ] ≃ₜ* Z[δ'] :=
  productCentralizerEquiv D D' δ δ'
    (productCentralizerEquiv (ContinuousMulEquiv.refl (L₁ × L₂))
      (ContinuousMulEquiv.refl (L₁' × L₂')) (D.symm δ).1 (D'.symm δ').1 Ψ₁ Ψ₂) Ψ₃

omit [IsTopologicalGroup L₁] [IsTopologicalGroup L₂] [IsTopologicalGroup J]
  [IsTopologicalGroup G] [IsTopologicalGroup L₁'] [IsTopologicalGroup L₂']
  [IsTopologicalGroup J'] [IsTopologicalGroup G'] in
/-- The assembled isomorphism applies the three factor isomorphisms to the components. -/
theorem tripleCentralizerEquiv_apply (c : Z[δ]) :
    ∃ (h₁ : (D.symm c.val).1.1 ∈ Z[(D.symm δ).1.1]) (h₂ : (D.symm c.val).1.2 ∈ Z[(D.symm δ).1.2])
      (h₃ : (D.symm c.val).2 ∈ Z[(D.symm δ).2]),
      (tripleCentralizerEquiv D D' δ δ' Ψ₁ Ψ₂ Ψ₃ c).val =
        D' (((Ψ₁ ⟨_, h₁⟩).val, (Ψ₂ ⟨_, h₂⟩).val), (Ψ₃ ⟨_, h₃⟩).val) := by
  obtain ⟨h₁₂, h₃, e⟩ := productCentralizerEquiv_apply D D' δ δ'
    (productCentralizerEquiv (ContinuousMulEquiv.refl (L₁ × L₂))
      (ContinuousMulEquiv.refl (L₁' × L₂')) (D.symm δ).1 (D'.symm δ').1 Ψ₁ Ψ₂) Ψ₃ c
  obtain ⟨h₁, h₂, e'⟩ := productCentralizerEquiv_apply (ContinuousMulEquiv.refl (L₁ × L₂))
    (ContinuousMulEquiv.refl (L₁' × L₂')) (D.symm δ).1 (D'.symm δ').1 Ψ₁ Ψ₂
    ⟨(D.symm c.val).1, h₁₂⟩
  refine ⟨h₁, h₂, h₃, ?_⟩
  change (productCentralizerEquiv D D' δ δ' _ Ψ₃ c).val = _
  rw [e, e']
  rfl

variable [T2Space L₁] [T2Space L₂] [T2Space J] [T2Space G]
  [T2Space L₁'] [T2Space L₂'] [T2Space J'] [T2Space G']
  [LocallyCompactSpace L₁] [LocallyCompactSpace L₂] [LocallyCompactSpace J]
  [LocallyCompactSpace G]
  [LocallyCompactSpace L₁'] [LocallyCompactSpace L₂'] [LocallyCompactSpace J']
  [LocallyCompactSpace G']
  [SecondCountableTopology L₁] [SecondCountableTopology L₂] [SecondCountableTopology J]
  [SecondCountableTopology G]
  [SecondCountableTopology L₁'] [SecondCountableTopology L₂'] [SecondCountableTopology J']
  [MeasurableSpace L₁] [MeasurableSpace L₂] [MeasurableSpace J] [MeasurableSpace G]
  [MeasurableSpace L₁'] [MeasurableSpace L₂'] [MeasurableSpace J'] [MeasurableSpace G']
  [BorelSpace L₁] [BorelSpace L₂] [BorelSpace J] [BorelSpace G]
  [BorelSpace L₁'] [BorelSpace L₂'] [BorelSpace J'] [BorelSpace G']

variable {D D' δ δ' Ψ₁ Ψ₂ Ψ₃}

set_option maxHeartbeats 1600000 in
/-- Matching through isomorphisms of centralizers is preserved by triple products. -/
theorem OrbitalMatchingVia.prod₃
    {μ₁ : Measure L₁} {μ₂ : Measure L₂} {μ₃ : Measure J}
    {μ₁' : Measure L₁'} {μ₂' : Measure L₂'} {μ₃' : Measure J'}
    [μ₁.IsHaarMeasure] [μ₁.IsMulRightInvariant] [μ₂.IsHaarMeasure] [μ₂.IsMulRightInvariant]
    [μ₃.IsHaarMeasure] [μ₃.IsMulRightInvariant]
    [μ₁'.IsHaarMeasure] [μ₁'.IsMulRightInvariant] [μ₂'.IsHaarMeasure] [μ₂'.IsMulRightInvariant]
    [μ₃'.IsHaarMeasure] [μ₃'.IsMulRightInvariant]
    {f₁ : L₁ → ℂ} {f₂ : L₂ → ℂ} {f₃ : J → ℂ} {f₁' : L₁' → ℂ} {f₂' : L₂' → ℂ} {f₃' : J' → ℂ}
    (h₁ : OrbitalMatchingVia (D.symm δ).1.1 (D'.symm δ').1.1 Ψ₁ μ₁ μ₁' f₁ f₁')
    (h₂ : OrbitalMatchingVia (D.symm δ).1.2 (D'.symm δ').1.2 Ψ₂ μ₂ μ₂' f₂ f₂')
    (h₃ : OrbitalMatchingVia (D.symm δ).2 (D'.symm δ').2 Ψ₃ μ₃ μ₃' f₃ f₃')
    (hcomm₁ : ∀ x y : Z[(D.symm δ).1.1], x * y = y * x)
    (hcomm₂ : ∀ x y : Z[(D.symm δ).1.2], x * y = y * x)
    (hcomm₃ : ∀ x y : Z[(D.symm δ).2], x * y = y * x) :
    OrbitalMatchingVia δ δ' (tripleCentralizerEquiv D D' δ δ' Ψ₁ Ψ₂ Ψ₃)
      (Measure.map D ((μ₁.prod μ₂).prod μ₃)) (Measure.map D' ((μ₁'.prod μ₂').prod μ₃'))
      (fun x => f₁ (D.symm x).1.1 * f₂ (D.symm x).1.2 * f₃ (D.symm x).2)
      (fun x => f₁' (D'.symm x).1.1 * f₂' (D'.symm x).1.2 * f₃' (D'.symm x).2) := by
  have h₁₂ := OrbitalMatchingVia.prod (D := ContinuousMulEquiv.refl (L₁ × L₂))
    (D' := ContinuousMulEquiv.refl (L₁' × L₂')) (δ := (D.symm δ).1) (δ' := (D'.symm δ').1)
    h₁ h₂ hcomm₁ hcomm₂
  have hid : Measure.map (ContinuousMulEquiv.refl (L₁ × L₂)) (μ₁.prod μ₂) = μ₁.prod μ₂ :=
    Measure.map_id
  have hid' : Measure.map (ContinuousMulEquiv.refl (L₁' × L₂')) (μ₁'.prod μ₂') = μ₁'.prod μ₂' :=
    Measure.map_id
  rw [hid, hid'] at h₁₂
  have hmem : ∀ x : Z[(D.symm δ).1],
      x.val.1 ∈ Z[(D.symm δ).1.1] ∧ x.val.2 ∈ Z[(D.symm δ).1.2] := fun x =>
    ⟨congrArg Prod.fst x.property, congrArg Prod.snd x.property⟩
  have hcomm₁₂ : ∀ x y : Z[(D.symm δ).1], x * y = y * x := by
    intro x y
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val (hcomm₁ ⟨x.val.1, (hmem x).1⟩ ⟨y.val.1, (hmem y).1⟩)
    · exact congrArg Subtype.val (hcomm₂ ⟨x.val.2, (hmem x).2⟩ ⟨y.val.2, (hmem y).2⟩)
  exact OrbitalMatchingVia.prod h₁₂ h₃ hcomm₁₂ hcomm₃

end Triple

end Langlands.TraceFormula