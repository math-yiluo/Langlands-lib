import Langlands.TraceFormula.CompactRationalTraceGeometry
import Langlands.TraceFormula.AbstractSimpleTwistedProof
import Langlands.TraceFormula.QuotientRightRegular

/-! # The finite twisted geometric expansion on a compact quotient -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology
open scoped CompactlySupported
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.QuotientIntegration

namespace Langlands.TraceFormula

/-- One rational representative per twisted conjugacy class meeting the support of a test. -/
structure ContributingTwistedClasses {G : Type*} [Group G] (Γ : Subgroup G)
    (θ : G →* G) (f : G → ℂ) where
  count : ℕ
  representative : Fin count → Γ
  distinct : ∀ i j,
    IsTwistedConjugate Γ θ (representative i : G) (representative j : G) → i = j
  contributes : ∀ i, ∃ x : G, f (twistedConj θ x (representative i : G)) ≠ 0
  covers : ∀ γ : Γ, (∃ x : G, f (twistedConj θ x γ) ≠ 0) →
    ∃ i, IsTwistedConjugate Γ θ (representative i : G) (γ : G)

section Geometry

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
  [CompactSpace (LeftQuotient Γ)]

omit [LocallyCompactSpace G] [CompactSpace (LeftQuotient Γ)] in
private theorem finite_in_compact {K : Set G} (hK : IsCompact K) :
    {r : Γ | (r : G) ∈ K}.Finite := by
  have hΓ := (Subgroup.isClosed_of_discreteTopology : IsClosed (Γ : Set G))
  exact (hΓ.isClosedEmbedding_subtypeVal.isCompact_preimage hK).finite_of_discrete

variable (θ : G →* G) (hθ : Continuous θ) (hθΓ : ∀ x ∈ Γ, θ x ∈ Γ)

include hθ hθΓ in
/-- Compactness gives a finite representative family for the contributing twisted classes. -/
theorem nonempty_contributingTwistedClasses (f : G → ℂ) (hf : HasCompactSupport f) :
    Nonempty (ContributingTwistedClasses Γ θ f) := by
  classical
  obtain ⟨K, hK, hcover⟩ := LeftCosetSpace.exists_isCompact_representatives Γ
  let R : Set Γ := {q | ∃ y ∈ K, f (twistedConj θ y (q : G)) ≠ 0}
  let V := (fun p : G × G => p.1 * p.2 * (θ p.1)⁻¹) '' (K ×ˢ tsupport f)
  have hV : IsCompact V :=
    (hK.prod hf).image ((continuous_fst.mul continuous_snd).mul (hθ.comp continuous_fst).inv)
  have hR : R.Finite := (finite_in_compact Γ hV).subset (by
    rintro q ⟨y, hy, hf⟩
    refine ⟨(y, twistedConj θ y (q : G)), ⟨hy, subset_tsupport f hf⟩, ?_⟩
    rw [twistedConj_apply]
    group)
  let : Finite R := hR
  let s : Setoid R :=
    { r := fun a b => IsTwistedConjugate Γ θ (a.val : G) (b.val : G)
      iseqv := ⟨fun a => IsTwistedConjugate.refl Γ θ (a.val : G),
        fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩ }
  obtain ⟨m, rep, c, hc, hrep, hfixed⟩ := exists_classRepresentatives s
  refine ⟨⟨m, fun i => (rep i).val, ?_, ?_, ?_⟩⟩
  · intro i j h
    rw [← hrep i, ← hrep j]
    exact hfixed _ _ h
  · intro i
    obtain ⟨y, -, hy⟩ := (rep i).property
    exact ⟨y, hy⟩
  · rintro q ⟨x, hx⟩
    obtain ⟨γ, hγ⟩ := hcover x
    let q' : Γ := ⟨(γ : G) * (q : G) * (θ γ)⁻¹,
      Γ.mul_mem (Γ.mul_mem γ.2 q.2) (Γ.inv_mem (hθΓ γ γ.2))⟩
    have hsub : twistedConj θ (γ : G) (q' : G) = (q : G) := by
      change (γ : G)⁻¹ * ((γ : G) * (q : G) * (θ γ)⁻¹) * θ γ = (q : G)
      group
    have hnonzero : f (twistedConj θ ((γ : G) * x) (q' : G)) ≠ 0 := by
      rw [← twistedConj_mul, hsub]
      exact hx
    let q'' : R := ⟨q', ⟨(γ : G) * x, hγ, hnonzero⟩⟩
    exact ⟨c q'', (hc q'').trans ⟨γ, γ.property, hsub⟩⟩

/-- A choice of the contributing twisted classes on a compact quotient. -/
def contributingTwistedClasses (f : G → ℂ) (hf : HasCompactSupport f) :
    ContributingTwistedClasses Γ θ f :=
  Classical.choice (nonempty_contributingTwistedClasses Γ θ hθ hθΓ f hf)

include hθ hθΓ in
/-- A twisted centralizer of a rational point has a compact quotient by its rational subgroup
when the original rational quotient is compact. -/
theorem compactSpace_twistedCentralizerQuotient (r : Γ) :
    CompactSpace (LeftQuotient (Γ.subgroupOf (twistedCentralizer θ (r : G)))) := by
  classical
  obtain ⟨K, hK, hcover⟩ := LeftCosetSpace.exists_isCompact_representatives Γ
  let C := twistedCentralizer θ (r : G)
  let D := Γ.subgroupOf C
  have hC : IsClosed (C : Set G) := isClosed_twistedCentralizer θ hθ (r : G)
  let V := (fun k : G => k * (r : G) * (θ k)⁻¹) '' K
  have hV : IsCompact V := hK.image ((continuous_id.mul continuous_const).mul hθ.inv)
  let R : Set Γ := {q | (q : G) ∈ V ∧ IsTwistedConjugate Γ θ (r : G) (q : G)}
  let : Finite R := (finite_in_compact Γ hV).subset (fun _ h => h.1)
  have hconj (q : R) : ∃ z : Γ, twistedConj θ (z : G) (r : G) = (q.val : G) := by
    obtain ⟨z, hz, he⟩ := q.property.2
    exact ⟨⟨z, hz⟩, he⟩
  choose z hz using hconj
  let L : Set C := Subtype.val ⁻¹' ⋃ q : R, (fun k : G => (z q : G) * k) '' K
  have hL : IsCompact L := hC.isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_iUnion fun q => hK.image (continuous_const.mul continuous_id))
  have hl (c : C) : ∃ d : D, (d : C) * c ∈ L := by
    obtain ⟨γ, hγ⟩ := hcover c.val
    let q : Γ := ⟨(γ : G) * (r : G) * (θ γ)⁻¹,
      Γ.mul_mem (Γ.mul_mem γ.2 r.2) (Γ.inv_mem (hθΓ γ γ.2))⟩
    have hc : (c : G)⁻¹ * (r : G) * θ c = (r : G) := c.property
    have hc' : (c : G) * (r : G) * (θ c)⁻¹ = (r : G) := by
      calc
        (c : G) * (r : G) * (θ c)⁻¹ =
            (c : G) * ((c : G)⁻¹ * (r : G) * θ c) * (θ c)⁻¹ :=
          congrArg (fun y : G => (c : G) * y * (θ c)⁻¹) hc.symm
        _ = (r : G) := by group
    have hq : ((γ : G) * c.val) * (r : G) * (θ ((γ : G) * c.val))⁻¹ = (q : G) := by
      rw [map_mul, mul_inv_rev]
      change _ = (γ : G) * (r : G) * (θ γ)⁻¹
      calc
        _ = (γ : G) * ((c : G) * (r : G) * (θ c)⁻¹) * (θ γ)⁻¹ := by group
        _ = _ := by rw [hc']
    have hsub : twistedConj θ (γ : G) (q : G) = (r : G) := by
      change (γ : G)⁻¹ * ((γ : G) * (r : G) * (θ γ)⁻¹) * θ γ = _
      group
    let q' : R := ⟨q, ⟨(γ : G) * c.val, hγ, hq⟩,
      (show IsTwistedConjugate Γ θ (q : G) (r : G) from ⟨γ, γ.2, hsub⟩).symm⟩
    have hd : (z q' : G) * (γ : G) ∈ C := by
      change twistedConj θ ((z q' : G) * (γ : G)) (r : G) = (r : G)
      rw [← twistedConj_mul, hz q']
      exact hsub
    refine ⟨⟨⟨_, hd⟩, Γ.mul_mem (z q').2 γ.2⟩, Set.mem_iUnion.mpr ⟨q', ?_⟩⟩
    exact ⟨(γ : G) * c.val, hγ, (mul_assoc _ _ _).symm⟩
  have himage : leftQuotientMap D '' L = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    obtain ⟨c, rfl⟩ := (leftQuotient_isOpenQuotientMap D).surjective q
    obtain ⟨d, hd⟩ := hl c
    exact ⟨(d : C) * c, hd, leftQuotientMap_subgroup_mul D d c⟩
  exact isCompact_univ_iff.mp (himage ▸ hL.image (leftQuotient_isOpenQuotientMap D).continuous)

end Geometry

section Trace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (LeftQuotient Γ)]
  [MeasurableSpace (LeftQuotient Γ)] [BorelSpace (LeftQuotient Γ)]
  (ν : Measure (LeftQuotient Γ)) (hν : IsCompatible Γ μ Measure.count ν)
  (θ : G ≃ₜ* G) (hθΓ : ∀ x : G, θ x ∈ Γ ↔ x ∈ Γ)
  (hθν : MeasurePreserving (quotientAutomorphism Γ θ hθΓ).symm ν ν)
  (f : C_c(G, ℂ))

local notation "θhom" => MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv θ)

/-- The trace-class twisted right convolution on a compact quotient has the finite geometric
expansion for any compatible centralizer measures. -/
theorem compactTwistedTraceExpansion :
    letI : T2Space (LeftQuotient Γ) :=
      leftQuotient_t2Space Γ Subgroup.isClosed_of_discreteTopology
    letI : ν.Regular := hν.regular
    let π := quotientRightRegular Γ ν hν.right_invariant
    let Rf := integratedIsometricAction μ π
      (norm_quotientRightRegular_apply Γ ν hν.right_invariant)
      (aestronglyMeasurable_quotientRightRegular_apply Γ ν hν.right_invariant μ) f
      (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
    let Tf := Rf.comp (twistOperator Γ θ hθΓ ν hθν)
    IsTraceClass Tf →
    let r := contributingTwistedClasses Γ θhom θ.continuous
      (fun x hx => (hθΓ x).mpr hx) f f.hasCompactSupport
    SimpleTraceGeometricExpansion Γ θhom μ f (operatorTrace Tf) r.representative := by
  intro π Rf Tf hTf r _ _ _ _ μC _ _ _ νC νΓC hνC hνΓC
  let : T2Space (LeftQuotient Γ) :=
    leftQuotient_t2Space Γ Subgroup.isClosed_of_discreteTopology
  let : ν.Regular := hν.regular
  have hfinite (j : Fin r.count) : νΓC j Set.univ ≠ ⊤ := by
    let : CompactSpace (LeftQuotient (Γ.subgroupOf (twistedCentralizer θhom
        (r.representative j : G)))) := compactSpace_twistedCentralizerQuotient Γ θhom θ.continuous
      (fun x hx => (hθΓ x).mpr hx) (r.representative j)
    let : (νΓC j).Regular := (hνΓC j).regular
    exact (isCompact_univ.measure_lt_top («μ» := νΓC j)).ne
  have hsupp := exists_isCompact_twistedSupport_of_compactSpace Γ
    Subgroup.isClosed_of_discreteTopology θhom f
  obtain ⟨hsum, hi⟩ := hasSum_twistedOrbitalIntegral_of_isCompatible μ Γ ν hν θhom
    θ.continuous (fun x hx => (hθΓ x).mpr hx) f hsupp r.representative
    r.distinct r.covers μC νC νΓC hνC hνΓC hfinite
  have hdiag := (integrable_twistedKernelDiagonal_and_operatorTrace_eq μ Γ ν hν θ hθΓ hθν
    π (norm_quotientRightRegular_apply Γ ν hν.right_invariant)
    (aestronglyMeasurable_quotientRightRegular_apply Γ ν hν.right_invariant μ)
    (quotientRightRegular_coeFn Γ ν hν.right_invariant) f hTf).2
  have hdiag' : twistedKernelDiagonal Γ θ (fun x hx => (hθΓ x).mpr hx) f =
      twistedKernelDiagonal Γ θhom (fun x hx => (hθΓ x).mpr hx) f := by
    funext q
    induction q using Quotient.inductionOn
    rfl
  rw [hdiag'] at hdiag
  exact ⟨hfinite, hi, hdiag.trans (hsum.unique (hasSum_fintype _))⟩

end Trace
end Langlands.TraceFormula
