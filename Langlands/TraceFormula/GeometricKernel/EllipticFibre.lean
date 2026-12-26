import Langlands.TraceFormula.GeometricKernel.EllipticCentralizer
import Langlands.TraceFormula.ExtendTwistedGeometricMeasures
import Langlands.Global.AdelicNormOneQuotientIso
import Langlands.Global.AdelicNormOneHaarRightInvariantProof
import Langlands.Global.CompactDiscreteQuotientUnimodularityProof
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # Proper elliptic orbits and compact centralizer quotients -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical ENNReal

namespace Langlands.TraceFormula

open GroupScheme Global AdelicGroupPoints ArthurTruncation TwistedParabolic
  GeometricKernel GeometricKernel.Adelic QuotientIntegration BaseChange

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "H" => normOneSubgroup F G
local notation "Γ₁" => rationalNormOneSubgroup F G
local notation "mH" => (Measure.haar : Measure (H))

namespace GeometricKernel.Adelic

/-- The rational element regarded as a norm-one adelic point. -/
def normOnePoint (d : Γ) : H := ⟨d.val,rationalSubgroup_le_normOneSubgroup F G d.property⟩

/-- Restriction of the adelic automorphism to the norm-one subgroup. -/
def normOneTwist (θ : G ≅ G) : H →* H := (normOnePointsIso θ).toMulEquiv.toMonoidHom

variable (θ : G ≅ G) (d : AdelicGroupPoints.rationalSubgroup F G)
local notation "C" => twistedCentralizer (normOneTwist θ) (normOnePoint d)
local notation "Λ" => rationalStabilizer θ d.val

section Algebra

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

theorem continuous_normOneTwist : Continuous (normOneTwist θ) := (normOnePointsIso θ).continuous

theorem mem_normOneCentralizer (x : H) : x ∈ C ↔ x.val ∈ twistedCentralizer (adelicPointsIso F θ) d.val := by
  rw [mem_twistedCentralizer,mem_twistedCentralizer,Subtype.ext_iff]
  rfl

theorem rationalStabilizer_le : Λ ≤ C := fun x hx => (mem_normOneCentralizer θ d x).mpr hx.2

theorem rationalStabilizer_subgroupOf (x : C) : x ∈ (Γ₁).subgroupOf (C) ↔ x.val ∈ Λ :=
  ⟨fun hx => ⟨hx,(mem_normOneCentralizer θ d x.val).mp x.property⟩,fun hx => hx.1⟩

end Algebra

set_option maxHeartbeats 900000 in
/-- The fibre at the rational point is compact and lifts to a compact set of
representatives in the full norm-one centralizer. -/
theorem compactSpace_centralizer_of_proper (hp : IsProperMap (rationalOrbitMap θ d.val)) :
    CompactSpace (LeftQuotient ((Γ₁).subgroupOf (C))) := by
  let Δ := (Γ₁).subgroupOf (C)
  have hC : IsClosed (C : Set H) :=
    isClosed_twistedCentralizer _ (continuous_normOneTwist θ) _
  have hΛ := (Λ).isClosed_of_isDiscrete (isDiscrete_rationalStabilizer θ d.val)
  obtain ⟨K,hK,hcov⟩ := leftQuotient_exists_isCompact_image (Λ) hΛ
    (hp.isCompact_preimage (isCompact_singleton (x := d.val)))
  let L : Set (C) := Subtype.val ⁻¹' K
  have hL : IsCompact L := hC.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  have he : leftQuotientMap Δ '' L = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    obtain ⟨c,rfl⟩ := LeftCosetSpace.mk_surjective Δ q
    have hc : leftQuotientMap (Λ) c.val ∈ leftQuotientMap (Λ) '' K := by
      rw [hcov]
      exact (mem_normOneCentralizer θ d c.val).mp c.property
    obtain ⟨k,hk,heq⟩ := hc
    have hkc : c.val * k⁻¹ ∈ Λ := (LeftCosetSpace.mk_eq_mk_iff (Λ) k c.val).mp heq
    have hkC : k ∈ C := by
      have := (C).inv_mem ((C).mul_mem ((C).inv_mem c.property) (rationalStabilizer_le θ d hkc))
      simpa only [inv_mul_cancel_left,inv_inv] using this
    refine ⟨⟨k,hkC⟩,hk,(LeftCosetSpace.mk_eq_mk_iff Δ _ _).mpr ?_⟩
    exact hkc.1
  exact isCompact_univ_iff.mp (he ▸ hL.image (leftQuotient_isOpenQuotientMap Δ).continuous)

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- Both quotient measures can be chosen with the same centralizer Haar measure. -/
theorem measures_of_proper (hG : IsConnectedReductive G) (hp : IsProperMap (rationalOrbitMap θ d.val)) :
    Nonempty (TwistedGeometricMeasures (Γ₁) (normOneTwist θ) (normOnePoint d) (mH)) := by
  let Δ := (Γ₁).subgroupOf (C)
  have hC : IsClosed (C : Set H) := isClosed_twistedCentralizer _ (continuous_normOneTwist θ) _
  have hΔ : IsDiscrete (Δ : Set (C)) := (isDiscrete_rationalNormOneSubgroup F G).preimage
    continuous_subtype_val.continuousOn Subtype.val_injective
  let : DiscreteTopology Δ := SetLike.isDiscrete_iff_discreteTopology.mp hΔ
  let : LocallyCompactSpace (C) := hC.locallyCompactSpace
  let : PolishSpace (C) := hC.polishSpace
  let : (mH).IsMulRightInvariant := normOneHaarRightInvariant F G hG.smooth hG.connectedSpace
  let mC : Measure (C) := Measure.haar
  let : mC.IsMulRightInvariant := compactDiscreteQuotientHaarRightInvariant (C) Δ hΔ
    (compactSpace_centralizer_of_proper θ d hp)
  let : (Measure.count : Measure Δ).IsHaarMeasure :=
    { lt_top_of_isCompact := fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete
      toIsMulLeftInvariant := inferInstance
      open_pos := fun _ _ hU => Measure.count_ne_zero hU }
  obtain ⟨ν,hν⟩ := compatibleMeasureExists (C) hC (mH) mC
  obtain ⟨σ,hσ⟩ := compatibleMeasureExists Δ (Δ.isClosed_of_isDiscrete hΔ) mC Measure.count
  exact ⟨⟨mC,inferInstance,inferInstance,inferInstance,ν,σ,hν,hσ⟩⟩

theorem finite_covolume_of_proper (hp : IsProperMap (rationalOrbitMap θ d.val))
    (M : TwistedGeometricMeasures (Γ₁) (normOneTwist θ) (normOnePoint d) (mH)) :
    M.rational Set.univ ≠ ⊤ := by
  let := compactSpace_centralizer_of_proper θ d hp
  let := M.rational_compatible.regular
  exact (show M.rational Set.univ < ⊤ from isCompact_univ.measure_lt_top).ne

end GeometricKernel.Adelic

namespace Ordinary.Truncation.Data

variable [IsAffineHom G.X.hom] (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)
  (hθ : FixesPair D.i D.ν θ) (hb : b.Transports) {s : Set (AdelicGroupPoints F G)}
  (hs : s = Set.univ ∨ ∃ O : Classes θ, s = O.val) (he : D.IsEllipticSelection b s)

attribute [local instance] Data.mono

include hθ hb hs he in
/-- Properness holds on the quotient by the rational stabilizer for every selected element. -/
theorem proper_elliptic_orbit (d : Γ) (hd : d.val ∈ s) : IsProperMap (rationalOrbitMap θ d.val) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_rationalOrbitMap θ d.val, fun {K} hK => ?_⟩
  obtain ⟨E⟩ := D.ellipticReduction b hθ hb he (D.coarse_stability b hθ hb hs).2 hK
  exact E.isCompact_preimage hK d.property hd

end Ordinary.Truncation.Data
end Langlands.TraceFormula
