import Langlands.TraceFormula.Local.EquisingularJRaoStatement
import Langlands.TraceFormula.Local.EquisingularJDescentProof
import Langlands.TraceFormula.Local.TwistedOrbitAveragingProof
import Langlands.Endoscopy.Weighted.RaoDomainProof
import Langlands.Endoscopy.Weighted.RaoCovarianceProof
import Langlands.Endoscopy.Weighted.RaoExponentialProof
import Langlands.Endoscopy.Weighted.ExponentialNaturalityProof
import Langlands.BruhatTits.Parabolic.QuotientCompactProof
import Langlands.Analysis.Local.OpenImageKernelWeilData
import Langlands.Representation.Aubert.General.RationalLeviUnimodularityReduction

/-! # Rao's density in the neutral centralizer for a twisted Jordan point -/

noncomputable section
set_option autoImplicit false

open Classical CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj Pointwise ENNReal

namespace Langlands.TraceFormula.Local
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.Weighted
open Endoscopy.Weighted.Unramified Langlands.AlgebraicGeometry.PointTopology QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances GroupScheme.Lie.FieldLie
open scoped Endoscopy.Weighted.RationalLie

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u
namespace TwistedRao

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]

section Transfer

variable {A B : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [LocallyCompactSpace A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [LocallyCompactSpace B]

omit [IsTopologicalGroup A] [LocallyCompactSpace A] [IsTopologicalGroup B]
    [LocallyCompactSpace B] in
theorem equiv_map (j : A →* B) (hj : IsClosedEmbedding j) (P : Subgroup A) :
    ∃ e : P ≃ₜ* (P.map j), ∀ q, (e q).val = j q.val := by
  let e := P.equivMapOfInjective j hj.injective
  have he : Continuous (fun x : P => (e x).val) := hj.continuous.comp continuous_subtype_val
  have hi : Continuous e.symm := by
    apply Continuous.subtype_mk
    apply hj.isEmbedding.continuous_iff.mpr
    have eq : j ∘ (fun x => (e.symm x).val) = (Subtype.val : P.map j → B) := by
      funext x
      exact congrArg Subtype.val (e.apply_symm_apply x)
    exact (show Continuous (j ∘ (fun x => (e.symm x).val)) by
      rw [eq]
      exact continuous_subtype_val)
  exact ⟨⟨e, he.subtype_mk _, hi⟩, fun _ => rfl⟩

omit [CharZero F] in
theorem lift_action (j : A →* B) (hj : IsClosedEmbedding j) (P : Subgroup A)
    (hP : IsClosed (P : Set A)) {α : Type} [Fintype α] {O : Set (α → F)}
    {D : MvPolynomial α F} {E : (α → F) → A}
    (h : RaoLinearAction (TwistedSpace.ofAut (MulEquiv.refl A)) P hP O D E)
    (τ : B ≃* B) (s : B) (hs : ∀ y, (j y)⁻¹ * s * τ (j y) = s) :
    ∃ hQ : IsClosed (P.map j : Set B),
      RaoLinearAction (TwistedSpace.ofAut τ) (P.map j) hQ O D (fun x => j (E x) * s) := by
  have hQ : IsClosed (P.map j : Set B) := hj.isClosedMap _ hP
  let : LocallyCompactSpace P := hP.locallyCompactSpace
  let : LocallyCompactSpace (P.map j) := hQ.locallyCompactSpace
  obtain ⟨e, he⟩ := equiv_map j hj P
  obtain ⟨idx, _, b, hb, ha⟩ := h
  refine ⟨hQ, idx, inferInstance, b, hb, ?_⟩
  intro q
  obtain ⟨p, rfl⟩ := e.surjective q
  obtain ⟨T, W, hT, hE, hW, hdet⟩ := ha p
  refine ⟨T, W, hT, ?_, hW, ?_⟩
  · intro x hx
    have hx' : E (T x) = p.val⁻¹ * E x * p.val := hE x hx
    have hsp : s * τ (j p.val) = j p.val * s := inv_mul_eq_iff_eq_mul.mp (by
      rw [← mul_assoc]; exact hs p.val)
    change j (E (T x)) * s = (e p).val⁻¹ * (j (E x) * s) * τ (e p).val
    simp only [hx', he, map_mul, map_inv, mul_assoc, hsp]
  · rw [Aubert.General.modularCharacter_continuousMulEquiv e p]
    exact hdet

omit [CharZero F] in
theorem orbit_measure [T2Space B] [MeasurableSpace B] [BorelSpace B]
    (j : A →* B) (hj : IsClosedEmbedding j) (P : Subgroup A)
    (hP : IsClosed (P : Set A)) {α : Type} [Fintype α] {O : Set (α → F)}
    {D : MvPolynomial α F} {E : (α → F) → A}
    (ho : IsOpen O) (hD : ∃ x ∈ O, MvPolynomial.eval x D ≠ 0) (hE : IsClosedEmbedding E)
    (z₀ : A) (hz : ∀ x ∈ O, ∃ q : P, E x = q.val⁻¹ * z₀ * q.val)
    (h : RaoLinearAction (TwistedSpace.ofAut (MulEquiv.refl A)) P hP O D E)
    (τ : B ≃* B) (s : B) (hs : ∀ y, (j y)⁻¹ * s * τ (j y) = s)
    (ht : (TwistedSpace.ofAut τ).IsTopological) :
    ∃ (hQ : IsClosed (P.map j : Set B)) (σ : Measure B) (_ : IsFiniteMeasureOnCompacts σ),
      σ ≠ 0 ∧ (∀ᵐ y ∂σ, ∃ q : P.map j, (TwistedSpace.ofAut τ).conj q.val (j z₀ * s) = y) ∧
      OrbitCovariance (TwistedSpace.ofAut τ) (P.map j) hQ σ := by
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have : SecondCountableTopology F :=
    Langlands.HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  obtain ⟨hQ, ha⟩ := lift_action j hj P hP h τ s hs
  let f := fun x => j (E x) * s
  have hf : IsClosedEmbedding f :=
    (Homeomorph.mulRight s).isClosedEmbedding.comp (hj.comp hE)
  let dx : Measure (α → F) := Measure.addHaar
  have : dx.IsAddHaarMeasure := inferInstanceAs (Measure.addHaar : Measure (α → F)).IsAddHaarMeasure
  let ν := dx.withDensity (raoDensity O D)
  obtain ⟨-, hc, hn, hO, hv⟩ := raoCovariance (TwistedSpace.ofAut τ) ht (P.map j) hQ
    dx O D f ho hD hf.continuous.measurable ha
  refine ⟨hQ, ν.map f, ?_, (Measure.map_ne_zero_iff hf.continuous.measurable.aemeasurable).mpr hn,
    ?_, hv⟩
  · constructor
    intro K hK
    rw [Measure.map_apply hf.continuous.measurable hK.measurableSet]
    exact (hf.isCompact_preimage hK).measure_lt_top
  · apply hf.measurableEmbedding.ae_map_iff.mpr
    filter_upwards [hO] with x hx
    obtain ⟨q, hq⟩ := hz x hx
    refine ⟨⟨j q.val, ⟨q.val, q.property, rfl⟩⟩, ?_⟩
    have hsp : s * τ (j q.val) = j q.val * s := inv_mul_eq_iff_eq_mul.mp (by
      rw [← mul_assoc]; exact hs q.val)
    change (j q.val)⁻¹ * (j z₀ * s) * τ (j q.val) = j (E x) * s
    simp only [hq, map_mul, map_inv, mul_assoc, hsp]

theorem shrink_compact (j : A →* B) (hj : Continuous j)
    (P : Subgroup A) (hP : IsClosed (P : Set A)) [CompactSpace (LeftQuotient P)]
    {H : Subgroup B} (hr : j.range = H) {D : Set (LeftQuotient H)}
    (hD : IsCompact D) (hH : IsClosed (H : Set B)) :
    ∃ T : Set B, IsCompact T ∧ ∀ g, leftQuotientMap H g ∈ D →
      ∃ q : P.map j, q.val⁻¹ * g ∈ T := by
  obtain ⟨L, hL, eL⟩ := leftQuotient_exists_isCompact_image P hP isCompact_univ
  obtain ⟨K, hK, eK⟩ := leftQuotient_exists_isCompact_image H hH hD
  refine ⟨(j '' L) * K, (hL.image hj).mul hK, ?_⟩
  intro g hg
  rw [← eK] at hg
  obtain ⟨k, hk, he⟩ := hg
  have hmem : g * k⁻¹ ∈ H := QuotientGroup.rightRel_apply.mp (Quotient.exact he)
  rw [← hr] at hmem
  obtain ⟨a, ha⟩ := hmem
  have hq : leftQuotientMap P a ∈ leftQuotientMap P '' L := by rw [eL]; trivial
  obtain ⟨l, hl, he'⟩ := hq
  have hp : a * l⁻¹ ∈ P := QuotientGroup.rightRel_apply.mp (Quotient.exact he')
  refine ⟨⟨j (a * l⁻¹), ⟨_, hp, rfl⟩⟩, j l, ⟨l, hl, rfl⟩, k, hk, ?_⟩
  change j l * k = (j (a * l⁻¹))⁻¹ * g
  rw [map_mul, map_inv, ha]
  group

end Transfer

section Domain

variable {J : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom J.X.hom]
    [IsAffine J.X.left] [Smooth J.X.hom]

set_option maxHeartbeats 1600000 in
theorem density_data (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ J)
    (X : RationalLie.Space J) (β : LinearMap.BilinForm F (RationalLie.Space J))
    (hs : β.IsSymm) (hn : β.Nondegenerate) (hl : β.lieInvariant (RationalLie.Space J))
    (hg : ∀ q ∈ (Dynamic.parabolic χ).rationalPoints, ∀ a b, β (q • a) (q • b) = β a b)
    (ht : (∃ Y, IsSl2Triple (Lie.cocharacterLieVector χ) X Y) ∨
      (X = 0 ∧ Lie.cocharacterLieVector χ = 0)) (z₀ : rationalPoints J)
    (hz : IsLieExponential J X z₀) :
    let P := (Dynamic.parabolic χ).rationalPoints
    ∃ (α : Type) (_ : Fintype α) (O : Set (α → F)) (D : MvPolynomial α F)
      (E : (α → F) → rationalPoints J) (hP : IsClosed (P : Set (rationalPoints J))),
      IsOpen O ∧ (∃ x ∈ O, MvPolynomial.eval x D ≠ 0) ∧ IsClosedEmbedding E ∧
      (∀ x ∈ O, ∃ q : P, E x = q.val⁻¹ * z₀ * q.val) ∧
      RaoLinearAction (TwistedSpace.ofAut (MulEquiv.refl _)) P hP O D E := by
  intro P
  let V := RationalLie.weightsFrom χ 2
  let α := Fin (Module.finrank F V)
  let a : (α → F) ≃ₗ[F] V := (Module.finBasis F V).equivFun.symm
  let i := V.subtype.comp a.toLinearMap
  have hi : Function.Injective i := V.subtype_injective.comp a.injective
  have he : LinearMap.range i = V := by
    rw [show i = V.subtype.comp a.toLinearMap from rfl, LinearMap.range_comp,
      LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  obtain ⟨E, hE, hEg, -⟩ := raoExponential χ i hi (he.le.trans (weightsFrom_le χ (by decide)))
  have heq (q : rationalPoints J) (_ : q ∈ P) (x : α → F) (hx : q⁻¹ • X = i x) :
      E x = q⁻¹ * z₀ * q := by
    have ht' : IsLieExponential J (q⁻¹ • X) (q⁻¹ * z₀ * q⁻¹⁻¹) :=
      ((exponentialNaturality F J).2 q⁻¹ X).2 z₀ hz
    rw [inv_inv, hx] at ht'
    exact (hEg x _).1 ht'
  let r := ContinuousMulEquiv.refl (rationalPoints J)
  let C := TwistedSpace.ofAut (MulEquiv.refl (rationalPoints J))
  obtain ⟨ho, -, h⟩ := raoDomain_openDensity χ X β hs hn hl hg ht i hi he
  have hPQ : (Dynamic.parabolic χ).rationalPoints.map r.toMonoidHom = P := by
    exact Subgroup.map_id P
  have hh := h r C z₀ E heq
  dsimp only at hh
  rw [hPQ] at hh
  obtain ⟨-, hQ, D, hD, -, ha⟩ := hh
  refine ⟨α, inferInstance, raoDomain χ X i, D, E, hQ, ho, hD, hE, ?_, ha⟩
  rintro x ⟨q,hq,hx⟩
  exact ⟨⟨q,hq⟩, heq q hq x hx⟩

end Domain
end TwistedRao

set_option maxHeartbeats 1800000 in
theorem equisingularJRao : EquisingularJRaoStatement.{u} := by
  intro F _ _ _ _ _ G _ _ _ hG θ hθ s A z hu C dg _ m J _ hJ j hj hr z₀ hz χ X β
    hs hn hl hg ht he
  have : Smooth J.X.hom := hJ.smooth
  have : IsAffine J.X.left := isAffine_of_isAffineHom J.X.hom
  have : IsClosedImmersion j.hom.hom.left := hj
  let f := rationalPoints.map j
  have hf : IsClosedEmbedding f := isClosedEmbedding_rationalPointMap F j.hom.hom
  have hA := schemeCentralizer G θ s A.Z A.i A.represents
  have hmem (y : rationalPoints J) : f y ∈ neutralPoints A.i := by
    rw [← hr]
    exact ⟨y, rfl⟩
  have hfix (y : rationalPoints J) : (f y)⁻¹ * s * rationalPoints.mapEquiv θ (f y) = s :=
    hA.2.1 (hmem y)
  let P := (Dynamic.parabolic χ).rationalPoints
  obtain ⟨α, _, O, D, E, hP, ho, hD, hE, hOrg, ha⟩ :=
    TwistedRao.density_data χ X β hs hn hl hg ht z₀ he
  obtain ⟨hQ, σ, hσ, hne, horb, hcov⟩ := TwistedRao.orbit_measure f hf P hP ho hD hE
    z₀ hOrg ha (rationalPoints.mapEquiv θ) s hfix (rationalTwist_isTopological θ)
  change f z₀ = z at hz
  rw [hz] at horb
  have : dg.IsMulRightInvariant := m.compat.isMulRightInvariant
  obtain ⟨-, hle, ⟨e⟩⟩ := schemeCentralizer G θ (z * s) C.Z C.i C.represents
  refine twistedOrbitAveraging (rationalTwist θ) (rationalTwist_isTopological θ) (z * s)
    hle (Finite.of_equiv _ e.symm) m (P.map f) hQ σ hne horb hcov ?_
  intro S hS
  obtain ⟨-, hc, -⟩ := equisingularJDescent hG hθ A (hz ▸ hmem z₀) hu C m
  obtain ⟨T, hT, hsT⟩ := hc S hS
  have hproper := semisimpleOrbitProper G hG θ hθ s A hA.2.1
  have : CompactSpace (LeftQuotient P) := (BruhatTits.dynamicParabolicQuotientCompact F J hJ χ).2
  have hH : IsClosed (neutralPoints A.i : Set (rationalPoints G)) := by
    rw [← hr]
    exact hf.isClosed_range
  obtain ⟨K, hK, hk⟩ := TwistedRao.shrink_compact f hf.continuous P hP hr
    (hproper.isCompact_preimage hT) hH
  exact ⟨K, hK, fun g h => hk g (hsT g h)⟩

end Langlands.TraceFormula.Local
