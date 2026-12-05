import Langlands.TraceFormula.NormOneThreePlaceOrbital
import Langlands.TraceFormula.AbstractSimpleWeightedStatement

/-!
# Weighted orbital integrals on the norm-one group: transfer, scaling, positivity, one place

For a character `ω` trivial on the centralizer `C_δ` of `δ`, the weighted orbital integral
`∫_{C_δ \ G} ω(x) f(x⁻¹ δ x) dx` is the ordinary orbital integral of the function
`weightTransfer ω δ f`, equal to `ω(x) f(y)` at a point `y = x⁻¹ δ x` of the orbit and to zero
off the orbit (`weightedOrbitalIntegral_eq_twistedOrbitalIntegral`). Consequences: the
nonvanishing of weighted orbital integrals does not depend on the compatible measures
(`weightedOrbitalIntegral_ne_zero_iff_of_isCompatible`), a positivity criterion
(`weightedOrbitalIntegral_ne_zero_of_re_nonneg`), and the factorization of a norm-one
weighted orbital integral at one finite place (`weightedNormOneFinitePlaceOrbital`).
See the paired Markdown.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Topology
open scoped CategoryTheory.MonObj NNReal CompactlySupported

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.QuotientIntegration AdelicGroupAutomorphism

universe u

section Transfer

variable {Y : Type*} [Group Y]

open Classical in
/-- The weight transfer of `f` along the orbit of `δ`: at `y = x⁻¹ δ x` it is `ω(x) f(y)` for
a chosen such `x`, and it is zero off the orbit. -/
def weightTransfer (ω : Y →* Circle) (δ : Y) (f : Y → ℂ) : Y → ℂ := fun y =>
  if h : ∃ x : Y, x⁻¹ * δ * x = y then (ω h.choose : ℂ) * f y else 0

/-- On the orbit, the weight transfer is `ω(x) f(x⁻¹ δ x)`, independently of the chosen
conjugating element, because `ω` is trivial on the centralizer. -/
theorem weightTransfer_conj (ω : Y →* Circle) (δ : Y)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id Y) δ, ω c = 1) (f : Y → ℂ) (x : Y) :
    weightTransfer ω δ f (x⁻¹ * δ * x) = (ω x : ℂ) * f (x⁻¹ * δ * x) := by
  have h : ∃ x' : Y, x'⁻¹ * δ * x' = x⁻¹ * δ * x := ⟨x, rfl⟩
  have key : ∀ x' : Y, x'⁻¹ * δ * x' = x⁻¹ * δ * x → ω x' = ω x := by
    intro x' hspec
    have hc : x' * x⁻¹ ∈ twistedCentralizer (MonoidHom.id Y) δ := by
      rw [mem_twistedCentralizer, MonoidHom.id_apply]
      calc (x' * x⁻¹)⁻¹ * δ * (x' * x⁻¹)
          = x * (x'⁻¹ * δ * x') * x⁻¹ := by group
        _ = δ := by rw [hspec]; group
    have hx : x' = (x' * x⁻¹) * x := by group
    rw [hx, map_mul, hω _ hc, one_mul]
  unfold weightTransfer
  split_ifs
  exact congrArg (fun z : Circle => (z : ℂ) * f (x⁻¹ * δ * x)) (key _ h.choose_spec)

/-- The ordinary orbit function of the weight transfer is the weighted orbit function. -/
theorem twistedOrbitFunction_weightTransfer (ω : Y →* Circle) (δ : Y)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id Y) δ, ω c = 1) (f : Y → ℂ) :
    twistedOrbitFunction (MonoidHom.id Y) δ (weightTransfer ω δ f) =
      weightedOrbitFunction ω δ hω f := by
  funext q
  induction q using Quotient.inductionOn with
  | h x => exact weightTransfer_conj ω δ hω f x

/-- A weighted orbital integral is the ordinary orbital integral of the weight transfer. -/
theorem weightedOrbitalIntegral_eq_twistedOrbitalIntegral (ω : Y →* Circle) (δ : Y)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id Y) δ, ω c = 1)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id Y) δ))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id Y) δ))) (f : Y → ℂ) :
    weightedOrbitalIntegral ω δ hω ν f =
      twistedOrbitalIntegral (MonoidHom.id Y) δ ν (weightTransfer ω δ f) := by
  unfold weightedOrbitalIntegral twistedOrbitalIntegral
  rw [twistedOrbitFunction_weightTransfer ω δ hω f]

/-- Orbital integrals only see the values of a function on the orbit. -/
theorem twistedOrbitalIntegral_congr_orbit (δ : Y)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id Y) δ))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id Y) δ))) (f g : Y → ℂ)
    (h : ∀ x : Y, f (x⁻¹ * δ * x) = g (x⁻¹ * δ * x)) :
    twistedOrbitalIntegral (MonoidHom.id Y) δ ν f =
      twistedOrbitalIntegral (MonoidHom.id Y) δ ν g := by
  unfold twistedOrbitalIntegral
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h x => exact h x

end Transfer

section Scaling

variable {Y : Type*} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- Weighted orbital integrals for two compatible choices of measures vanish together. -/
theorem weightedOrbitalIntegral_ne_zero_iff_of_isCompatible (ω : Y →* Circle) (δ : Y)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id Y) δ, ω c = 1)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id Y) δ))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id Y) δ))] (μY : Measure Y)
    {μC μC' : Measure (twistedCentralizer (MonoidHom.id Y) δ)}
    [μC.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μC] [μC.IsOpenPosMeasure]
    [μC'.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μC'] [μC'.IsOpenPosMeasure]
    {ν ν' : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id Y) δ))}
    (h : IsCompatible (twistedCentralizer (MonoidHom.id Y) δ) μY μC ν)
    (h' : IsCompatible (twistedCentralizer (MonoidHom.id Y) δ) μY μC' ν') (f : Y → ℂ) :
    weightedOrbitalIntegral ω δ hω ν f ≠ 0 ↔ weightedOrbitalIntegral ω δ hω ν' f ≠ 0 := by
  rw [weightedOrbitalIntegral_eq_twistedOrbitalIntegral,
    weightedOrbitalIntegral_eq_twistedOrbitalIntegral]
  exact twistedOrbitalIntegral_ne_zero_iff_of_isCompatible (MonoidHom.id Y) continuous_id δ μY
    h h' _

end Scaling

section Positivity

/-- A weighted orbital integral of a continuous function is nonzero when the weighted integrand
`ω(x) φ(x⁻¹ δ x)` has nonnegative real part everywhere, `φ(δ)` has positive real part, and the
weighted orbit function is integrable. -/
theorem weightedOrbitalIntegral_ne_zero_of_re_nonneg {Z : Type*} [Group Z] [TopologicalSpace Z]
    [IsTopologicalGroup Z] [MeasurableSpace Z] (ω : Z →* Circle) (hωc : Continuous ω) (δ : Z)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id Z) δ, ω c = 1)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id Z) δ))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id Z) δ))]
    [MeasurableSpace (twistedCentralizer (MonoidHom.id Z) δ)]
    [MeasurableMul (twistedCentralizer (MonoidHom.id Z) δ)]
    (μZ : Measure Z) (μC : Measure (twistedCentralizer (MonoidHom.id Z) δ))
    [μC.IsMulRightInvariant] (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id Z) δ)))
    (hν : IsCompatible (twistedCentralizer (MonoidHom.id Z) δ) μZ μC ν) (φ : Z → ℂ)
    (hφ : Continuous φ) (hnn : ∀ x, 0 ≤ ((ω x : ℂ) * φ (x⁻¹ * δ * x)).re)
    (hpos : 0 < (φ δ).re) (hint : Integrable (weightedOrbitFunction ω δ hω φ) ν) :
    weightedOrbitalIntegral ω δ hω ν φ ≠ 0 := by
  have := hν.isOpenPosMeasure
  let g : LeftQuotient (twistedCentralizer (MonoidHom.id Z) δ) → ℝ := fun q =>
    (weightedOrbitFunction ω δ hω φ q).re
  have hcont : Continuous (weightedOrbitFunction ω δ hω φ) := by
    apply continuous_quot_lift
    exact (continuous_subtype_val.comp hωc).mul
      (hφ.comp ((continuous_inv.mul continuous_const).mul continuous_id))
  have hg : Continuous g := Complex.continuous_re.comp hcont
  have hg0 : 0 ≤ g := fun q => by
    induction q using Quotient.inductionOn with
    | h x => exact hnn x
  have hg1 : 0 < g (Quotient.mk _ 1) := by
    change 0 < ((ω 1 : ℂ) * φ (1⁻¹ * δ * 1)).re
    simpa only [map_one, Circle.coe_one, one_mul, inv_one, mul_one] using hpos
  have hgint : Integrable g ν := hint.re
  have hpos' : 0 < ∫ q, g q ∂ν := by
    rw [integral_pos_iff_support_of_nonneg hg0 hgint]
    have hsub : {q | 0 < g q} ⊆ Function.support g := fun q hq => (ne_of_gt hq)
    exact lt_of_lt_of_le ((isOpen_lt continuous_const hg).measure_pos ν ⟨_, hg1⟩)
      (measure_mono hsub)
  intro h0
  have hre : (weightedOrbitalIntegral ω δ hω ν φ).re = ∫ q, g q ∂ν := by
    unfold weightedOrbitalIntegral
    exact (integral_re hint).symm
  rw [h0, Complex.zero_re] at hre
  linarith

end Positivity

section Exterior

variable {Y : Type*} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
  [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y]

private theorem exteriorQuotient_exists_of_comm (C : Subgroup Y) (hC : IsClosed (C : Set Y))
    (μY : Measure Y) [μY.IsHaarMeasure] [μY.IsMulRightInvariant]
    (hcomm : ∀ x y : C, x * y = y * x)
    [MeasurableSpace (LeftQuotient C)] [BorelSpace (LeftQuotient C)] :
    ∃ (μC : Measure C) (_ : μC.IsHaarMeasure) (hR : μC.IsMulRightInvariant),
      letI := hR
      ∃ ν : Measure (LeftQuotient C), IsCompatible C μY μC ν := by
  let : LocallyCompactSpace C := hC.locallyCompactSpace
  let : SecondCountableTopology C := TopologicalSpace.Subtype.secondCountableTopology (C : Set Y)
  let : BorelSpace C := Subtype.borelSpace (· ∈ C)
  let μC : Measure C := Measure.haar
  have hR : μC.IsMulRightInvariant := ⟨fun y => by
    have h : (fun x : C => x * y) = fun x => y * x := funext fun x => hcomm x y
    rw [h, map_mul_left_eq_self]⟩
  exact ⟨μC, inferInstance, hR, compatibleMeasureExists C hC μY μC⟩

end Exterior

section NormOne

variable (K : Type u) [Field K] [NumberField K]
  (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
  (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
  (hc : IsCentral i)

local notation "H" => normOneSubgroup K G

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

/-- The local component at `v` of a character of the norm-one group: its restriction along the
norm-one inclusion of the local group. -/
abbrev localWeight (v : Langlands.Global.FinitePlace K) (ω : H →* Circle) :
    PlaceGroupPoints K G (.inr v) →* Circle :=
  ω.comp (normOneFinitePlaceInclusion K G v T i hi I e hc).toMonoidHom

omit [LocallyOfFiniteType G.X.hom] in
set_option maxRecDepth 3400 in
/-- A character trivial on the centralizer of `δ` has local components trivial on the local
centralizers. -/
theorem localWeight_trivial (v : Langlands.Global.FinitePlace K) (ω : H →* Circle) (δ : H)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id H) δ, ω c = 1) :
    ∀ c ∈ twistedCentralizer (MonoidHom.id (PlaceGroupPoints K G (.inr v)))
      (normOneFinitePlaceProjection K G v δ), localWeight K G T i hi I e hc v ω c = 1 := by
  intro c hcv
  let D := normOneFinitePlaceDecomposition K G v T i hi I e hc
  have hD : D (c, 1) = normOneFinitePlaceInclusion K G v T i hi I e hc c :=
    mul_one (normOneFinitePlaceInclusion K G v T i hi I e hc c)
  have hcv' : c⁻¹ * (D.symm δ).1 * c = (D.symm δ).1 := hcv
  have hmem : D (c, 1) ∈ twistedCentralizer (MonoidHom.id H) δ := by
    rw [mem_twistedCentralizer, MonoidHom.id_apply]
    conv_lhs => rw [← D.apply_symm_apply δ]
    rw [← map_inv, ← map_mul, ← map_mul]
    conv_rhs => rw [← D.apply_symm_apply δ]
    congr 1
    refine Prod.ext ?_ ?_
    · exact hcv'
    · change (1 : _)⁻¹ * (D.symm δ).2 * 1 = (D.symm δ).2
      rw [inv_one, one_mul, mul_one]
  have h1 := hω _ hmem
  rw [hD] at h1
  exact h1

set_option maxRecDepth 3400 in
set_option maxHeartbeats 3800000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- **One finite-place factor of a weighted norm-one orbital integral.** For a character `ω` of
the norm-one group trivial on the commutative centralizer of `δ` and compatible local measures
at a finite place `v`, there are compatible norm-one measures for which the weighted orbital
integral of the positive average of `x ↦ fv(x_v) fw(x)` is the local weighted orbital integral
of `fv`, weighted by the local component of `ω`, times a functional of `fw`. -/
theorem weightedNormOneFinitePlaceOrbital (v : Langlands.Global.FinitePlace K)
    [MeasurableSpace (PlaceGroupPoints K G (.inr v))] [BorelSpace (PlaceGroupPoints K G (.inr v))]
    [(Measure.haar : Measure H).IsMulRightInvariant] (δ : H) (ω : H →* Circle)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id H) δ, ω c = 1)
    (hcomm : ∀ x y : twistedCentralizer (MonoidHom.id H) δ, x * y = y * x)
    (μv : Measure (PlaceGroupPoints K G (.inr v))) [μv.IsHaarMeasure]
    (μCv : Measure (twistedCentralizer (MonoidHom.id (PlaceGroupPoints K G (.inr v)))
      (normOneFinitePlaceProjection K G v δ)))
    [μCv.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μCv] [μCv.IsOpenPosMeasure]
    (νv : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id (PlaceGroupPoints K G (.inr v)))
      (normOneFinitePlaceProjection K G v δ))))
    (hνv : IsCompatible _ μv μCv νv) :
    ∃ (μC : Measure (twistedCentralizer (MonoidHom.id H) δ))
      (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H) δ))),
      IsFiniteMeasureOnCompacts μC ∧ μC.IsOpenPosMeasure ∧
      ∃ hR : μC.IsMulRightInvariant, letI := hR
      IsCompatible _ (Measure.haar : Measure H) μC ν ∧
      ∃ E : (AdelicGroupPoints K G → ℂ) → ℂ,
        ∀ (fv : PlaceGroupPoints K G (.inr v) → ℂ) (fw : AdelicGroupPoints K G → ℂ),
          (∀ z x, fw (z * finitePlacePointInclusion K G v x) = fw z) →
          weightedOrbitalIntegral ω δ hω ν
              (normOnePositiveAverage K G T i (normalizedPositiveHaarMeasure K G T i hi I e hc)
                (fun x => fv (atPlace K G (.inr v) x) * fw x)) =
            weightedOrbitalIntegral (localWeight K G T i hi I e hc v ω)
              (normOneFinitePlaceProjection K G v δ)
              (localWeight_trivial K G T i hi I e hc v ω δ hω) νv fv * E fw := by
  classical
  let μH : Measure H := Measure.haar
  let P := normOneFinitePlaceProjection K G v
  let J := P.toMonoidHom.ker
  let D := normOneFinitePlaceDecomposition K G v T i hi I e hc
  let ρ := normalizedPositiveHaarMeasure K G T i hi I e hc
  let θ := MonoidHom.id H
  let θv := MonoidHom.id (PlaceGroupPoints K G (.inr v))
  let θJ := MonoidHom.id J
  let Cv := twistedCentralizer θv (D.symm δ).1
  let Cj := twistedCentralizer θJ (D.symm δ).2
  let C := twistedCentralizer θ δ
  let : LocallyCompactSpace (Langlands.Global.FiniteCompletion K v) :=
    (isCompact_adicCompletionIntegers K v).locallyCompactSpace_of_mem_nhds_of_addGroup
      ((Valued.isOpen_valuationSubring _).mem_nhds (v.adicCompletionIntegers K).zero_mem)
  let : LocallyCompactSpace (PlaceGroupPoints K G (.inr v)) :=
    G.affinePointsLocallyCompactSpace (placeCompletion K (.inr v))
  let : SecondCountableTopology J := TopologicalSpace.Subtype.secondCountableTopology (J : Set H)
  let : BorelSpace J := Subtype.borelSpace (· ∈ J)
  have hJ : IsClosed (J : Set H) := isClosed_eq P.continuous continuous_const
  let : LocallyCompactSpace J := hJ.locallyCompactSpace
  have hθ (p : PlaceGroupPoints K G (.inr v) × J) : θ (D p) = D (θv p.1, θJ p.2) := rfl
  have hCv : IsClosed (Cv : Set (PlaceGroupPoints K G (.inr v))) :=
    isClosed_twistedCentralizer θv continuous_id (D.symm δ).1
  have hCj : IsClosed (Cj : Set J) := isClosed_twistedCentralizer θJ continuous_id (D.symm δ).2
  let : LocallyCompactSpace Cv := hCv.locallyCompactSpace
  let : LocallyCompactSpace Cj := hCj.locallyCompactSpace
  let : SecondCountableTopology Cv :=
    TopologicalSpace.Subtype.secondCountableTopology (Cv : Set (PlaceGroupPoints K G (.inr v)))
  let : SecondCountableTopology Cj := TopologicalSpace.Subtype.secondCountableTopology (Cj : Set J)
  let μCv' : Measure Cv := μCv
  let νv' : Measure (LeftQuotient Cv) := νv
  have : μCv'.IsMulRightInvariant := (inferInstance : μCv.IsMulRightInvariant)
  have : IsFiniteMeasureOnCompacts μCv' := (inferInstance : IsFiniteMeasureOnCompacts μCv)
  have : μCv'.IsOpenPosMeasure := (inferInstance : μCv.IsOpenPosMeasure)
  have hνv' : IsCompatible Cv μv μCv' νv' := hνv
  let : SigmaFinite μCv' := SigmaFinite.of_isFiniteMeasureOnCompacts μCv'
  let E := (prodSubgroupHomeomorph Cv Cj).symm.trans
    (twistedCentralizerProductEquiv D θv θJ θ hθ δ)
  let j : Cj →* C := E.toMonoidHom.comp (MonoidHom.inr Cv Cj)
  have hj : Function.Injective j := fun x y h => congrArg Prod.snd (E.injective h)
  have hcommJ (x y : Cj) : x * y = y * x := by
    apply hj
    rw [map_mul, map_mul, hcomm]
  obtain ⟨μJ, hJHaar, _, hJRight, hprod⟩ :=
    productHaarNormalization D μv μH inferInstance inferInstance inferInstance
  let := hJHaar
  let := hJRight
  obtain ⟨μCj, hCjHaar, hCjRight, νj, hCjCompat⟩ :=
    exteriorQuotient_exists_of_comm Cj hCj μJ hcommJ
  let := hCjHaar
  let := hCjRight
  let : SigmaFinite μCj := SigmaFinite.of_isFiniteMeasureOnCompacts μCj
  let μC := twistedCentralizerProductMeasure D θv θJ θ hθ δ μCv' μCj
  let ν := twistedOrbitProductMeasure D θv θJ θ hθ δ νv' νj
  obtain ⟨hCompat, hFactor⟩ :=
    twistedOrbitalProduct D θv θJ θ hθ δ μv μJ μCv' μCj νv' νj hCv hCj hνv' hCjCompat
  -- the two components of the character
  let ωv := localWeight K G T i hi I e hc v ω
  let ωJ : J →* Circle := ω.comp J.subtype
  have hωv : ∀ c ∈ twistedCentralizer (MonoidHom.id (PlaceGroupPoints K G (.inr v)))
      (D.symm δ).1, ωv c = 1 := localWeight_trivial K G T i hi I e hc v ω δ hω
  have hωJ : ∀ c ∈ twistedCentralizer (MonoidHom.id J) (D.symm δ).2, ωJ c = 1 := by
    intro c hcJ
    have hcJ' : c⁻¹ * (D.symm δ).2 * c = (D.symm δ).2 := hcJ
    have hD : D (1, c) = (c : H) := by
      change normOneFinitePlaceInclusion K G v T i hi I e hc 1 * (c : H) = (c : H)
      rw [map_one, one_mul]
    have hmem : D (1, c) ∈ twistedCentralizer (MonoidHom.id H) δ := by
      rw [mem_twistedCentralizer, MonoidHom.id_apply]
      conv_lhs => rw [← D.apply_symm_apply δ]
      rw [← map_inv, ← map_mul, ← map_mul]
      conv_rhs => rw [← D.apply_symm_apply δ]
      congr 1
      refine Prod.ext ?_ ?_
      · change (1 : PlaceGroupPoints K G (.inr v))⁻¹ * (D.symm δ).1 * 1 = (D.symm δ).1
        rw [inv_one, one_mul, mul_one]
      · exact hcJ'
    have h1 := hω _ hmem
    rw [hD] at h1
    exact h1
  have hωD (x : H) : (ω x : ℂ) = (ωv (D.symm x).1 : ℂ) * (ωJ (D.symm x).2 : ℂ) := by
    conv_lhs => rw [← D.apply_symm_apply x]
    change ((ω (normOneFinitePlaceInclusion K G v T i hi I e hc (D.symm x).1 *
      ((D.symm x).2 : H)) : Circle) : ℂ) = _
    rw [map_mul, Circle.coe_mul]
    rfl
  refine ⟨μC, ν, inferInstance, inferInstance, inferInstance, ?_,
    fun fw => weightedOrbitalIntegral ωJ (D.symm δ).2 hωJ νj
      (fun z : J => normOnePositiveAverage K G T i ρ fw z.val), ?_⟩
  · have h := hCompat
    rw [hprod] at h
    exact h
  · intro fv fw hfw
    let F := normOnePositiveAverage K G T i ρ (fun x => fv (atPlace K G (.inr v) x) * fw x)
    let W : J → ℂ := fun y => normOnePositiveAverage K G T i ρ fw y.val
    have hF : F = fun z => fv (D.symm z).1 * W (D.symm z).2 := by
      funext z
      have hz := finitePlacePositiveTensor K G v T i hi I e hc fv fw hfw (D.symm z)
      change F (D (D.symm z)) = fv (D.symm z).1 * W (D.symm z).2 at hz
      rwa [D.apply_symm_apply] at hz
    change weightedOrbitalIntegral ω δ hω ν F =
      weightedOrbitalIntegral ωv (D.symm δ).1 hωv νv' fv *
        weightedOrbitalIntegral ωJ (D.symm δ).2 hωJ νj W
    rw [weightedOrbitalIntegral_eq_twistedOrbitalIntegral,
      weightedOrbitalIntegral_eq_twistedOrbitalIntegral,
      weightedOrbitalIntegral_eq_twistedOrbitalIntegral, ← hFactor]
    apply twistedOrbitalIntegral_congr_orbit
    intro x
    have hDx : D.symm (x⁻¹ * δ * x) =
        ((D.symm x).1⁻¹ * (D.symm δ).1 * (D.symm x).1,
          (D.symm x).2⁻¹ * (D.symm δ).2 * (D.symm x).2) := by
      rw [map_mul, map_mul, map_inv]
      rfl
    rw [weightTransfer_conj ω δ hω, hDx, weightTransfer_conj ωv _ hωv,
      weightTransfer_conj ωJ _ hωJ, hF]
    simp only [hDx]
    rw [hωD x]
    ring

/-- The local data at one point `x` of the local group for a weight `ωv` trivial on the
centralizer of `x`: compatible local measures for which the weighted local orbital integral of
`t` at `x` is nonzero. -/
def WeightedLocalOrbitalNonvanishingAt (v : Langlands.Global.FinitePlace K)
    [MeasurableSpace (PlaceGroupPoints K G (.inr v))] [BorelSpace (PlaceGroupPoints K G (.inr v))]
    (ωv : PlaceGroupPoints K G (.inr v) →* Circle) (x : PlaceGroupPoints K G (.inr v))
    (hωv : ∀ c ∈ twistedCentralizer (MonoidHom.id (PlaceGroupPoints K G (.inr v))) x, ωv c = 1)
    (t : PlaceGroupPoints K G (.inr v) → ℂ) : Prop :=
  ∃ (μv : Measure (PlaceGroupPoints K G (.inr v))) (_ : μv.IsHaarMeasure)
    (μCv : Measure (twistedCentralizer (MonoidHom.id (PlaceGroupPoints K G (.inr v))) x))
    (_ : μCv.IsMulRightInvariant) (_ : IsFiniteMeasureOnCompacts μCv) (_ : μCv.IsOpenPosMeasure)
    (νv : Measure (LeftQuotient (twistedCentralizer
      (MonoidHom.id (PlaceGroupPoints K G (.inr v))) x))),
    IsCompatible _ μv μCv νv ∧ weightedOrbitalIntegral ωv x hωv νv t ≠ 0

/-- The tensor with two prescribed finite factors and an exterior function. -/
def twoPlaceTensor (v₀ v₁ : Langlands.Global.FinitePlace K)
    (s₀ : PlaceGroupPoints K G (.inr v₀) → ℂ) (s₁ : PlaceGroupPoints K G (.inr v₁) → ℂ)
    (w : AdelicGroupPoints K G → ℂ) (x : AdelicGroupPoints K G) : ℂ :=
  s₀ (atPlace K G (.inr v₀) x) * (s₁ (atPlace K G (.inr v₁) x) * w x)

set_option maxHeartbeats 3200000 in
/-- **Weighted nonvanishing for two prescribed local factors.** Let `t₀, t₁` be local functions
at two distinct finite places whose weighted local orbital integrals at the components of `δ`
are nonzero for some compatible local measures, and let `b₀, b₁` be local functions such that
the weighted norm-one orbital integral of the positive average of `b₀ ⊗ b₁ ⊗ w` is nonzero for
every compatible choice of measures. Then the same holds for `t₀ ⊗ t₁ ⊗ w`. Each step factors
out one place with `weightedNormOneFinitePlaceOrbital`. -/
theorem weightedTwoPlaceTensor_orbitalIntegral_ne_zero
    [∀ v : Langlands.Global.FinitePlace K, MeasurableSpace (PlaceGroupPoints K G (.inr v))]
    [∀ v : Langlands.Global.FinitePlace K, BorelSpace (PlaceGroupPoints K G (.inr v))]
    [(Measure.haar : Measure H).IsMulRightInvariant]
    (v₀ v₁ : Langlands.Global.FinitePlace K) (h01 : v₀ ≠ v₁) (δ : H) (ω : H →* Circle)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id H) δ, ω c = 1)
    (hcomm : ∀ x y : twistedCentralizer (MonoidHom.id H) δ, x * y = y * x)
    (t₀ b₀ : PlaceGroupPoints K G (.inr v₀) → ℂ) (t₁ b₁ : PlaceGroupPoints K G (.inr v₁) → ℂ)
    (w : AdelicGroupPoints K G → ℂ)
    (hw₀ : ∀ z x, w (z * finitePlacePointInclusion K G v₀ x) = w z)
    (hw₁ : ∀ z x, w (z * finitePlacePointInclusion K G v₁ x) = w z)
    (hloc₀ : WeightedLocalOrbitalNonvanishingAt K G v₀ (localWeight K G T i hi I e hc v₀ ω)
      (normOneFinitePlaceProjection K G v₀ δ) (localWeight_trivial K G T i hi I e hc v₀ ω δ hω) t₀)
    (hloc₁ : WeightedLocalOrbitalNonvanishingAt K G v₁ (localWeight K G T i hi I e hc v₁ ω)
      (normOneFinitePlaceProjection K G v₁ δ) (localWeight_trivial K G T i hi I e hc v₁ ω δ hω) t₁)
    (hpos : ∀ (μC : Measure (twistedCentralizer (MonoidHom.id H) δ)) [μC.IsMulRightInvariant]
      [IsFiniteMeasureOnCompacts μC] [μC.IsOpenPosMeasure]
      (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H) δ))),
      IsCompatible _ (Measure.haar : Measure H) μC ν →
      weightedOrbitalIntegral ω δ hω ν
        (normOnePositiveAverage K G T i (normalizedPositiveHaarMeasure K G T i hi I e hc)
          (twoPlaceTensor K G v₀ v₁ b₀ b₁ w)) ≠ 0)
    (μC : Measure (twistedCentralizer (MonoidHom.id H) δ)) [μC.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μC] [μC.IsOpenPosMeasure]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H) δ)))
    (hν : IsCompatible _ (Measure.haar : Measure H) μC ν) :
    weightedOrbitalIntegral ω δ hω ν
      (normOnePositiveAverage K G T i (normalizedPositiveHaarMeasure K G T i hi I e hc)
        (twoPlaceTensor K G v₀ v₁ t₀ t₁ w)) ≠ 0 := by
  let ρ := normalizedPositiveHaarMeasure K G T i hi I e hc
  let O (ν' : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H) δ)))
      (s₀ : PlaceGroupPoints K G (.inr v₀) → ℂ) (s₁ : PlaceGroupPoints K G (.inr v₁) → ℂ) : ℂ :=
    weightedOrbitalIntegral ω δ hω ν'
      (normOnePositiveAverage K G T i ρ (twoPlaceTensor K G v₀ v₁ s₀ s₁ w))
  change O ν t₀ t₁ ≠ 0
  -- the place `v₀`
  obtain ⟨μv₀, _, μCv₀, _, _, _, νv₀, hνv₀, hO₀⟩ := hloc₀
  obtain ⟨μC₀, ν₀, _, _, hR₀, hc₀, E₀, hE₀⟩ :=
    weightedNormOneFinitePlaceOrbital K G T i hi I e hc v₀ δ ω hω hcomm μv₀ μCv₀ νv₀ hνv₀
  let := hR₀
  have hF₀ (s₀ : PlaceGroupPoints K G (.inr v₀) → ℂ) (s₁ : PlaceGroupPoints K G (.inr v₁) → ℂ) :
      O ν₀ s₀ s₁ = weightedOrbitalIntegral (localWeight K G T i hi I e hc v₀ ω)
        (normOneFinitePlaceProjection K G v₀ δ) (localWeight_trivial K G T i hi I e hc v₀ ω δ hω)
        νv₀ s₀ * E₀ (fun x => s₁ (atPlace K G (.inr v₁) x) * w x) := by
    apply hE₀
    intro z x
    rw [atPlace_mul_finitePlacePointInclusion_of_ne K G (Ne.symm h01), hw₀]
  have hb₀ : O ν₀ b₀ b₁ ≠ 0 := hpos μC₀ ν₀ hc₀
  have hA : O ν₀ t₀ b₁ ≠ 0 := by
    rw [hF₀] at hb₀ ⊢
    exact mul_ne_zero hO₀ (right_ne_zero_of_mul hb₀)
  -- the place `v₁`
  obtain ⟨μv₁, _, μCv₁, _, _, _, νv₁, hνv₁, hO₁⟩ := hloc₁
  obtain ⟨μC₁, ν₁, _, _, hR₁, hc₁, E₁, hE₁⟩ :=
    weightedNormOneFinitePlaceOrbital K G T i hi I e hc v₁ δ ω hω hcomm μv₁ μCv₁ νv₁ hνv₁
  let := hR₁
  have hF₁ (s₀ : PlaceGroupPoints K G (.inr v₀) → ℂ) (s₁ : PlaceGroupPoints K G (.inr v₁) → ℂ) :
      O ν₁ s₀ s₁ = weightedOrbitalIntegral (localWeight K G T i hi I e hc v₁ ω)
        (normOneFinitePlaceProjection K G v₁ δ) (localWeight_trivial K G T i hi I e hc v₁ ω δ hω)
        νv₁ s₁ * E₁ (fun x => s₀ (atPlace K G (.inr v₀) x) * w x) := by
    have h : twoPlaceTensor K G v₀ v₁ s₀ s₁ w = fun x => s₁ (atPlace K G (.inr v₁) x) *
        (s₀ (atPlace K G (.inr v₀) x) * w x) := by
      funext x
      simp only [twoPlaceTensor]
      ring
    change weightedOrbitalIntegral ω δ hω ν₁
      (normOnePositiveAverage K G T i ρ (twoPlaceTensor K G v₀ v₁ s₀ s₁ w)) = _
    rw [h]
    apply hE₁
    intro z x
    rw [atPlace_mul_finitePlacePointInclusion_of_ne K G h01, hw₁]
  have hB : O ν₁ t₀ t₁ ≠ 0 := by
    have h1 : O ν₁ t₀ b₁ ≠ 0 :=
      (weightedOrbitalIntegral_ne_zero_iff_of_isCompatible ω δ hω _ hc₀ hc₁ _).mp hA
    rw [hF₁] at h1 ⊢
    exact mul_ne_zero hO₁ (right_ne_zero_of_mul h1)
  exact (weightedOrbitalIntegral_ne_zero_iff_of_isCompatible ω δ hω _ hc₁ hν _).mp hB

end NormOne

end Langlands.TraceFormula
