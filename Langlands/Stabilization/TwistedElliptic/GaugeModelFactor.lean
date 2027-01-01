import Langlands.Stabilization.TwistedElliptic.GaugeCongruenceMass
import Langlands.Stabilization.TwistedElliptic.GaugeCongruenceBalls
import Langlands.Stabilization.TwistedElliptic.SemisimpleGaugeGoodReduction
import Langlands.Global.CompletionIntegersSmoothPointLifting
import Langlands.Global.IntegralModelCompletions

/-! # A gauge factor at a place with a smooth model -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology Metric MeasureTheory
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme GroupScheme.GaloisPointComparison Global Adelic AdelicGroupPoints LocalModularCharacter

universe u v

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 90000

private theorem gauge_limit_same_tangent {F K : Type u} [Field F] [NontriviallyNormedField K]
    [Algebra F K] {d n mult : ℕ} {B : Type v} [Group B] [TopologicalSpace B]
    [IsTopologicalGroup B] [MeasurableSpace B] {S : Subgroup B}
    [BorelSpace S] [LocallyCompactSpace S] [SecondCountableTopology S]
    {M : B → Matrix (Fin n) (Fin n) K} {m : Measure S} [m.IsHaarMeasure]
    {vol : ℕ → ℝ → ℝ} {X : Fin d → Matrix (Fin n) (Fin n) F} (hf : ChartField K mult)
    (hM : M 1 = 1) (hM' : ∀ x y, M (x * y) = M x * M y) (hX : (gramOf X).det ≠ 0)
    (h : LocalGaugeMeasure S M (fun i => (algebraMap F K).mapMatrix (X i)) vol m)
    (c : Chart S M d) (hc : c.tangent = fun i => (algebraMap F K).mapMatrix (X i)) :
    Tendsto (fun r => (m (c.param '' ball 0 r)).toReal / vol d r) (𝓝[>] 0) (𝓝 1) := by
  have hg : c.gram.det = algebraMap F K (gramOf X).det := by
    rw [← c.gramOf_tangent, hc, RingHom.map_det, map_gramOf]
  have hn : c.gram.det ≠ 0 := hg ▸ (map_ne_zero (algebraMap F K)).mpr hX
  have hw : c.density mult = Real.sqrt (‖algebraMap F K (gramOf X).det‖ ^ mult) := by
    rw [Chart.density, hg]
  have hp := c.density_pos mult hn
  have ht := (LocalGaugeMeasure.toTrace hf hM hM' hX h hw).2 d c hn
  have hl := ht.div_const (c.density mult)
  rw [div_self hp.ne'] at hl
  refine hl.congr fun r => ?_
  rw [mass_toNNReal_smul _ _ hp, Chart.tube_one_preimage, mul_div_assoc, mul_div_cancel_left₀ _ hp.ne']

local instance (priority := high) gaugeFactorRealTopology : TopologicalSpace ℝ := inferInstance

attribute [local instance] identityChartTopology identityChartTopologicalRing
  identityChartPointsTopology identityChartPointsTopologicalGroup gaugeKernelAdd

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {d : ℕ} (a : GaugeLevel G d)
  (b : Module.Basis (Fin d) F (Additive (lieKernel G F)))

private theorem gauge_limit_parameters
    (hb : a.X = fun i => a.ρ.kernelDifferential F (b i))
    {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] [Algebra F K]
    {mult : ℕ} (hf : ChartField K mult) (p : Place F)
    (e : Lie.AffinePoints G K ≃ₜ* atOnly (⊤ : Subgroup (AdelicGroupPoints F G)) p)
    (π : AdelicGroupPoints F G →ₜ* Lie.AffinePoints G K) (he : ∀ x, π (e x).val = x)
    (ha : LocalGaugeMeasure (atOnly ⊤ p)
      (fun g => (a.ρ.affineMatrix (CommAlgCat.of F K) (π g)).val)
      (fun i => (algebraMap F K).mapMatrix (a.X i)) (gaugeBall p) (a.dm p))
    (c : RegularParameters G K d)
    (hc : ∀ i, c.tangent (Pi.single i 1) = Lie.kernelBaseChangeBasis G K b i) :
    Tendsto (fun r => (a.dm p ((fun x => e (c.param x)) '' ball 0 r)).toReal / gaugeBall p d r)
      (𝓝[>] 0) (𝓝 1) := by
  have := AdelicGroupPoints.secondCountableTopology F G
  have htop : IsClosed ((⊤ : Subgroup (AdelicGroupPoints F G)) : Set (AdelicGroupPoints F G)) :=
    isClosed_univ
  have : LocallyCompactSpace (atOnly (⊤ : Subgroup (AdelicGroupPoints F G)) p) :=
    (isClosed_atOnly htop p).locallyCompactSpace
  have : SecondCountableTopology (atOnly (⊤ : Subgroup (AdelicGroupPoints F G)) p) :=
    (isClosed_atOnly htop p).isClosedEmbedding_subtypeVal.isInducing.secondCountableTopology
  have := a.slice p
  let N := fun g => (a.ρ.affineMatrix (CommAlgCat.of F K) (π g)).val
  let C := c.chartOf a.ρ e N (fun x => by simp only [N, he])
  refine gauge_limit_same_tangent (M := N) hf (by simp [N]) (by intro x y; simp [N])
    a.det_ne_zero ha C ?_
  funext i
  dsimp only [C]
  rw [RegularParameters.chartOf_tangent, hc, Lie.kernelBaseChangeBasis_apply, hb]
  exact a.ρ.tangentMatrix_naturality (Algebra.ofId F K) (b i).toMul

omit [NumberField F] [IsAffine G.X.left] in
private theorem lie_dimension_extension (K : Type u) [Field K] [Algebra F K]
    [IsAffineHom (baseChanged F K G).X.hom]
    (z : Module.Basis (Fin d) F (Additive (lieKernel G F))) :
    Lie.dimension (baseChanged F K G) = d := by
  let b' := (Lie.kernelBaseChangeBasis G K z).map (Lie.kernelBaseChangeLinearEquiv F K G K).symm
  exact (Module.finrank_eq_card_basis b').trans (Fintype.card_fin _)

section Comparison

variable {R A K : Type u} [CommRing R] [IsDomain R] [Algebra R F] [IsFractionRing R F]
  (M : IntegralModel R F G) [CommRing A] [IsDomain A] [HenselianLocalRing A]
  [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] [CompactSpace A] [IsNoetherianRing A]
  [NontriviallyNormedField K] [Algebra R A] [Algebra A K] [IsFractionRing A K]
  [Algebra F K] [Algebra R K] [IsScalarTower R A K] [IsScalarTower R F K]

local notation "k" => IsLocalRing.ResidueField A

private instance : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom

omit [NumberField F] in
private theorem gauge_factor_of_model [Finite k] (hM : M.IsSmooth)
    (hprincipal : (IsLocalRing.maximalIdeal A).IsPrincipal)
    (hne : IsLocalRing.maximalIdeal A ≠ ⊥) (hAK : Continuous (algebraMap A K))
    {m : ℕ} (c : Fin m → AffineCoordinateRing R M.group.X)
    (hc : Algebra.adjoin R (Set.range c) = ⊤) (t : RegularParameters G K d)
    (hn : ∀ᶠ x in 𝓝 0, ‖fun j => familyValue G t.param (M.genericCoordinate (c j)) x -
      familyValue G t.param (M.genericCoordinate (c j)) 0‖ = ‖x‖)
    (r : ℕ → ℝ) (ht : Tendsto r atTop (𝓝[>] 0)) (hp : ∀ n, 0 < r n)
    (hm : ∀ (n : ℕ) (x : A), x ∈ IsLocalRing.maximalIdeal A ^ (n + 1) ↔
      ‖algebraMap A K x‖ < r n)
    (vol : ℝ → ℝ) (unit : ℝ)
    (ha : ∀ n, ((Nat.card k : ℝ) ^ d) ^ (n + 1) * vol (r n) = unit)
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H] [MeasurableMul H]
    (e : Lie.AffinePoints G K ≃ₜ* H) (mass : Measure H) [mass.IsMulLeftInvariant]
    (U : Set H) (hU : IsCompact U) (hU' : U ∈ 𝓝 1)
    (hu : U = e '' ((M.baseChange A K).coefficientIntegralPoints F K : Set _))
    (hl : Tendsto (fun s => (mass ((fun x => e (t.param x)) '' ball 0 s)).toReal / vol s)
      (𝓝[>] 0) (𝓝 1))
    (z : Module.Basis (Fin d) F (Additive (lieKernel G F))) :
    Lie.dimension (M.baseChange A K).specialFibre = d ∧
      (mass U).toReal / unit =
        (Nat.card (rationalPoints (M.baseChange A K).specialFibre) : ℝ) / (Nat.card k : ℝ) ^ d := by
  let B := M.baseChange A K
  let V := B.coefficientIntegralPoints F K
  let i := baseChangeCoeffEquiv F K G
  let f := e.toMonoidHom.comp i.toMonoidHom
  have hV : IsOpen (V : Set (Lie.AffinePoints G K)) := by
    apply V.isOpen_of_mem_nhds (g := 1)
    have h := e.continuous.continuousAt.preimage_mem_nhds
      (show U ∈ 𝓝 (e 1) by rw [map_one]; exact hU')
    change e ⁻¹' U ∈ 𝓝 1 at h
    rw [hu, Set.preimage_image_eq _ e.injective] at h
    exact h
  have hB : B.IsSmooth := M.isSmooth_baseChange A K hM
  have : IsAffineHom (baseChanged F K G).X.hom := by
    change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F K))
    infer_instance
  obtain ⟨⟨w⟩, hw⟩ := gauge_lie_ranks B hB (lie_dimension_extension K z)
  refine ⟨hw, gauge_mass_of_indices B hB hprincipal hne w f (e.injective.comp i.injective)
    mass U hU ?_ (fun n => (fun x => e (t.param x)) '' ball 0 (r n)) ?_
      (fun n => vol (r n)) unit ha (hl.comp ht)⟩
  · rw [hu, IntegralModel.coefficientIntegralPoints_eq_map]
    exact Set.image_image e i (B.integralPoints : Set _)
  · filter_upwards [eventually_image_eq_congruence M c hc t hn r ht hp hm hAK hV] with n hn'
    rw [← Set.image_image]
    refine ⟨e.isOpenMap _ hn'.1, ?_⟩
    rw [hn'.2]
    exact Set.image_image e i (B.congruenceSubgroupAt n.succPNat : Set _)

end Comparison

section Completions

open IntegralModelCompletions

variable (S : Finset (FinitePlace F)) (M : IntegralModel ((S : Set (FinitePlace F)).integer F) F G)

omit [IsAffineHom G.X.hom] in
/-- At almost all places where the integral model gives the prescribed slice,
the local mass quotient is the normalized special-fibre cardinality. -/
theorem GaugeLevel.eventually_localFactor_of_model (hM : M.IsSmooth) :
    ∀ᶠ v : FinitePlace F in cofinite, ∀ h : v ∉ S,
      (Subtype.val ⁻¹' a.K : Set (atOnly (⊤ : Subgroup (AdelicGroupPoints F G)) (.inr v))) =
        topSliceEquiv (A := G) (.inr v) ''
          (subgroup F S ⟨v,h⟩ M : Set (G.affinePoints (CommAlgCat.of F (FiniteCompletion F v)))) →
      Lie.dimension (model F S ⟨v,h⟩ M).specialFibre = d ∧
        a.localFactor (.inr v) =
          (Nat.card (rationalPoints (model F S ⟨v,h⟩ M).specialFibre) : ℝ) /
          (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers F)) : ℝ) ^ d := by
  have := a.reductive.isAffineHom
  obtain ⟨m, c, hc⟩ := M.exists_modelTests
  obtain ⟨z, hz⟩ := a.basis
  filter_upwards [eventually_norm_modelCoordinates M c hc z] with v hv h hs
  let R := (S : Set (FinitePlace F)).integer F
  let A := v.adicCompletionIntegers F
  let K := FiniteCompletion F v
  let : NontriviallyNormedField K :=
    Valued.toNontriviallyNormedField K (WithZero (Multiplicative ℤ))
  let : HenselianLocalRing A := adicCompletionIntegers_henselian _ F v
  let : CompactSpace A := isCompact_iff_compactSpace.mp (isCompact_adicCompletionIntegers F v)
  let : Algebra R A := (integerMap F S ⟨v,h⟩).toAlgebra
  let : Algebra R K := ((algebraMap F K).comp (algebraMap R F)).toAlgebra
  let : SMul R F := (inferInstance : Algebra R F).toSMul
  let : SMul R K := (inferInstance : Algebra R K).toSMul
  let : IsScalarTower R A K :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := A) (A := K) fun _ => rfl
  let : IsScalarTower R F K :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := F) (A := K) fun _ => rfl
  obtain ⟨t, ht⟩ := regularParameters_of_basis (K := K) a.reductive.smooth z
  obtain ⟨r, hr, hp, hm, ha⟩ := exists_gaugeRadii v d
  have := a.slice (.inr v)
  have hl := gauge_limit_parameters a z hz (ChartField.finitePlace v) (.inr v)
    (topSliceEquiv (A := G) (.inr v)) (atFinitePlace F G v)
    (atPlace_topSliceEquiv (A := G) (.inr v)) (a.gauge (.inr v)) t ht
  exact gauge_factor_of_model (A := A) (K := K) M hM (by infer_instance)
    (IsDiscreteValuationRing.not_a_field A) continuous_subtype_val c hc t (hv t ht)
    r hr hp hm (gaugeBall (.inr v) d) (gaugeUnitMass d (.inr v)) ha
    (topSliceEquiv (A := G) (.inr v)) (a.dm (.inr v)) (Subtype.val ⁻¹' a.K)
    ((isClosed_atOnly (S := ⊤) isClosed_univ (.inr v)).isClosedEmbedding_subtypeVal.isCompact_preimage
      a.compact) (continuous_subtype_val.continuousAt.preimage_mem_nhds a.nhds) hs hl z

end Completions

end Langlands.Stabilization.TwistedElliptic.TraceDensity
