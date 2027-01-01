import Langlands.Stabilization.TwistedElliptic.GaugeSplitting

/-! # Local coordinates for integration over a kernel -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology Metric
open scoped CategoryTheory.MonObj NNReal ENNReal Matrix.Norms.Operator

namespace Langlands.Stabilization.TwistedElliptic.GaugeQuotient
open GroupScheme Global Adelic AdelicGroupPoints TraceDensity LocalModularCharacter
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {k h n d : ℕ}

section Chart
variable {E : Type u} [NontriviallyNormedField E] [CompleteSpace E]
  {G : Type v} [Group G] [TopologicalSpace G] {S : Subgroup G}
  {M : G → Matrix (Fin n) (Fin n) E}

/-- Replacing a parametrization by one with the same first derivative gives a
chart on a possibly smaller ball. -/
theorem perturb (c : Chart S M d) (hc : c.gram.det ≠ 0) (f : (Fin d → E) → S)
    (hf : f 0 = 1) (ht : ContinuousAt f 0)
    (hd : HasStrictFDerivAt (fun x => M (f x)) c.differential 0) :
    ∃ a : Chart S M d, a.param = f ∧ a.tangent = c.tangent := by
  obtain ⟨g, L, hg, hL, hi⟩ := c.exists_retraction hc
  let φ := fun x => g (M (f x))
  have hφ : φ 0 = 0 := by simpa [φ, hf, c.origin] using hi.self_of_nhds
  let I := ContinuousLinearEquiv.refl E (Fin d → E)
  have hD : HasStrictFDerivAt φ I.toContinuousLinearMap 0 := by
    rw [show I.toContinuousLinearMap = L.comp c.differential from
      ContinuousLinearMap.ext fun x => (hL x).symm]
    have h : HasStrictFDerivAt g L (M (f 0)) := by rw [hf]; exact hg
    exact h.comp 0 hd
  let e := hD.toOpenPartialHomeomorph φ
  have hs : e.source ∈ 𝓝 0 := e.open_source.mem_nhds hD.mem_toOpenPartialHomeomorph_source
  have hm : ∀ᶠ x in 𝓝 0, φ x ∈ ball 0 c.radius := hD.continuousAt.preimage_mem_nhds
    (by rw [hφ]; exact ball_mem_nhds _ c.positive)
  have he : ∀ᶠ x in 𝓝 0, c.param (φ x) = f x := by
    have ht' : Tendsto f (𝓝 0) (𝓝 1) := hf ▸ ht.tendsto
    filter_upwards [ht' (c.image_mem_nhds hi)] with x hx
    obtain ⟨y, hy, hy'⟩ := hx
    change c.param y = f x at hy'
    change g (M (c.param y)) = y at hy
    dsimp only [φ]
    rw [← hy', hy]
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hs (hm.and he))
  refine ⟨⟨f, hf, r, hr, ?_, c.deriv, ?_⟩, rfl, rfl⟩
  · have hm' : Set.MapsTo φ (ball 0 r) (ball 0 c.radius) := fun x hx => (hsub hx).2.1
    have ho : IsOpenEmbedding (fun x : ball (0 : Fin d → E) r => φ x.val) :=
      e.isOpenEmbedding_restrict.comp
        (IsOpenEmbedding.inclusion (show ball 0 r ⊆ e.source from fun x hx => (hsub hx).1)
          (isOpen_ball.preimage continuous_subtype_val))
    have H : IsOpenEmbedding (ball (0 : Fin d → E) r |>.domRestrict f) := by
      have heq : (ball (0 : Fin d → E) r).domRestrict f =
          (fun x : ball (0 : Fin d → E) c.radius => c.param x.val) ∘
            (fun x : ball (0 : Fin d → E) r => (⟨φ x.val, hm' x.property⟩ : ball (0 : Fin d → E) c.radius)) :=
        funext fun x => (hsub x.property).2.2.symm
      rw [heq]
      apply c.chart.comp
      exact IsOpenEmbedding.of_comp _ isOpen_ball.isOpenEmbedding_subtypeVal ho
    exact H
  · intro i j
    let P := (Matrix.entryLinearMap E E (m := Fin n) (n := Fin n) i j).toContinuousLinearMap
    exact P.hasStrictFDerivAt.comp 0 hd

end Chart

def first (E : Type*) [NontriviallyNormedField E] [CompleteSpace E] (k h : ℕ) :
    (Fin (k+h) → E) →L[E] (Fin k → E) :=
  (LinearMap.fst E _ _ ∘ₗ (split E k h).toLinearMap).toContinuousLinearMap

def last (E : Type*) [NontriviallyNormedField E] [CompleteSpace E] (k h : ℕ) :
    (Fin (k+h) → E) →L[E] (Fin h → E) :=
  (LinearMap.snd E _ _ ∘ₗ (split E k h).toLinearMap).toContinuousLinearMap

def embed (E : Type*) [NontriviallyNormedField E] [CompleteSpace E] (k h : ℕ) :
    (Fin h → E) →L[E] (Fin (k+h) → E) :=
  ((split E k h).symm.toLinearMap ∘ₗ LinearMap.inr E _ _).toContinuousLinearMap

theorem embed_single {E : Type*} [NontriviallyNormedField E] [CompleteSpace E] (j : Fin h) :
    embed E k h (Pi.single j 1) = Pi.single (Fin.natAdd k j) 1 := by
  change (split E k h).symm (0, Pi.single j 1) = _
  rw [← split_right, LinearEquiv.symm_apply_apply]

section Parameters
attribute [local instance] identityChartTopology identityChartTopologicalRing
  identityChartPointsTopology identityChartPointsTopologicalGroup gaugeKernelAdd

variable {F E : Type u} [Field F] [NontriviallyNormedField E] [Algebra F E]
  {K B H A : GroupScheme (Spec (CommRingCat.of F))} [IsAffine A.X.left]

/-- A parametrization and its rational first derivatives in a representation. -/
def Frame (ρ : MatrixRepresentation A (Fin n)) (X : Fin d → Matrix (Fin n) (Fin n) F)
    (f : (Fin d → E) → Lie.AffinePoints A E) : Prop :=
  f 0 = 1 ∧ ContinuousAt f 0 ∧
    ∃ D : (Fin d → E) →L[E] Matrix (Fin n) (Fin n) E,
      HasStrictFDerivAt (fun x => (ρ.affineMatrix (CommAlgCat.of F E) (f x)).val) D 0 ∧
      ∀ j, D (Pi.single j 1) = (algebraMap F E).mapMatrix (X j)

variable [CompleteSpace E] [IsAffineHom A.X.hom]
    [LocallyOfFiniteType A.X.hom]

/-- One choice of regular parameters works in every representation. -/
theorem frames (hs : Smooth A.X.hom) (a : Module.Basis (Fin d) F (Additive (lieKernel A F))) :
    ∃ f : (Fin d → E) → Lie.AffinePoints A E, ∀ {n : ℕ} (ρ : MatrixRepresentation A (Fin n)),
      Frame ρ (fun j => ρ.kernelDifferential F (a j)) f := by
  obtain ⟨c, hc⟩ := regularParameters_of_basis (K := E) hs a
  refine ⟨c.param, fun {n} ρ => ?_⟩
  let M := fun x => (ρ.affineMatrix (CommAlgCat.of F E) x).val
  let C := c.chartOf ρ (topInclusion _) M (fun _ => rfl)
  refine ⟨c.origin, continuous_subtype_val.continuousAt.comp C.continuousAt_param,
    C.differential, C.differential_strict, ?_⟩
  intro j
  rw [C.differential_single]
  dsimp only [C]
  rw [RegularParameters.chartOf_tangent, hc, Lie.kernelBaseChangeBasis_apply]
  exact ρ.tangentMatrix_naturality (Algebra.ofId F E) (a j).toMul

variable {ρ : MatrixRepresentation A (Fin n)}
    {a : Module.Basis (Fin d) F (Additive (lieKernel A F))}
    {f : (Fin d → E) → Lie.AffinePoints A E}
    {G : Type v} [Group G] [TopologicalSpace G] {S : Subgroup G}
    {M : G → Matrix (Fin n) (Fin n) E}

theorem Frame.chart [CharZero F] (h : Frame ρ (fun j => ρ.kernelDifferential F (a j)) f)
    (hr : IsConnectedReductive A) (hρ : IsClosedSubgroup ρ)
    (e : Lie.AffinePoints A E ≃ₜ* S) (he : ∀ x, M (e x).val = (ρ.affineMatrix (CommAlgCat.of F E) x).val) :
    ∃ c : Chart S M d, c.param = e ∘ f ∧ c.tangent = fun j =>
      (algebraMap F E).mapMatrix (ρ.kernelDifferential F (a j)) := by
  obtain ⟨c, hc⟩ := exists_chart_of_basis hr.smooth ρ a e M he
  obtain ⟨h0, ht, D, hd, hD⟩ := h
  have hdiff : D = c.differential := by
    ext1 x
    rw [c.differential_eq_sum, hc]
    simp_rw [← hD, ← map_smul, ← map_sum]
    congr 1
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hg : c.gram.det ≠ 0 := by
    rw [← c.gramOf_tangent, hc, ← map_gramOf, ← RingHom.map_det]
    exact (map_ne_zero _).mpr (gramOf_det_ne_zero ρ hr hρ a)
  have hd' : HasStrictFDerivAt (fun x => M (e (f x))) c.differential 0 := by
    simp_rw [he, ← hdiff]
    exact hd
  obtain ⟨b, hb, hbc⟩ := perturb c hg (e ∘ f) (by simp [h0]) (e.continuous.continuousAt.comp ht) hd'
  exact ⟨b, hb, hbc.trans hc⟩

variable [IsAffine K.X.left] [IsAffine B.X.left] [IsAffine H.X.left]
    [IsAffineHom K.X.hom] [IsAffineHom B.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType K.X.hom] [LocallyOfFiniteType B.X.hom]

variable {aK : Module.Basis (Fin k) F (Additive (lieKernel K F))}
  {aB : Module.Basis (Fin (k+h)) F (Additive (lieKernel B F))}
  {aH : Module.Basis (Fin h) F (Additive (lieKernel H F))}
  {fK : (Fin k → E) → Lie.AffinePoints K E}
  {fB : (Fin (k+h) → E) → Lie.AffinePoints B E}

omit [IsAffine K.X.left] [LocallyOfFiniteType K.X.hom] [LocallyOfFiniteType B.X.hom] in
theorem middle (i : K ⟶ B) (σ : MatrixRepresentation B (Fin n))
    (hi : ∀ j, aB (Fin.castAdd h j) = Lie.targetMapLinear i F (aK j))
    (hk : Frame (σ.restrict i) (fun j => (σ.restrict i).kernelDifferential F (aK j)) fK)
    (hb : Frame σ (fun j => σ.kernelDifferential F (aB j)) fB) :
    Frame σ (fun j => σ.kernelDifferential F (aB j))
      (fun x => K.affinePointsTarget i (CommAlgCat.of F E) (fK (first E k h x)) *
        fB (embed E k h (last E k h x))) := by
  obtain ⟨hk0, hkc, L, hdL, hL⟩ := hk
  obtain ⟨hb0, hbc, R, hdR, hR⟩ := hb
  let P := first E k h
  let Q := (embed E k h).comp (last E k h)
  have hp : ContinuousAt (fun x => fK (P x)) 0 :=
    (show ContinuousAt fK (P 0) by rw [map_zero]; exact hkc).comp (f := P) P.continuous.continuousAt
  have hq : ContinuousAt (fun x => fB (Q x)) 0 :=
    (show ContinuousAt fB (Q 0) by rw [map_zero]; exact hbc).comp (f := Q) Q.continuous.continuousAt
  refine ⟨by simp only [map_zero, hk0, hb0, map_one, one_mul],
    ((K.continuous_affinePointsTarget _ i).continuousAt.comp hp).mul hq,
    L.comp P + R.comp Q, ?_, ?_⟩
  · rw [← map_zero P] at hdL
    have h1 := hdL.comp 0
      P.hasStrictFDerivAt
    rw [← map_zero Q] at hdR
    have h2 := hdR.comp 0
      Q.hasStrictFDerivAt
    have hprod := h1.mul' h2
    simp only [map_zero, hk0, hb0, map_one, Units.val_one] at hprod
    convert! hprod using 1
    · funext x
      rw [map_mul, Units.val_mul]
      simp only [affinePointsTarget_apply]
      rfl
    · apply ContinuousLinearMap.ext
      intro x
      simp [add_comm]
  · intro j
    simp only [add_apply, ContinuousLinearMap.comp_apply]
    change L (split E k h (Pi.single j 1)).1 +
      R (embed E k h (split E k h (Pi.single j 1)).2) = _
    refine Fin.addCases (fun m => ?_) (fun m => ?_) j
    · rw [split_left, hi]
      simp only [hL, map_zero, add_zero, MatrixRepresentation.kernelDifferential_apply,
        MatrixRepresentation.tangentMatrix_restrict]
      rfl
    · rw [split_right]
      simp only [map_zero, zero_add, embed_single, hR]

omit [IsAffine B.X.left] [IsAffine H.X.left] [LocallyOfFiniteType B.X.hom] in
theorem quotient (π : B ⟶ H) (σ : MatrixRepresentation H (Fin n))
    (hπ : ∀ j, Lie.targetMapLinear π F (aB (Fin.natAdd k j)) = aH j)
    (hb : Frame (σ.restrict π) (fun j => (σ.restrict π).kernelDifferential F (aB j)) fB) :
    Frame σ (fun j => σ.kernelDifferential F (aH j))
      (fun x => B.affinePointsTarget π (CommAlgCat.of F E) (fB (embed E k h x))) := by
  obtain ⟨h0, ht, D, hd, hD⟩ := hb
  have hc : ContinuousAt (fun x => fB (embed E k h x)) 0 :=
    (show ContinuousAt fB (embed E k h 0) by rw [map_zero]; exact ht).comp (f := embed E k h)
      (embed E k h).continuous.continuousAt
  refine ⟨by simp only [map_zero, h0, map_one], (B.continuous_affinePointsTarget _ π).continuousAt.comp hc,
    D.comp (embed E k h), ?_, ?_⟩
  · rw [← map_zero (embed E k h)] at hd
    exact hd.comp 0
      (embed E k h).hasStrictFDerivAt
  · intro j
    rw [ContinuousLinearMap.comp_apply, embed_single, hD]
    dsimp only
    rw [← hπ]
    simp only [MatrixRepresentation.kernelDifferential_apply, MatrixRepresentation.tangentMatrix_restrict]
    rfl

end Parameters
end Langlands.Stabilization.TwistedElliptic.GaugeQuotient
