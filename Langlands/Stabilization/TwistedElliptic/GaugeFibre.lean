import Langlands.Stabilization.TwistedElliptic.GaugeParameters

/-! # Local tests for the quotient integration identity -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology Metric
open scoped CategoryTheory.MonObj NNReal ENNReal

namespace Langlands.Stabilization.TwistedElliptic.GaugeQuotient
open GroupScheme Global Adelic AdelicGroupPoints TraceDensity LocalModularCharacter
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {k h n d : ℕ}

/-- The middle set projects into the last, and each fibre over the last set
is a right translate of the first set in the specified coordinates. -/
def Fibres {X Y Z : Type*} [Group X] [Group Y] [Group Z] (i : X →* Y) (π : Y →* Z)
    (U : Set X) (V : Set Y) (W : Set Z) : Prop :=
  Set.MapsTo π V W ∧ ∀ z ∈ W, ∃ y, π y = z ∧ ∀ t, i t * y ∈ V ↔ t ∈ U

section
variable {F : Type u} [Field F] {K B H : GroupScheme (Spec (CommRingCat.of F))}
  (i : K ⟶ B) (π : B ⟶ H)

theorem exact_points (hπ : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) π)
    (A : CommAlgCat.{u} (CommRingCat.of F)) (y : B.affinePoints A) :
    B.affinePointsTarget π A y = 1 ↔ ∃ x, K.affinePointsTarget i A x = y := by
  change _ ↔ y ∈ (SubgroupFunctor.range i).carrier _
  rw [← hπ.2.2.2, mem_range_kernelι_iff]
  rfl

theorem inj_points (hi : IsClosedSubgroup i) (A : CommAlgCat.{u} (CommRingCat.of F)) :
    Function.Injective (K.affinePointsTarget i A) := by
  have := hi.mono_overHom
  exact fun _ _ h => (cancel_mono i.hom.hom).mp h

variable {E : Type u} [NontriviallyNormedField E] [Algebra F E] [CompleteSpace E]

theorem local_fibres (hi : IsClosedSubgroup i)
    (hπ : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) π)
    (f : (Fin k → E) → Lie.AffinePoints K E) (s : (Fin h → E) → Lie.AffinePoints B E)
    {r : ℝ} (hr : 0 < r)
    (hs : Set.InjOn (fun y => B.affinePointsTarget π (CommAlgCat.of F E) (s y)) (ball 0 r)) :
    Fibres (K.affinePointsTarget i (CommAlgCat.of F E)) (B.affinePointsTarget π (CommAlgCat.of F E))
      (f '' ball 0 r) ((fun x => K.affinePointsTarget i (CommAlgCat.of F E) (f (first E k h x)) *
        s (last E k h x)) '' ball 0 r)
      ((fun y => B.affinePointsTarget π (CommAlgCat.of F E) (s y)) '' ball 0 r) := by
  let A := CommAlgCat.of F E
  have kill (t : Lie.AffinePoints K E) : B.affinePointsTarget π A (K.affinePointsTarget i A t) = 1 :=
    (exact_points i π hπ A _).mpr ⟨t, rfl⟩
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨last E k h x, ((split_ball hr).mp hx).2, ?_⟩
    dsimp only
    rw [map_mul, kill, one_mul]
  · rintro _ ⟨y,hy,rfl⟩
    refine ⟨s y, rfl, fun t => ?_⟩
    constructor
    · rintro ⟨x,hx,hxy⟩
      obtain ⟨h1,h2⟩ := (split_ball hr).mp hx
      dsimp only at hxy
      have he := congrArg (B.affinePointsTarget π A) hxy
      rw [map_mul, map_mul, kill, kill, one_mul, one_mul] at he
      have hlast : last E k h x = y := hs h2 hy he
      rw [hlast] at hxy
      exact ⟨first E k h x, h1, inj_points i hi A (mul_right_cancel hxy)⟩
    · rintro ⟨x,hx,rfl⟩
      refine ⟨(split E k h).symm (x,y), (split_ball hr).mpr ?_, ?_⟩
      · rw [LinearEquiv.apply_symm_apply]; exact ⟨hx,hy⟩
      · change K.affinePointsTarget i A (f (split E k h ((split E k h).symm (x,y))).1) *
          s (split E k h ((split E k h).symm (x,y))).2 = _
        rw [LinearEquiv.apply_symm_apply]

end

variable {F : Type u} [Field F] [NumberField F]
  {K B H A : GroupScheme (Spec (CommRingCat.of F))}

abbrev Slice (A : GroupScheme (Spec (CommRingCat.of F))) (p : Place F) :=
  atOnly (⊤ : Subgroup (AdelicGroupPoints F A)) p

def factor (l : GaugeLevel A d) (q : F) (p : Place F) :=
  gramFactor q p / gramFactor (gramOf l.X).det p

section
local instance (priority := high) fibreRealTopology : TopologicalSpace ℝ := inferInstance

attribute [local instance] identityChartTopology identityChartTopologicalRing
  identityChartPointsTopology identityChartPointsTopologicalGroup gaugeKernelAdd

variable [IsAffine A.X.left] [IsAffineHom A.X.hom] [LocallyOfFiniteType A.X.hom]
    {E : Type u} [NontriviallyNormedField E] [CompleteSpace E] [Algebra F E]
    {mult : ℕ} {p : Place F}

/-- The chart mass in any specified rational frame. -/
theorem frame_limit (l : GaugeLevel A d) (a : Module.Basis (Fin d) F (Additive (lieKernel A F)))
    (hf : ChartField E mult) (hw : ∀ t : F, gramFactor t p = Real.sqrt (‖algebraMap F E t‖ ^ mult))
    (e : Lie.AffinePoints A E ≃ₜ* Slice A p) (P : AdelicGroupPoints F A →ₜ* Lie.AffinePoints A E)
    (he : ∀ x, P (e x).val = x)
    (h : LocalGaugeMeasure (Slice A p)
      (fun g => (l.ρ.affineMatrix (CommAlgCat.of F E) (P g)).val)
      (fun i => (algebraMap F E).mapMatrix (l.X i)) (gaugeBall p) (l.dm p))
    {f : (Fin d → E) → Lie.AffinePoints A E}
    (hF : Frame l.ρ (fun j => l.ρ.kernelDifferential F (a j)) f) :
    (∀ᶠ r : ℝ in 𝓝[>] 0, IsOpen (f '' ball 0 r) ∧ Set.InjOn f (ball 0 r)) ∧
    Tendsto (fun r => (l.dm p (e '' (f '' ball 0 r))).toReal / gaugeBall p d r) (𝓝[>] 0)
      (𝓝 (factor l (gramOf (fun j => l.ρ.kernelDifferential F (a j))).det p)) := by
  let M := fun g => (l.ρ.affineMatrix (CommAlgCat.of F E) (P g)).val
  obtain ⟨c, hc, ht⟩ := hF.chart l.reductive l.closed e (M := M) (by intro x; simp only [M, he])
  constructor
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds c.positive)] with r hr
    have ho := c.isOpen_image_ball (le_of_lt hr)
    have hinj := c.injOn_param.mono (ball_subset_ball (le_of_lt hr))
    rw [hc, Set.image_comp] at ho
    rw [hc] at hinj
    have hpre : IsOpen (e ⁻¹' (e '' (f '' ball 0 r))) := ho.preimage e.continuous
    rw [Set.preimage_image_eq _ e.injective] at hpre
    exact ⟨hpre, fun x hx y hy hxy => hinj hx hy (congrArg e hxy)⟩
  · have := AdelicGroupPoints.secondCountableTopology F A
    have hcl := isClosed_atOnly (S := (⊤ : Subgroup (AdelicGroupPoints F A))) isClosed_univ p
    have : LocallyCompactSpace (Slice A p) := hcl.locallyCompactSpace
    have : SecondCountableTopology (Slice A p) :=
      hcl.isClosedEmbedding_subtypeVal.isInducing.secondCountableTopology
    have := l.slice p
    let Y := fun j => l.ρ.kernelDifferential F (a j)
    have hg : c.gram.det = algebraMap F E (gramOf Y).det := by
      rw [← c.gramOf_tangent, ht, RingHom.map_det, map_gramOf]
    have hn : c.gram.det ≠ 0 := by
      rw [hg]; exact (map_ne_zero _).mpr (gramOf_det_ne_zero l.ρ l.reductive l.closed a)
    have hm := (LocalGaugeMeasure.toTrace (M := M) hf (by simp [M])
      (by intro x y; simp [M]) l.det_ne_zero h (hw _)).2 d c hn
    rw [show c.density mult = gramFactor (gramOf Y).det p by rw [Chart.density, hg, hw]] at hm
    refine (hm.div_const (gramFactor (gramOf l.X).det p)).congr fun r => ?_
    have hp := gramFactor_pos l.det_ne_zero p
    rw [mass_toNNReal_smul _ _ hp, Chart.tube_one_preimage, mul_div_assoc,
      mul_div_cancel_left₀ _ hp.ne', hc, Set.image_comp]

end

variable [IsAffine K.X.left] [IsAffine B.X.left] [IsAffine H.X.left]
    [IsAffineHom K.X.hom] [IsAffineHom B.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType K.X.hom] [LocallyOfFiniteType B.X.hom] [LocallyOfFiniteType H.X.hom]

def mass [IsAffine A.X.left] (l : GaugeLevel A d) (p : Place F) (U : Set (PlaceGroupPoints F A p)) :=
  (l.dm p (topSliceEquiv p '' U)).toReal

variable (i : K ⟶ B) (π : B ⟶ H) (l : GaugeLevel K k) (m : GaugeLevel B (k+h))
  (n : GaugeLevel H h)

/-- Open tests adapted to the quotient at one place. -/
def Tests (p : Place F) (q : F) : Prop :=
  ∃ (U : ℝ → Set (PlaceGroupPoints F K p)) (V : ℝ → Set (PlaceGroupPoints F B p))
      (W : ℝ → Set (PlaceGroupPoints F H p)),
    (∀ᶠ r in 𝓝[>] (0 : ℝ), IsOpen (U r) ∧ IsOpen (V r) ∧ IsOpen (W r) ∧
      Fibres (K.affinePointsTarget i (placeCompletion F p))
        (B.affinePointsTarget π (placeCompletion F p)) (U r) (V r) (W r)) ∧
    Tendsto (fun r => mass l p (U r) / gaugeBall p k r) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun r => mass m p (V r) / gaugeBall p (k+h) r) (𝓝[>] 0) (𝓝 (factor m q p)) ∧
    Tendsto (fun r => mass n p (W r) / gaugeBall p h r) (𝓝[>] 0) (𝓝 1)

section
local instance (priority := high) fibreRealTopology' : TopologicalSpace ℝ := inferInstance
attribute [local instance] identityChartTopology identityChartTopologicalRing
  identityChartPointsTopology identityChartPointsTopologicalGroup gaugeKernelAdd

variable (hi : IsClosedSubgroup i) (hπ : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) π)
    (a : Module.Basis (Fin k) F (Additive (lieKernel K F)))
    (b : Module.Basis (Fin (k+h)) F (Additive (lieKernel B F)))
    (c : Module.Basis (Fin h) F (Additive (lieKernel H F)))
    (ha : l.X = fun j => l.ρ.kernelDifferential F (a j))
    (hc : n.X = fun j => n.ρ.kernelDifferential F (c j))
    (h1 : ∀ j, b (Fin.castAdd h j) = Lie.targetMapLinear i F (a j))
    (h2 : ∀ j, Lie.targetMapLinear π F (b (Fin.natAdd k j)) = c j)

include hi hπ ha hc h1 h2 in
theorem completion_tests {E : Type u} [NontriviallyNormedField E] [CompleteSpace E] [Algebra F E]
    {mult : ℕ} (p : Place F) (hf : ChartField E mult)
    (hw : ∀ t : F, gramFactor t p = Real.sqrt (‖algebraMap F E t‖ ^ mult))
    (eK : Lie.AffinePoints K E ≃ₜ* Slice K p) (eB : Lie.AffinePoints B E ≃ₜ* Slice B p)
    (eH : Lie.AffinePoints H E ≃ₜ* Slice H p)
    (P : AdelicGroupPoints F K →ₜ* Lie.AffinePoints K E)
    (Q : AdelicGroupPoints F B →ₜ* Lie.AffinePoints B E)
    (R : AdelicGroupPoints F H →ₜ* Lie.AffinePoints H E)
    (heK : ∀ x, P (eK x).val = x) (heB : ∀ x, Q (eB x).val = x) (heH : ∀ x, R (eH x).val = x)
    (hl : LocalGaugeMeasure (Slice K p)
      (fun g => (l.ρ.affineMatrix (CommAlgCat.of F E) (P g)).val)
      (fun j => (algebraMap F E).mapMatrix (l.X j)) (gaugeBall p) (l.dm p))
    (hm : LocalGaugeMeasure (Slice B p)
      (fun g => (m.ρ.affineMatrix (CommAlgCat.of F E) (Q g)).val)
      (fun j => (algebraMap F E).mapMatrix (m.X j)) (gaugeBall p) (m.dm p))
    (hn : LocalGaugeMeasure (Slice H p)
      (fun g => (n.ρ.affineMatrix (CommAlgCat.of F E) (R g)).val)
      (fun j => (algebraMap F E).mapMatrix (n.X j)) (gaugeBall p) (n.dm p)) :
    ∃ (U : ℝ → Set (Lie.AffinePoints K E)) (V : ℝ → Set (Lie.AffinePoints B E))
      (W : ℝ → Set (Lie.AffinePoints H E)),
    (∀ᶠ r in 𝓝[>] (0 : ℝ), IsOpen (U r) ∧ IsOpen (V r) ∧ IsOpen (W r) ∧
      Fibres (K.affinePointsTarget i (CommAlgCat.of F E))
        (B.affinePointsTarget π (CommAlgCat.of F E)) (U r) (V r) (W r)) ∧
    Tendsto (fun r => (l.dm p (eK '' U r)).toReal / gaugeBall p k r) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun r => (m.dm p (eB '' V r)).toReal / gaugeBall p (k+h) r) (𝓝[>] 0)
      (𝓝 (factor m (gramOf (fun j => m.ρ.kernelDifferential F (b j))).det p)) ∧
    Tendsto (fun r => (n.dm p (eH '' W r)).toReal / gaugeBall p h r) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨f,hfK⟩ := frames (E := E) l.reductive.smooth a
  obtain ⟨g,hfB⟩ := frames (E := E) m.reductive.smooth b
  obtain ⟨oK,tK⟩ := frame_limit l a hf hw eK P heK hl (hfK l.ρ)
  obtain ⟨oB,tB⟩ := frame_limit m b hf hw eB Q heB hm
    (middle i m.ρ h1 (hfK _) (hfB _))
  obtain ⟨oH,tH⟩ := frame_limit n c hf hw eH R heH hn (quotient π n.ρ h2 (hfB _))
  rw [← ha, factor, div_self (gramFactor_pos l.det_ne_zero p).ne'] at tK
  rw [← hc, factor, div_self (gramFactor_pos n.det_ne_zero p).ne'] at tH
  refine ⟨_, _, _, ?_, tK, tB, tH⟩
  filter_upwards [oK,oB,oH,self_mem_nhdsWithin] with r u v w hr
  exact ⟨u.1, v.1, w.1, local_fibres i π hi hπ f (fun y => g (embed E k h y)) hr w.2⟩

include hi hπ ha hc h1 h2 in
theorem tests (p : Place F) :
    Tests i π l m n p (gramOf (fun j => m.ρ.kernelDifferential F (b j))).det := by
  cases p with
  | inl w =>
    let : NontriviallyNormedField w.Completion :=
      Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
    let p : Place F := .inl w
    exact completion_tests i π l m n hi hπ a b c ha hc h1 h2 p (ChartField.infinitePlace w)
      (fun _ => rfl) (topSliceEquiv p) (topSliceEquiv p) (topSliceEquiv p)
      (atInfinitePlace F K w) (atInfinitePlace F B w) (atInfinitePlace F H w)
      (atPlace_topSliceEquiv p) (atPlace_topSliceEquiv p) (atPlace_topSliceEquiv p)
      (l.gauge (.inl w)) (m.gauge (.inl w)) (n.gauge (.inl w))
  | inr v =>
    let : NontriviallyNormedField (FiniteCompletion F v) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
    let p : Place F := .inr v
    exact completion_tests i π l m n hi hπ a b c ha hc h1 h2 p (ChartField.finitePlace v)
      (fun _ => by rw [pow_one]; rfl) (topSliceEquiv p) (topSliceEquiv p) (topSliceEquiv p)
      (atFinitePlace F K v) (atFinitePlace F B v) (atFinitePlace F H v)
      (atPlace_topSliceEquiv p) (atPlace_topSliceEquiv p) (atPlace_topSliceEquiv p)
      (l.gauge (.inr v)) (m.gauge (.inr v)) (n.gauge (.inr v))
end

end Langlands.Stabilization.TwistedElliptic.GaugeQuotient
