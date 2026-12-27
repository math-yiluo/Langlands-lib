import Langlands.Stabilization.TwistedElliptic.QuasiTamagawaInputs

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj ENNReal NNReal

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer QuotientIntegration

universe u

section Scaling

variable {F : Type u} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} (i : I ⟶ G) [IsAffineHom G.X.hom]

/-- Scaling the ambient Haar measure and the quotient measure by the same
finite nonzero constant preserves the Weil formula. -/
theorem IsOrbitMeasure.smul {m : AdelicMeasure I} {dg : AdelicMeasure G} {dq : OrbitMeasure i}
    (h : IsOrbitMeasure i m dg dq) {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞) :
    IsOrbitMeasure i m (c • dg) (c • dq) := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : MeasurableSpace (Orbit i) := borel _
  have : BorelSpace (Orbit i) := ⟨rfl⟩
  obtain ⟨hm, hdg, hr, hcomp⟩ := h
  have := hcomp.regular
  refine ⟨hm, Measure.IsHaarMeasure.smul dg hc hc', hr, ?_⟩
  exact
    { nonzero := by
        intro h0
        apply hcomp.nonzero
        rw [← Measure.measure_univ_eq_zero]
        have h1 : (c • dq) Set.univ = 0 := by rw [h0]; rfl
        rw [Measure.smul_apply, smul_eq_mul, mul_eq_zero] at h1
        exact h1.resolve_left hc
      regular := Measure.Regular.smul hc'
      right_invariant := fun g =>
        ⟨(hcomp.right_invariant g).measurable, by
          rw [Measure.map_smul c (hcomp.right_invariant g).measurable.aemeasurable,
            (hcomp.right_invariant g).map_eq]⟩
      averaging_integrable := fun f hf hfc =>
        (hcomp.averaging_integrable f hf hfc).smul_measure hc'
      integral_formula := fun f hf hfc => by
        rw [integral_smul_measure, integral_smul_measure, hcomp.integral_formula f hf hfc] }

end Scaling

section General

variable {F : Type u} [Field F] [NumberField F] (I : GroupScheme (Spec (CommRingCat.of F)))
  [Smooth I.X.hom] [IsAffineHom I.X.hom]

theorem IsConnectedTamagawa.isHaarMeasure {G : GroupScheme (Spec (CommRingCat.of F))}
    {m : AdelicMeasure G} (h : IsConnectedTamagawa m) : m.IsHaarMeasure := by
  obtain ⟨_, _, hcov, _⟩ := h
  exact hcov.1

theorem IsQuasiTamagawa.isHaarMeasure {m : AdelicMeasure I} (h : IsQuasiTamagawa I m) :
    m.IsHaarMeasure := by
  obtain ⟨_, _, _, _, _, hdq, _⟩ := h
  exact hdq.2.1

/-- Two quasi-Tamagawa measures coincide once the connected Tamagawa measure
of the identity component is unique and quotient measures are unique. -/
theorem IsQuasiTamagawa.eq
    (hc : ∀ m₀ m₀' : AdelicMeasure (identityComponent I),
      IsConnectedTamagawa m₀ → IsConnectedTamagawa m₀' → m₀ = m₀')
    (ho : HasOrbitMeasures (identityComponentι I))
    {m m' : AdelicMeasure I} (h : IsQuasiTamagawa I m) (h' : IsQuasiTamagawa I m') :
    m' = m := by
  let : IsAffine I.X.left := isAffine_of_isAffineHom I.X.hom
  obtain ⟨-, hpos, m₀, dq, hm₀, hdq, htot⟩ := h
  obtain ⟨-, -, m₀', dq', hm₀', hdq', htot'⟩ := h'
  have e : m₀' = m₀ := hc _ _ hm₀' hm₀
  rw [e] at hdq'
  have hmH : m.IsHaarMeasure := hdq.2.1
  have hm'H : m'.IsHaarMeasure := hdq'.2.1
  have key : m' = (Measure.haarScalarFactor m' m : ℝ≥0∞) • m :=
    Measure.isMulLeftInvariant_eq_smul m' m
  set k : ℝ≥0 := Measure.haarScalarFactor m' m
  have hk : (k : ℝ≥0∞) ≠ 0 := by
    intro hk0
    have h1 : 0 < m' Set.univ := isOpen_univ.measure_pos m' Set.univ_nonempty
    rw [key, hk0, zero_smul] at h1
    exact lt_irrefl _ h1
  have hdq'' := hdq.smul _ hk ENNReal.coe_ne_top
  rw [← key] at hdq''
  have heq : dq' = (k : ℝ≥0∞) • dq :=
    (ho.2 m₀ m' hm₀.isHaarMeasure hm'H).unique hdq' hdq''
  rw [heq, Measure.smul_apply, htot, smul_eq_mul] at htot'
  have hne : ENNReal.ofReal (Components.mass I) ≠ 0 := by
    simpa using hpos
  have hk1 : (k : ℝ≥0∞) = 1 := by
    exact (ENNReal.mul_left_inj hne ENNReal.ofReal_ne_top).1
      (htot'.trans (one_mul _).symm)
  rw [key, hk1, one_smul]

/-- Assembly of the quasi-Tamagawa normalization from its inputs on a fixed
smooth affine group scheme. -/
theorem quasiTamagawa_of_inputs
    (hl : Components.HasLocalOrders I)
    (hc : ∃! m₀ : AdelicMeasure (identityComponent I), IsConnectedTamagawa m₀)
    (ho : HasOrbitMeasures (identityComponentι I))
    (hk : HasCompactOrbit (identityComponentι I))
    (hv : HasCovolumes I) :
    Components.HasLocalOrders I ∧ 0 < Components.mass I ∧
    (∃! m, IsQuasiTamagawa I m) ∧
    ∀ m, IsQuasiTamagawa I m → ∃! t, HasTamagawa I m t := by
  let : IsAffine I.X.left := isAffine_of_isAffineHom I.X.hom
  have hmass := Components.mass_bounds I hl
  have hc' : ∀ m₀ m₀' : AdelicMeasure (identityComponent I),
      IsConnectedTamagawa m₀ → IsConnectedTamagawa m₀' → m₀ = m₀' :=
    fun _ _ h h' => hc.unique h h'
  refine ⟨hl, hmass.1, ?_, ?_⟩
  · obtain ⟨m₀, hm₀, -⟩ := hc
    obtain ⟨dq, hdq, -⟩ :=
      ho.2 m₀ (Measure.haar : AdelicMeasure I) hm₀.isHaarMeasure inferInstance
    let : MeasurableSpace (Orbit (identityComponentι I)) := borel _
    have : BorelSpace (Orbit (identityComponentι I)) := ⟨rfl⟩
    have : CompactSpace (Orbit (identityComponentι I)) := hk
    have hdq0 := hdq
    obtain ⟨_, _, _, hcomp⟩ := hdq0
    have := hcomp.regular
    have hfin : dq Set.univ ≠ ∞ := isCompact_univ.measure_lt_top.ne
    have hz : dq Set.univ ≠ 0 := by
      rw [Ne, Measure.measure_univ_eq_zero]
      exact hcomp.nonzero
    have hne : ENNReal.ofReal (Components.mass I) ≠ 0 := by
      simpa using hmass.1
    set c := ENNReal.ofReal (Components.mass I) / dq Set.univ
    have hc0 : c ≠ 0 := (ENNReal.div_pos_iff.2 ⟨hne, hfin⟩).ne'
    have hcT : c ≠ ∞ := ENNReal.div_ne_top ENNReal.ofReal_ne_top hz
    refine ⟨c • (Measure.haar : AdelicMeasure I),
      ⟨hl, hmass.1, m₀, c • dq, hm₀, hdq.smul _ hc0 hcT, ?_⟩, ?_⟩
    · rw [Measure.smul_apply, smul_eq_mul, ENNReal.div_mul_cancel hz hfin]
    · intro m' hm'
      exact IsQuasiTamagawa.eq I hc' ho
        ⟨hl, hmass.1, m₀, c • dq, hm₀, hdq.smul _ hc0 hcT, by
          rw [Measure.smul_apply, smul_eq_mul, ENNReal.div_mul_cancel hz hfin]⟩ hm'
  · intro m hm
    obtain ⟨t, ht⟩ := hv m (hm.isHaarMeasure I)
    exact ⟨t, ⟨hm, ht⟩, fun t' ht' => ht'.2.unique ht⟩

end General

/-- The component normalization for stable centralizers from the connected
Tamagawa statement, the quotient-measure statement and the three inputs on
the stable centralizer itself. -/
theorem quasiTamagawaStatement_of_inputs
    (hc : ConnectedTamagawaStatement.{u}) (ho : OrbitMeasureStatement.{u})
    (hl : ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
      (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
      IsQuasiSemisimple θ p → Components.HasLocalOrders (stable hG θ p))
    (hr : ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
      (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
      IsQuasiSemisimple θ p → IsConnectedReductive (identityComponent (stable hG θ p)))
    (hv : ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
      (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
      IsQuasiSemisimple θ p → HasCovolumes (stable hG θ p)) :
    QuasiTamagawaStatement.{u} := by
  intro F _ _ G hG θ p hp
  have hO := ho hG θ p hp
  exact quasiTamagawa_of_inputs (stable hG θ p) (hl hG θ p hp)
    (hc (hr hG θ p hp)).2.2.2 hO.2.1 hO.2.2 (hv hG θ p hp)

/-- Proof of `QuasiTamagawaReductionStatement`. -/
theorem quasiTamagawaReduction : QuasiTamagawaReductionStatement.{u} :=
  fun hc ho hr hl hv =>
    quasiTamagawaStatement_of_inputs hc ho (fun hG θ p _ => hl (stable hG θ p)) hr hv

end Langlands.Stabilization.TwistedElliptic
