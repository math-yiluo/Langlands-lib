import Langlands.Stabilization.TwistedElliptic.InnerTransportTests
import Langlands.Stabilization.TwistedElliptic.TraceDensityConjugation
import Langlands.Global.AdelicGroupPolish

/-! # Normalizing a left Haar measure by the box comparisons -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic TraceDensity

universe u

private theorem map_right_subtype {B : Type*} [Group B] [TopologicalSpace B]
    [IsTopologicalGroup B] [MeasurableSpace B] [BorelSpace B]
    {S : Subgroup B} (hS : IsClosed (S : Set B)) (m : Measure S) [m.IsHaarMeasure]
    (g : S) (A : Set B) :
    ((m.map (· * g)).map Subtype.val) A = (m.map Subtype.val) ((MulAut.conj g.val) '' A) := by
  have he : MeasurableEmbedding (Subtype.val : S → B) :=
    MeasurableEmbedding.subtype_coe hS.measurableSet
  have hr : MeasurableEmbedding (fun z : S => z * g) :=
    (Homeomorph.mulRight g).toMeasurableEquiv.measurableEmbedding
  rw [he.map_apply, he.map_apply, hr.map_apply, ← measure_preimage_mul m g⁻¹]
  congr 1
  ext z
  simp only [Set.mem_preimage, Set.mem_image, MulAut.conj_apply, Subgroup.coe_mul,
    Subgroup.coe_inv]
  constructor
  · intro h
    exact ⟨_, h, by group⟩
  · rintro ⟨b, hb, hz⟩
    rw [← hz]
    simpa [mul_assoc]

variable {F : Type u} [Field F] [NumberField F]

theorem TraceDensity.isClosed_outside {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] {S : Subgroup (AdelicGroupPoints F H)}
    (hS : IsClosed (S : Set (AdelicGroupPoints F H))) (s : Finset (Place F)) :
    IsClosed (outside S s : Set (AdelicGroupPoints F H)) := by
  have heq : (outside S s : Set (AdelicGroupPoints F H)) =
      (S : Set _) ∩ ⋂ p ∈ s, (AdelicGroupPoints.atPlace F H p) ⁻¹' {1} := by
    ext
    simp [outside]
  rw [heq]
  exact hS.inter (isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_singleton.preimage (AdelicGroupPoints.atPlace F H p).continuous)

namespace Enlargement.Inner.TransportTest

variable {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L} {Y : P.Inner D}
  {x : WidePoints P.H} (t : Y.TransportTest x)

theorem factor_pos : 0 < t.factor :=
  Finset.prod_pos fun p hp => (t.ratios p hp).pos

theorem compact_nhds (hS : IsClosed (Y.stabilizer x : Set (AdelicGroupPoints F Y.B))) :
    ∃ C : Set (outside (Y.stabilizer x) t.s), IsCompact C ∧ C ∈ 𝓝 1 := by
  have := Y.reductive.isAffineHom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have := Y.reductive.smooth
  have : LocallyCompactSpace (outside (Y.stabilizer x) t.s) :=
    (isClosed_outside hS t.s).locallyCompactSpace
  obtain ⟨C, hC, hc⟩ := (compact_basis_nhds (1 : outside (Y.stabilizer x) t.s)).ex_mem
  exact ⟨C, hc, hC⟩

variable {m m' : Measure (Y.stabilizer x)} {di : AdelicMeasure P.I} {l : ℝ}

theorem quotient_smul (b : ℝ≥0) (C : Set (outside (Y.stabilizer x) t.s)) (r : ℝ) :
    t.quotient (b • m) di C r = (b : ℝ) * t.quotient m di C r := by
  unfold quotient
  rw [Measure.map_smul b measurable_subtype_coe.aemeasurable, Measure.smul_apply,
    ENNReal.toReal_smul, NNReal.smul_def, smul_eq_mul, mul_div_assoc]

theorem HasLimit.smul {t : Y.TransportTest x} (h : t.HasLimit m di l) (b : ℝ≥0) :
    t.HasLimit (b • m) di (b * l) := by
  intro C hc hC
  simp_rw [show t.quotient (b • m) di C = _ from funext (t.quotient_smul b C (m := m) (di := di))]
  exact (h C hc hC).const_mul _

theorem eq_of_limit [m.IsHaarMeasure] [m'.IsHaarMeasure]
    (hS : IsClosed (Y.stabilizer x : Set (AdelicGroupPoints F Y.B)))
    (h : t.HasLimit m di t.factor) (h' : t.HasLimit m' di t.factor) : m' = m := by
  have := Y.reductive.isAffineHom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have := Y.reductive.smooth
  have : LocallyCompactSpace (Y.stabilizer x) := hS.locallyCompactSpace
  have := AdelicGroupPoints.secondCountableTopology F Y.B
  have : SecondCountableTopology (Y.stabilizer x) :=
    hS.isClosedEmbedding_subtypeVal.isInducing.secondCountableTopology
  let b := Measure.haarScalarFactor m' m
  have heq : m' = b • m := Measure.isMulLeftInvariant_eq_smul m' m
  obtain ⟨C, hc, hC⟩ := t.compact_nhds hS
  rw [heq] at h'
  have he : (b : ℝ) * t.factor = t.factor :=
    tendsto_nhds_unique (h.smul b C hc hC) (h' C hc hC)
  have hb : b = 1 := NNReal.eq (mul_right_cancel₀ t.factor_pos.ne' (he.trans (one_mul _).symm))
  rw [heq, hb, one_smul]

/-- Change the stabilizer coordinates by an inner automorphism. -/
def conjugate [IsAffine Y.B.X.left] (g : Y.stabilizer x) : Y.TransportTest x where
  n := t.n
  ρ := t.ρ
  τ := t.τ
  s := t.s
  e := (conjugateOn _ g.val (conj_mem_outside g t.s)).symm.trans t.e
  U p r := (MulAut.conj g.val) '' t.U p r
  V := t.V
  a := t.a
  matched := t.matched
  away := t.away.conjugate_left g
  ratios p hp := (t.ratios p hp).conjugate_left g

theorem quotient_map_right [IsAffine Y.B.X.left] [m.IsHaarMeasure]
    (hS : IsClosed (Y.stabilizer x : Set (AdelicGroupPoints F Y.B)))
    (g : Y.stabilizer x) (C : Set (outside (Y.stabilizer x) t.s)) (r : ℝ) :
    t.quotient (m.map (· * g)) di C r = (t.conjugate g).quotient m di
      ((conjugateOn _ g.val (conj_mem_outside g t.s)) '' C) r := by
  let φ := conjugateOn _ g.val (conj_mem_outside g t.s)
  have hin : Subtype.val '' (φ '' C) = MulAut.conj g.val '' (Subtype.val '' C) := by
    rw [Set.image_image, Set.image_image]
    rfl
  have hout : (φ.symm.trans t.e) '' (φ '' C) = t.e '' C := by
    rw [Set.image_image]
    simp
  change _ = (m.map Subtype.val (box t.s (Subtype.val '' (φ '' C))
    (fun p r => MulAut.conj g.val '' t.U p r) r)).toReal /
    (di.map (AdelicGroupPoints.map F P.I P.H P.i)
      (box t.s (Subtype.val '' ((φ.symm.trans t.e) '' (φ '' C))) t.V r)).toReal
  rw [hin, hout, box_image, quotient, map_right_subtype hS]

theorem right_invariant [m.IsHaarMeasure]
    (hS : IsClosed (Y.stabilizer x : Set (AdelicGroupPoints F Y.B)))
    (h : ∀ u : Y.TransportTest x, u.HasLimit m di u.factor)
    (t₀ : Y.TransportTest x) : m.IsMulRightInvariant := by
  have := Y.reductive.isAffineHom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  constructor
  intro g
  apply t₀.eq_of_limit hS (h t₀)
  intro C hc hC
  let φ := conjugateOn _ g.val (conj_mem_outside g t₀.s)
  have h1 : φ 1 = 1 := Subtype.ext (show g.val * 1 * g.val⁻¹ = 1 by simp)
  have hC' : φ '' C ∈ 𝓝 1 := h1 ▸ φ.isOpenMap.image_mem_nhds hC
  refine (h (t₀.conjugate g) _ (hc.image φ.continuous) hC').congr' ?_
  exact Eventually.of_forall fun r => (t₀.quotient_map_right hS g C r).symm

end Enlargement.Inner.TransportTest

/-- Choose the normalization by first fixing the connected measure. -/
theorem innerTransport_of_tests (hclosed : InnerStabilizerClosedStatement.{u})
    (htam : ConnectedTamagawaStatement.{u}) (htest : InnerTransportTestsStatement.{u})
    (hdensity : InnerTransportDensityStatement.{u}) : InnerTransportStatement.{u} := by
  intro F _ _ G hG θ L D q M R P hq Y x hx
  have := Y.reductive.isAffineHom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have := Y.reductive.smooth
  have hS := hclosed D P Y x
  have : LocallyCompactSpace (Y.stabilizer x) := hS.locallyCompactSpace
  obtain ⟨di, hdi, huniq⟩ := (htam P.connected).2.2.2
  have hdi' : di.IsHaarMeasure := by
    obtain ⟨_, _, h, _⟩ := hdi
    exact h.1
  obtain ⟨t⟩ := htest hG D P hq Y x hx
  let m₀ : Measure (Y.stabilizer x) := Measure.haar
  obtain ⟨c, hc, hlim⟩ := hdensity hG D P hq Y x hx m₀ di (by unfold m₀; infer_instance) hdi'
  let b : ℝ≥0 := ⟨c⁻¹, (inv_pos.mpr hc).le⟩
  have hb : 0 < b := inv_pos.mpr hc
  let m := b • m₀
  have hm : m.IsHaarMeasure := Measure.IsHaarMeasure.nnreal_smul Measure.haar hb.ne'
  have h : ∀ u : Y.TransportTest x, u.HasLimit m di u.factor := by
    intro u
    have hl := (hlim u).smul b
    rw [show (b : ℝ) = c⁻¹ from rfl, inv_mul_cancel_left₀ hc.ne'] at hl
    exact hl
  refine ⟨m, ⟨hm, t.right_invariant hS h, di, t.n, t.ρ, t.τ, t.s, t.e, t.U, t.V, t.a,
    hdi, t.matched, t.away, t.ratios, t.compact_nhds hS, h t⟩, ?_⟩
  rintro m' ⟨hm', _, di', n, ρ, τ, s, e, U, V, a, hdi'', hρτ, he, ha, _, h'⟩
  obtain rfl := huniq di' hdi''
  let t' : Y.TransportTest x := ⟨n, ρ, τ, s, e, U, V, a, hρτ, he, ha⟩
  exact t'.eq_of_limit hS (h t') h'

theorem innerTransportReduction : InnerTransportReductionStatement.{u} := by
  intro hinner hclosed htam htest hdensity F _ _ G hG θ L D q M R P hq
  exact ⟨hinner D P, fun Y x hx => ⟨hclosed D P Y x,
    innerTransport_of_tests hclosed htam htest hdensity hG D P hq Y x hx⟩⟩

end Langlands.Stabilization.TwistedElliptic
