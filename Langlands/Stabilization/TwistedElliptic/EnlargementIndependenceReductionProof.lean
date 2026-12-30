import Langlands.Stabilization.TwistedElliptic.EnlargementIndependenceReduction
import Langlands.Stabilization.TwistedElliptic.EnlargementProjectionReductionProof
import Langlands.Stabilization.TwistedElliptic.AdelicTransportReductionProof
import Langlands.Stabilization.TwistedElliptic.HomogeneousMeasureCharts
import Langlands.Analysis.Local.QuotientKernelCancellation
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.GroupScheme.CentralIsogeny.Basic
import Langlands.GroupScheme.SplitSolvableSmoothExtension
import Langlands.Global.SimilitudeNormMultiplierGeometry

/-! # Comparing the normalization of stabilizer measures along a refinement -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj ENNReal NNReal

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer

universe u v

namespace TraceDensity

variable {B : Type v} [Group B] [TopologicalSpace B] [MeasurableSpace B]
  {K : Type u} [NontriviallyNormedField K] {n : ℕ}

/-- A common rescaling leaves the relative density unchanged. -/
theorem Agrees.smul_both {M : B → Matrix (Fin n) (Fin n) K} {mult : ℕ} {S T : Subgroup B}
    {C : Set B} {mx my : Measure B} {b : ℝ≥0} (h : Agrees M mult S T C mx my) (hb : b ≠ 0) :
    Agrees M mult S T C (b • mx) (b • my) := by
  obtain ⟨d, c, c', hc, hc', ht⟩ := h
  refine ⟨d, c, c', hc, hc', ht.congr' ?_⟩
  filter_upwards with r
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, mul_div_mul_left _ _ hb']

end TraceDensity

variable {F : Type u} [Field F] [NumberField F]
  {I G H B : GroupScheme (Spec (CommRingCat.of F))}
  {K : CommGroupScheme (Spec (CommRingCat.of F))}

namespace TraceDensity

theorem Compare.smul_both {n : ℕ} {ρ : MatrixRepresentation H (Fin n)}
    {S T : Subgroup (AdelicGroupPoints F H)} {C : Set (AdelicGroupPoints F H)}
    {mx my : AdelicMeasure H} {b : ℝ≥0} {p : Place F}
    (h : Compare ρ S T C mx my p) (hb : b ≠ 0) : Compare ρ S T C (b • mx) (b • my) p := by
  cases p with
  | inl w =>
    let : NontriviallyNormedField w.Completion :=
      Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
    exact Agrees.smul_both h hb
  | inr v =>
    let : NontriviallyNormedField (FiniteCompletion F v) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
    exact Agrees.smul_both h hb

end TraceDensity

namespace AdelicPair

variable [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} {R S : TorusResolution i}
  {P : AdelicPair R} {Q : AdelicPair S}

/-- Uniqueness of transport propagates every predicate preserved in both directions
by the conjugation and one-place steps. -/
theorem all_of_transport_unique (hu : ∃! m : Q.Family, Q.IsTransport m) (T : Q.Rep → Prop)
    (hbase : ∀ x : Q.Rep, x.val = 1 → T x)
    (hstep : ∀ x y, Q.Step x y → (T x ↔ T y)) (x : Q.Rep) : T x := by
  classical
  have := Q.reductive.isAffineHom
  have := Q.reductive.smooth
  have : IsAffine Q.H.X.left := isAffine_of_isAffineHom Q.H.X.hom
  have : SecondCountableTopology (AdelicGroupPoints F Q.H) :=
    AdelicGroupPoints.secondCountableTopology F Q.H
  obtain ⟨m, hm, huniq⟩ := hu
  let b (y : Q.Rep) : ℝ≥0 := if T y then 1 else 2
  have hb (y : Q.Rep) : b y ≠ 0 := by
    unfold b
    split <;> norm_num
  have he (y z : Q.Rep) (h : Q.Step y z) : b y = b z := by simp only [b, hstep y z h]
  let m' : Q.Family := fun y => b y • m y
  have hpush (y : Q.Rep) : Q.push m' y = b y • Q.push m y := Q.push_smul m y (b y)
  have hm' : Q.IsTransport m' := by
    obtain ⟨da, hda, ha⟩ := hm.2.1
    refine ⟨?_, ⟨da, hda, ?_⟩, ?_, ?_⟩
    · intro y
      have := (hm.1 y).1
      have := (hm.1 y).2
      refine ⟨Measure.IsHaarMeasure.nnreal_smul (m y) (hb y), ?_⟩
      change (b y • m y).IsMulRightInvariant
      infer_instance
    · intro y hy
      rw [hpush, show b y = 1 from ite_eq_left (hbase y hy), one_smul, ha y hy]
    · intro y z g hg
      have hc : Continuous (fun a : AdelicGroupPoints F Q.H => g⁻¹ * a * g) :=
        (continuous_const.mul continuous_id).mul continuous_const
      rw [hpush, hpush, he y z (.inl ⟨g, hg⟩), hm.2.2.1 y z g hg,
        Measure.map_smul _ hc.measurable.aemeasurable]
    · intro y z v hv n ρ hρ C hc hn
      rw [hpush, hpush, he y z (.inr ⟨v, hv⟩)]
      exact (hm.2.2.2 y z v hv n ρ hρ C hc hn).smul_both (hb z)
  have hmx : b x • m x = m x := congrFun (huniq m' hm') x
  have : LocallyCompactSpace (Q.stab x) :=
    (Q.isClosed_stab x).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have := (hm.1 x).1
  obtain ⟨C, hc, hn⟩ := exists_compact_mem_nhds (1 : Q.stab x)
  have hpos : 0 < (m x C).toReal :=
    ENNReal.toReal_pos ((m x).measure_pos_of_mem_nhds hn).ne' hc.measure_lt_top.ne
  by_contra hx
  have h := congrArg (fun dm : Measure (Q.stab x) => (dm C).toReal) hmx
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, b, ite_eq_right hx] at h
  norm_num at h
  linarith

end AdelicPair

open CentralSequence QuotientIntegration

namespace AdelicPair.Refinement

variable [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} {R S : TorusResolution i}
  {P : AdelicPair R} {Q : AdelicPair S} (r : Q.Refinement P)

abbrev proj := AdelicGroupPoints.map F Q.H P.H r.π
abbrev subProj := AdelicGroupPoints.map F Q.A P.A r.α

omit [NumberField F] in
theorem mem_preimage {U : Over (Spec (CommRingCat.of F))} (w : U ⟶ Q.H.X) :
    w ∈ (SubgroupFunctor.range Q.a).carrier U ↔
      w ≫ r.π.hom.hom ∈ (SubgroupFunctor.range P.a).carrier U := by
  rw [← r.preimage, SubgroupFunctor.mem_comap]

theorem wide_mem (w : WidePoints Q.H) :
    w ∈ (wideMap Q.a).range ↔ wideMap r.π w ∈ (wideMap P.a).range :=
  r.mem_preimage w

/-- Project a geometric representative using the inverse image condition. -/
def rep (x : Q.Rep) : P.Rep := by
  refine ⟨wideMap r.π x.val, fun σ => ?_⟩
  have h := (r.wide_mem _).mp (x.property σ)
  rwa [map_mul, map_inv, wideMap_action] at h

theorem presents_iff (c : AdelicCoset i) (w : WidePoints Q.H) :
    Q.Presents c w ↔ P.Presents c (wideMap r.π w) := by
  have h (U : Over (Spec (CommRingCat.of F))) (u : U ⟶ _) (g : U ⟶ G.X) :
      (g ≫ Q.j.hom.hom) * (u ≫ w)⁻¹ ∈ (SubgroupFunctor.range Q.a).carrier U ↔
        (g ≫ P.j.hom.hom) * (u ≫ wideMap r.π w)⁻¹ ∈ (SubgroupFunctor.range P.a).carrier U := by
    rw [r.mem_preimage, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc,
      ← Grp.comp_hom_hom, r.original, wideMap_apply, Category.assoc]
  exact ⟨fun hc U u g => (hc U u g).trans (h U u g),
    fun hc U u g => (hc U u g).trans (h U u g).symm⟩

theorem extend_proj (g : AdelicGroupPoints F Q.H) :
    extend P.H (r.proj g) = wideMap r.π (extend Q.H g) := by
  rw [wideMap_apply, extend_eq_comp, extend_eq_comp, Category.assoc]
  rfl

theorem presents_translate (x : Q.Rep) (g : AdelicGroupPoints F Q.H) (c : AdelicCoset i) :
    Q.Presents c (x.val * extend Q.H g) ↔
      P.Presents c ((r.rep x).val * extend P.H (r.proj g)) := by
  rw [r.presents_iff, map_mul, r.extend_proj]
  rfl

theorem stab_comap (x : Q.Rep) : Q.stab x = (P.stab (r.rep x)).comap r.proj.toMonoidHom := by
  ext g
  change g ∈ Q.stab x ↔ r.proj g ∈ P.stab (r.rep x)
  rw [mem_stab, mem_stab, r.wide_mem, map_mul, map_mul, map_inv, r.extend_proj]
  rfl

theorem proj_conj {x y : Q.Rep} {g : AdelicGroupPoints F Q.H}
    (hg : y.val * (x.val * extend Q.H g)⁻¹ ∈ (wideMap Q.a).range) :
    (r.rep y).val * ((r.rep x).val * extend P.H (r.proj g))⁻¹ ∈ (wideMap P.a).range := by
  have h := (r.wide_mem _).mp hg
  rw [map_mul, map_inv, map_mul, ← r.extend_proj] at h
  exact h

theorem proj_subgroup (b : AdelicGroupPoints F Q.A) :
    r.proj (AdelicGroupPoints.map F Q.A Q.H Q.a b) =
      AdelicGroupPoints.map F P.A P.H P.a (r.subProj b) := by
  change (b ≫ Q.a.hom.hom) ≫ r.π.hom.hom = (b ≫ r.α.hom.hom) ≫ P.a.hom.hom
  rw [Category.assoc, ← Grp.comp_hom_hom, r.square, Grp.comp_hom_hom, Category.assoc]

theorem incl_kernel (t : AdelicGroupPoints F r.K.toGrp) :
    AdelicGroupPoints.map F Q.A Q.H Q.a (AdelicGroupPoints.map F r.K.toGrp Q.A r.l t) =
      AdelicGroupPoints.map F r.K.toGrp Q.H r.k t := by
  change (t ≫ r.l.hom.hom) ≫ Q.a.hom.hom = t ≫ r.k.hom.hom
  rw [Category.assoc, ← Grp.comp_hom_hom, r.kernel]

theorem subProj_range (a : AdelicGroupPoints F P.A)
    (h : AdelicGroupPoints.map F P.A P.H P.a a ∈ Set.range r.proj) : a ∈ Set.range r.subProj := by
  obtain ⟨b, hb⟩ := h
  have hmem : b ∈ (SubgroupFunctor.range Q.a).carrier _ :=
    (r.mem_preimage b).mpr (SubgroupFunctor.mem_range.mpr ⟨a, hb.symm⟩)
  obtain ⟨b', hb'⟩ := SubgroupFunctor.mem_range.mp hmem
  have : Mono P.a.hom.hom := P.closedA.mono_overHom
  refine ⟨b', (cancel_mono P.a.hom.hom).mp ?_⟩
  change AdelicGroupPoints.map F P.A P.H P.a (r.subProj b') = AdelicGroupPoints.map F P.A P.H P.a a
  rw [← r.proj_subgroup, ← hb]
  exact congrArg r.proj hb'

/-- At the identity the stabilizer formula follows by restriction to the two
connected subgroups. The full inverse image condition also controls the zero extension. -/
theorem integrates_base (hCT : CentralTamagawaIntegrationStatement.{u})
    {dk : AdelicMeasure r.K.toGrp} (hdk : IsConnectedTamagawa dk)
    {m : Q.Family} {n : P.Family} (hm : Q.IsTransport m) (hn : P.IsTransport n)
    (x : Q.Rep) (hx : x.val = 1) :
    Integrates r.k r.π dk (Q.push m x) (P.push n (r.rep x)) := by
  obtain ⟨db, hdb, hb⟩ := hm.2.1
  obtain ⟨da, hda, ha⟩ := hn.2.1
  have hz : (r.rep x).val = 1 := by
    change wideMap r.π x.val = 1
    rw [hx, map_one]
  intro f g hf hg hfg
  rw [hb x hx, ha _ hz,
    lintegral_map (g := AdelicGroupPoints.map F P.A P.H P.a) hg
      (AdelicGroupPoints.map F P.A P.H P.a).continuous.measurable,
    lintegral_map (g := AdelicGroupPoints.map F Q.A Q.H Q.a) hf
      (AdelicGroupPoints.map F Q.A Q.H Q.a).continuous.measurable]
  refine (hCT r.l r.α r.torus r.subgroup dk db da hdk hdb hda)
    (f ∘ AdelicGroupPoints.map F Q.A Q.H Q.a) (g ∘ AdelicGroupPoints.map F P.A P.H P.a)
    (hf.comp (AdelicGroupPoints.map F Q.A Q.H Q.a).continuous.measurable)
    (hg.comp (AdelicGroupPoints.map F P.A P.H P.a).continuous.measurable) ⟨?_, ?_⟩
  · exact fun a h => hfg.1 _ (fun h' => h (r.subProj_range a h'))
  · intro b
    change g (AdelicGroupPoints.map F P.A P.H P.a (r.subProj b)) = _
    rw [← r.proj_subgroup]
    refine (hfg.2 _).trans ?_
    simp only [Function.comp_apply, map_mul, r.incl_kernel]

end AdelicPair.Refinement

namespace CentralSequence

variable {k : K.toGrp ⟶ B} {π : B ⟶ H} {dk : AdelicMeasure K.toGrp}
  {db : AdelicMeasure B} {dh : AdelicMeasure H}

theorem commute (h : CentralSequence k π) (t : AdelicGroupPoints F K.toGrp)
    (b : AdelicGroupPoints F B) : Commute (AdelicGroupPoints.map F K.toGrp B k t) b :=
  commute_of_mem_center (h.2.1 _ (SubgroupFunctor.mem_range.mpr ⟨t, rfl⟩)) b

theorem map_kernel (h : CentralSequence k π) (t : AdelicGroupPoints F K.toGrp) :
    AdelicGroupPoints.map F B H π (AdelicGroupPoints.map F K.toGrp B k t) = 1 := by
  rw [AdelicGroupPoints.map_apply, affinePointsTarget_apply, ← mem_range_kernelι_iff,
    h.2.2.2.2.2, SubgroupFunctor.mem_range]
  exact ⟨t, rfl⟩

/-- Conjugation preserves fibre integration because it acts trivially on the kernel. -/
theorem Integrates.conj [IsAffine B.X.left] [IsAffine H.X.left]
    (hi : Integrates k π dk db dh) (h : CentralSequence k π) (a : AdelicGroupPoints F B) :
    let y := AdelicGroupPoints.map F B H π a
    Integrates k π dk (db.map (fun b => a⁻¹ * b * a)) (dh.map (fun z => y⁻¹ * z * y)) := by
  let φ := AdelicGroupPoints.map F B H π
  let y := φ a
  let u (b : AdelicGroupPoints F B) := a⁻¹ * b * a
  let v (z : AdelicGroupPoints F H) := y⁻¹ * z * y
  have hu : Continuous u := (continuous_const.mul continuous_id).mul continuous_const
  have hv : Continuous v := (continuous_const.mul continuous_id).mul continuous_const
  change Integrates k π dk (db.map u) (dh.map v)
  intro f g hf hg hfg
  rw [lintegral_map hg hv.measurable, lintegral_map hf hu.measurable]
  refine hi (f ∘ u) (g ∘ v) (hf.comp hu.measurable) (hg.comp hv.measurable) ⟨?_, ?_⟩
  · intro z hz
    apply hfg.1
    rintro ⟨b, hb⟩
    apply hz
    refine ⟨a * b * a⁻¹, ?_⟩
    change φ b = y⁻¹ * z * y at hb
    change φ (a * b * a⁻¹) = z
    rw [map_mul, map_mul, map_inv, hb]
    dsimp [y]
    group
  · intro b
    have hvb : v (φ b) = φ (u b) := by simp only [v, y, u, map_mul, map_inv]
    change g (v (φ b)) = _
    rw [hvb]
    refine (hfg.2 (u b)).trans ?_
    apply lintegral_congr
    intro t
    simp only [Function.comp_apply, u, ← mul_assoc, (h.commute t a⁻¹).eq]

end CentralSequence

namespace AdelicPair.Refinement

variable [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} {R S : TorusResolution i}
  {P : AdelicPair R} {Q : AdelicPair S} (r : Q.Refinement P)
  {dk : AdelicMeasure r.K.toGrp} {m : Q.Family} {n : P.Family}

theorem integrates_conj (hm : Q.IsTransport m) (hn : P.IsTransport n)
    {x y : Q.Rep} {g : AdelicGroupPoints F Q.H}
    (hg : y.val * (x.val * extend Q.H g)⁻¹ ∈ (wideMap Q.a).range)
    (hx : Integrates r.k r.π dk (Q.push m x) (P.push n (r.rep x))) :
    Integrates r.k r.π dk (Q.push m y) (P.push n (r.rep y)) := by
  have := Q.reductive.isAffineHom
  have := P.reductive.isAffineHom
  have : IsAffine Q.H.X.left := isAffine_of_isAffineHom Q.H.X.hom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  rw [hm.2.2.1 x y g hg, hn.2.2.1 _ _ _ (r.proj_conj hg)]
  exact hx.conj r.ambient g

/-- The integration identity propagates along the same two types of step as transport. -/
theorem integrates_of_transport (hCT : CentralTamagawaIntegrationStatement.{u})
    (hu : ∃! m : Q.Family, Q.IsTransport m) (hdk : IsConnectedTamagawa dk)
    (hm : Q.IsTransport m) (hn : P.IsTransport n)
    (hv : ∀ x y : Q.Rep, Q.PlaceStep x y →
      Integrates r.k r.π dk (Q.push m x) (P.push n (r.rep x)) →
      Integrates r.k r.π dk (Q.push m y) (P.push n (r.rep y))) (x : Q.Rep) :
    Integrates r.k r.π dk (Q.push m x) (P.push n (r.rep x)) := by
  refine all_of_transport_unique hu (fun y =>
    Integrates r.k r.π dk (Q.push m y) (P.push n (r.rep y)))
    (r.integrates_base hCT hdk hm hn) ?_ x
  intro a b hab
  rcases hab with ⟨g, hg⟩ | ⟨v, hv'⟩
  · have hg' : a.val * (b.val * extend Q.H g⁻¹)⁻¹ ∈ (wideMap Q.a).range := by
      rw [map_inv, mul_inv_rev, inv_inv, ← mul_assoc]
      have h := (wideMap Q.a).range.inv_mem hg
      rwa [mul_inv_rev, inv_inv] at h
    exact ⟨r.integrates_conj hm hn hg, r.integrates_conj hm hn hg'⟩
  · exact ⟨hv a b ⟨v, hv'⟩, hv b a ⟨v, hv'.symm⟩⟩

end AdelicPair.Refinement

namespace CentralSequence

variable {k : K.toGrp ⟶ B} {π : B ⟶ H} {dk : AdelicMeasure K.toGrp}
  {db : AdelicMeasure B} {dh : AdelicMeasure H}

/-- Use the pushforward of the torus measure to the actual kernel for both identities. -/
theorem sameKernel [IsAffine B.X.left] [IsAffine H.X.left]
    (h : CentralSequence k π) {L : Subgroup (AdelicGroupPoints F B)}
    {M : Subgroup (AdelicGroupPoints F H)} (p : OpenProjection L M)
    (hp : p.hom = (AdelicGroupPoints.map F B H π).toMonoidHom)
    {dl : Measure L} {dm : Measure M}
    (he : ∀ f, Measurable f → ∃ g, Measurable g ∧ Average k π dk f g)
    (hi : Integrates k π dk db dh)
    (hs : Integrates k π dk (dl.map Subtype.val) (dm.map Subtype.val)) :
    p.SameKernel db dl dh dm := by
  let j := AdelicGroupPoints.map F K.toGrp B k
  let t : AdelicGroupPoints F K.toGrp → p.hom.ker := fun a =>
    ⟨j a, by rw [MonoidHom.mem_ker, hp]; exact h.map_kernel a⟩
  have ht : Measurable t := (j.continuous.subtype_mk _).measurable
  have havg (f : AdelicGroupPoints F B → ℝ≥0∞) (g : AdelicGroupPoints F H → ℝ≥0∞)
      (hf : Measurable f) (hg : Average k π dk f g) (b : AdelicGroupPoints F B) :
      g (p.hom b) = ∫⁻ a : p.hom.ker, f (a.val * b) ∂dk.map t := by
    have hc : Continuous (fun a : p.hom.ker => a.val * b) :=
      continuous_subtype_val.mul continuous_const
    have he : p.hom b = AdelicGroupPoints.map F B H π b :=
      congrArg (fun f => f b) hp
    rw [lintegral_map (f := fun a : p.hom.ker => f (a.val * b)) (hf.comp hc.measurable) ht, he]
    exact hg.2 b
  have hz (f : AdelicGroupPoints F B → ℝ≥0∞) (g : AdelicGroupPoints F H → ℝ≥0∞)
      (hg : Average k π dk f g) (y : AdelicGroupPoints F H) (hy : y ∉ Set.range p.hom) :
      g y = 0 := by
    rw [hp] at hy
    exact hg.1 y hy
  refine ⟨dk.map t, ?_, ?_⟩
  · intro f hf
    obtain ⟨g, hg, ha⟩ := he f hf
    exact ⟨g, hg, hz f g ha, havg f g hf ha, hi f g hf hg ha⟩
  · intro f g hf hg hzero hgavg
    obtain ⟨G, hG, ha⟩ := he f hf
    have heq : g = G ∘ Subtype.val := by
      funext y
      by_cases hy : y.val ∈ Set.range p.hom
      · obtain ⟨b, hb⟩ := hy
        have hb' : b ∈ L := by rw [p.comap, Subgroup.mem_comap, hb]; exact y.property
        rw [hgavg ⟨b, hb'⟩ y hb.symm, Function.comp_apply, ← hb]
        exact (havg f G hf ha b).symm
      · exact (hzero y hy).trans (hz f G ha y.val hy).symm
    have h' := hs f G hf hG ha
    rw [lintegral_map hG measurable_subtype_coe, lintegral_map hf measurable_subtype_coe] at h'
    rw [heq]
    exact h'

end CentralSequence

namespace CentralSequence

variable {k : K.toGrp ⟶ B} {π : B ⟶ H} {dk : AdelicMeasure K.toGrp}

theorem isOpenMap (h : CentralSequence k π) (hK : IsTorus K.toGrp)
    (hB : IsConnectedReductive B) (hH : IsConnectedReductive H) :
    IsOpenMap (AdelicGroupPoints.map F B H π) := by
  have hr := hK.isConnectedReductive_of_fieldSplitting
  have := hB.isAffineHom
  have := hB.smooth
  have := hH.isAffineHom
  have := hH.smooth
  have := hr.isAffineHom
  have := hr.smooth
  have : IsAffine B.X.left := isAffine_of_isAffineHom B.X.hom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have : ConnectedSpace K.toGrp.X.left := hr.connectedSpace
  have hrep : (SubgroupFunctor.range k).IsRepresentedBy k := ⟨h.1.mono_overHom, rfl⟩
  have : QuasiCompact π.hom.hom.left := inferInstance
  have : Smooth π.hom.hom.left := h.2.2.smooth_of_smooth_kernel hrep hr.smooth
  have : Surjective π.hom.hom.left := h.2.2.2.1
  have : GeometricallyConnected π.hom.hom.left :=
    h.2.2.geometricallyConnected_of_connected_kernel hrep
  exact AdelicGroupPoints.isOpenMap_of_smooth_surjective_geometricallyConnected π

/-- Descend the fibre integral through the measurable surjection onto the open range. -/
theorem exists_average (h : CentralSequence k π) (hK : IsTorus K.toGrp)
    (hB : IsConnectedReductive B) (hH : IsConnectedReductive H) (hdk : dk.IsHaarMeasure)
    (f : AdelicGroupPoints F B → ℝ≥0∞) (hf : Measurable f) :
    ∃ g, Measurable g ∧ Average k π dk f g := by
  have hr := hK.isConnectedReductive_of_fieldSplitting
  have := hB.isAffineHom
  have := hB.smooth
  have := hH.isAffineHom
  have := hH.smooth
  have := hr.isAffineHom
  have := hr.smooth
  have : IsAffine B.X.left := isAffine_of_isAffineHom B.X.hom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have : IsAffine K.toGrp.X.left := isAffine_of_isAffineHom K.toGrp.X.hom
  let j := AdelicGroupPoints.map F K.toGrp B k
  let φ := AdelicGroupPoints.map F B H π
  let q : AdelicGroupPoints F B → Set.range φ := fun b => ⟨φ b, b, rfl⟩
  have hq : Measurable q := (φ.continuous.subtype_mk _).measurable
  have hsur : Function.Surjective q := by
    rintro ⟨_, b, rfl⟩
    exact ⟨b, rfl⟩
  let avg (b : AdelicGroupPoints F B) := ∫⁻ t, f (j t * b) ∂dk
  have havg : Measurable avg := by
    exact Measurable.lintegral_prod_right (hf.comp
      ((j.continuous.comp continuous_snd).mul continuous_fst).measurable)
  have hfac : Function.FactorsThrough avg q := by
    intro a b hab
    have he : φ a = φ b := congrArg Subtype.val hab
    have hker : φ (a * b⁻¹) = 1 := by rw [map_mul, map_inv, he, mul_inv_cancel]
    have hmem : a * b⁻¹ ∈ (SubgroupFunctor.range k).carrier _ := by
      rw [← h.2.2.2.2.2, mem_range_kernelι_iff]
      exact hker
    obtain ⟨u, hu⟩ := SubgroupFunctor.mem_range.mp hmem
    have ha : a = j u * b := by
      change j u = a * b⁻¹ at hu
      rw [hu, inv_mul_cancel_right]
    refine Eq.trans ?_ (lintegral_mul_left_eq_self («μ» := dk) (fun t => f (j t * b)) u)
    apply lintegral_congr
    intro t
    have hcomm : j u * j t = j t * j u := (h.commute u (j t)).eq
    rw [ha, map_mul, ← mul_assoc, hcomm]
  let g := Function.extend q avg (fun _ => 0)
  have hg : Measurable g := by
    apply (hq.measurable_comp_iff_of_surjective hsur).mp
    rw [show g ∘ q = avg from funext (hfac.extend_apply (fun _ => 0))]
    exact havg
  have hem : MeasurableEmbedding (Subtype.val : Set.range φ → AdelicGroupPoints F H) :=
    MeasurableEmbedding.subtype_coe (h.isOpenMap hK hB hH).isOpen_range.measurableSet
  refine ⟨Function.extend Subtype.val g (fun _ => 0), hem.measurable_extend hg measurable_const,
    ?_, ?_⟩
  · intro y hy
    exact Function.extend_apply' g _ y (by rintro ⟨a, rfl⟩; exact hy a.property)
  · intro b
    exact (hem.injective.extend_apply g (fun _ => 0) (q b)).trans (hfac.extend_apply _ b)

end CentralSequence

/-- Each central refinement gives measure-compatible open projections of the orbits. -/
theorem AdelicPair.Refinement.projects (hC : ConnectedTamagawaStatement.{u})
    (hT : AdelicTransportStatement.{u}) (hCT : CentralTamagawaIntegrationStatement.{u})
    (hD : CentralDensityStepStatement.{u}) {hG : IsConnectedReductive G} {θ : G ≅ G}
    {p : rationalPoints G} (hqs : IsQuasiSemisimple θ p)
    {S R : TorusResolution (stableι hG θ p)} {Q : AdelicPair S} {P : AdelicPair R}
    (r : Q.Refinement P) : Q.Projects P := by
  have := Q.reductive.isAffineHom
  have := P.reductive.isAffineHom
  have : IsAffine Q.H.X.left := isAffine_of_isAffineHom Q.H.X.hom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  obtain ⟨dk, hdk, -⟩ := (hC r.torus.isConnectedReductive_of_fieldSplitting).2.2.2
  have hhaar : dk.IsHaarMeasure := by
    obtain ⟨-, t, hc, -⟩ := hdk
    exact hc.1
  intro x
  let u : OpenProjection (Q.stab x) (P.stab (r.rep x)) :=
    ⟨r.proj.toMonoidHom, r.proj.continuous, r.ambient.isOpenMap r.torus Q.reductive P.reductive,
      r.stab_comap x⟩
  refine ⟨r.rep x, u, r.presents_translate x, ?_⟩
  intro dc m dh n hdc hm hdh hn
  refine r.ambient.sameKernel u rfl
    (r.ambient.exists_average r.torus Q.reductive P.reductive hhaar)
    (hCT r.k r.π r.torus r.ambient dk dc dh hdk hdc hdh) ?_
  refine r.integrates_of_transport hCT (hT hG θ p hqs S Q).2 hdk hm hn ?_ x
  rintro a b ⟨v, hv⟩
  obtain ⟨hv', hstep⟩ := hD hG θ p hqs S Q R P r a b (r.rep a) (r.rep b) v rfl rfl hv
  exact hstep dk (m a) (m b) (n (r.rep a)) (n (r.rep b)) hhaar (hm.1 a).1 (hm.1 b).1
    (hn.1 _).1 (hn.1 _).1 (hm.2.2.2 a b v hv) (hn.2.2.2 _ _ v hv')

/-- Connected normalization and one-place compatibility imply independence by
comparing the projections of each common representative. -/
theorem enlargementIndependenceReduction : EnlargementIndependenceReductionStatement.{u} := by
  intro hC hT hE hCT hD
  apply enlargementProjectionReduction hC hT
  intro F _ _ G hG θ p hqs R P R' P'
  obtain ⟨S, Q, ⟨r⟩, ⟨r'⟩⟩ := hE hG θ p hqs R P R' P'
  exact ⟨S, Q, r.projects hC hT hCT hD hqs, r'.projects hC hT hCT hD hqs⟩

end Langlands.Stabilization.TwistedElliptic
