import Langlands.Stabilization.TwistedElliptic.SpecialProjectionSlices
import Langlands.Stabilization.TwistedElliptic.ProjectionEventualSlice
import Langlands.Stabilization.TwistedElliptic.InnerNormalizationBridge
import Mathlib.Order.Filter.Curry

/-! # Transport and trace product limits for independent outside cuts -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer TraceDensity

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F]
  {H : GroupScheme (Spec (CommRingCat.of F))}

namespace TraceDensity

/-- A fixed ambient compact neighborhood for cutting the outside factor
as the finite set of places varies. -/
structure Cut (H : GroupScheme (Spec (CommRingCat.of F))) where
  carrier : Set (AdelicGroupPoints F H)
  compact : IsCompact carrier
  nhds : carrier ∈ 𝓝 1

namespace Cut

variable (C : Cut H) (S : Subgroup (AdelicGroupPoints F H)) (s : Finset (Place F))

theorem nonempty (h : IsConnectedReductive H) : Nonempty (Cut H) := by
  have := h.isAffineHom
  have := h.smooth
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  obtain ⟨U, hc, hn⟩ := exists_compact_mem_nhds (1 : AdelicGroupPoints F H)
  exact ⟨⟨U, hc, hn⟩⟩

def part : Set (outside S s) := Subtype.val ⁻¹' C.carrier

theorem part_compact [IsAffine H.X.left] (h : IsClosed (S : Set (AdelicGroupPoints F H))) :
    IsCompact (C.part S s) :=
  (isClosed_outside h s).isClosedEmbedding_subtypeVal.isCompact_preimage C.compact

theorem part_nhds : C.part S s ∈ 𝓝 1 :=
  continuous_subtype_val.continuousAt.preimage_mem_nhds C.nhds

def boxes (U : Place F → ℝ → Set (AdelicGroupPoints F H)) (r : ℝ) :=
  box s (Subtype.val '' (C.part S s)) U r

def mass (m : AdelicMeasure H) (U : Place F → ℝ → Set (AdelicGroupPoints F H)) (r : ℝ) :=
  (m (C.boxes S s U r)).toReal

variable {S s} {T : Subgroup (AdelicGroupPoints F H)} {m : Measure S}
  {dm : ∀ p, Measure (atOnly S p)}

theorem unitLimit [IsAffine H.X.left] {b : BoxMeasures m dm} (h : b.UnitLimit) :
    Tendsto (fun t => (b.away t (C.part S t)).toReal) atTop (𝓝 1) := by
  obtain ⟨D, hd, hD, hl⟩ := h
  refine hl.congr' ?_
  filter_upwards [eventually_away_mem_nhds hd C.nhds,
    eventually_away_mem_nhds C.compact hD] with t hs ht
  have he : (Subtype.val : outside S t → _) ⁻¹' D = C.part S t := by
    ext x
    have hx := ((mem_outside _ _ _).mp x.property).2
    exact ⟨fun h => hs _ h hx, fun h => ht _ h hx⟩
  rw [he]

/-- For fixed exceptional set the ratio includes the two outside masses.
Their quotient tends to one as the exceptional set grows. -/
theorem trace_limits [IsAffine H.X.left] (E : Cut H)
    {n : ℕ} {ρ : MatrixRepresentation H (Fin n)} {vol : Place F → ℕ → ℝ → ℝ}
    {mu nu : AdelicMeasure H} (hmu : IsTraceProduct S ρ vol mu) (hnu : IsTraceProduct T ρ vol nu)
    {U V : Place F → ℝ → Set (AdelicGroupPoints F H)} {a : Place F → ℝ}
    (hr : ∀ p, RatioAt S T ρ ρ (U p) (V p) (a p) p) :
    ∃ d : Finset (Place F) → ℝ, Tendsto d atTop (𝓝 1) ∧ ∀ t,
      Tendsto (fun r => C.mass S t mu U r / E.mass T t nu V r)
        (𝓝[>] 0) (𝓝 (d t * ∏ p ∈ t, a p)) := by
  obtain ⟨m, dm, b, _, hm, hdm, hb⟩ := hmu
  obtain ⟨l, dl, e, _, hl, hdl, he⟩ := hnu
  refine ⟨fun t => (b.away t (C.part S t)).toReal / (e.away t (E.part T t)).toReal,
    by simpa only [div_one, Pi.div_def] using (C.unitLimit hb).div (E.unitLimit he) one_ne_zero, fun t => ?_⟩
  have h : Tendsto (fun r => ∏ p ∈ t, sliceMass dm p (U p r) / sliceMass dl p (V p r))
      (𝓝[>] 0) (𝓝 (∏ p ∈ t, a p)) :=
    tendsto_finsetProd t fun p _ => (hdm p).ratio (hdl p) (hr p)
  refine (h.const_mul _).congr fun r => ?_
  unfold mass boxes
  rw [← hm, ← hl, b.formula _ _ _ _ (fun p _ => ((hr p).subsets r).1),
    e.formula _ _ _ _ (fun p _ => ((hr p).subsets r).2), Finset.prod_div_distrib, mul_div_mul_comm]

/-- Connected Tamagawa measures of two closed subgroups with equivalent
geometric character modules admit the same local normalizing volumes. -/
theorem connected_limits (E : Cut H) (ht : ConnectedTraceProductStatement.{u})
    {I J : GroupScheme (Spec (CommRingCat.of F))}
    (hH : IsConnectedReductive H) (hI : IsConnectedReductive I) (hJ : IsConnectedReductive J)
    (hchar : SameCharacters I J) {i : I ⟶ H} {j : J ⟶ H}
    (hi : IsClosedSubgroup i) (hj : IsClosedSubgroup j)
    {n : ℕ} {ρ : MatrixRepresentation H (Fin n)} (hρ : IsClosedSubgroup ρ)
    {di : AdelicMeasure I} {dj : AdelicMeasure J} (hdi : IsConnectedTamagawa di)
    (hdj : IsConnectedTamagawa dj)
    {U V : Place F → ℝ → Set (AdelicGroupPoints F H)} {a : Place F → ℝ}
    (hr : ∀ p, RatioAt (adelicImage i) (adelicImage j) ρ ρ (U p) (V p) (a p) p) :
    ∃ d : Finset (Place F) → ℝ, Tendsto d atTop (𝓝 1) ∧ ∀ t,
      Tendsto (fun r => C.mass (adelicImage i) t (di.map (AdelicGroupPoints.map F I H i)) U r /
        E.mass (adelicImage j) t (dj.map (AdelicGroupPoints.map F J H j)) V r)
        (𝓝[>] 0) (𝓝 (d t * ∏ p ∈ t, a p)) := by
  have := hH.isAffineHom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  obtain ⟨_, a, hcv, ha⟩ := hdi
  obtain ⟨_, b, hcw, hb⟩ := hdj
  obtain ⟨vol, hvol⟩ := ht hI
  obtain ⟨d₁, h₁, hτ⟩ := hvol hI (SameCharacters.refl _) a hcv.2.1 ha hH i hi n ρ hρ
  obtain ⟨d₂, h₂, hτ'⟩ := hvol hJ hchar b hcw.2.1 hb hH j hj n ρ hρ
  rw [(connected_existsUnique_isCovolume hI hcv.2.1).unique h₁ hcv] at hτ
  rw [(connected_existsUnique_isCovolume hJ hcw.2.1).unique h₂ hcw] at hτ'
  exact C.trace_limits E hτ hτ' hr

end Cut

/-- Cancellation first at fixed finite set, then in the outside limit. -/
theorem tendsto_cut_cancel {Idx : Type*} {l : Filter Idx}
    {n d n' d' j w : Idx → ℝ → ℝ} {a b c : Idx → ℝ}
    (hc : Tendsto c l (𝓝 1)) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (h : ∀ᶠ i in l, Tendsto (fun r => n i r / d i r) (𝓝[>] 0) (𝓝 (a i)))
    (h' : ∀ᶠ i in l, Tendsto (fun r => n' i r / d' i r) (𝓝[>] 0) (𝓝 (b i)))
    (hj : ∀ i, Tendsto (fun r => d' i r / j i r) (𝓝[>] 0) (𝓝 (c i * (a i / b i))))
    (hw : ∀ᶠ i in l, ∀ᶠ r in 𝓝[>] (0 : ℝ), d i r = w i r * j i r) :
    Tendsto (fun x : Idx × ℝ => w x.1 x.2 * n' x.1 x.2 / n x.1 x.2)
      (l.curry (𝓝[>] 0)) (𝓝 1) := by
  intro U hU
  obtain ⟨V, hVU, hVo, hV⟩ := mem_nhds_iff.mp hU
  apply mem_curry_iff.mpr
  filter_upwards [h, h', hw, hc.eventually (hVo.mem_nhds hV)] with i hi hi' he hv
  have hl := (hi'.div hi (ha i)).mul (hj i)
  rw [show b i / a i * (c i * (a i / b i)) = c i by
    have := ha i
    have := hb i
    field_simp] at hl
  filter_upwards [hl.eventually (hVo.mem_nhds hv), hi.eventually_ne (ha i),
    hi'.eventually_ne (hb i), he] with r hr hn hn' hd
  obtain ⟨hn, hd₁⟩ := div_ne_zero_iff.mp hn
  obtain ⟨-, hd₂⟩ := div_ne_zero_iff.mp hn'
  rw [hd] at hd₁
  obtain ⟨hw₀, hj₀⟩ := mul_ne_zero_iff.mp hd₁
  apply hVU
  change w i r * n' i r / n i r ∈ V
  change n' i r / d' i r / (n i r / d i r) * (d' i r / j i r) ∈ V at hr
  rwa [hd, show n' i r / d' i r / (n i r / (w i r * j i r)) * (d' i r / j i r) =
    w i r * n' i r / n i r by field_simp] at hr

end TraceDensity

namespace Enlargement.Inner

variable {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {D : TwistedInnerForm θ L} {P : Enlargement M R} {Y : P.Inner D} {x : WidePoints P.H}

theorem OutsideMap.restrict {s t : Finset (Place F)}
    {e : outside (Y.stabilizer x) s ≃ₜ outside (adelicImage P.i) s}
    (he : Y.OutsideMap x s e) (hst : s ⊆ t) :
    ∀ d : outside (Y.stabilizer x) t ≃ₜ outside (adelicImage P.i) t,
      (∀ g, (d g).val = (e (Subgroup.inclusion (outside_anti hst) g)).val) →
      Y.OutsideMap x t d := by
  intro d hd p hp
  obtain ⟨u, hu⟩ := he p (fun h => hp (hst h))
  refine ⟨u, fun g => ?_⟩
  rw [hd g, hu, Subgroup.coe_inclusion]

/-- The cuts used to compute the transport ratio may be chosen independently
because every outside identification eventually matches them. -/
theorem IsTransport.cut_limits {m : Measure (Y.stabilizer x)} (hm : Y.IsTransport x m)
    {di : AdelicMeasure P.I} (ht : ∀ t : Y.TransportTest x, t.HasLimit m di t.factor)
    (C : Cut Y.B) (E : Cut P.H) {n : ℕ} {ρ : MatrixRepresentation Y.B (Fin n)}
    {τ : MatrixRepresentation P.H (Fin n)} (hρ : Y.Matched ρ τ)
    {U : Place F → ℝ → Set (AdelicGroupPoints F Y.B)}
    {V : Place F → ℝ → Set (AdelicGroupPoints F P.H)} {a : Place F → ℝ}
    (hr : ∀ p, RatioAt (Y.stabilizer x) (adelicImage P.i) ρ τ (U p) (V p) (a p) p) :
    ∀ᶠ s : Finset (Place F) in atTop,
      Tendsto (fun r => C.mass (Y.stabilizer x) s (m.map Subtype.val) U r /
        E.mass (adelicImage P.i) s (di.map (AdelicGroupPoints.map F P.I P.H P.i)) V r)
        (𝓝[>] 0) (𝓝 (∏ p ∈ s, a p)) := by
  have := P.reductive.isAffineHom
  have := P.connected.isAffineHom
  have := Y.reductive.isAffineHom
  have : IsAffine P.I.X.left := isAffine_of_isAffineHom P.I.X.hom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have : IsClosedImmersion P.i.hom.hom.left := P.closedI
  have hS := innerStabilizerClosed D P Y x
  have hT : IsClosed (adelicImage P.i : Set (AdelicGroupPoints F P.H)) :=
    (AdelicGroupPoints.isClosedEmbedding_map F P.I P.H P.i).isClosed_range
  obtain ⟨_, v, -, -⟩ := hm.test
  filter_upwards [eventually_ge_atTop v.s, v.away.comparison.eventually_image hS hT
    C.compact C.nhds E.compact E.nhds] with s hs he
  let t : Y.TransportTest x := ⟨n, ρ, τ, s, (v.away.comparison.restrict hs).equiv.toHomeomorph,
    U, V, a, hρ, v.away.restrict hs _ (v.away.comparison.restrict_val hs), fun p _ => hr p⟩
  have hl := ht t (C.part _ s) (C.part_compact _ s hS) (C.part_nhds _ s)
  refine hl.congr fun r => ?_
  have he' : t.e '' C.part _ s = E.part _ s := he hs
  unfold TransportTest.quotient
  rw [he']
  rfl

end Enlargement.Inner
end Langlands.Stabilization.TwistedElliptic
