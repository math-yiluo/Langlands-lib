import Langlands.Stabilization.TwistedElliptic.InnerNormalizationBridge
import Langlands.Stabilization.TwistedElliptic.RationalBaseCharts
import Langlands.Stabilization.TwistedElliptic.AdelicTransportGlobal
import Langlands.Stabilization.TwistedElliptic.SpecialMeasureReductionProof

/-! # From ordinary one-place measures to the special tube comparison -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer TraceDensity

universe u v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {F : Type u} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} {X : Type v}
  {θ : G ≅ G} {L : QuasiSplitChart F} {q : Geom L.group} {M : StableModel L q}
  {R : TorusResolution M.i} {P : Enlargement M R} {D : TwistedInnerForm θ L}

/-- Simultaneous one-place Haar measures on a family of subgroups,
comparing for all closed representations of the ambient group. -/
def TraceDensity.HasSliceFamily (S : X → Subgroup (AdelicGroupPoints F H)) : Prop :=
  ∃ dm : ∀ (x : X) p, Measure (atOnly (S x) p), (∀ x p, (dm x p).IsHaarMeasure) ∧
    ∀ (x y : X) {k : ℕ} {ρ : MatrixRepresentation H (Fin k)}, IsClosedSubgroup ρ →
      ∀ p, SliceComparison (dm x) (dm y) ρ p

namespace Enlargement.Inner

variable {Y : P.Inner D} {z : WidePoints P.H}

/-- Fix the source measures first, then normalize the model against them. -/
theorem LocalChartsAt.match_source (h : ∀ p, Y.LocalChartsAt z p)
    (dm : ∀ p, Measure (atOnly (Y.stabilizer z) p)) (hdm : ∀ p, (dm p).IsHaarMeasure) :
    ∃ dn : ∀ p, Measure (atOnly (adelicImage P.i) p), (∀ p, (dn p).IsHaarMeasure) ∧
      ∀ {k : ℕ} {ρ : MatrixRepresentation Y.B (Fin k)} {τ : MatrixRepresentation P.H (Fin k)},
        Y.Matched ρ τ → ∀ p, SliceMatch p (dm p) (dn p) ρ τ := by
  have := Y.reductive.isAffineHom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have := Y.reductive.smooth
  have := P.reductive.isAffineHom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have := AdelicGroupPoints.secondCountableTopology F Y.B
  choose m n hm hn hmn using fun p => (h p).measures
  let c (p : Place F) := Measure.haarScalarFactor (dm p) (m p)
  have hc (p : Place F) : 0 < c p := Measure.haarScalarFactor_pos_of_isHaarMeasure _ _
  refine ⟨fun p => c p • n p, fun p => Measure.IsHaarMeasure.nnreal_smul (n p) (hc p).ne', ?_⟩
  intro k ρ τ hρτ p
  have hc' := isClosed_atOnly (innerStabilizerClosed D P Y z) p
  have : LocallyCompactSpace (atOnly (Y.stabilizer z) p) := hc'.locallyCompactSpace
  have : SecondCountableTopology (atOnly (Y.stabilizer z) p) :=
    hc'.isClosedEmbedding_subtypeVal.isInducing.secondCountableTopology
  have he : dm p = c p • m p := Measure.isMulLeftInvariant_eq_smul (dm p) (m p)
  have hs : SliceMatch p (m p) (n p) ρ τ := ⟨LocalChartsAt.ratios h hρτ p, hmn p hρτ⟩
  rw [he]
  exact hs.smul (hc p)

/-- Use a single base stabilizer to compare the one-place measures with the
model, even at representatives without a separate admissibility hypothesis. -/
theorem compare_of_sliceFamily (Y : P.Inner D) (f : X → WidePoints P.H) (o : X)
    (hc : ∀ p, Y.LocalChartsAt (f o) p)
    (ho : ∀ h : IsConnectedReductive P.I,
      letI := h.smooth
      letI := h.isAffineHom
      ∀ R S : TorusResolution (𝟙 P.I), Nat.card R.AmbientClassH1 = Nat.card S.AmbientClassH1)
    (hs : HasSliceFamily (fun x => Y.stabilizer (f x))) (x y : X) (p : Place F)
    (hp : away (Y.stabilizer (f x)) p = away (Y.stabilizer (f y)) p)
    {m : Measure (Y.stabilizer (f x))} {m' : Measure (Y.stabilizer (f y))}
    (hm : Y.IsTransport (f x) m) (hm' : Y.IsTransport (f y) m')
    {k : ℕ} {ρ : MatrixRepresentation Y.B (Fin k)} (hρ : IsClosedSubgroup ρ)
    (C : Set (away (Y.stabilizer (f x)) p)) (hk : IsCompact C) (hC : C ∈ 𝓝 1) :
    Compare ρ (atOnly (Y.stabilizer (f x)) p) (atOnly (Y.stabilizer (f y)) p)
      (Subtype.val '' C) (m.map Subtype.val) (m'.map Subtype.val) p := by
  have := Y.reductive.isAffineHom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have := Y.reductive.smooth
  have := hm.1
  have := hm'.1
  obtain ⟨dm, hdm, h⟩ := hs
  obtain ⟨dn, hdn, hbase⟩ := LocalChartsAt.match_source hc (dm o) (hdm o)
  have hmatch (u : X) {j : ℕ} {σ : MatrixRepresentation Y.B (Fin j)}
      {τ : MatrixRepresentation P.H (Fin j)} (het : Y.Matched σ τ) (v : Place F) :
      SliceMatch v (dm u v) (dn v) σ τ := by
    have hu : SliceMatch v (dm u v) (dm o v) σ σ := h u o het.1 v
    exact hu.trans (hbase het v)
  obtain ⟨b⟩ := (Y.stabilizer_isPlacewise (f x)).boxMeasures
    (innerStabilizerClosed D P Y (f x)) m (dm x)
  obtain ⟨b'⟩ := (Y.stabilizer_isPlacewise (f y)).boxMeasures
    (innerStabilizerClosed D P Y (f y)) m' (dm y)
  have heq : outside (Y.stabilizer (f x)) {p} = outside (Y.stabilizer (f y)) {p} := by
    rw [outside_singleton, outside_singleton, hp]
  obtain ⟨e, he⟩ := OutsideEquiv.exists_id heq
  have he' := SliceComparison.preserves (h x y hρ) b b' e 1 (fun u => by simp [he])
  have hscale := IsTransport.scales_of_match ho hm hm' b b' dn hdn (hmatch x) (hmatch y) he'
  exact (h y x hρ p).compare b b' e he hscale C hk hC

end Enlargement.Inner

/-- Rational frame comparison from the local ordinary measures and the
independence of the order used in connected Tamagawa normalization. -/
theorem specialOnePlaceDensity_of_slices
    (ho : ∀ {F : Type u} [Field F] [NumberField F] {J : GroupScheme (Spec (CommRingCat.of F))}
      (h : IsConnectedReductive J),
      letI := h.smooth
      letI := h.isAffineHom
      ∀ R S : TorusResolution (𝟙 J), Nat.card R.AmbientClassH1 = Nat.card S.AmbientClassH1)
    (hs : ∀ {F : Type u} [Field F] [NumberField F] {I G : GroupScheme (Spec (CommRingCat.of F))}
      [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} {T : TorusResolution i}
      (O : AdelicPair T), HasSliceFamily O.stab) : SpecialOnePlaceDensityStatement.{u} := by
  intro F _ _ G hG θ L D q M R P _ p w T O W hW x y v hv m m' hm hm' n ρ hρ C hk hC
  let o : O.Rep := ⟨1, O.invariant_one⟩
  have hl : W.lift w o = P.constantPoint w := by
    change P.constantPoint w * W.model.wide 1 = _
    rw [map_one, mul_one]
  have hc : ∀ v, W.model.LocalChartsAt (W.lift w o) v := by
    rw [hl]
    exact hW.1.localChartsAt O.connected O.closedA
  have hstab : (fun z : O.Rep => W.model.stabilizer (W.lift w z)) = O.stab :=
    funext fun z => (hW.stab_eq z).symm
  have hslice : HasSliceFamily (fun z : O.Rep => W.model.stabilizer (W.lift w z)) := by
    rw [hstab]
    exact hs O
  have hx := congrArg (fun S => away S v) (hW.stab_eq x)
  have hy := congrArg (fun S => away S v) (hW.stab_eq y)
  obtain ⟨C', hk', hC', he⟩ := exists_transfer hx C hk hC
  have h := W.model.compare_of_sliceFamily (W.lift w) o hc ho hslice x y v
    (hx.symm.trans (hv.trans hy)) hm hm' hρ C' hk' hC'
  rw [← he, congrArg (fun S => atOnly S v) (hW.stab_eq x),
    congrArg (fun S => atOnly S v) (hW.stab_eq y)]
  exact h

end Langlands.Stabilization.TwistedElliptic
