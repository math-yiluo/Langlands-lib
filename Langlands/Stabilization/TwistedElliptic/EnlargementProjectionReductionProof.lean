import Langlands.Stabilization.TwistedElliptic.EnlargementProjectionReduction
import Langlands.Stabilization.TwistedElliptic.HomogeneousMeasureCharts
import Langlands.Stabilization.TwistedElliptic.AdelicCosetComparisonProof
import Langlands.Stabilization.TwistedElliptic.AdelicStabilizerClosedProof
import Langlands.Analysis.MatchedMeasureCharts

/-! # Independence of the homogeneous measure from common projections -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer QuotientIntegration Langlands.Analysis

universe u

namespace AdelicPair

variable {F : Type u} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
  {i : I ⟶ G} {R R' S : TorusResolution i} {P : AdelicPair R} {P' : AdelicPair R'}
  {Q : AdelicPair S} {e : AdelicCoset i ≃ Q.Fixed}
  {dx dx' : CosetMeasure i}

attribute [local instance] isAffineHomH isAffineH finiteTypeH fibreMeasurableSpace fibreBorelSpace

/-- Every point is the origin of a chart of the common enlargement. -/
private theorem exists_origin
    (he : ∀ c x, (e c).val = Quotient.mk _ x ↔ Q.Presents c x) (c : AdelicCoset i) :
    ∃ x : Q.Rep, Q.Presents c (x.val * extend Q.H 1) := by
  obtain ⟨x, hx⟩ := Quotient.exists_rep (e c).val
  refine ⟨⟨x, (e c).property x hx⟩, ?_⟩
  rw [map_one, mul_one]
  exact (he c x).1 hx.symm

/-- A chart of the source is the composite of the open quotient embedding with
an orbit chart of the target. -/
theorem Projects.open_orbitMap (h : Q.Projects P) (hdx : P.Measures dx)
    (he : ∀ c x, (e c).val = Quotient.mk _ x ↔ Q.Presents c x) (x : Q.Rep) :
    letI := dx.topology
    IsOpenEmbedding (Q.orbitMap e x) := by
  let := dx.topology
  obtain ⟨z, p, hp, -⟩ := h x
  obtain ⟨-, -, dh, n, -, -, hf⟩ := hdx
  obtain ⟨a, ν, -, ha, hag, -⟩ := hf z
  have heq : Q.orbitMap e x = a ∘ p.chart := by
    funext q
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    exact (Q.presents_iff_orbitMap he x g _).1 ((hp g _).2 ((hag _ _).2 rfl))
  rw [heq]
  exact ha.comp p.isOpenEmbedding_chart

/-- The open source charts have a countable subcover in the given topology.
Their projections into the second enlargement give its countable orbit cover. -/
theorem Projects.countable_cover (h : Q.Projects P) (h' : Q.Projects P')
    (hdx : P.Measures dx) :
    ∃ T : Set P'.Rep, T.Countable ∧ ∀ c, ∃ z ∈ T, ∃ g : AdelicGroupPoints F P'.H,
      P'.Presents c (z.val * extend P'.H g) := by
  let := dx.topology
  have : SecondCountableTopology (AdelicCoset i) :=
    (P.regular_invariant_of_measures P.isClosed_stab hdx).1.2.2.1
  obtain ⟨e, he⟩ := adelicComparison S Q
  let V (x : Q.Rep) := Set.range (Q.orbitMap e x)
  obtain ⟨T, hT, ht⟩ := TopologicalSpace.isOpen_iUnion_countable V
    (fun x => (h.open_orbitMap hdx he x).isOpen_range)
  have htarget (x : Q.Rep) : ∃ z : P'.Rep, ∀ c ∈ V x, ∃ g : AdelicGroupPoints F P'.H,
      P'.Presents c (z.val * extend P'.H g) := by
    obtain ⟨z, p, hp, -⟩ := h' x
    refine ⟨z, ?_⟩
    rintro c ⟨q, hq⟩
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    exact ⟨p.hom g, (hp g c).1 ((Q.presents_iff_orbitMap he x g c).2 hq)⟩
  choose z hz using htarget
  refine ⟨z '' T, hT.image z, fun c => ?_⟩
  have hc : c ∈ ⋃ x ∈ T, V x := by
    rw [ht]
    obtain ⟨x, hx⟩ := exists_origin he c
    exact Set.mem_iUnion.mpr ⟨x, Q.project x 1, (Q.presents_iff_orbitMap he x 1 c).1 hx⟩
  obtain ⟨x, hx, hxc⟩ := Set.mem_iUnion₂.mp hc
  exact ⟨z x, Set.mem_image_of_mem z hx, hz x c hxc⟩

/-- Cancel the two kernel measures separately. The source group and its stabilizer
then give one integral for the two chart images. -/
private theorem Projects.matched (h : Q.Projects P) (h' : Q.Projects P')
    {τ : TopologicalSpace (AdelicCoset i)} {μ₁ μ₂ : @Measure (AdelicCoset i) (@borel _ τ)}
    (hμ : P.Measures ⟨τ, μ₁⟩) (hν : P'.Measures ⟨τ, μ₂⟩)
    {dc : AdelicMeasure Q.H} {m : Q.Family} (hc : IsConnectedTamagawa dc) (hm : Q.IsTransport m)
    {c : AdelicCoset i} {x : Q.Rep} (hx : Q.Presents c (x.val * extend Q.H 1)) :
    letI := τ
    letI := borel (AdelicCoset i)
    MatchedMeasureCharts.{u} (Equiv.refl _) μ₁ μ₂ c := by
  let := τ
  let := borel (AdelicCoset i)
  obtain ⟨z, p, hp, hk⟩ := h x
  obtain ⟨z', p', hp', hk'⟩ := h' x
  obtain ⟨-, -, dh, n, hd, hn, hf⟩ := hμ
  obtain ⟨-, -, dh', n', hd', hn', hf'⟩ := hν
  obtain ⟨a, da, hr, ha, hap, hda, hma⟩ := hf z
  obtain ⟨b, db, hr', hb, hbp, hdb, hmb⟩ := hf' z'
  have := (P.rightInvariant_regular_of_isConnectedTamagawa hd).1
  have := (P'.rightInvariant_regular_of_isConnectedTamagawa hd').1
  have := (hn.1 z).1
  have := (hn'.1 z').1
  have := (hm.1 x).1
  have := (hm.1 x).2
  refine MatchedMeasureCharts.of_projections (hk dc m dh n hc hm hd hn)
    (hk' dc m dh' n' hc hm hd' hn') (P.isClosed_stab z) (P'.isClosed_stab z')
    hda hdb ha hb hma hmb ?_ ?_
  · intro g
    exact (hap (p.hom g) _).1 ((hp g _).1 ((hp' g _).2 ((hbp _ _).2 rfl)))
  · have hc₁ := (hap _ c).1 ((hp 1 c).1 hx)
    rw [map_one] at hc₁
    exact hc₁.symm

/-- The source charts determine the topology. Matching their measures on a
countable cover identifies the Borel measures for that topology. -/
theorem Projects.eq_of_measures (h : Q.Projects P) (h' : Q.Projects P')
    (hdx : P.Measures dx) (hdx' : P'.Measures dx')
    {dc : AdelicMeasure Q.H} {m : Q.Family} (hc : IsConnectedTamagawa dc) (hm : Q.IsTransport m) :
    dx = dx' := by
  obtain ⟨e, he⟩ := adelicComparison S Q
  have htop : dx.topology = dx'.topology := by
    refine OrbitGluing.topology_eq_of_isOpenEmbedding (E := Q.orbitMap e)
      (h.open_orbitMap hdx he) (h'.open_orbitMap hdx' he) ?_
    intro c
    obtain ⟨x, hx⟩ := exists_origin he c
    exact ⟨x, Q.project x 1, (Q.presents_iff_orbitMap he x 1 c).1 hx⟩
  obtain ⟨τ, μ₁⟩ := dx
  obtain ⟨τ', μ₂⟩ := dx'
  dsimp only at htop
  subst τ'
  let := τ
  let := borel (AdelicCoset i)
  have : BorelSpace (AdelicCoset i) := ⟨rfl⟩
  have : SecondCountableTopology (AdelicCoset i) :=
    (P.regular_invariant_of_measures P.isClosed_stab hdx).1.2.2.1
  have hall : ∀ c, MatchedMeasureCharts.{u} (Equiv.refl _) μ₁ μ₂ c := by
    intro c
    obtain ⟨x, hx⟩ := exists_origin he c
    exact h.matched h' hdx hdx' hc hm hx
  have heq : μ₁.map id = μ₂ := (MatchedMeasureCharts.measurePreserving hall).map_eq
  rw [Measure.map_id] at heq
  exact congrArg (CosetMeasure.mk τ) heq

end AdelicPair

/-- Use the first topology to construct the second measure and compare both
through the open charts of the common enlargement. -/
theorem enlargementProjectionReduction : EnlargementProjectionReductionStatement.{u} := by
  intro ht hm hp F _ _ G hG θ p hqs R P R' P' dx hdx
  obtain ⟨S, Q, h, h'⟩ := hp hG θ p hqs R P R' P'
  obtain ⟨dh, hd, -⟩ := (ht P'.reductive).2.2.2
  obtain ⟨hclosed, n, hn, -⟩ := hm hG θ p hqs R' P'
  obtain ⟨dx', hdx'⟩ := P'.exists_measures (adelicComparison R' P')
    (h.countable_cover h' hdx) hclosed hd hn
  obtain ⟨dc, hc, -⟩ := (ht Q.reductive).2.2.2
  obtain ⟨-, m, htr, -⟩ := hm hG θ p hqs S Q
  rw [h.eq_of_measures h' hdx hdx' hc htr]
  exact hdx'

end Langlands.Stabilization.TwistedElliptic
