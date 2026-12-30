import Langlands.Stabilization.TwistedElliptic.TraceDensityCommonTarget
import Langlands.Stabilization.TwistedElliptic.TraceDensityBridge
import Langlands.Stabilization.TwistedElliptic.InnerLocalPreservation
import Langlands.Stabilization.TwistedElliptic.StripCovolume

/-! # Identifying the outside scale of special transports -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic TraceDensity

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Independence of the ambient class order suffices to identify any two
connected normalizations already given. -/
theorem IsConnectedTamagawa.eq_of_order (ho : ∀ h : IsConnectedReductive G,
    letI := h.smooth
    letI := h.isAffineHom
    ∀ R S : TorusResolution (𝟙 G), Nat.card R.AmbientClassH1 = Nat.card S.AmbientClassH1)
    {m n : AdelicMeasure G} (hm : IsConnectedTamagawa m) (hn : IsConnectedTamagawa n) : m = n := by
  obtain ⟨hG, t, ht, h⟩ := hm
  obtain ⟨_, t', ht', h'⟩ := hn
  have := hG.isAffineHom
  have := hG.smooth
  obtain ⟨R, hR⟩ := h
  obtain ⟨S, hS⟩ := h'
  have he : t = t' := by rw [hR, hS, ho hG R S]
  exact (connected_existsUnique_isCovolume hG ht.2.1).unique ht (he.symm ▸ ht')

namespace Enlargement.Inner

variable {θ : G ≅ G} {L : QuasiSplitChart F} {q : Geom L.group}
  {M : StableModel L q} {R : TorusResolution M.i} {P : Enlargement M R}
  {D : TwistedInnerForm θ L} {Y : P.Inner D} {x : WidePoints P.H}

/-- The box measures on the model subgroup, with the global measure
pushed forward from the rational group and the given one-place measures. -/
theorem model_boxMeasures (P : Enlargement M R) {di : AdelicMeasure P.I}
    (hi : IsConnectedTamagawa di) (dn : ∀ p, Measure (atOnly (adelicImage P.i) p))
    (hdn : ∀ p, (dn p).IsHaarMeasure) :
    ∃ n : Measure (adelicImage P.i),
      n.map Subtype.val = di.map (AdelicGroupPoints.map F P.I P.H P.i) ∧
      Nonempty (BoxMeasures n dn) := by
  have := P.reductive.isAffineHom
  have := P.connected.isAffineHom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have : IsAffine P.I.X.left := isAffine_of_isAffineHom P.I.X.hom
  have := P.reductive.smooth
  have : IsClosedImmersion P.i.hom.hom.left := P.closedI
  have he := AdelicGroupPoints.isClosedEmbedding_map F P.I P.H P.i
  let j : AdelicGroupPoints F P.I ≃ₜ* adelicImage P.i :=
    AdelicGroupPoints.rangeEquiv F P.i he.isEmbedding
  obtain ⟨_, _, hdi, _⟩ := hi
  have := hdi.1
  refine ⟨di.map j, ?_,
    (adelicImage_isPlacewise P.i P.closedI).boxMeasures he.isClosed_range (di.map j) dn⟩
  have hj : Measurable (⇑j) := j.continuous.measurable
  rw [Measure.map_map measurable_subtype_coe hj]
  rfl

theorem IsTransport.test {m : Measure (Y.stabilizer x)} (hm : Y.IsTransport x m) :
    ∃ (di : AdelicMeasure P.I) (t : Y.TransportTest x),
      IsConnectedTamagawa di ∧ t.HasLimit m di t.factor := by
  obtain ⟨_, _, di, k, ρ, τ, s, e, U, V, a, hi, hρτ, he, h, _, ht⟩ := hm
  exact ⟨di, ⟨k, ρ, τ, s, e, U, V, a, hρτ, he, h⟩, hi, ht⟩

/-- The comparison with fixed one-place model measures gives equality of
the outside factors for any supplied special transport test. -/
theorem TransportTest.unitScale_of_match (t : Y.TransportTest x) {m : Measure (Y.stabilizer x)}
    {di : AdelicMeasure P.I} {n : Measure (adelicImage P.i)}
    {dm : ∀ p, Measure (atOnly (Y.stabilizer x) p)}
    {dn : ∀ p, Measure (atOnly (adelicImage P.i) p)}
    (b : BoxMeasures m dm) (d : BoxMeasures n dn)
    (hn : n.map Subtype.val = di.map (AdelicGroupPoints.map F P.I P.H P.i))
    (ht : t.HasLimit m di t.factor)
    (h : ∀ {k : ℕ} {ρ : MatrixRepresentation Y.B (Fin k)} {τ : MatrixRepresentation P.H (Fin k)},
      Y.Matched ρ τ → ∀ p, SliceMatch p (dm p) (dn p) ρ τ) : b.UnitScale d := by
  have := b.slice_haar
  have := d.slice_haar
  let c := LocalNormalization.ofCompare (Y := Y) (x := x) dm dn
    (fun hm p => (h hm p).1) (fun hm p => (h hm p).2)
  exact t.unitScale c b d hn ht

/-- Compare through the common model. The lifts can have different tests,
exceptional sets and matched representations. -/
theorem IsTransport.scales_of_match
    (ho : ∀ h : IsConnectedReductive P.I,
      letI := h.smooth
      letI := h.isAffineHom
      ∀ R S : TorusResolution (𝟙 P.I), Nat.card R.AmbientClassH1 = Nat.card S.AmbientClassH1)
    {y : WidePoints P.H} {m : Measure (Y.stabilizer x)} {m' : Measure (Y.stabilizer y)}
    (hm : Y.IsTransport x m) (hm' : Y.IsTransport y m')
    {dm : ∀ p, Measure (atOnly (Y.stabilizer x) p)}
    {dm' : ∀ p, Measure (atOnly (Y.stabilizer y) p)}
    (b : BoxMeasures m dm) (b' : BoxMeasures m' dm')
    (dn : ∀ p, Measure (atOnly (adelicImage P.i) p)) (hdn : ∀ p, (dn p).IsHaarMeasure)
    (h : ∀ {k : ℕ} {ρ : MatrixRepresentation Y.B (Fin k)} {τ : MatrixRepresentation P.H (Fin k)},
      Y.Matched ρ τ → ∀ p, SliceMatch p (dm p) (dn p) ρ τ)
    (h' : ∀ {k : ℕ} {ρ : MatrixRepresentation Y.B (Fin k)} {τ : MatrixRepresentation P.H (Fin k)},
      Y.Matched ρ τ → ∀ p, SliceMatch p (dm' p) (dn p) ρ τ)
    {s : Finset (Place F)} {e : OutsideEquiv (Y.stabilizer x) (Y.stabilizer y) s}
    (he : e.PreservesSlices dm dm') : b.Scales b' e.equiv 1 := by
  have := Y.reductive.isAffineHom
  have := P.reductive.isAffineHom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have := Y.reductive.smooth
  have := P.reductive.smooth
  obtain ⟨di, t, hi, ht⟩ := hm.test
  obtain ⟨di', t', hi', ht'⟩ := hm'.test
  obtain rfl := hi.eq_of_order ho hi'
  obtain ⟨n, hn, ⟨d⟩⟩ := model_boxMeasures P hi dn hdn
  exact (t.unitScale_of_match b d hn ht h).common_target (t'.unitScale_of_match b' d hn ht' h') he

end Enlargement.Inner
end Langlands.Stabilization.TwistedElliptic
