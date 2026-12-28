import Langlands.Stabilization.TwistedElliptic.TraceDensityScalar
import Langlands.Stabilization.TwistedElliptic.InnerStabilizerLocal
import Langlands.Stabilization.TwistedElliptic.InnerMatchedProof
import Langlands.Global.AdelicParabolicModulus

/-! # Local hypotheses for special transport -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic TraceDensity GeometricTransport

universe u v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace TraceDensity

theorem LocalRatio.subsets {B C : Type v} [Group B] [TopologicalSpace B]
    [Group C] [TopologicalSpace C] {K : Type u} [NontriviallyNormedField K] {n : ℕ}
    {S : Subgroup B} {T : Subgroup C} {M : B → Matrix (Fin n) (Fin n) K}
    {N : C → Matrix (Fin n) (Fin n) K} {mult U V a}
    (h : LocalRatio S T M N mult U V a) (r : ℝ) : U r ⊆ S ∧ V r ⊆ T := by
  obtain ⟨_, c, d, _, _, rfl, rfl, _⟩ := h
  constructor
  · rintro _ ⟨x, _, _, (rfl : _ = (1 : B)), rfl⟩
    rw [mul_one]
    exact (c.param x).property
  · rintro _ ⟨x, _, _, (rfl : _ = (1 : C)), rfl⟩
    rw [mul_one]
    exact (d.param x).property

variable {F : Type u} [Field F] [NumberField F]
  {H J : GroupScheme (Spec (CommRingCat.of F))}
  {S : Subgroup (AdelicGroupPoints F H)} {T : Subgroup (AdelicGroupPoints F J)}

theorem RatioAt.subsets {n : ℕ} {ρ : MatrixRepresentation H (Fin n)}
    {τ : MatrixRepresentation J (Fin n)} {U V a p} (h : RatioAt S T ρ τ U V a p) (r : ℝ) :
    U r ⊆ atOnly S p ∧ V r ⊆ atOnly T p := by
  cases p with
  | inl w =>
    let : NontriviallyNormedField w.Completion :=
      Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
    exact LocalRatio.subsets h r
  | inr v =>
    let : NontriviallyNormedField (FiniteCompletion F v) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
    exact LocalRatio.subsets h r

private theorem trivial_iff [IsAffine H.X.left] (p : Place F) (g : AdelicGroupPoints F H) :
    AdelicGroupPoints.atPlace F H p g = 1 ↔ extend H g ∈ GeometricTransport.away H {p} := by
  have h := (mem_outside (⊤ : Subgroup (AdelicGroupPoints F H)) {p} g).symm.trans
    (mem_outside_iff _ _ _)
  simpa using h

end TraceDensity

namespace Enlargement.Inner

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L} {Y : P.Inner D} {x : WidePoints P.H}
  {s : Finset (Place F)} {e : outside (Y.stabilizer x) s ≃ₜ outside (adelicImage P.i) s}

/-- The geometric formula forces multiplicativity and equality of supports. -/
def OutsideMap.comparison (h : Y.OutsideMap x s e) :
    OutsideEquiv (Y.stabilizer x) (adelicImage P.i) s where
  equiv :=
    { toHomeomorph := e
      map_mul' := by
        have := P.reductive.isAffineHom
        have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
        obtain ⟨y, hy⟩ := h
        change ∀ g, extend P.H (e g).val = conjugate Y.e (wideMap P.i y * x) (extend Y.B g.val) at hy
        intro g k
        change e (g * k) = e g * e k
        apply Subtype.ext
        apply extend_inj P.H
        rw [hy (g * k), Subgroup.coe_mul, Subgroup.coe_mul, map_mul (extend P.H), hy g, hy k,
          map_mul (extend Y.B), map_mul] }
  support := by
    have := P.reductive.isAffineHom
    have := Y.reductive.isAffineHom
    have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
    have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
    obtain ⟨y, hy⟩ := h
    intro g p
    change AdelicGroupPoints.atPlace F P.H p (e g).val = 1 ↔ _
    change ∀ g, extend P.H (e g).val = conjugate Y.e (wideMap P.i y * x) (extend Y.B g.val) at hy
    rw [trivial_iff, trivial_iff, hy, conjugate_mem_away]

/-- Paired one-place Haar measures giving the trace ratios and transported
by the one-place restrictions of all allowed outside maps. -/
structure LocalNormalization (Y : P.Inner D) (x : WidePoints P.H) where
  source : ∀ p, Measure (atOnly (Y.stabilizer x) p)
  target : ∀ p, Measure (atOnly (adelicImage P.i) p)
  source_haar : ∀ p, (source p).IsHaarMeasure
  target_haar : ∀ p, (target p).IsHaarMeasure
  compare : ∀ {n : ℕ} {ρ : MatrixRepresentation Y.B (Fin n)} {τ : MatrixRepresentation P.H (Fin n)},
    Y.Matched ρ τ → ∀ (p : Place F) (U V a),
      RatioAt (Y.stabilizer x) (adelicImage P.i) ρ τ U V a p →
      Tendsto (fun r => sliceMass source p (U r) / sliceMass target p (V r)) (𝓝[>] 0) (𝓝 a)
  preserve : ∀ {s : Finset (Place F)} {e : outside (Y.stabilizer x) s ≃ₜ outside (adelicImage P.i) s}
    (h : Y.OutsideMap x s e), h.comparison.PreservesSlices source target

theorem LocalNormalization.limits (b : Y.LocalNormalization x)
    (m : Measure (Y.stabilizer x)) (di : AdelicMeasure P.I) [m.IsHaarMeasure] [di.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ t : Y.TransportTest x, t.HasLimit m di (c * t.factor) := by
  have := Y.reductive.isAffineHom
  have := P.reductive.isAffineHom
  have := P.connected.isAffineHom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have : IsAffine P.I.X.left := isAffine_of_isAffineHom P.I.X.hom
  have := Y.reductive.smooth
  have := P.reductive.smooth
  have : IsClosedImmersion P.i.hom.hom.left := P.closedI
  have he := AdelicGroupPoints.isClosedEmbedding_map F P.I P.H P.i
  let j : AdelicGroupPoints F P.I ≃ₜ* adelicImage P.i :=
    AdelicGroupPoints.rangeEquiv F P.i he.isEmbedding
  have hmap : (di.map j).map Subtype.val = di.map (AdelicGroupPoints.map F P.I P.H P.i) := by
    have hj : Measurable j := j.continuous.measurable
    rw [Measure.map_map measurable_subtype_coe hj]
    rfl
  have := b.source_haar
  have := b.target_haar
  obtain ⟨b₁⟩ := (Y.stabilizer_isPlacewise x).boxMeasures (innerStabilizerClosed D P Y x) m b.source
  obtain ⟨b₂⟩ := (adelicImage_isPlacewise P.i P.closedI).boxMeasures he.isClosed_range (di.map j) b.target
  obtain ⟨c, hc, h⟩ := b₁.exists_common_scalar b₂
  refine ⟨c, hc, fun t C hC hc' => ?_⟩
  have hlim := (h t.s t.away.comparison (b.preserve t.away)).tendsto_box_ratio hC hc' t.U t.V t.a
    (fun p hp r => ((t.ratios p hp).subsets r).1) (fun p hp r => ((t.ratios p hp).subsets r).2)
    (fun p hp => b.compare t.matched p _ _ _ (t.ratios p hp))
  rw [hmap] at hlim
  exact hlim

/-- Construct a test from an outside correction and local charts. -/
theorem transportTest_of_local (Y : P.Inner D) (x : WidePoints P.H)
    (hz : ∃ (s : Finset (Place F)) (y : WidePoints P.I), P.CentralAway D (wideMap P.i y * x) s)
    (hc : ∀ {n : ℕ} {ρ : MatrixRepresentation Y.B (Fin n)} {τ : MatrixRepresentation P.H (Fin n)},
      Y.Matched ρ τ → ∀ p : Place F, ∃ U V a,
        RatioAt (Y.stabilizer x) (adelicImage P.i) ρ τ U V a p) : Nonempty (Y.TransportTest x) := by
  obtain ⟨s, y, hy⟩ := hz
  obtain ⟨e, he⟩ := Y.exists_outsideMap_of_centralAway x y hy
  obtain ⟨n, ρ, τ, h⟩ := innerMatched D P Y
  choose U V a hA using hc h
  exact ⟨⟨n, ρ, τ, s, e, U, V, a, h, he, fun p _ => hA p⟩⟩

end Enlargement.Inner
end Langlands.Stabilization.TwistedElliptic
