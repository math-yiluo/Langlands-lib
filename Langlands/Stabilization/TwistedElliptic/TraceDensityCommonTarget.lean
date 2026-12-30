import Langlands.Stabilization.TwistedElliptic.InnerTransportLocal

/-! # Comparing outside measures through a common target -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Global

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {F : Type u} [Field F] [NumberField F]
  {H J K : GroupScheme (Spec (CommRingCat.of F))}
  {S : Subgroup (AdelicGroupPoints F H)} {T : Subgroup (AdelicGroupPoints F J)}
  {R : Subgroup (AdelicGroupPoints F K)} {s : Finset (Place F)}
  {m : Measure S} {n : Measure T} {l : Measure R}
  {dm : ∀ p, Measure (atOnly S p)} {dn : ∀ p, Measure (atOnly T p)}
  {dl : ∀ p, Measure (atOnly R p)}

namespace OutsideEquiv

/-- Compose comparisons that are defined off the same finite set. -/
def trans (e : OutsideEquiv S T s) (f : OutsideEquiv T R s) : OutsideEquiv S R s where
  equiv := e.equiv.trans f.equiv
  support x p := (f.support _ p).trans (e.support x p)

private theorem restrict_comp {X Y Z : Type*} [Group X] [Group Y] [Group Z]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A U : Subgroup X} {B V : Subgroup Y} {C W : Subgroup Z}
    (a : A ≤ U) (b : B ≤ V) (e : U ≃ₜ* V) (f : V ≃ₜ* W)
    (i : A ≃ₜ* B) (j : B ≃ₜ* C) (k : A ≃ₜ* C)
    (hi : ∀ x, (i x).val = (e (Subgroup.inclusion a x)).val)
    (hj : ∀ y, (j y).val = (f (Subgroup.inclusion b y)).val)
    (hk : ∀ x, (k x).val = ((e.trans f) (Subgroup.inclusion a x)).val) :
    k = i.trans j := by
  ext x : 1
  apply Subtype.ext
  rw [hk, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.trans_apply, hj]
  exact congrArg (fun y => (f y).val) (Subtype.ext (hi x).symm)

theorem trans_single (e : OutsideEquiv S T s) (f : OutsideEquiv T R s)
    {p : Place F} (hp : p ∉ s) :
    (e.trans f).single hp = (e.single hp).trans (f.single hp) :=
  restrict_comp (atOnly_le_outside hp) (atOnly_le_outside hp) e.equiv f.equiv
    (e.single hp) (f.single hp) ((e.trans f).single hp)
    (e.single_val hp) (f.single_val hp) ((e.trans f).single_val hp)

theorem PreservesSlices.trans {e : OutsideEquiv S T s} {f : OutsideEquiv T R s}
    (he : e.PreservesSlices dm dn) (hf : f.PreservesSlices dn dl) :
    (e.trans f).PreservesSlices dm dl := by
  intro p hp A
  rw [he p hp A, hf p hp (e.single hp '' A), trans_single, Set.image_image]
  rfl

end OutsideEquiv

namespace BoxMeasures

/-- There is an outside comparison with the prescribed slice masses and
with equality of the remaining Haar factors. -/
def UnitScale (b : BoxMeasures m dm) (d : BoxMeasures n dn) : Prop :=
  ∃ (s : Finset (Place F)) (e : OutsideEquiv S T s),
    e.PreservesSlices dm dn ∧ b.Scales d e.equiv 1

variable [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine K.X.left]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom] [LocallyOfFiniteType K.X.hom]
  {b : BoxMeasures m dm} {d : BoxMeasures n dn} {a : BoxMeasures l dl}

theorem UnitScale.scales (h : b.UnitScale d) {e : OutsideEquiv S T s}
    (he : e.PreservesSlices dm dn) : b.Scales d e.equiv 1 := by
  obtain ⟨_, f, hf, h₁⟩ := h
  obtain ⟨c, _, hc⟩ := b.exists_scales d e.equiv
  rwa [h₁.unique hf hc he]

/-- When two systems agree with the same reference, every comparison
between them preserving the slice masses identifies the outside measures. -/
theorem UnitScale.common_target (h : b.UnitScale a) (k : d.UnitScale a)
    {e : OutsideEquiv S T s} (he : e.PreservesSlices dm dn) : b.Scales d e.equiv 1 := by
  classical
  obtain ⟨c, _, hc⟩ := b.exists_scales d e.equiv
  obtain ⟨t, f, hf, hk⟩ := k
  have hs : s ⊆ s ∪ t := Finset.subset_union_left
  have ht : t ⊆ s ∪ t := Finset.subset_union_right
  have h₁ := hc.restrict he hs
  have h₂ := hk.restrict hf ht
  have h₃ := h.scales ((he.restrict hs).trans (hf.restrict ht))
  have h₄ : b.Scales a ((e.restrict hs).trans (f.restrict ht)).equiv c := by
    intro A
    rw [h₁ A, h₂ _, one_mul, Set.image_image]
    rfl
  have hpres := (he.restrict hs).trans (hf.restrict ht)
  rwa [h₃.unique hpres h₄ hpres]

end BoxMeasures
end Langlands.Stabilization.TwistedElliptic.TraceDensity

namespace Langlands.Stabilization.TwistedElliptic.Enlargement.Inner

open GroupScheme Global Adelic TraceDensity

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L} {Y : P.Inner D} {x : WidePoints P.H}

/-- A single normalized transport test determines the outside scale. -/
theorem TransportTest.unitScale (t : Y.TransportTest x) (d : Y.LocalNormalization x)
    {m : Measure (Y.stabilizer x)} {di : AdelicMeasure P.I} {n : Measure (adelicImage P.i)}
    (b : BoxMeasures m d.source) (a : BoxMeasures n d.target)
    (hn : n.map Subtype.val = di.map (AdelicGroupPoints.map F P.I P.H P.i))
    (ht : t.HasLimit m di t.factor) : b.UnitScale a := by
  have := P.reductive.isAffineHom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have := P.reductive.smooth
  have := Y.reductive.isAffineHom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have := Y.reductive.smooth
  obtain ⟨c, _, hc⟩ := b.exists_scales a t.away.comparison.equiv
  obtain ⟨C, hk, hC⟩ := t.compact_nhds b.closed
  have h := hc.tendsto_box_ratio hk hC t.U t.V t.a
    (fun p hp r => ((t.ratios p hp).subsets r).1) (fun p hp r => ((t.ratios p hp).subsets r).2)
    (fun p hp => d.compare t.matched p _ _ _ (t.ratios p hp))
  rw [hn] at h
  have hlim : Tendsto (t.quotient m di C) (𝓝[>] 0) (𝓝 (c * t.factor)) := h
  have heq : c = 1 := mul_right_cancel₀ t.factor_pos.ne'
    ((tendsto_nhds_unique hlim (ht C hk hC)).trans (one_mul t.factor).symm)
  exact ⟨t.s, t.away.comparison, d.preserve t.away, heq ▸ hc⟩

end Langlands.Stabilization.TwistedElliptic.Enlargement.Inner
