import Langlands.Stabilization.TwistedElliptic.ProjectionChartSlice
import Langlands.Stabilization.TwistedElliptic.SpecialProjectionSlices
import Langlands.Stabilization.TwistedElliptic.TraceDensityKernelBlock
import Langlands.Stabilization.TwistedElliptic.InnerLocalCharts

/-! # Compatible product charts give the local slices of a special projection -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic AdelicGroupPoints Centralizer TraceDensity

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {F : Type u} [Field F] [NumberField F]
  {B H : GroupScheme (Spec (CommRingCat.of F))}
  {L₀ : CommGroupScheme (Spec (CommRingCat.of F))}

theorem TraceDensity.atOnly_injective [IsAffine H.X.left]
    (S : Subgroup (AdelicGroupPoints F H)) (p : Place F) :
    Function.Injective fun g : atOnly S p => atPlace F H p g.val := by
  intro x y h
  apply Subtype.ext
  apply ext_atPlace F H
  intro q
  by_cases hq : q = p
  · exact hq.symm ▸ h
  · exact (((mem_atOnly _ _ _).mp x.property).2 q hq).trans
      (((mem_atOnly _ _ _).mp y.property).2 q hq).symm

omit [NumberField F] in
theorem TraceDensity.closed_injective {i : B ⟶ H} (hi : IsClosedSubgroup i)
    (A : CommAlgCat.{u} (CommRingCat.of F)) : Function.Injective (B.affinePointsTarget i A) := by
  have : Mono i.hom.hom := hi.mono_overHom
  exact fun _ _ h => (cancel_mono i.hom.hom).mp h

omit [NumberField F] in
theorem CentralSequence.points_exact {k : L₀.toGrp ⟶ B} {π : B ⟶ H}
    (h : CentralSequence k π) (A : CommAlgCat.{u} (CommRingCat.of F)) :
    (GroupScheme.affinePointsTarget L₀.toGrp k A).range = (B.affinePointsTarget π A).ker := by
  ext x
  change x ∈ (SubgroupFunctor.range k).carrier _ ↔ _
  rw [← h.2.2.2.2.2, mem_range_kernelι_iff]
  rfl

omit [NumberField F] in
theorem CentralSequence.points_kernel {k : L₀.toGrp ⟶ B} {π : B ⟶ H}
    (h : CentralSequence k π) (A : CommAlgCat.{u} (CommRingCat.of F)) (t : GroupScheme.affinePoints L₀.toGrp A) :
    B.affinePointsTarget π A (GroupScheme.affinePointsTarget L₀.toGrp k A t) = 1 := by
  apply MonoidHom.mem_ker.mp
  rw [← h.points_exact]
  exact ⟨t, rfl⟩

theorem TraceDensity.RelatedBy.gram_det_ne_zero {V E : Type*} [Field V] [CommRing E]
    [Algebra V E] [Nontrivial E] {n d : ℕ} {T : Matrix (Fin d) (Fin d) E}
    {X Y : Fin d → Matrix (Fin n) (Fin n) V}
    (h : RelatedBy T X Y) (ht : IsUnit T.det) (hy : (gramOf Y).det ≠ 0) :
    (gramOf X).det ≠ 0 := by
  have hm := (ht.pow 2).mul ((isUnit_iff_ne_zero.mpr hy).map (algebraMap V E))
  rw [← h.det] at hm
  intro hx
  exact hm.ne_zero (by rw [hx, map_zero])

/-- The Gram determinant in the chart's normed field structure is nonzero. -/
abbrev TraceDensity.Chart.RegularGram {K B : Type*} [NontriviallyNormedField K]
    [TopologicalSpace B] [Group B] {n d : ℕ} {S : Subgroup B}
    {M : B → Matrix (Fin n) (Fin n) K} (c : Chart S M d) : Prop :=
  c.gram.det ≠ 0

/-- A parameter map is an open embedding on a ball about zero. -/
abbrev TraceDensity.OpenOnBall {K B : Type*} [NontriviallyNormedField K]
    [TopologicalSpace B] {k : ℕ} (u : (Fin k → K) → B) : Prop :=
  ∃ s : ℝ, 0 < s ∧ IsOpenEmbedding (fun v : Metric.ball (0 : Fin k → K) s => u v.val)

namespace Enlargement.InnerProjection.Comparison

variable {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q r y : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {N : StableModel L r} {S : TorusResolution N.i}
  {D : TwistedInnerForm θ L} {P : Enlargement M R} {Q : Enlargement N S}
  {Y : P.Inner D} {Z : Q.Inner D} {x : WidePoints P.H} {z : WidePoints Q.H}
  {f : InnerProjection Y Z} {c : f.Comparison y} {n m : ℕ}

attribute [local instance] chartNorm

/-- Coordinates for the two projections with one kernel chart and compatible
changes of tangent basis on the total and quotient spaces. -/
structure ProjectionCharts (c : f.Comparison y) (x : WidePoints P.H) (z : WidePoints Q.H)
    (ρ : MatrixRepresentation Y.B (Fin n)) (τ : MatrixRepresentation P.H (Fin n))
    (ρ' : MatrixRepresentation Z.B (Fin m)) (τ' : MatrixRepresentation Q.H (Fin m))
    (p : Place F) where
  k : ℕ
  d : ℕ
  kernel : (Fin k → placeCompletion F p) → PlaceGroupPoints F c.K.toGrp p
  origin : kernel 0 = 1
  regular : OpenOnBall kernel
  lift : (Fin d → placeCompletion F p) → PlaceGroupPoints F Y.B p
  sectionI : (Fin d → placeCompletion F p) → PlaceGroupPoints F P.I p
  total : Chart (atOnly (Y.stabilizer x) p) (chartMatrix ρ p) (k + d)
  stable : Chart (atOnly (adelicImage P.i) p) (chartMatrix τ p) (k + d)
  quotient : Chart (atOnly (Z.stabilizer z) p) (chartMatrix ρ' p) d
  reference : Chart (atOnly (adelicImage Q.i) p) (chartMatrix τ' p) d
  image : Chart (atOnly (adelicImage c.j) p) (chartMatrix τ' p) d
  total_eq : ∀ v, atPlace F Y.B p (total.param v).val =
    GroupScheme.affinePointsTarget c.K.toGrp c.k (placeCompletion F p)
      (kernel (splitParameters _ k d v).1) * lift (splitParameters _ k d v).2
  stable_eq : ∀ v, atPlace F P.H p (stable.param v).val =
    P.I.affinePointsTarget P.i (placeCompletion F p)
      (GroupScheme.affinePointsTarget c.K.toGrp c.l (placeCompletion F p)
        (kernel (splitParameters _ k d v).1) * sectionI (splitParameters _ k d v).2)
  quotient_eq : ∀ v, atPlace F Z.B p (quotient.param v).val =
    Y.B.affinePointsTarget f.hom (placeCompletion F p) (lift v)
  image_eq : ∀ v, atPlace F Q.H p (image.param v).val =
    c.J.affinePointsTarget c.j (placeCompletion F p)
      (P.I.affinePointsTarget c.π (placeCompletion F p) (sectionI v))
  stable_det : stable.RegularGram
  reference_det : reference.RegularGram
  image_det : image.RegularGram
  changeBasis : ∃ (E : Type u) (_ : CommRing E) (_ : Algebra (placeCompletion F p) E)
    (_ : Nontrivial E) (A : Matrix (Fin k) (Fin d) E) (T : Matrix (Fin d) (Fin d) E),
    IsUnit T.det ∧ RelatedBy (kernelBlock A T) total.tangent stable.tangent ∧
      RelatedBy T quotient.tangent image.tangent

variable {ρ : MatrixRepresentation Y.B (Fin n)} {τ : MatrixRepresentation P.H (Fin n)}
  {ρ' : MatrixRepresentation Z.B (Fin m)} {τ' : MatrixRepresentation Q.H (Fin m)}
  {p : Place F}

/-- The density of the reference chart cancels between the quotient
comparison and the rational image comparison. -/
theorem ProjectionCharts.slices (t : c.ProjectionCharts x z ρ τ ρ' τ' p) :
    Nonempty (c.LocalSlices x z ρ τ ρ' τ' p) := by
  obtain ⟨E, _, _, _, A, T, hT, h₁, h₂⟩ := t.changeBasis
  have ht : t.total.RegularGram := h₁.gram_det_ne_zero
    (by rw [det_kernelBlock]; exact hT) t.stable_det
  have hq : t.quotient.RegularGram := h₂.gram_det_ne_zero hT t.image_det
  let l := chartPower p
  have href := t.reference.density_pos l t.reference_det
  have hpos := div_pos (t.quotient.density_pos l hq) href
  refine ⟨t.total.tube {1}, t.stable.tube {1}, t.quotient.tube {1}, t.reference.tube {1},
    t.image.tube {1}, (fun r => t.kernel '' Metric.ball 0 r),
    t.total.density l / t.stable.density l, t.quotient.density l / t.reference.density l,
    ratioAt_iff.mpr ⟨_, t.total, t.stable, ht, t.stable_det, rfl, rfl, rfl⟩,
    ratioAt_iff.mpr ⟨_, t.quotient, t.reference, hq, t.reference_det, rfl, rfl, rfl⟩,
    ratioAt_iff.mpr ⟨_, t.reference, t.image, t.reference_det, t.image_det, rfl, rfl, ?_⟩, ?_⟩
  · exact (div_eq_iff hpos.ne').mpr ((Chart.factor_of_kernelBlock h₁ h₂ t.stable_det
      t.image_det l _ href).trans (mul_comm _ _))
  · have := c.torus.isConnectedReductive_of_fieldSplitting.isAffineHom
    have : IsAffine c.K.toGrp.X.left := isAffine_of_isAffineHom c.K.toGrp.X.hom
    have := Z.reductive.isAffineHom
    have : IsAffine Z.B.X.left := isAffine_of_isAffineHom Z.B.X.hom
    have := Q.reductive.isAffineHom
    have : IsAffine Q.H.X.left := isAffine_of_isAffineHom Q.H.X.hom
    have : ProperSpace (placeCompletion F p) := (chartField_at p).1
    obtain ⟨s, hs, he⟩ := t.regular
    have hK := kernel_ball_eventually hs t.origin he
    have hI := hasSlice_tubes t.total t.quotient (atPlace F Y.B p) (atPlace F Z.B p)
      id id _ _ t.kernel t.lift Function.injective_id Function.injective_id
      (atOnly_injective _ p) (closed_injective c.ambient.1 _) (c.ambient.points_kernel _)
      t.total_eq t.quotient_eq
    have hR := hasSlice_tubes t.stable t.image (atPlace F P.H p) (atPlace F Q.H p)
      _ _ _ _ t.kernel t.sectionI (closed_injective P.closedI _) (closed_injective c.closed _)
      (atOnly_injective _ p) (closed_injective c.stable.1 _) (c.stable.points_kernel _)
      t.stable_eq t.image_eq
    filter_upwards [hK, hI, hR] with r hr hi hrat
    exact ⟨hr.1, hr.2, hi, hrat⟩

end Enlargement.InnerProjection.Comparison
end Langlands.Stabilization.TwistedElliptic
