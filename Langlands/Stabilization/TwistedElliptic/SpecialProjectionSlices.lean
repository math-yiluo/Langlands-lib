import Langlands.Stabilization.TwistedElliptic.SpecialRationalBox
import Langlands.Stabilization.TwistedElliptic.ProjectionBoxAssembly
import Langlands.Stabilization.TwistedElliptic.ProjectionBoxMeasurable
import Langlands.Stabilization.TwistedElliptic.ProjectionOutsideSlice
import Langlands.Stabilization.TwistedElliptic.InnerTransportLocal

/-! # Local and outside slices for the two special projections -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic AdelicGroupPoints Centralizer TraceDensity

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q r y : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {N : StableModel L r} {S : TorusResolution N.i}
  {D : TwistedInnerForm θ L} {P : Enlargement M R} {Q : Enlargement N S}
  {Y : P.Inner D} {Z : Q.Inner D} {x : WidePoints P.H} {z : WidePoints Q.H}
  {f : Enlargement.InnerProjection Y Z} {c : f.Comparison y}

namespace Enlargement.InnerProjection.Comparison

/-- The two outside slices use the same part of the kernel. -/
structure OutsideSlices (c : f.Comparison y) (x : WidePoints P.H) (z : WidePoints Q.H) where
  s : Finset (Place F)
  e : outside (Y.stabilizer x) s ≃ₜ outside (adelicImage P.i) s
  e' : outside (Z.stabilizer z) s ≃ₜ outside (adelicImage Q.i) s
  j : OutsideEquiv (adelicImage Q.i) (adelicImage c.j) s
  away : Y.OutsideMap x s e
  away' : Z.OutsideMap z s e'
  conjugate : j.ByConjugation
  C : Set (outside (Y.stabilizer x) s)
  E : Set (outside (Z.stabilizer z) s)
  A : Set (awayKernel F c.K.toGrp s)
  compactC : IsCompact C
  compactE : IsCompact E
  compactA : IsCompact A
  nhdsC : C ∈ 𝓝 1
  nhdsE : E ∈ 𝓝 1
  nhdsA : A ∈ 𝓝 1
  inner : HasSlice (awayKernelMap F s c.k) (awayKernelMap F s f.hom)
    (awaySet C) (awaySet E) A
  rational : HasSlice (awayKernelMap F s c.l) (awayKernelMap F s c.π)
    (awayKernelMap F s P.i ⁻¹' awaySet (e '' C))
    (awayKernelMap F s c.j ⁻¹' awaySet (j.equiv '' (e' '' E))) A

/-- Three chart comparisons and two compatible projection slices at one place. -/
structure LocalSlices (c : f.Comparison y) (x : WidePoints P.H) (z : WidePoints Q.H)
    {n m : ℕ} (ρ : MatrixRepresentation Y.B (Fin n)) (τ : MatrixRepresentation P.H (Fin n))
    (ρ' : MatrixRepresentation Z.B (Fin m)) (τ' : MatrixRepresentation Q.H (Fin m))
    (p : Place F) where
  U : ℝ → Set (AdelicGroupPoints F Y.B)
  V : ℝ → Set (AdelicGroupPoints F P.H)
  U' : ℝ → Set (AdelicGroupPoints F Z.B)
  V' : ℝ → Set (AdelicGroupPoints F Q.H)
  J : ℝ → Set (AdelicGroupPoints F Q.H)
  W : ℝ → Set (PlaceGroupPoints F c.K.toGrp p)
  a : ℝ
  b : ℝ
  source : RatioAt (Y.stabilizer x) (adelicImage P.i) ρ τ U V a p
  target : RatioAt (Z.stabilizer z) (adelicImage Q.i) ρ' τ' U' V' b p
  image : RatioAt (adelicImage Q.i) (adelicImage c.j) τ' τ' V' J (a / b) p
  slices : ∀ᶠ r in 𝓝[>] (0 : ℝ),
    IsCompact (closure (W r)) ∧ W r ∈ 𝓝 1 ∧
    HasSlice (GroupScheme.affinePointsTarget c.K.toGrp c.k (placeCompletion F p))
      (Y.B.affinePointsTarget f.hom (placeCompletion F p))
      (atPlace F Y.B p '' U r) (atPlace F Z.B p '' U' r) (W r) ∧
    HasSlice (GroupScheme.affinePointsTarget c.K.toGrp c.l (placeCompletion F p))
      (P.I.affinePointsTarget c.π (placeCompletion F p))
      (P.I.affinePointsTarget P.i (placeCompletion F p) ⁻¹' (atPlace F P.H p '' V r))
      (c.J.affinePointsTarget c.j (placeCompletion F p) ⁻¹' (atPlace F Q.H p '' J r)) (W r)

variable {n m : ℕ} {ρ : MatrixRepresentation Y.B (Fin n)} {τ : MatrixRepresentation P.H (Fin n)}
  {ρ' : MatrixRepresentation Z.B (Fin m)} {τ' : MatrixRepresentation Q.H (Fin m)}

/-- Assemble product boxes for both projections using a single rectangle in the torus. -/
theorem productBoxes_of_slices (o : c.OutsideSlices x z) (h : Y.Matched ρ τ)
    (h' : Z.Matched ρ' τ') (l : ∀ p, c.LocalSlices x z ρ τ ρ' τ' p) :
    Nonempty (c.ProductBoxes x z) := by
  let t : Y.TransportTest x := ⟨n, ρ, τ, o.s, o.e, fun p => (l p).U, fun p => (l p).V,
    fun p => (l p).a, h, o.away, fun p _ => (l p).source⟩
  let v : Z.TransportTest z := ⟨m, ρ', τ', o.s, o.e', fun p => (l p).U', fun p => (l p).V',
    fun p => (l p).b, h', o.away', fun p _ => (l p).target⟩
  let u : ImageTest c v := ⟨o.j, o.conjugate, fun p => (l p).J,
    fun p => (l p).a / (l p).b, fun p _ => (l p).image⟩
  have := c.torus.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffine c.K.toGrp.X.left := isAffine_of_isAffineHom c.K.toGrp.X.hom
  let W := fun r => kernelRectangle o.A (fun i : o.s => (l i).W r)
  refine ⟨⟨t, v, u, Finset.prod_div_distrib t.a v.a, o.C, o.E, o.compactC, o.compactE,
    o.nhdsC, o.nhdsE, W, ?_⟩⟩
  have := P.connected.isAffineHom
  have : IsAffine P.I.X.left := isAffine_of_isAffineHom P.I.X.hom
  have := P.reductive.isAffineHom
  have := Q.reductive.isAffineHom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have : IsAffine Q.H.X.left := isAffine_of_isAffineHom Q.H.X.hom
  have := Y.reductive.isAffineHom
  have := Z.reductive.isAffineHom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have : IsAffine Z.B.X.left := isAffine_of_isAffineHom Z.B.X.hom
  have := c.reductive.isAffineHom
  have : IsAffine c.J.X.left := isAffine_of_isAffineHom c.J.X.hom
  filter_upwards [(eventually_all_finite o.s.finite_toSet).mpr
    (fun p _ => ((l p).source.eventually_isSigmaCompact.and
      ((l p).target.eventually_isSigmaCompact.and
        ((l p).image.eventually_isSigmaCompact.and (l p).slices))))] with r hr
  have hU : MeasurableSet (t.innerBox o.C r) :=
    measurableSet_box (o.compactC.image continuous_subtype_val) (fun p hp => (hr p hp).1.1)
  have hV : MeasurableSet (t.rationalBox o.C r) :=
    measurableSet_box ((o.compactC.image o.e.continuous).image continuous_subtype_val)
      (fun p hp => (hr p hp).1.2)
  have hU' : MeasurableSet (v.innerBox o.E r) :=
    measurableSet_box (o.compactE.image continuous_subtype_val) (fun p hp => (hr p hp).2.1.1)
  have hJ : MeasurableSet (u.imageBox o.E r) :=
    measurableSet_box (((o.compactE.image o.e'.continuous).image
      o.j.equiv.continuous).image continuous_subtype_val) (fun p hp => (hr p hp).2.2.1.2)
  refine ⟨kernelRectangle_compactClosure o.compactA (fun i => (hr i i.property).2.2.2.1),
    kernelRectangle_nhds o.nhdsA (fun i => (hr i i.property).2.2.2.2.1), ?_, hV, hJ, ?_⟩
  · exact fiberBox_of_slices c.k f.hom hU hU'
      (factorsAt_box o.C t.U r (fun p _ => ((l p).source.subsets r).1))
      (factorsAt_box o.E v.U r (fun p _ => ((l p).target.subsets r).1))
      o.inner (fun i => (hr i i.property).2.2.2.2.2.1)
  · exact fiberBox_of_slices c.l c.π
      (hV.preimage (AdelicGroupPoints.map F P.I P.H P.i).continuous.measurable)
      (hJ.preimage (AdelicGroupPoints.map F c.J Q.H c.j).continuous.measurable)
      ((factorsAt_box (o.e '' o.C) t.V r (fun p _ => ((l p).source.subsets r).2)).preimage P.i)
      ((factorsAt_box (o.j.equiv '' (o.e' '' o.E)) u.U r
        (fun p _ => ((l p).image.subsets r).2)).preimage c.j)
      o.rational (fun i => (hr i i.property).2.2.2.2.2.2)

end Enlargement.InnerProjection.Comparison

end Langlands.Stabilization.TwistedElliptic
