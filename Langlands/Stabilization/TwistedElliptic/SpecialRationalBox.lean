import Langlands.Stabilization.TwistedElliptic.SpecialKernelReduction
import Langlands.Analysis.Local.ProjectionFiberBox
import Langlands.Stabilization.TwistedElliptic.SpecialProjectionComparison
import Langlands.Stabilization.TwistedElliptic.EnlargementIndependenceReductionProof
import Langlands.Stabilization.TwistedElliptic.InnerTamagawaDensityReductionProof
import Langlands.Stabilization.TwistedElliptic.EnlargementInnerProof

/-! # Rational box ratios via the image of the rational stabilizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter TensorProduct
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer TraceDensity QuotientIntegration GeometricTransport

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {F : Type u} [Field F] [NumberField F]
  {B H : GroupScheme (Spec (CommRingCat.of F))}
  {K : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Package central integration with the existence of the measurable average. -/
theorem connectedFiberAverage_of_central (h : CentralTamagawaIntegrationStatement.{u}) :
    ConnectedFiberAverageStatement.{u} := by
  intro F _ _ B H K k π hK hk hz hπ dk db dh hdk hdb hdh
  have hseq : CentralSequence k π := ⟨hk, hz, hπ⟩
  have hi := h k π hK hseq dk db dh hdk hdb hdh
  obtain ⟨hB, -⟩ := hdb
  obtain ⟨hH, -⟩ := hdh
  obtain ⟨_, _, hcov, -⟩ := hdk
  refine ⟨hseq.map_kernel, fun f hf => ?_⟩
  obtain ⟨g, hg, hav⟩ := hseq.exists_average hK hB hH hcov.1 f hf
  exact ⟨g, ⟨hf, hg, hav.1, hav.2⟩, hi f g hf hg hav⟩

theorem CentralSequence.adelic_exact {k : K.toGrp ⟶ B} {π : B ⟶ H}
    (h : CentralSequence k π) :
    (AdelicGroupPoints.map F K.toGrp B k).toMonoidHom.range =
      (AdelicGroupPoints.map F B H π).toMonoidHom.ker := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact h.map_kernel t
  · intro hx
    have hmem : x ∈ (SubgroupFunctor.range k).carrier _ := by
      rw [← h.2.2.2.2.2, mem_range_kernelι_iff]
      exact hx
    exact SubgroupFunctor.mem_range.mp hmem

namespace TraceDensity.OutsideEquiv

variable {S T : Subgroup (AdelicGroupPoints F H)} {s : Finset (Place F)}
  {n : ℕ} (e : OutsideEquiv S T s) (ρ : MatrixRepresentation H (Fin n))

/-- At each place one conjugation implements the outside map on all points. -/
def ByConjugation : Prop :=
  ∀ p : Place F,
    let j : placeCompletion F p →ₐ[F] AlgebraicClosure F ⊗[F] (placeCompletion F p) :=
      Algebra.TensorProduct.includeRight
    ∃ w : Lie.AffinePoints H (AlgebraicClosure F ⊗[F] (placeCompletion F p)), ∀ g : outside S s,
      Lie.affineMap H j (AdelicGroupPoints.atPlace F H p (e.equiv g).val) =
        w * Lie.affineMap H j (AdelicGroupPoints.atPlace F H p g.val) * w⁻¹

theorem conjugate_at_place (he : e.ByConjugation) (p : Place F) :
    ConjugateOver (Algebra.TensorProduct.includeRight :
        placeCompletion F p →ₐ[F] AlgebraicClosure F ⊗[F] (placeCompletion F p)).toRingHom
      (fun g : outside S s => (ρ.affineMatrix (CommAlgCat.of F (placeCompletion F p))
        (AdelicGroupPoints.atPlace F H p g.val)).val)
      (fun g => (ρ.affineMatrix (CommAlgCat.of F (placeCompletion F p))
        (AdelicGroupPoints.atPlace F H p (e.equiv g).val)).val) := by
  obtain ⟨u, hu⟩ := he p
  let R := CommAlgCat.of F (AlgebraicClosure F ⊗[F] (placeCompletion F p))
  refine ⟨ρ.affineMatrix R u, fun g => ?_⟩
  have h := congrArg (ρ.affineMatrix R) (hu g)
  rw [map_mul, map_mul, map_inv] at h
  change ρ.affineMatrix R _ = ρ.affineMatrix R u * ρ.affineMatrix R _ *
    (ρ.affineMatrix R u)⁻¹ at h
  rw [Lie.affineMap_apply, Lie.affineMap_apply, MatrixRepresentation.affineMatrix_naturality,
    MatrixRepresentation.affineMatrix_naturality] at h
  exact congrArg Units.val h

variable {vol : Place F → ℕ → ℝ → ℝ}

theorem preserves_of_conjugation (hH : IsConnectedReductive H) (he : e.ByConjugation)
    {m : Measure S} {l : Measure T} {dm : ∀ p, Measure (atOnly S p)}
    {dl : ∀ p, Measure (atOnly T p)} (b : BoxMeasures m dm) (d : BoxMeasures l dl)
    (hs : ∀ p, TraceMeasureAt S ρ vol dm p) (ht : ∀ p, TraceMeasureAt T ρ vol dl p) :
    e.PreservesSlices dm dl := by
  intro p hp
  have := hH.isAffineHom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have := hH.smooth
  have := AdelicGroupPoints.secondCountableTopology F H
  have : LocallyCompactSpace (atOnly T p) := (isClosed_atOnly d.closed p).locallyCompactSpace
  have : SecondCountableTopology (atOnly T p) :=
    (isClosed_atOnly d.closed p).isClosedEmbedding_subtypeVal.isInducing.secondCountableTopology
  have := b.slice_haar p
  have := d.slice_haar p
  let j : placeCompletion F p →ₐ[F] AlgebraicClosure F ⊗[F] (placeCompletion F p) :=
    Algebra.TensorProduct.includeRight
  have hj : Function.Injective j.toRingHom :=
    Algebra.TensorProduct.includeRight_injective (algebraMap F (AlgebraicClosure F)).injective
  let M := fun g => (ρ.affineMatrix (CommAlgCat.of F (placeCompletion F p))
    (AdelicGroupPoints.atPlace F H p g)).val
  obtain ⟨U, hU⟩ := (hs p).conjugate (ht p) (e.single hp) hj
    (e.conjugate_single hp M M (e.conjugate_at_place ρ he p))
  exact image_mass_of_ratio_one (e.single hp) (dm p) (dl p) U hU

/-- Compare masses of two boxes in the same ambient representation, using
one common trace normalization. -/
theorem limit_of_conjugation (hH : IsConnectedReductive H) (he : e.ByConjugation)
    {mS mT : AdelicMeasure H} (hs : IsTraceProduct S ρ vol mS) (ht : IsTraceProduct T ρ vol mT)
    {C : Set (outside S s)} (hc : IsCompact C) (hC : C ∈ 𝓝 1)
    {U V : Place F → ℝ → Set (AdelicGroupPoints F H)} {a : Place F → ℝ}
    (hr : ∀ p ∈ s, RatioAt S T ρ ρ (U p) (V p) (a p) p) :
    Tendsto (fun r => (mS (box s (Subtype.val '' C) U r)).toReal /
      (mT (box s (Subtype.val '' (e.equiv '' C)) V r)).toReal)
      (𝓝[>] 0) (𝓝 (∏ p ∈ s, a p)) := by
  have := hH.isAffineHom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have := hH.smooth
  obtain ⟨m, dm, b, _, hmS, hdm, hb⟩ := hs
  obtain ⟨l, dl, d, _, hmT, hdl, hd⟩ := ht
  have hscale := hb.scales hd (e.preserves_of_conjugation ρ hH he b d hdm hdl)
  have hl := hscale.tendsto_box_ratio hc hC U V a
    (fun p hp r => ((hr p hp).subsets r).1) (fun p hp r => ((hr p hp).subsets r).2)
    (fun p hp => (hdm p).ratio (hdl p) (hr p hp))
  rw [hmS, hmT, one_mul] at hl
  exact hl

end TraceDensity.OutsideEquiv

variable {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q r y : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {N : StableModel L r} {S : TorusResolution N.i}
  {D : TwistedInnerForm θ L} {P : Enlargement M R} {Q : Enlargement N S}
  {Y : P.Inner D} {Z : Q.Inner D} {x : WidePoints P.H} {z : WidePoints Q.H}
  {f : Enlargement.InnerProjection Y Z} {c : f.Comparison y}

namespace Enlargement

def Inner.TransportTest.rationalBox (t : Y.TransportTest x)
    (C : Set (outside (Y.stabilizer x) t.s)) (r : ℝ) :=
  box t.s (Subtype.val '' (t.e '' C)) t.V r

namespace InnerProjection.Comparison

/-- Compare a test on the target with the image of the rational source.
The common outside comparison is induced by geometric conjugation. -/
structure ImageTest (c : f.Comparison y) (v : Z.TransportTest z) where
  e : OutsideEquiv (adelicImage Q.i) (adelicImage c.j) v.s
  conjugate : e.ByConjugation
  U : Place F → ℝ → Set (AdelicGroupPoints F Q.H)
  a : Place F → ℝ
  ratios : ∀ p ∈ v.s, RatioAt (adelicImage Q.i) (adelicImage c.j) v.τ v.τ (v.V p) (U p) (a p) p

namespace ImageTest

variable {v : Z.TransportTest z} (u : ImageTest c v)

def imageBox (E : Set (outside (Z.stabilizer z) v.s)) (r : ℝ) :=
  box v.s (Subtype.val '' (u.e.equiv '' (v.e '' E))) u.U r

theorem limit (ht : ConnectedTraceProductStatement.{u})
    {di' : AdelicMeasure Q.I} {dj : AdelicMeasure c.J}
    (hdi' : IsConnectedTamagawa di') (hdj : IsConnectedTamagawa dj)
    {E : Set (outside (Z.stabilizer z) v.s)} (hc : IsCompact E) (hE : E ∈ 𝓝 1) :
    Tendsto (fun r => v.rationalMass di' E r /
      ((dj.map (AdelicGroupPoints.map F c.J Q.H c.j)) (u.imageBox E r)).toReal)
      (𝓝[>] 0) (𝓝 (∏ p ∈ v.s, u.a p)) := by
  obtain ⟨_, a, hcv, ha⟩ := hdi'
  obtain ⟨_, b, hcw, hb⟩ := hdj
  obtain ⟨vol, hvol⟩ := ht Q.connected
  obtain ⟨d₁, h₁, hρ⟩ := hvol Q.connected (SameCharacters.refl _) a hcv.2.1 ha
    Q.reductive Q.i Q.closedI v.n v.τ v.matched.2.1
  obtain ⟨d₂, h₂, hτ⟩ := hvol c.reductive (sameCharacters_of_inner c.reductive c.e c.descent)
    b hcw.2.1 hb Q.reductive c.j c.closed v.n v.τ v.matched.2.1
  rw [(connected_existsUnique_isCovolume Q.connected hcv.2.1).unique h₁ hcv] at hρ
  rw [(connected_existsUnique_isCovolume c.reductive hcw.2.1).unique h₂ hcw] at hτ
  have hone : v.e 1 = 1 := map_one v.away.comparison.equiv
  have ho : v.e '' E ∈ 𝓝 1 := hone ▸ v.e.isOpenMap.image_mem_nhds hE
  exact u.e.limit_of_conjugation v.τ Q.reductive u.conjugate hρ hτ
    (hc.image v.e.continuous) ho u.ratios

end ImageTest

/-- Compatible inner and rational boxes sharing a kernel slice. All
conditions here are independent of the choices of Haar measures. -/
structure ProductBoxes (c : f.Comparison y) (x : WidePoints P.H) (z : WidePoints Q.H) where
  t : Y.TransportTest x
  v : Z.TransportTest z
  u : ImageTest c v
  factor : (∏ p ∈ v.s, u.a p) = t.factor / v.factor
  C : Set (outside (Y.stabilizer x) t.s)
  E : Set (outside (Z.stabilizer z) v.s)
  compactC : IsCompact C
  compactE : IsCompact E
  nhdsC : C ∈ 𝓝 1
  nhdsE : E ∈ 𝓝 1
  W : ℝ → Set (AdelicGroupPoints F c.K.toGrp)
  slices : ∀ᶠ r in 𝓝[>] (0 : ℝ),
    IsCompact (closure (W r)) ∧ W r ∈ 𝓝 1 ∧
    FiberBox (AdelicGroupPoints.map F c.K.toGrp Y.B c.k).toMonoidHom
      (AdelicGroupPoints.map F Y.B Z.B f.hom).toMonoidHom (t.innerBox C r) (v.innerBox E r) (W r) ∧
    MeasurableSet (t.rationalBox C r) ∧ MeasurableSet (u.imageBox E r) ∧
    FiberBox (AdelicGroupPoints.map F c.K.toGrp P.I c.l).toMonoidHom
      (AdelicGroupPoints.map F P.I c.J c.π).toMonoidHom
      ((AdelicGroupPoints.map F P.I P.H P.i) ⁻¹' t.rationalBox C r)
      ((AdelicGroupPoints.map F c.J Q.H c.j) ⁻¹' u.imageBox E r) (W r)

end InnerProjection.Comparison
end Enlargement

/-- Geometric product charts for the comparison of special projections. -/
def SpecialProjectionProductBoxesStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} (P : Enlargement M R)
    {r : Geom L.group} {N : StableModel L r} {S : TorusResolution N.i}
    (Q : Enlargement N S) (y : Geom L.group) (_hy : D.Identifies q r y)
    (Y : P.Inner D) (Z : Q.Inner D) (f : Enlargement.InnerProjection Y Z)
    (a : P.Space D) (b : Q.Space D) (_h : Enlargement.Related D P Q y a b)
    (x : WidePoints P.H) (z : WidePoints Q.H)
    (_hx : Quotient.mk _ x = a.val) (_hz : Quotient.mk _ z = b.val)
    (c : f.Comparison y), Nonempty (c.ProductBoxes x z)

/-- Central integration computes the mass of the rational source box.
Trace products then compare its image with the rational target box. -/
theorem specialProjectionBox_of_product (hc : ConnectedTamagawaStatement.{u})
    (ht : ConnectedTraceProductStatement.{u}) (ha : ConnectedFiberAverageStatement.{u})
    (hcomp : SpecialProjectionComparisonStatement.{u}) (hp : SpecialProjectionProductBoxesStatement.{u}) :
    SpecialProjectionBoxStatement.{u} := by
  intro F _ _ G hG θ L D q M R P r N S Q y hy Y Z f a b h x z hx hz
  obtain ⟨c⟩ := hcomp f hy
  obtain ⟨d⟩ := hp hG D P Q y hy Y Z f a b h x z hx hz c
  refine ⟨c.K, c.k, c.torus, c.ambient.1, c.ambient.2.1, c.ambient.2.2, ?_⟩
  intro dk di di' hdk hdi hdi'
  obtain ⟨dj, hdj, -⟩ := (hc c.reductive).2.2.2
  obtain ⟨-, hav⟩ := ha c.l c.π c.torus c.stable.1 c.stable.2.1 c.stable.2.2
    dk di dj hdk hdi hdj
  obtain ⟨hK, _, hcov, -⟩ := hdk
  have := hK.isAffineHom
  have := hK.smooth
  have : IsAffine c.K.toGrp.X.left := isAffine_of_isAffineHom c.K.toGrp.X.hom
  have := AdelicGroupPoints.secondCountableTopology F c.K.toGrp
  have := P.connected.isAffineHom
  have := P.connected.smooth
  have : IsAffine P.I.X.left := isAffine_of_isAffineHom P.I.X.hom
  have := AdelicGroupPoints.secondCountableTopology F P.I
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
  have : dk.IsHaarMeasure := hcov.1
  have : dk.IsMulRightInvariant := by
    have : (Measure.haar : AdelicMeasure c.K.toGrp).IsMulRightInvariant :=
      Global.AdelicGroupPoints.adelicHaarUnimodularity.2 F c.K.toGrp hK
    rw [Measure.isMulLeftInvariant_eq_smul dk (Measure.haar : AdelicMeasure c.K.toGrp)]
    infer_instance
  refine ⟨d.t, d.v, d.C, d.E, fun r => dk (d.W r), d.compactC, d.nhdsC, d.compactE, d.nhdsE,
    ?_, ?_⟩
  · filter_upwards [d.slices] with r hslice
    exact hslice.2.2.1.fiberTest (q := f.projection hy h hx hz) c.ambient.adelic_exact dk
  have hl := d.u.limit ht hdi' hdj d.compactE d.nhdsE
  rw [d.factor] at hl
  refine hl.congr' ?_
  filter_upwards [d.slices] with r hslice
  obtain ⟨hW, hw, -, hs, ht', hb⟩ := hslice
  have hw' : (dk (d.W r)).toReal ≠ 0 :=
    (ENNReal.toReal_pos (dk.measure_pos_of_mem_nhds hw).ne'
      (lt_of_le_of_lt (measure_mono subset_closure) hW.measure_lt_top).ne).ne'
  have heq : d.t.rationalMass di d.C r = (dk (d.W r)).toReal *
      ((dj.map (AdelicGroupPoints.map F c.J Q.H c.j)) (d.u.imageBox d.E r)).toReal := by
    change ((di.map (AdelicGroupPoints.map F P.I P.H P.i)) (d.t.rationalBox d.C r)).toReal = _
    have hPi : Measurable (AdelicGroupPoints.map F P.I P.H P.i) :=
      (AdelicGroupPoints.map F P.I P.H P.i).continuous.measurable
    have hcj : Measurable (AdelicGroupPoints.map F c.J Q.H c.j) :=
      (AdelicGroupPoints.map F c.J Q.H c.j).continuous.measurable
    rw [Measure.map_apply hPi hs, Measure.map_apply hcj ht',
      hb.measure_eq c.stable.adelic_exact (AdelicGroupPoints.map F c.K.toGrp P.I c.l).continuous.measurable hav,
      ENNReal.toReal_mul]
  rw [heq, mul_div_mul_left _ _ hw']

/-- Assemble the common projections using geometric product boxes and the
connected and local normalization inputs. -/
theorem specialEnlargementProjection_of_product
    (hc : ConnectedTamagawaStatement.{u}) (ht : ConnectedTraceProductStatement.{u})
    (ha : CentralTamagawaIntegrationStatement.{u}) (hi : InnerTransportTestsStatement.{u})
    (hd : InnerTransportDensityStatement.{u}) (hg : SpecialCommonEnlargementStatement.{u})
    (hcomp : SpecialProjectionComparisonStatement.{u})
    (hp : SpecialProjectionProductBoxesStatement.{u}) :
    SpecialEnlargementProjectionStatement.{u} := by
  have hs : SpecialTransportStatement.{u} :=
    innerTransportReduction enlargementInner innerStabilizerClosed hc hi hd
  have hav : ConnectedFiberAverageStatement.{u} := connectedFiberAverage_of_central ha
  have hb : SpecialProjectionBoxStatement.{u} := specialProjectionBox_of_product hc ht hav hcomp hp
  have hk : SpecialProjectionKernelStatement.{u} := specialProjectionKernel_of_boxes hc hd hav hb
  exact @specialEnlargementProjection_of_kernel.{u} hg hk hc hs

end Langlands.Stabilization.TwistedElliptic
