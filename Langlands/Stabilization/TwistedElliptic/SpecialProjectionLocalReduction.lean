import Langlands.Stabilization.TwistedElliptic.ProjectionCutLimit
import Langlands.Stabilization.TwistedElliptic.SpecialCommonEnlargementProof

/-! # Special projection measures from local slices -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic AdelicGroupPoints Centralizer TraceDensity QuotientIntegration

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {F : Type u} [Field F] [NumberField F]
  {B : GroupScheme (Spec (CommRingCat.of F))}

namespace TraceDensity.Cut

variable {T : Subgroup (AdelicGroupPoints F B)} {s : Finset (Place F)}
  {U : Place F → ℝ → Set (AdelicGroupPoints F B)} {r : ℝ} (C : Cut B)

theorem factors [IsAffine B.X.left] (hU : ∀ p ∈ s, U p r ⊆ atOnly T p) :
    FactorsAt (C.boxes T s U r) (awayCut T C.carrier s)
      (fun i : s => atPlace F B i '' U i r) := by
  rw [← awaySet_cut]
  exact factorsAt_box (C.part T s) U r hU

theorem measurable [IsAffine B.X.left] (h : IsClosed (T : Set (AdelicGroupPoints F B)))
    (hU : ∀ p ∈ s, IsSigmaCompact (U p r)) : MeasurableSet (C.boxes T s U r) :=
  measurableSet_box ((C.part_compact T s h).image continuous_subtype_val) hU

end TraceDensity.Cut

variable {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q r y : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {N : StableModel L r} {S : TorusResolution N.i}
  {D : TwistedInnerForm θ L} {P : Enlargement M R} {Q : Enlargement N S}
  {Y : P.Inner D} {Z : Q.Inner D} {x : WidePoints P.H} {z : WidePoints Q.H}
  {f : Enlargement.InnerProjection Y Z} {c : f.Comparison y} {a : P.Space D} {b : Q.Space D}
  {n m : ℕ} {ρ : MatrixRepresentation Y.B (Fin n)} {τ : MatrixRepresentation P.H (Fin n)}
  {ρ' : MatrixRepresentation Z.B (Fin m)} {τ' : MatrixRepresentation Q.H (Fin m)}

namespace Enlargement.InnerProjection.Comparison

variable (l : ∀ p, c.LocalSlices x z ρ τ ρ' τ' p)
  (C : Cut Y.B) (E : Cut Z.B) (A : Cut P.H) (J : Cut Q.H) (W : Cut c.K.toGrp)

/-- The same torus rectangle is used in the two fiber formulas. -/
def rectangle (s : Finset (Place F)) (t : ℝ) : Set (AdelicGroupPoints F c.K.toGrp) :=
  letI := c.torus.isConnectedReductive_of_fieldSplitting.isAffineHom
  letI : IsAffine c.K.toGrp.X.left := isAffine_of_isAffineHom c.K.toGrp.X.hom
  kernelRectangle ((Subtype.val : awayKernel F c.K.toGrp s → _) ⁻¹' W.carrier)
    (fun i : s => (l i).W t)

theorem inner_boxes (hy : D.Identifies q r y) (h : Related D P Q y a b)
    (hx : Quotient.mk _ x = a.val) (hz : Quotient.mk _ z = b.val) :
    ∀ᶠ s : Finset (Place F) in atTop, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      FiberBox (AdelicGroupPoints.map F c.K.toGrp Y.B c.k).toMonoidHom
        (AdelicGroupPoints.map F Y.B Z.B f.hom).toMonoidHom
        (C.boxes (Y.stabilizer x) s (fun p => (l p).U) t)
        (E.boxes (Z.stabilizer z) s (fun p => (l p).U') t) (rectangle l W s t) := by
  have := Y.reductive.isAffineHom
  have := Z.reductive.isAffineHom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have : IsAffine Z.B.X.left := isAffine_of_isAffineHom Z.B.X.hom
  have := c.torus.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffine c.K.toGrp.X.left := isAffine_of_isAffineHom c.K.toGrp.X.hom
  have : IsClosedImmersion c.k.hom.hom.left := c.ambient.1
  have hp : Y.stabilizer x =
      (Z.stabilizer z).comap (AdelicGroupPoints.map F Y.B Z.B f.hom).toMonoidHom :=
    (f.projection hy h hx hz).comap
  have hk (g : AdelicGroupPoints F c.K.toGrp) :
      AdelicGroupPoints.map F c.K.toGrp Y.B c.k g ∈ Y.stabilizer x := by
    apply hp.ge
    change AdelicGroupPoints.map F Y.B Z.B f.hom _ ∈ Z.stabilizer z
    rw [c.ambient.map_kernel]
    exact (Z.stabilizer z).one_mem
  filter_upwards [eventually_hasSlice_cut c.k f.hom (isClosedEmbedding_map F _ _ c.k)
    hk hp (f.projection hy h hx hz).isOpenMap C.compact C.nhds E.compact E.nhds
    W.compact W.nhds] with s hs
  filter_upwards [(eventually_all_finite s.finite_toSet).mpr
    (fun p _ => ((l p).source.eventually_isSigmaCompact.and
      ((l p).target.eventually_isSigmaCompact.and (l p).slices)))] with t ht
  exact fiberBox_of_slices c.k f.hom
    (C.measurable (innerStabilizerClosed D P Y x) (fun p hp => (ht p hp).1.1))
    (E.measurable (innerStabilizerClosed D Q Z z) (fun p hp => (ht p hp).2.1.1))
    (C.factors (fun p _ => ((l p).source.subsets t).1))
    (E.factors (fun p _ => ((l p).target.subsets t).1)) hs
    (fun i => (ht i i.property).2.2.2.2.1)

theorem rational_boxes :
    ∀ᶠ s : Finset (Place F) in atTop, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      MeasurableSet (A.boxes (adelicImage P.i) s (fun p => (l p).V) t) ∧
      MeasurableSet (J.boxes (adelicImage c.j) s (fun p => (l p).J) t) ∧
      FiberBox (AdelicGroupPoints.map F c.K.toGrp P.I c.l).toMonoidHom
        (AdelicGroupPoints.map F P.I c.J c.π).toMonoidHom
        (AdelicGroupPoints.map F P.I P.H P.i ⁻¹' A.boxes (adelicImage P.i) s (fun p => (l p).V) t)
        (AdelicGroupPoints.map F c.J Q.H c.j ⁻¹' J.boxes (adelicImage c.j) s (fun p => (l p).J) t)
        (rectangle l W s t) := by
  have := P.connected.isAffineHom
  have := P.reductive.isAffineHom
  have := Q.reductive.isAffineHom
  have := c.reductive.isAffineHom
  have := c.torus.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffine P.I.X.left := isAffine_of_isAffineHom P.I.X.hom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have : IsAffine Q.H.X.left := isAffine_of_isAffineHom Q.H.X.hom
  have : IsAffine c.J.X.left := isAffine_of_isAffineHom c.J.X.hom
  have : IsAffine c.K.toGrp.X.left := isAffine_of_isAffineHom c.K.toGrp.X.hom
  have : IsClosedImmersion c.l.hom.hom.left := c.stable.1
  have : IsClosedImmersion P.i.hom.hom.left := P.closedI
  have : IsClosedImmersion c.j.hom.hom.left := c.closed
  have hi := isClosedEmbedding_map F P.I P.H P.i
  have hj := isClosedEmbedding_map F c.J Q.H c.j
  filter_upwards [eventually_hasSlice_image c.l c.π P.i c.j (isClosedEmbedding_map F _ _ c.l)
    (c.stable.isOpenMap c.torus P.connected c.reductive) hi hj A.compact A.nhds J.compact J.nhds
    W.compact W.nhds] with s hs
  filter_upwards [(eventually_all_finite s.finite_toSet).mpr
    (fun p _ => ((l p).source.eventually_isSigmaCompact.and
      ((l p).image.eventually_isSigmaCompact.and (l p).slices)))] with t ht
  have hA : MeasurableSet (A.boxes (adelicImage P.i) s (fun p => (l p).V) t) :=
    A.measurable hi.isClosed_range (fun p hp => (ht p hp).1.2)
  have hJ : MeasurableSet (J.boxes (adelicImage c.j) s (fun p => (l p).J) t) :=
    J.measurable hj.isClosed_range (fun p hp => (ht p hp).2.1.2)
  exact ⟨hA, hJ, fiberBox_of_slices c.l c.π
    (hA.preimage (AdelicGroupPoints.map F P.I P.H P.i).continuous.measurable)
    (hJ.preimage (AdelicGroupPoints.map F c.J Q.H c.j).continuous.measurable)
    ((A.factors (fun p _ => ((l p).source.subsets t).2)).preimage P.i)
    ((J.factors (fun p _ => ((l p).image.subsets t).2)).preimage c.j) hs
    (fun i => (ht i i.property).2.2.2.2.2)⟩

theorem rational_mass (ha : ConnectedFiberAverageStatement.{u})
    {dk : AdelicMeasure c.K.toGrp} {di : AdelicMeasure P.I} {dj : AdelicMeasure c.J}
    (hdk : IsConnectedTamagawa dk) (hdi : IsConnectedTamagawa di) (hdj : IsConnectedTamagawa dj)
    [dk.IsMulRightInvariant] :
    ∀ᶠ s : Finset (Place F) in atTop, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      A.mass (adelicImage P.i) s (di.map (AdelicGroupPoints.map F P.I P.H P.i)) (fun p => (l p).V) t =
        (dk (rectangle l W s t)).toReal * J.mass (adelicImage c.j) s
          (dj.map (AdelicGroupPoints.map F c.J Q.H c.j)) (fun p => (l p).J) t := by
  have := P.connected.isAffineHom
  have := P.connected.smooth
  have : IsAffine P.I.X.left := isAffine_of_isAffineHom P.I.X.hom
  have := AdelicGroupPoints.secondCountableTopology F P.I
  have := P.reductive.isAffineHom
  have := Q.reductive.isAffineHom
  have := c.reductive.isAffineHom
  have := c.torus.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have : IsAffine Q.H.X.left := isAffine_of_isAffineHom Q.H.X.hom
  have : IsAffine c.J.X.left := isAffine_of_isAffineHom c.J.X.hom
  have : IsAffine c.K.toGrp.X.left := isAffine_of_isAffineHom c.K.toGrp.X.hom
  obtain ⟨-, hav⟩ := ha c.l c.π c.torus c.stable.1 c.stable.2.1 c.stable.2.2
    dk di dj hdk hdi hdj
  filter_upwards [rational_boxes l A J W] with s hs
  filter_upwards [hs] with t ht
  obtain ⟨hA, hJ, hb⟩ := ht
  unfold Cut.mass
  have hi : Measurable (AdelicGroupPoints.map F P.I P.H P.i) :=
    (AdelicGroupPoints.map F P.I P.H P.i).continuous.measurable
  have hj : Measurable (AdelicGroupPoints.map F c.J Q.H c.j) :=
    (AdelicGroupPoints.map F c.J Q.H c.j).continuous.measurable
  rw [Measure.map_apply hi hA, Measure.map_apply hj hJ,
    hb.measure_eq c.stable.adelic_exact (AdelicGroupPoints.map F c.K.toGrp P.I c.l).continuous.measurable hav,
    ENNReal.toReal_mul]

/-- At fixed finite set the three local factors cancel, leaving the ratio of
outside masses. The latter tends to one. -/
theorem mass_limit (ht : ConnectedTraceProductStatement.{u})
    (ha : ConnectedFiberAverageStatement.{u}) (hρ : Y.Matched ρ τ) (hρ' : Z.Matched ρ' τ')
    {dk : AdelicMeasure c.K.toGrp} {di : AdelicMeasure P.I} {di' : AdelicMeasure Q.I}
    {dj : AdelicMeasure c.J} (hdk : IsConnectedTamagawa dk) (hdi : IsConnectedTamagawa di)
    (hdi' : IsConnectedTamagawa di') (hdj : IsConnectedTamagawa dj) [dk.IsMulRightInvariant]
    {u : Measure (Y.stabilizer x)} {v : Measure (Z.stabilizer z)}
    (hu : Y.IsTransport x u) (hv : Z.IsTransport z v)
    (htu : ∀ t : Y.TransportTest x, t.HasLimit u di t.factor)
    (htv : ∀ t : Z.TransportTest z, t.HasLimit v di' t.factor) :
    Tendsto (fun st : Finset (Place F) × ℝ =>
      (dk (rectangle l W st.1 st.2)).toReal *
      E.mass (Z.stabilizer z) st.1 (v.map Subtype.val) (fun p => (l p).U') st.2 /
      C.mass (Y.stabilizer x) st.1 (u.map Subtype.val) (fun p => (l p).U) st.2)
      (atTop.curry (𝓝[>] 0)) (𝓝 1) := by
  obtain ⟨A⟩ := Cut.nonempty P.reductive
  obtain ⟨I⟩ := Cut.nonempty Q.reductive
  obtain ⟨J⟩ := Cut.nonempty Q.reductive
  have hs := hu.cut_limits htu C A hρ (fun p => (l p).source)
  have hs' := hv.cut_limits htv E I hρ' (fun p => (l p).target)
  obtain ⟨d, hd, hlim⟩ := I.connected_limits J ht Q.reductive Q.connected c.reductive
    (sameCharacters_of_inner c.reductive c.e c.descent) Q.closedI c.closed hρ'.2.1 hdi' hdj
    (fun p => (l p).image)
  refine tendsto_cut_cancel
    (a := fun s => ∏ p ∈ s, (l p).a) (b := fun s => ∏ p ∈ s, (l p).b)
    (n := fun s => C.mass (Y.stabilizer x) s (u.map Subtype.val) (fun p => (l p).U))
    (n' := fun s => E.mass (Z.stabilizer z) s (v.map Subtype.val) (fun p => (l p).U'))
    (d := fun s => A.mass (adelicImage P.i) s (di.map (AdelicGroupPoints.map F P.I P.H P.i))
      (fun p => (l p).V))
    (d' := fun s => I.mass (adelicImage Q.i) s (di'.map (AdelicGroupPoints.map F Q.I Q.H Q.i))
      (fun p => (l p).V'))
    (j := fun s => J.mass (adelicImage c.j) s (dj.map (AdelicGroupPoints.map F c.J Q.H c.j))
      (fun p => (l p).J)) (w := fun s t => (dk (rectangle l W s t)).toReal)
    hd (fun _ => (Finset.prod_pos fun p _ => (l p).source.pos).ne')
    (fun _ => (Finset.prod_pos fun p _ => (l p).target.pos).ne') hs hs' ?_
    (rational_mass l A J W ha hdk hdi hdj)
  intro s
  have hh := hlim s
  rw [Finset.prod_div_distrib] at hh
  exact hh

end Enlargement.InnerProjection.Comparison

/-- Local geometric input for comparing the two projections. One choice of
matched representations must work at every place. -/
def SpecialProjectionLocalSlicesStatement : Prop :=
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
    (c : f.Comparison y),
    ∃ (n m : ℕ) (ρ : MatrixRepresentation Y.B (Fin n)) (τ : MatrixRepresentation P.H (Fin n))
      (ρ' : MatrixRepresentation Z.B (Fin m)) (τ' : MatrixRepresentation Q.H (Fin m)),
      Y.Matched ρ τ ∧ Z.Matched ρ' τ' ∧ ∀ p, Nonempty (c.LocalSlices x z ρ τ ρ' τ' p)

private theorem curry_neBot {α β : Type*} (l : Filter α) (k : Filter β) [l.NeBot] [k.NeBot] :
    (l.curry k).NeBot := by
  apply forall_mem_nonempty_iff_neBot.mp
  intro s hs
  obtain ⟨x, hx⟩ := (mem_curry_iff.mp hs).exists
  obtain ⟨y, hy⟩ := hx.exists
  exact ⟨(x, y), hy⟩

open Enlargement.InnerProjection.Comparison in
/-- The local slices suffice for the common kernel identities. -/
theorem specialProjectionKernel_of_local (hc : ConnectedTamagawaStatement.{u})
    (ht : ConnectedTraceProductStatement.{u}) (ha : ConnectedFiberAverageStatement.{u})
    (hd : InnerTransportDensityStatement.{u}) (hcomp : SpecialProjectionComparisonStatement.{u})
    (hl : SpecialProjectionLocalSlicesStatement.{u}) : SpecialProjectionKernelStatement.{u} := by
  intro F _ _ G hG θ L D q M R P r N S Q y hy Y Z f a b h x z hx hz db db' u v hdb hdb' hu hv
  obtain ⟨c⟩ := hcomp f hy
  obtain ⟨n, m, ρ, τ, ρ', τ', hρ, hρ', hl⟩ := hl hG D P Q y hy Y Z f a b h x z hx hz c
  let l := fun p => Classical.choice (hl p)
  obtain ⟨A, B, hA, hB, hq, hr, -⟩ := hy.2
  obtain ⟨di, hdi, htu⟩ := hu.all_limits hd hG ⟨A, hA, hq⟩ (a.2 x hx)
  obtain ⟨di', hdi', htv⟩ := hv.all_limits hd hG ⟨B, hB, hr⟩ (b.2 z hz)
  have hred := c.torus.isConnectedReductive_of_fieldSplitting
  obtain ⟨dk, hdk, -⟩ := (hc hred).2.2.2
  obtain ⟨dj, hdj, -⟩ := (hc c.reductive).2.2.2
  obtain ⟨hker, hav⟩ := ha c.k f.hom c.torus c.ambient.1 c.ambient.2.1 c.ambient.2.2
    dk db db' hdk hdb hdb'
  obtain ⟨C⟩ := Cut.nonempty Y.reductive
  obtain ⟨E⟩ := Cut.nonempty Z.reductive
  obtain ⟨W⟩ := Cut.nonempty hred
  have := Y.reductive.isAffineHom
  have := Z.reductive.isAffineHom
  have := hred.isAffineHom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have : IsAffine Z.B.X.left := isAffine_of_isAffineHom Z.B.X.hom
  have : IsAffine c.K.toGrp.X.left := isAffine_of_isAffineHom c.K.toGrp.X.hom
  have := Y.reductive.smooth
  have := Z.reductive.smooth
  have := hred.smooth
  have := AdelicGroupPoints.secondCountableTopology F Y.B
  have := AdelicGroupPoints.secondCountableTopology F Z.B
  have := AdelicGroupPoints.secondCountableTopology F c.K.toGrp
  have hS := innerStabilizerClosed D P Y x
  have hT := innerStabilizerClosed D Q Z z
  have : LocallyCompactSpace (Y.stabilizer x) := hS.locallyCompactSpace
  have : LocallyCompactSpace (Z.stabilizer z) := hT.locallyCompactSpace
  have : SecondCountableTopology (Y.stabilizer x) :=
    hS.isClosedEmbedding_subtypeVal.isInducing.secondCountableTopology
  have : SecondCountableTopology (Z.stabilizer z) :=
    hT.isClosedEmbedding_subtypeVal.isInducing.secondCountableTopology
  have : u.IsHaarMeasure := hu.1
  have : u.IsMulRightInvariant := hu.2.1
  have : v.IsHaarMeasure := hv.1
  have : v.IsMulRightInvariant := hv.2.1
  have : v.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant v
  have : dk.IsHaarMeasure := by
    obtain ⟨_, _, hcov, -⟩ := hdk
    exact hcov.1
  have : dk.IsMulRightInvariant := by
    have : (Measure.haar : AdelicMeasure c.K.toGrp).IsMulRightInvariant :=
      Global.AdelicGroupPoints.adelicHaarUnimodularity.2 F c.K.toGrp hred
    rw [Measure.isMulLeftInvariant_eq_smul dk (Measure.haar : AdelicMeasure c.K.toGrp)]
    infer_instance
  have : dk.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant dk
  let L₀ := (atTop : Filter (Finset (Place F))).curry (𝓝[>] (0 : ℝ))
  have : L₀.NeBot := curry_neBot _ _
  refine (f.projection hy h hx hz).sameKernel_of_fiberTest
    (AdelicGroupPoints.map F c.K.toGrp Y.B c.k).toMonoidHom
    (AdelicGroupPoints.map F c.K.toGrp Y.B c.k).continuous hker hav (l := L₀)
    (s := fun st => C.boxes (Y.stabilizer x) st.1 (fun p => (l p).U) st.2)
    (t := fun st => E.boxes (Z.stabilizer z) st.1 (fun p => (l p).U') st.2)
    (b := fun st => dk (rectangle l W st.1 st.2)) ?_ ?_
  · apply eventually_curry_iff.mpr
    filter_upwards [inner_boxes l C E W hy h hx hz] with s hs
    filter_upwards [hs] with t hbox
    exact hbox.fiberTest (q := f.projection hy h hx hz) c.ambient.adelic_exact dk
  · simp only [ENNReal.toReal_mul]
    exact mass_limit l C E W ht ha hρ hρ' hdk hdi hdi' hdj hu hv htu htv

/-- The common enlargement and the connected normalization inputs reduce
the projection theorem to a local geometric comparison. -/
theorem specialEnlargementProjection_of_local
    (hc : ConnectedTamagawaStatement.{u}) (ht : ConnectedTraceProductStatement.{u})
    (ha : CentralTamagawaIntegrationStatement.{u}) (hi : InnerTransportTestsStatement.{u})
    (hd : InnerTransportDensityStatement.{u}) (hcomp : SpecialProjectionComparisonStatement.{u})
    (hl : SpecialProjectionLocalSlicesStatement.{u}) : SpecialEnlargementProjectionStatement.{u} := by
  have hs : SpecialTransportStatement.{u} :=
    innerTransportReduction enlargementInner innerStabilizerClosed hc hi hd
  have hk : SpecialProjectionKernelStatement.{u} :=
    specialProjectionKernel_of_local hc ht (connectedFiberAverage_of_central ha) hd hcomp hl
  exact @specialEnlargementProjection_of_kernel.{u} specialCommonEnlargement hk hc hs

end Langlands.Stabilization.TwistedElliptic
