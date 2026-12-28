import Langlands.Stabilization.TwistedElliptic.SpecialMeasureReduction
import Langlands.Stabilization.TwistedElliptic.InnerTransportCovariance
import Langlands.Stabilization.TwistedElliptic.AdelicChartDescentProof
import Langlands.Stabilization.TwistedElliptic.CriterionOriginal
import Langlands.Stabilization.TwistedElliptic.EnlargementContinuity
import Langlands.Global.AdelicHaarUnimodularityProof
import Langlands.Analysis.MatchedMeasureCharts

/-! # The special-space measure from group-level normalizations -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer QuotientIntegration Langlands.Analysis

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q r : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {N : StableModel L r} {S : TorusResolution N.i}
  {D : TwistedInnerForm θ L} {P : Enlargement M R} {Q : Enlargement N S}

private theorem tamagawa_haar {A : GroupScheme (Spec (CommRingCat.of F))} {m : AdelicMeasure A}
    (hm : IsConnectedTamagawa m) : m.IsHaarMeasure := by
  obtain ⟨_, _, ht, -⟩ := hm
  exact ht.1

namespace Enlargement

/-- The central defect of the inner cochain survives change of base point. -/
theorem cochain_discrepancy {x : WidePoints P.H} (hx : P.Admissible D x) :
    P.Cochain D (P.discrepancy D x) := by
  refine ⟨(D.u_cont.comp (fun z => x * P.constantPoint z)).mul
    (isLocallyConstant_widePoints P.reductive x).inv, ?_, hx⟩
  intro σ τ
  calc
    _ = x * P.constantPoint (defect D.u σ τ) * x⁻¹ := by
      simp only [discrepancy, defect, constantPoint, MonoidHom.comp_apply, map_mul, map_inv,
        action_wideMap, action_diagonal_smul,
        show (action P.H σ * action P.H τ) x = action P.H σ (action P.H τ x) from rfl]
      group
    _ = _ := by rw [← (P.commute_constantPoint (D.defect_central σ τ) x).eq, mul_inv_cancel_right]

namespace Inner

variable (Y : P.Inner D)

set_option backward.isDefEq.respectTransparency false in
theorem wide_bijective : Function.Bijective Y.wide := by
  rw [wide_eq_wideTransport]
  constructor
  · intro x y h
    rw [wideTransport_apply, wideTransport_apply] at h
    have he := MulEquiv.injective _ h
    have hi : Y.e.hom.hom.hom ≫ Y.e.inv.hom.hom = 𝟙 _ :=
      congrArg (fun f => f.hom.hom) Y.e.hom_inv_id
    have h' := congrArg (fun z => z ≫ Y.e.inv.hom.hom) he
    simp only [Category.assoc, hi, Category.comp_id] at h'
    exact MulEquiv.injective _ h'
  · intro x
    let y := (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) P.H (GeomAdeles F)).symm x
    refine ⟨Lie.affineBaseChangeEquiv F (AlgebraicClosure F) Y.B (GeomAdeles F)
      (y ≫ Y.e.inv.hom.hom), ?_⟩
    have hi : Y.e.inv.hom.hom ≫ Y.e.hom.hom.hom = 𝟙 _ :=
      congrArg (fun f => f.hom.hom) Y.e.inv_hom_id
    rw [wideTransport_apply, MulEquiv.symm_apply_apply, Category.assoc, hi, Category.comp_id]
    exact MulEquiv.apply_symm_apply _ _

/-- Untwist the fixed point condition and descend the affine coordinates. -/
theorem exists_wide_of_fixed (w : WidePoints P.H)
    (hw : ∀ σ, action P.H σ w = (P.constantPoint (D.u σ))⁻¹ * w * P.constantPoint (D.u σ)) :
    ∃ g, Y.wide (extend Y.B g) = w := by
  have := Y.reductive.isAffineHom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  obtain ⟨z, rfl⟩ := Y.wide_bijective.2 w
  have hfix : ∀ σ, action Y.B σ z = z := by
    intro σ
    have h := hw σ
    rw [action_wide Y] at h
    exact Y.wide_bijective.1 (mul_left_cancel (mul_right_cancel h))
  obtain ⟨g, hg⟩ := exists_extend_of_fixed z hfix
  exact ⟨g, by rw [hg]⟩

theorem acts_of_cochainClass {x y : WidePoints P.H}
    (hc : P.discrepancy D y ∈ P.cochainClass (P.discrepancy D x)) :
    ∃ g, (Quotient.mk _ y : LeftQuotient (wideMap P.i).range) = Quotient.mk _ (Y.acts x g) := by
  obtain ⟨i, hi, hc⟩ := hc
  have hw : ∀ σ, action P.H σ (x⁻¹ * i⁻¹ * y) =
      (P.constantPoint (D.u σ))⁻¹ * (x⁻¹ * i⁻¹ * y) * P.constantPoint (D.u σ) := by
    intro σ
    let U := P.constantPoint (D.u σ)
    have he : y * U * (action P.H σ y)⁻¹ = i * (x * U * (action P.H σ x)⁻¹) *
        (action P.H σ i)⁻¹ := hc σ
    simp only [map_mul, map_inv]
    calc
      _ = U⁻¹ * x⁻¹ * i⁻¹ * (i * (x * U * (action P.H σ x)⁻¹) * (action P.H σ i)⁻¹) *
          action P.H σ y := by group
      _ = U⁻¹ * (x⁻¹ * i⁻¹ * y) * U := by rw [← he]; group
  obtain ⟨g, hg⟩ := Y.exists_wide_of_fixed _ hw
  refine ⟨g, Eq.symm (Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_))⟩
  rw [acts, hg, show y * (x * (x⁻¹ * i⁻¹ * y))⁻¹ = i by group]
  exact hi

/-- Use one admissible transporter for each realized cochain class. -/
theorem countable_cover (hc : (P.cochainClass '' {c | P.Cochain D c}).Countable) :
    ∃ T : Set (WidePoints P.H), T.Countable ∧ (∀ x ∈ T, P.Admissible D x) ∧
      ∀ a : P.Space D, ∃ x ∈ T, ∃ g, a.val = Quotient.mk _ (Y.acts x g) := by
  let t := fun x => P.cochainClass (P.discrepancy D x)
  let U := t '' {x | P.Admissible D x}
  have hU : U.Countable := hc.mono (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, cochain_discrepancy hx, rfl⟩)
  have h : ∀ a : U, ∃ x, P.Admissible D x ∧ t x = a.val := fun a => a.property
  choose f hf ht using h
  have : Countable U := hU.to_subtype
  refine ⟨Set.range f, Set.countable_range f, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact hf a
  · intro a
    obtain ⟨y, hy⟩ := Quotient.exists_rep a.val
    let c : U := ⟨t y, y, a.property y hy, rfl⟩
    refine ⟨f c, Set.mem_range_self _, ?_⟩
    rw [← hy]
    apply Y.acts_of_cochainClass
    change P.discrepancy D y ∈ t (f c)
    rw [ht]
    exact ⟨1, (wideMap P.i).range.one_mem, fun σ => by simp⟩

theorem exists_of_cochain_count (hG : IsConnectedReductive G) (hq : D.IsSpecialPoint q)
    (ht : ConnectedTamagawaStatement.{u}) (hs : SpecialSpaceStatement.{u})
    (hm : SpecialTransportStatement.{u}) (hc : SpecialDiscrepancyCountStatement.{u}) :
    ∃ dx : P.Volume D, Y.Measures dx := by
  have := Y.reductive.isAffineHom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have := Y.reductive.smooth
  obtain ⟨db, hdb, -⟩ := (ht Y.reductive).2.2.2
  have : db.IsHaarMeasure := tamagawa_haar hdb
  have : (Measure.haar : AdelicMeasure Y.B).IsMulRightInvariant :=
    AdelicGroupPoints.adelicHaarUnimodularity.2 F Y.B Y.reductive
  have hu : db.IsMulRightInvariant := by
    rw [Measure.isMulLeftInvariant_eq_smul db (Measure.haar : AdelicMeasure Y.B)]
    infer_instance
  obtain ⟨T, hT, hTa, hTc⟩ := Y.countable_cover (hc hG D P hq)
  have hd := (hm hG D P hq).2 Y
  exact Y.exists_measures (hs hG D P hq).1.1 hT hTa hTc hdb hu
    (fun x hx => (hd x hx).1) (fun x hx => (hd x (hTa x hx)).2.exists)
    (fun _ _ _ _ hx _ e he hm => IsTransport.map_conjugate hx hm e he)

end Inner

namespace Volume

variable {dx dx' : P.Volume D} {dz : Q.Volume D}

theorem regular_of_tamagawa (hG : IsConnectedReductive G) (hq : D.IsSpecialPoint q)
    (hs : SpecialSpaceStatement.{u}) (hm : SpecialTransportStatement.{u})
    (hx : dx.Tamagawa) : dx.Regular := by
  obtain ⟨Y, hY⟩ := hx
  exact Y.regular_of_measures (hs hG D P hq).1.1 (fun x hx => ((hm hG D P hq).2 Y x hx).1) hY

/-- Compare the two Weil integrals at a single pair of corresponding points. -/
theorem matched_of_projection {Y : P.Inner D} {Z : Q.Inner D} {e : P.Space D ≃ Q.Space D}
    {a : P.Space D} {x : WidePoints P.H} {z : WidePoints Q.H} (hx : Quotient.mk _ x = a.val)
    (hc : IsClosed (Y.stabilizer x : Set (AdelicGroupPoints F Y.B)))
    (hc' : IsClosed (Z.stabilizer z : Set (AdelicGroupPoints F Z.B)))
    {db : AdelicMeasure Y.B} {db' : AdelicMeasure Z.B} (hb : IsConnectedTamagawa db)
    (hb' : IsConnectedTamagawa db') (hY : Y.MeasuredOrbit dx db x) (hZ : Z.MeasuredOrbit dz db' z)
    (hp : ∀ (m : Measure (Y.stabilizer x)) (m' : Measure (Z.stabilizer z)),
      Y.IsTransport x m → Z.IsTransport z m' → CommonProjection e Y Z x z db db' m m') :
    letI := dx.topology
    letI := dz.topology
    letI := borel (P.Space D)
    letI := borel (Q.Space D)
    MatchedMeasureCharts.{u} e dx.measure dz.measure a := by
  let := dx.topology
  let := dz.topology
  let := borel (P.Space D)
  let := borel (Q.Space D)
  have := Y.reductive.isAffineHom
  have := Z.reductive.isAffineHom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have : IsAffine Z.B.X.left := isAffine_of_isAffineHom Z.B.X.hom
  have := Y.reductive.smooth
  have := Z.reductive.smooth
  let := borel (Y.Orbit x)
  let := borel (Z.Orbit z)
  have : BorelSpace (Y.Orbit x) := ⟨rfl⟩
  have : BorelSpace (Z.Orbit z) := ⟨rfl⟩
  obtain ⟨m, ν, f, hi, ht, hf, hfg, hν, hνf⟩ := hY
  obtain ⟨m', ν', f', hi', ht', hf', hfg', hν', hνf'⟩ := hZ
  obtain ⟨C, hC, J, p, s, dc, dj, hj, hr, hp, hs, he⟩ := hp m m' ht ht'
  have := hC.isAffineHom
  have : IsAffine C.X.left := isAffine_of_isAffineHom C.X.hom
  have := hC.smooth
  have := tamagawa_haar hb
  have := tamagawa_haar hb'
  have := ht.1
  have := ht'.1
  refine MatchedMeasureCharts.of_projections hp hs hc hc' hν hν' hf hf' hνf hνf' ?_ ?_
  · exact fun c => he c _ _ (hfg _) (hfg' _)
  · have h1 := hfg 1
    rw [Y.acts_one] at h1
    exact Subtype.ext (hx.symm.trans h1.symm)

/-- The common kernel normalizations give the measure comparison even if the
common projections cover only open parts of the respective orbits. -/
theorem compare_of_tamagawa (hG : IsConnectedReductive G) (hq : D.IsSpecialPoint q)
    (hs : SpecialSpaceStatement.{u}) (hm : SpecialTransportStatement.{u})
    (hp : SpecialEnlargementProjectionStatement.{u}) {y : Geom L.group}
    (hx : dx.Tamagawa) (hz : dz.Tamagawa) (hy : D.Identifies q r y) : dx.Compare dz y := by
  have hr : D.IsSpecialPoint r := by
    obtain ⟨_, A, B, _, hB, _, h, -⟩ := hy
    exact ⟨B, hB, h⟩
  have hreg := regular_of_tamagawa hG hr hs hm hz
  obtain ⟨Y, -, db, hb, hY⟩ := hx
  obtain ⟨Z, -, db', hb', hZ⟩ := hz
  obtain ⟨e, hrel, hend, he⟩ := hp hG D P hq Q y hy
  let := dx.topology
  let := dz.topology
  let := borel (P.Space D)
  let := borel (Q.Space D)
  have : BorelSpace (P.Space D) := ⟨rfl⟩
  have : BorelSpace (Q.Space D) := ⟨rfl⟩
  have : SecondCountableTopology (Q.Space D) := hreg.2.2.1
  have h : ∀ a, MatchedMeasureCharts.{u} e dx.measure dz.measure a := by
    intro a
    obtain ⟨x, hx⟩ := Quotient.exists_rep a.val
    obtain ⟨z, hz⟩ := Quotient.exists_rep (e a).val
    have hxa := a.property x hx
    have hza := (e a).property z hz
    exact matched_of_projection hx ((hm hG D P hq).2 Y x hxa).1 ((hm hG D Q hr).2 Z z hza).1
      hb hb' (hY x hxa) (hZ z hza) (fun m m' => he Y Z a x z hx hz db db' m m' hb hb')
  exact ⟨MatchedMeasureCharts.homeomorph h, MatchedMeasureCharts.measurePreserving h, hrel, hend⟩

/-- The section graph determines the map, so two comparisons to a fixed
volume determine equal topologies and equal Borel measures on the source. -/
theorem eq_of_compare {y : Geom L.group} (hx : dx.Compare dz y) (hx' : dx'.Compare dz y) :
    dx = dx' := by
  obtain ⟨t, m⟩ := dx
  obtain ⟨t', m'⟩ := dx'
  obtain ⟨e, he, hr, -⟩ := hx
  obtain ⟨f, hf, hs, -⟩ := hx'
  have hef : (e : P.Space D → Q.Space D) = f :=
    funext fun a => (hr a (f a)).mp ((hs a (f a)).mpr rfl)
  have ht : t = t' := by
    have heq := @Homeomorph.induced_eq _ _ t dz.topology e
    rw [hef] at heq
    exact heq.symm.trans (@Homeomorph.induced_eq _ _ t' dz.topology f)
  subst t'
  let := t
  let := dz.topology
  let := borel (P.Space D)
  let := borel (Q.Space D)
  have : BorelSpace (P.Space D) := ⟨rfl⟩
  have : BorelSpace (Q.Space D) := ⟨rfl⟩
  have heq : m.map e = m'.map f := he.map_eq.trans hf.map_eq.symm
  rw [hef] at heq
  have hmf : MeasurableEmbedding (f : P.Space D → Q.Space D) :=
    f.toMeasurableEquiv.measurableEmbedding
  exact congrArg (Volume.mk t) (hmf.map_injective heq)

theorem eq_of_tamagawa (hG : IsConnectedReductive G) (hq : D.IsSpecialPoint q)
    (hs : SpecialSpaceStatement.{u}) (hm : SpecialTransportStatement.{u})
    (hp : SpecialEnlargementProjectionStatement.{u}) (hx : dx.Tamagawa) (hx' : dx'.Tamagawa) :
    dx = dx' := by
  have hy : D.Identifies q q 1 := by
    obtain ⟨A, ha, hs⟩ := hq
    refine ⟨?_, A, A, ha, ha, hs, hs, fun σ => ?_⟩
    · rw [Endoscopy.TwistedSpace.conj, inv_one, Endoscopy.TwistedSpace.one_left,
        Endoscopy.TwistedSpace.right_one]
    · simp
  exact eq_of_compare (compare_of_tamagawa hG hq hs hm hp hx hx hy)
    (compare_of_tamagawa hG hq hs hm hp hx' hx hy)

end Volume

namespace Inner

variable {Y : P.Inner D} {w : Geom L.group}

/-- Read the trace test and the two cohomological normalizations from the respective
transport and connected Tamagawa predicates. -/
theorem IsTransport.at_base (hG : IsConnectedReductive G) (hq : D.IsSpecialPoint q)
    (hd : InnerTamagawaDensityStatement.{u}) (hx : P.Admissible D (P.constantPoint w))
    {A : GroupScheme (Spec (CommRingCat.of F))} (hA : IsConnectedReductive A)
    {a : A ⟶ Y.B} (ha : IsClosedSubgroup a) (hi : Y.BaseIdentification w a)
    {da : AdelicMeasure A} (hda : IsConnectedTamagawa da)
    {m : Measure (Y.stabilizer (P.constantPoint w))} (hm : Y.IsTransport (P.constantPoint w) m) :
    m.map Subtype.val = da.map (AdelicGroupPoints.map F A Y.B a) := by
  obtain ⟨_, v, hv, hv'⟩ := hda
  obtain ⟨h, _, di, n, ρ, τ, s, f, U, V, b, ⟨_, u, hu, hu'⟩, he, hf, hb, _, hl⟩ := hm
  exact hd hG D P hq Y w hx hA a ha hi da di v u hv hv' hu hu' m
    ⟨n, ρ, τ, s, f, U, V, b, he, hf, hb⟩ h hl

/-- Point normalization test. With the identity as the rational subgroup,
the actual measured orbit assigns mass one to the base point. -/
theorem MeasuredOrbit.point_mass (hG : IsConnectedReductive G) (hq : D.IsSpecialPoint q)
    (hd : InnerTamagawaDensityStatement.{u}) (hi : Y.BaseIdentification w (𝟙 Y.B))
    {a : P.Space D} (ha : Quotient.mk _ (P.constantPoint w) = a.val)
    {db : AdelicMeasure Y.B} (hb : IsConnectedTamagawa db) {dx : P.Volume D}
    (hm : Y.MeasuredOrbit dx db (P.constantPoint w)) : dx.measure {a} = 1 := by
  let := dx.topology
  have := Y.reductive.isAffineHom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have := Y.reductive.smooth
  have := tamagawa_haar hb
  let x := P.constantPoint w
  let := borel (Y.Orbit x)
  have : BorelSpace (Y.Orbit x) := ⟨rfl⟩
  have hid : (AdelicGroupPoints.map F Y.B Y.B (𝟙 Y.B) : AdelicGroupPoints F Y.B → _) = id := by
    funext g
    simp [affinePointsTarget_apply]
  have ht : Y.stabilizer x = ⊤ := by
    rw [hi.1]
    exact top_unique fun g _ => ⟨g, congrFun hid g⟩
  obtain ⟨m, ν, e, hr, htr, _, he, hν, hmass⟩ := hm
  have := htr.1
  have hp := IsTransport.at_base (a := 𝟙 Y.B) hG hq hd (a.property _ ha) Y.reductive
    (IsClosedSubgroup.of_iso (Iso.refl _)) hi hb htr
  rw [hid, Measure.map_id] at hp
  have h1 := (hν.full_mass_one_iff ht).mpr hp
  have he1 : e (Y.orbitMap x 1) = a := Subtype.ext ((he 1).trans (by rw [acts_one]; exact ha))
  have hset : e '' Set.univ = {a} := by
    ext b
    constructor
    · rintro ⟨z, _, rfl⟩
      obtain ⟨g, rfl⟩ := Quotient.exists_rep z
      have hg : Y.orbitMap x g = Y.orbitMap x 1 :=
        Quotient.sound (QuotientGroup.rightRel_apply.mpr (by rw [ht]; exact Subgroup.mem_top _))
      exact (congrArg e hg).trans he1
    · rintro (rfl : b = a)
      exact ⟨_, Set.mem_univ _, he1⟩
  rw [← hset, ← hmass _ MeasurableSet.univ, h1]

end Inner

private theorem measure_of_equal_subgroups {B : Type*} [Group B] [TopologicalSpace B]
    [MeasurableSpace B] {H K : Subgroup B} (h : H = K)
    (m : Measure K) (hm : m.IsHaarMeasure) (hr : m.IsMulRightInvariant) :
    ∃ d : Measure H, (d.IsHaarMeasure ∧ d.IsMulRightInvariant) ∧
      d.map Subtype.val = m.map Subtype.val := by
  subst K
  exact ⟨m, ⟨hm, hr⟩, rfl⟩

namespace RationalFrame

variable {hG : IsConnectedReductive G} {p : rationalPoints G}
  {T : TorusResolution (stableι hG θ p)} {O : AdelicPair T}
  {W : RationalFrame P D O} {w : Geom L.group}
  {dc : CosetMeasure (stableι hG θ p)} {dx : P.Volume D}
  {e : AdelicCoset (stableι hG θ p) ≃ P.Space D}

set_option backward.isDefEq.respectTransparency false in
theorem Realizes.stab_eq (h : W.Realizes w) (x : O.Rep) :
    O.stab x = W.model.stabilizer (W.lift w x) := by
  ext g
  rw [O.mem_stab, W.model.mem_stabilizer, h.2.1, lift]
  simp only [map_mul, map_inv, mul_inv_rev, mul_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem Realizes.mk_lift (h : W.Realizes w) {x y : O.Rep} {g : AdelicGroupPoints F O.H}
    (hxy : y.val * (x.val * extend O.H g)⁻¹ ∈ (wideMap O.a).range) :
    (Quotient.mk _ (W.lift w y) : LeftQuotient (wideMap P.i).range) =
      Quotient.mk _ (W.model.acts (W.lift w x) g) := by
  apply Eq.symm
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  have hm := (h.2.1 _).mp hxy
  simp only [lift, Inner.acts, map_mul, map_inv, mul_inv_rev, mul_assoc] at hm ⊢
  exact hm

theorem Realizes.admissible (h : W.Realizes w)
    (he : ∀ c x, Quotient.mk _ x = (e c).val ↔ P.Corresponds D w c x)
    {db : AdelicMeasure O.H} {d : O.Family} {x : O.Rep} (hf : O.MeasuredFibre dc db d x) :
    P.Admissible D (W.lift w x) := by
  obtain ⟨a, _, _, _, ha, -⟩ := hf
  have hex := (he _ _).mpr (h.2.2 x 1 _ ((ha 1 (a (O.project x 1))).mpr rfl))
  erw [Inner.acts_one] at hex
  exact (e _).property _ hex

/-- Compare the entire ordinary family of stabilizer measures to the special transports.
The equality is expressed on the ambient group to avoid any choice of subgroup coordinates. -/
theorem Realizes.transport (h : W.Realizes w) (hq : D.IsSpecialPoint q)
    (hp : IsQuasiSemisimple θ p) (ht : ConnectedTamagawaStatement.{u})
    (hm : SpecialTransportStatement.{u}) (ho : AdelicTransportStatement.{u})
    (hd : InnerTamagawaDensityStatement.{u}) (hl : SpecialOnePlaceDensityStatement.{u})
    (hw : P.Admissible D (P.constantPoint w))
    (ha : ∀ x : O.Rep, P.Admissible D (W.lift w x)) {d : O.Family} (hd' : O.IsTransport d) :
    ∀ (x : O.Rep) (m : Measure (W.model.stabilizer (W.lift w x))),
      W.model.IsTransport (W.lift w x) m → O.push d x = W.push w x m := by
  have := O.reductive.isAffineHom
  have : IsAffine O.H.X.left := isAffine_of_isAffineHom O.H.X.hom
  have := O.reductive.smooth
  have htr := fun x : O.Rep => ((hm hG D P hq).2 W.model _ (ha x)).2
  choose m hm₁ using fun x => (htr x).exists
  have hmeas (x : O.Rep) : ∃ l : Measure (O.stab x), (l.IsHaarMeasure ∧ l.IsMulRightInvariant) ∧
      l.map Subtype.val = W.push w x (m x) :=
    measure_of_equal_subgroups (h.stab_eq x) (m x) (hm₁ x).1 (hm₁ x).2.1
  choose l hhaar hpush using hmeas
  have he : ∀ x, O.push l x = W.push w x (m x) := hpush
  obtain ⟨da, hda, -⟩ := (ht O.connected).2.2.2
  have hbase : ∀ (z : WidePoints P.H) (b : Measure (W.model.stabilizer z)),
      z = P.constantPoint w → W.model.IsTransport z b →
      b.map Subtype.val = da.map (AdelicGroupPoints.map F O.A O.H O.a) := by
    rintro _ b rfl hb
    exact Inner.IsTransport.at_base hG hq hd hw O.connected O.closedA h.1 hda hb
  have hl' : O.IsTransport l := by
    refine ⟨hhaar, ⟨da, hda, ?_⟩, ?_, ?_⟩
    · intro x hx
      rw [he]
      exact hbase _ _ (by erw [lift, hx, map_one, mul_one]) (hm₁ x)
    · intro x y g hxy
      have : IsAffine W.model.B.X.left := ‹IsAffine O.H.X.left›
      have hx := h.mk_lift hxy
      let c := W.model.conjStabilizer hx
      have hc := W.model.conjStabilizer_apply hx
      have hc' := Inner.IsTransport.map_conjugate hx (hm₁ x) c hc
      have hy := (htr y).unique (hm₁ y) hc'
      rw [he, he, hy]
      have hmap := TraceDensity.map_conjugate_val (m x) c g⁻¹
        (fun a => by erw [inv_inv]; exact hc a)
      refine hmap.trans ?_
      exact congrArg (fun f => (W.push w x (m x)).map f) (funext fun (z : AdelicGroupPoints F O.H) => by
        change g⁻¹ * z * (g⁻¹)⁻¹ = g⁻¹ * z * g
        rw [inv_inv])
    · intro x y v hv n ρ hρ C hk hn
      rw [he, he]
      exact hl hG D P hq p w T O W h x y v hv _ _ (hm₁ x) (hm₁ y) n ρ hρ C hk hn
  obtain rfl := (ho hG θ p hp T O).2.unique hd' hl'
  intro x b hb
  rw [(htr x).unique hb (hm₁ x)]
  exact he x

end RationalFrame

/-- Uniqueness in the Weil formula on equal stabilizers. The pushforwards
are compared inside the common ambient group. -/
private theorem charts_of_equal_subgroups {B : Type u} [Group B] [TopologicalSpace B]
    [IsTopologicalGroup B] [LocallyCompactSpace B] [MeasurableSpace B] [BorelSpace B]
    {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Z] [BorelSpace Z] {e : X ≃ Z} {dx : Measure X} {dz : Measure Z}
    {H K : Subgroup B} (h : H = K) (hc : IsClosed (H : Set B))
    {m : Measure H} {n : Measure K} [m.IsHaarMeasure] [m.IsMulRightInvariant]
    [n.IsMulRightInvariant] (hm : m.map Subtype.val = n.map Subtype.val)
    {db : Measure B} {a : LeftQuotient H → X} {b : LeftQuotient K → Z}
    (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b)
    (he : ∀ g : B, e (a (Quotient.mk _ g)) = b (Quotient.mk _ g))
    {x : X} (hx : x ∈ Set.range a) :
    letI := borel (LeftQuotient H)
    letI := borel (LeftQuotient K)
    letI : BorelSpace (LeftQuotient H) := ⟨rfl⟩
    letI : BorelSpace (LeftQuotient K) := ⟨rfl⟩
    ∀ (v : Measure (LeftQuotient H)) (v' : Measure (LeftQuotient K)),
      IsCompatible H db m v → IsCompatible K db n v' →
      (∀ s, MeasurableSet s → v s = dx (a '' s)) →
      (∀ s, MeasurableSet s → v' s = dz (b '' s)) → MatchedMeasureCharts.{u} e dx dz x := by
  subst K
  have hi : MeasurableEmbedding (Subtype.val : H → B) :=
    MeasurableEmbedding.subtype_coe hc.measurableSet
  obtain rfl := hi.map_injective hm
  have heq : e ∘ a = b := by
    funext q
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    exact he g
  let := borel (LeftQuotient H)
  have : BorelSpace (LeftQuotient H) := ⟨rfl⟩
  intro v v' hv hv' h₁ h₂
  obtain rfl := hv.unique hc hv'
  refine ⟨LeftQuotient H, inferInstance, a, hx, ha, by rw [heq]; exact hb, fun s hs => ?_⟩
  rw [heq, ← h₁ s hs, ← h₂ s hs]

namespace RationalFrame

variable {hG : IsConnectedReductive G} {p : rationalPoints G}
  {T : TorusResolution (stableι hG θ p)} {O : AdelicPair T}
  {W : RationalFrame P D O} {w : Geom L.group}
  {dc : CosetMeasure (stableι hG θ p)} {dx : P.Volume D}
  {e : AdelicCoset (stableι hG θ p) ≃ P.Space D}

/-- The section formula identifies the two open orbit maps pointwise. -/
theorem Realizes.matched (h : W.Realizes w)
    (he : ∀ c x, Quotient.mk _ x = (e c).val ↔ P.Corresponds D w c x)
    {x : O.Rep} (hc : IsClosed (O.stab x : Set (AdelicGroupPoints F O.H)))
    {d : O.Family} (hd : (d x).IsHaarMeasure)
    (hm : ∀ m, W.model.IsTransport (W.lift w x) m → O.push d x = W.push w x m)
    {db : AdelicMeasure O.H} (hf : O.MeasuredFibre dc db d x)
    (ho : W.model.MeasuredOrbit dx db (W.lift w x))
    {c : AdelicCoset (stableι hG θ p)} {g : AdelicGroupPoints F O.H}
    (hg : O.Presents c (x.val * extend O.H g)) :
    letI := dc.topology
    letI := dx.topology
    letI := borel (AdelicCoset (stableι hG θ p))
    letI := borel (P.Space D)
    MatchedMeasureCharts.{u} e dc.measure dx.measure c := by
  let := dc.topology
  let := dx.topology
  let := borel (AdelicCoset (stableι hG θ p))
  let := borel (P.Space D)
  have : BorelSpace (AdelicCoset (stableι hG θ p)) := ⟨rfl⟩
  have : BorelSpace (P.Space D) := ⟨rfl⟩
  have := O.reductive.isAffineHom
  have : IsAffine O.H.X.left := isAffine_of_isAffineHom O.H.X.hom
  have := O.reductive.smooth
  obtain ⟨a, v, hr, ha, hap, hv, hvd⟩ := hf
  obtain ⟨m, v', b, hr', ht, hb, hbp, hv', hvd'⟩ := ho
  have heq : ∀ k : AdelicGroupPoints F O.H,
      e (a (O.project x k)) = b (W.model.orbitMap (W.lift w x) k) := by
    intro k
    have hp := (hap k (a (O.project x k))).mpr rfl
    exact Subtype.ext (((he _ _).mpr (h.2.2 x k _ hp)).symm.trans (hbp k).symm)
  let K : Subgroup (AdelicGroupPoints F O.H) := W.model.stabilizer (W.lift w x)
  let n : Measure K := m
  have : n.IsMulRightInvariant := hr'
  exact charts_of_equal_subgroups (db := db) (m := d x) (K := K) (n := n) (h.stab_eq x) hc (hm m ht)
    ha hb heq ⟨_, (hap g c).mp hg⟩ v v' hv hv' hvd hvd'

end RationalFrame

/-- Upgrade the rational set comparison to a measure-preserving homeomorphism. -/
theorem Volume.atRational_of_measures {hG : IsConnectedReductive G} {p : rationalPoints G}
    {w : Geom L.group} (hq : D.IsSpecialPoint q) (hp : IsQuasiSemisimple θ p)
    (ht : ConnectedTamagawaStatement.{u}) (hm : SpecialTransportStatement.{u})
    (ho : AdelicTransportStatement.{u}) (hd : InnerTamagawaDensityStatement.{u})
    (hl : SpecialOnePlaceDensityStatement.{u}) (hr : P.RationalComparison D hG p w)
    {T : TorusResolution (stableι hG θ p)} {O : AdelicPair T} {W : RationalFrame P D O}
    (hW : W.Realizes w) {dc : CosetMeasure (stableι hG θ p)} {dx : P.Volume D}
    (hc : O.Measures dc) (hx : W.model.Measures dx) (hreg : dx.Regular) : dx.AtRational dc w := by
  obtain ⟨⟨a, ha, -⟩, e, he, hend⟩ := hr
  obtain ⟨-, ⟨_, _, hcov⟩, db, d, hb, htr, hf⟩ := hc
  obtain ⟨-, db', hb', horb⟩ := hx
  have hbq : db = db' := (ht O.reductive).2.2.2.unique hb hb'
  subst db'
  have had := fun x => hW.admissible he (hf x)
  have hpush := hW.transport hq hp ht hm ho hd hl (a.property _ ha) had htr
  let := dc.topology
  let := dx.topology
  let := borel (AdelicCoset (stableι hG θ p))
  let := borel (P.Space D)
  have : BorelSpace (AdelicCoset (stableι hG θ p)) := ⟨rfl⟩
  have : BorelSpace (P.Space D) := ⟨rfl⟩
  have : SecondCountableTopology (P.Space D) := hreg.2.2.1
  have h : ∀ c, MatchedMeasureCharts.{u} e dc.measure dx.measure c := by
    intro c
    obtain ⟨x, _, g, hg⟩ := hcov c
    exact hW.matched he ((ho hG θ p hp T O).1 x) (htr.1 x).1 (hpush x) (hf x) (horb _ (had x)) hg
  exact ⟨MatchedMeasureCharts.homeomorph h, MatchedMeasureCharts.measurePreserving h, he, hend⟩

end Enlargement

open Enlargement

/-- Count the realized cochain classes, glue the orbit charts, and compare
the results through common projections and rational coordinates. -/
theorem specialMeasureReduction : SpecialMeasureReductionStatement.{u} := by
  intro ht hs hm hh ho hc hp hd hf hl F _ _ G hG θ L D q M R P hq
  have hex := fun Y : P.Inner D => Y.exists_of_cochain_count hG hq ht hs hm hc
  obtain ⟨Y⟩ := (hm hG D P hq).1
  obtain ⟨dx₀, h₀⟩ := hex Y
  have hu : ∀ {dx dz : P.Volume D}, dx.Tamagawa → dz.Tamagawa → dx = dz :=
    fun {_ _} => Volume.eq_of_tamagawa hG hq hs hm hp
  refine ⟨⟨dx₀, ⟨Y, h₀⟩, fun _ hx => hu hx ⟨Y, h₀⟩⟩, ?_⟩
  intro dx hx
  have hreg := Volume.regular_of_tamagawa hG hq hs hm hx
  have hall : ∀ Z : P.Inner D, Z.Measures dx := by
    intro Z
    obtain ⟨dz, hz⟩ := hex Z
    rw [hu hx ⟨Z, hz⟩]
    exact hz
  refine ⟨hreg, hall, ?_, ?_⟩
  · intro r N S Q dz y hz hy
    exact Volume.compare_of_tamagawa hG hq hs hm hp hx hz hy
  intro p w hqss hw ha dc hdc
  have hr := (hs hG D P hq).2 p w hqss hw ha
  obtain ⟨T, O, W, hW⟩ := hf hG D P hq p w hqss hw ha
  have hO := ((hh hG θ p hqss).2 dc hdc).2.2 T O
  exact Volume.atRational_of_measures hq hqss ht hm ho hd hl hr hW hO (hall W.model) hreg

end Langlands.Stabilization.TwistedElliptic
