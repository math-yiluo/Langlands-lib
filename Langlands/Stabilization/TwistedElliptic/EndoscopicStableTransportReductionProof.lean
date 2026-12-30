import Langlands.Stabilization.TwistedElliptic.EndoscopicStableTransportReduction
import Langlands.Stabilization.TwistedElliptic.OrbitalNeutralComparison
import Langlands.Stabilization.TwistedElliptic.EllipticTransport
import Langlands.Stabilization.TwistedElliptic.CriterionAdelic
import Langlands.Stabilization.TwistedElliptic.CriterionRational
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.Stabilization.TwistedElliptic.SpecialRational
import Langlands.Stabilization.TwistedElliptic.ConnectedEnlargementProof
import Langlands.Stabilization.TwistedElliptic.SpecialCentreProof
import Langlands.Stabilization.TwistedElliptic.StableGroupTorus
import Langlands.Stabilization.TwistedElliptic.StableGroupGalois
import Langlands.Stabilization.TwistedElliptic.AdelicCosetEndpointProof
import Langlands.GroupScheme.Rational.QuasiSplitClosurePinningProof
import Langlands.GroupScheme.Reductive.PinnedIsomorphismFunctoriality

/-! # Transport between rational origins on the endoscopic central form -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global GaloisH1 Adelic Centralizer Endoscopy Endoscopy.SimultaneousTransfer

universe u

set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}

namespace EllipticEndoscopy

variable (A : EllipticEndoscopy L)

/-- The underlying quasi-split group with trivial twisting automorphism. -/
def untwisted : QuasiSplitChart F where
  group := A.M.group
  quasiSplit := A.H.quasiSplit
  twist := Iso.refl _
  preservesSplitting := by
    let := A.M.reductive.isAffineHom
    obtain ⟨d⟩ := quasiSplitClosurePinning F (AlgebraicClosure F) A.M.group A.H.quasiSplit
    exact ⟨d, SplitPinning.Iso.refl d.pinning, (Functor.mapIso_refl _ _).symm⟩

variable {A} {D : TwistedInnerForm θ L} {p q : A.M.FPoints D}

omit [NumberField F] in
private theorem geomIso_id (x : Geom G) :
    geomIso (Iso.refl (overClosure G)) x = x := by
  change geomEquiv G (rationalPoints.map (𝟙 (overClosure G)) ((geomEquiv G).symm x)) = x
  exact (geomEquiv G).apply_symm_apply x

private theorem point_descent (p : A.M.FPoints D) (σ : Gal F) :
    σ • p.val = A.M.z D σ * p.val :=
  inv_mul_eq_iff_eq_mul.mp (p.property σ)

namespace OrbitalData

variable (m : A.OrbitalData D p)

private theorem adjoint_geom :
    (GroupScheme.baseChange (toAlgebraicClosure F)).map m.origin.φ.hom =
      ((overClosure A.M.group).innerIso ((geomEquiv A.M.group).symm p.val)).hom := by
  have := A.M.reductive.isAffineHom
  have := A.M.reductive.smooth
  have : Smooth (overClosure A.M.group).X.hom := IdentityComponent.smooth_baseChange A.M.group
    (algebraMap F (AlgebraicClosure F))
  have : IsReduced (overClosure A.M.group).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      (AlgebraicClosure F) (overClosure A.M.group).X.left (overClosure A.M.group).X.hom
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro t
  have ht := geomEquiv_symm_onPoints m.origin.φ.hom (geomEquiv A.M.group t)
  rw [m.origin.adjoint, map_mul, map_mul, map_inv, MulEquiv.symm_apply_apply] at ht
  rw [comp_innerIso_hom, constantPoint_self]
  exact ht.symm

/-- The chart at the unit for the rational adjoint automorphism. Its descent
cochains are independent of the chosen rational origin. -/
def innerForm : TwistedInnerForm m.origin.φ A.untwisted where
  groupIso := Iso.refl _
  origin := p.val
  compatible := by
    apply Iso.ext
    simp only [untwisted, Iso.trans_hom, Iso.refl_hom, Functor.mapIso_refl,
      Category.id_comp, Category.comp_id]
    exact m.adjoint_geom
  u := fun _ => 1
  z := A.M.z D
  u_cont := IsLocallyConstant.const 1
  z_cont := A.M.z_cont D
  z_central := A.M.z_central D
  defect_central := by
    intro σ τ
    simp only [defect, smul_one, inv_one, mul_one]
    exact Subgroup.one_mem _
  defect_eq := by
    intro σ τ
    simp only [defect, A.M.z_cocycle, smul_one, inv_one, mul_one, mul_inv_cancel, map_one]
  group_descent := by
    intro σ x
    simp only [untwisted, geomIso_id, one_mul, inv_one, mul_one]
  space_descent := by
    intro σ x
    change geomIso (Iso.refl _) (σ • x) * p.val = (A.M.z D σ)⁻¹ *
      (((1 : Geom A.M.group)⁻¹)⁻¹ * (σ • (geomIso (Iso.refl _) x * p.val)) *
        geomAut (Iso.refl (A.M.group)) (1⁻¹))
    simp only [geomIso_id, inv_one, map_one, mul_one, one_mul]
    rw [smul_mul', point_descent,
      ← mul_assoc (σ • x), ← (commute_of_mem_center (A.M.z_central D σ) (σ • x)).eq,
      mul_assoc, inv_mul_cancel_left]

end OrbitalData

private theorem untwisted_action (r : Geom A.M.group) :
    (A.untwisted.actionAt r).hom =
      ((overClosure A.M.group).innerIso ((geomEquiv A.M.group).symm r)).hom := by
  simp only [untwisted, QuasiSplitChart.actionAt, QuasiSplitChart.twistClosure,
    adjointAt, Iso.trans_hom, Functor.mapIso_refl, Iso.refl_hom, Category.id_comp]

private theorem chart_I (T : QuasiSplitChart F) (r : Geom T.group) :
    T.I r = (stablePoints T.reductiveClosure T.twistClosure
      ((geomEquiv T.group).symm r)).map (geomEquiv T.group).toMonoidHom := rfl

private theorem endoscopic_I (r : Geom A.M.group) :
    A.stableGroup r = (stablePoints A.geomReductive (Iso.refl _)
      ((geomEquiv A.M.group).symm r)).map (geomEquiv A.M.group).toMonoidHom := rfl

private theorem untwisted_I (r : Geom A.M.group) :
    A.untwisted.I r = A.stableGroup r := by
  rw [chart_I, endoscopic_I]
  have ht : A.untwisted.twistClosure = Iso.refl (overClosure A.M.group) :=
    Functor.mapIso_refl _ _
  rw [ht]
  rfl

private theorem pair_le_stableGroup {r : Geom A.M.group} (P : A.untwisted.PreservedPair r) :
    A.untwisted.pairTorus r P ≤ A.stableGroup r := by
  let y := (geomEquiv A.M.group).symm r
  have ht : P.t ≫ ((overClosure A.M.group).innerIso y).hom = P.t := by
    have h := PreservedPairCentre.pair_centralizes A.geomReductive P.pair 1 y
      (by rw [one_smul, SubgroupFunctor.basePoint_smul_range, ← untwisted_action (A := A)]
          exact P.preservesBorel)
      (by rw [one_smul, SubgroupFunctor.basePoint_smul_range, ← untwisted_action (A := A)]
          exact P.preservesTorus)
    rwa [inv_one, one_mul] at h
  obtain ⟨b, hb⟩ := StableGroupTorus.exists_of_commute A.geomReductive P.pair.2.1 y (by
    intro s
    have e := congrArg (fun f => rationalPoints.map f s) ht
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc] at e
    have hconj := comp_innerIso_hom (overClosure A.M.group) y _ (rationalPoints.map P.t s)
    rw [constantPoint_self] at hconj
    exact hconj.symm.trans e)
  rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
  have hs := StableGroupTorus.torus_mem_stablePoints A.geomReductive P.pair.2.1 s b
  rw [hb] at hs
  exact ⟨_, hs, rfl⟩

private theorem central_mem_J {r z : Geom A.M.group} (P : A.untwisted.PreservedPair r)
    (hz : IsCentralPoint z) : z ∈ A.untwisted.J r := by
  obtain ⟨b, hb⟩ := StableGroupTorus.exists_of_commute A.geomReductive P.pair.2.1
    ((geomEquiv A.M.group).symm z) (by
      intro s
      apply (geomEquiv A.M.group).injective
      rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply,
        (commute_of_mem_center hz _).eq, mul_inv_cancel_right])
  rw [QuasiSplitChart.J_eq _ _ P]
  have hle : A.untwisted.pairTorus r P ≤
      A.untwisted.connectedPoints r ⊔ A.untwisted.pairTorus r P := le_sup_right
  apply hle
  refine ⟨_, ⟨b, rfl⟩, ?_⟩
  exact (congrArg (geomEquiv A.M.group) hb).trans ((geomEquiv A.M.group).apply_symm_apply z)

namespace OrbitalData

variable (m : A.OrbitalData D p)

include m in
private theorem preserved : Nonempty (A.untwisted.PreservedPair p.val) := by
  have h := m.origin.elliptic.1
  simp only [IsQuasiSemisimple, adjointAt, Iso.trans_hom, innerIso_one_hom,
    Category.comp_id, m.adjoint_geom] at h
  obtain ⟨B, T, b, t, hp, hb, ht⟩ := h
  exact ⟨⟨B, T, b, t, hp, by rw [untwisted_action (A := A)]; exact hb,
    by rw [untwisted_action (A := A)]; exact ht⟩⟩

include m in
private theorem semiSpecial : A.untwisted.SemiSpecial p.val := by
  obtain ⟨P⟩ := m.preserved
  have hJ : A.untwisted.J p.val = A.stableGroup p.val := by
    have hi := (specialCentre A.untwisted p.val ⟨P⟩).1
    have hn : A.untwisted.connectedPoints p.val ≤ A.untwisted.I p.val := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, (stableCentralizer A.untwisted.reductiveClosure A.untwisted.twistClosure
        ((geomEquiv A.untwisted.group).symm p.val)).2.2.2.2.2.1 hy, rfl⟩
    rw [untwisted_I (A := A)] at hn hi
    refine le_antisymm ?_ hi
    rw [QuasiSplitChart.J_eq _ _ P]
    exact sup_le hn (pair_le_stableGroup P)
  refine ⟨⟨P⟩, ?_, ?_⟩
  · have hs (σ : Gal F) (t : Geom A.M.group) (ht : t ∈ A.stableGroup p.val) :
        σ • t ∈ A.stableGroup p.val := by
      have h := A.smul_mem_stableGroup ht σ
      rwa [point_descent, A.stableGroup_central_mul (A.M.z_central D σ)] at h
    intro σ t
    rw [hJ]
    exact ⟨fun h => by simpa only [inv_smul_smul] using hs σ⁻¹ _ h, hs σ t⟩
  · intro σ
    change p.val * (σ • p.val)⁻¹ ∈ A.untwisted.centerJ p.val
    rw [point_descent, mul_inv_rev, mul_inv_cancel_left]
    have hz := A.M.z_central D σ
    exact (specialCentre A.untwisted p.val ⟨P⟩).2.2.1 _
      (Subgroup.inv_mem _ (central_mem_J P hz))
      (fun t _ => (commute_of_mem_center hz t).inv_left.eq)

/-- A stable conjugator supplies the same special point for both rational charts. -/
private theorem common_point (n : A.OrbitalData D q) (x : Geom A.M.group)
    (hx : x⁻¹ * p.val * x = q.val)
    (hs : ∀ σ : Gal F, x * (σ • x)⁻¹ ∈ A.stableGroup p.val)
    (hp : A.untwisted.SemiSpecial p.val) :
    n.innerForm.translate x (geometricPoint 1) = p.val ∧
    ∃ B : LPair n.innerForm, B.point = p.val ∧ B.Special ∧ n.innerForm.translatedCochain x = B.a := by
  have hI : ∀ σ, n.innerForm.translatedCochain x σ ∈ A.untwisted.I p.val := by
    intro σ
    rw [untwisted_I (A := A)]
    change x * 1 * (σ • x)⁻¹ ∈ A.stableGroup p.val
    rw [mul_one]
    exact hs σ
  have hc := specialCentre A.untwisted p.val hp.1
  refine ⟨?_, ⟨p.val, hp.1, _, n.innerForm.translatedCochain_isLocallyConstant x,
    fun σ => hc.1 (hI σ), n.innerForm.defect_translatedCochain x, ?_⟩, rfl,
      ⟨hp, fun σ => ⟨_, hI σ, fun _ _ => rfl⟩⟩, rfl⟩
  · have h1 : geometricPoint (1 : rationalPoints A.M.group) = 1 := by
      rw [geometricPoint, map_one, map_one]
    change (x⁻¹)⁻¹ * (geomIso (Iso.refl (overClosure A.M.group))
      (geometricPoint (1 : rationalPoints A.M.group)) * q.val) *
      geomAut (Iso.refl A.M.group) x⁻¹ = p.val
    rw [h1, map_one, one_mul, inv_inv, geomAut, Functor.mapIso_refl, geomIso_id, ← hx]
    group
  · intro σ
    rw [hc.2.1 _ (hI σ)]
    exact point_descent p σ

private theorem phi_eq (δ : AdelicGroupPoints F A.M.group) :
    m.innerForm.phiAdelic δ = (A.chart D (A.diagonalPoint D p) δ).val := by
  let e := Lie.affineBaseChangeEquiv F (AlgebraicClosure F) A.M.group (GeomAdeles F)
  change e (e.symm (extend A.M.group δ) ≫ 𝟙 _) * diagonal A.M.group p.val =
    extend A.M.group δ * diagonal A.M.group p.val
  rw [Category.comp_id, MulEquiv.apply_symm_apply]

section Comparison

variable {r : Geom A.M.group} {M : StableModel A.untwisted r} {R : TorusResolution M.i}
  {P : Enlargement M R}

set_option maxHeartbeats 1200000 in
/-- Neither admissibility nor the measured orbit conditions use the origin
or the adjoint automorphism once the cochains have been fixed. -/
private theorem same_measure (n : A.OrbitalData D q) (dx : P.Volume m.innerForm)
    (h : dx.Tamagawa) :
    (⟨dx.topology, dx.measure⟩ : P.Volume n.innerForm).Tamagawa := by
  obtain ⟨Y, hY⟩ := h
  exact ⟨⟨Y.B, Y.reductive, Y.e, Y.descent⟩, hY⟩

private theorem comparison (hm : SpecialMeasureStatement.{u}) (dx : P.Volume m.innerForm)
    (h : dx.Tamagawa) (w : Geom A.M.group)
    (hw : m.innerForm.translate w (geometricPoint 1) = r ∧
      ∃ B : LPair m.innerForm, B.point = r ∧ B.Special ∧ m.innerForm.translatedCochain w = B.a) :
    letI := m.dx.topology
    letI := dx.topology
    letI := borel (Kappa.Space m.unitPoint)
    letI := borel (P.Space m.innerForm)
    ∃ e : Kappa.Space m.unitPoint ≃ₜ P.Space m.innerForm,
      MeasurePreserving e m.dx.measure dx.measure ∧
      ∀ c y, Quotient.mk _ y = (e c).val →
        y * wideMap P.j (A.chart D (A.diagonalPoint D p) (Kappa.endpoint m.unitPoint c)).val *
          (wideMap P.twist.hom y)⁻¹ = wideMap P.j (diagonal A.M.group r) := by
  have hr : m.innerForm.IsSpecialPoint r := by
    obtain ⟨B, hb, hs, _⟩ := hw.2
    exact ⟨B, hb, hs⟩
  obtain ⟨e, he, -, hend⟩ := ((hm A.M.reductive m.innerForm P hr).2 dx h).2.2.2
    1 w m.origin.elliptic.1 hw.1 hw.2 m.dx m.normalized
  refine ⟨e, he, ?_⟩
  intro c y hy
  have hδ : P.endpoint m.innerForm (e c) = Kappa.endpoint m.unitPoint c :=
    (hend c _).mp (Classical.epsilon_spec
      (adelicCosetEndpoint A.M.reductive m.origin.φ 1 c).exists)
  have hd := (specialSpaceStatement A.M.reductive m.innerForm P hr).1
  have ht := (((hd.2.2 (e c)).2 y hy).1 _).mpr hδ.symm
  rw [← m.phi_eq]
  exact ht.1

end Comparison

set_option maxHeartbeats 1200000 in
/-- The two normalized spaces have a common measured model. -/
private theorem measured (hm : SpecialMeasureStatement.{u}) (n : A.OrbitalData D q)
    (h : A.Stable p.val q.val) :
    letI := m.dx.topology
    letI := n.dx.topology
    letI := borel (Kappa.Space m.unitPoint)
    letI := borel (Kappa.Space n.unitPoint)
    ∃ e : Kappa.Space m.unitPoint ≃ₜ Kappa.Space n.unitPoint,
      MeasurePreserving e m.dx.measure n.dx.measure ∧
      ∀ c, A.chart D (A.diagonalPoint D q) (Kappa.endpoint n.unitPoint (e c)) =
        A.chart D (A.diagonalPoint D p) (Kappa.endpoint m.unitPoint c) := by
  obtain ⟨x, hx, hs⟩ := h
  have hp := m.semiSpecial
  have h₁ := m.common_point (p := p) 1 (by simp) (by intro σ; simp) hp
  have h₂ := n.common_point x hx hs hp
  have hr : m.innerForm.IsSpecialPoint p.val := by
    obtain ⟨B, hb, hB, -⟩ := h₁.2
    exact ⟨B, hb, hB⟩
  have hP := connectedEnlargement m.innerForm p.val hr
  obtain ⟨M⟩ := hP.1
  obtain ⟨R⟩ := (hP.2 M).1
  obtain ⟨P⟩ := (hP.2 M).2 R
  obtain ⟨dx, hd⟩ := (hm A.M.reductive m.innerForm P hr).1.exists
  let dy : P.Volume n.innerForm := ⟨dx.topology, dx.measure⟩
  have hd' : dy.Tamagawa := m.same_measure n dx hd
  let := m.dx.topology
  let := n.dx.topology
  let := dx.topology
  let := dy.topology
  let := borel (Kappa.Space m.unitPoint)
  let := borel (Kappa.Space n.unitPoint)
  let := borel (P.Space m.innerForm)
  let := borel (P.Space n.innerForm)
  let : BorelSpace (Kappa.Space n.unitPoint) := ⟨rfl⟩
  let : BorelSpace (P.Space n.innerForm) := ⟨rfl⟩
  obtain ⟨a, ha, hA⟩ := m.comparison hm dx hd 1 h₁
  obtain ⟨b, hb, hB⟩ := n.comparison hm dy hd' x h₂
  refine ⟨a.trans b.symm, (MeasurePreserving.symm b.toMeasurableEquiv hb).comp ha, ?_⟩
  intro c
  let y := (a c).val.out
  have hy : Quotient.mk _ y = (a c).val := Quotient.out_eq _
  have hy' : Quotient.mk _ y = (b (b.symm (a c))).val := by
    rw [b.apply_symm_apply]
    exact hy
  have he := (hB _ y hy').trans (hA c y hy).symm
  exact Subtype.ext (TransporterConcrete.wideMap_injective P.closedJ
    (mul_left_cancel (mul_right_cancel he)))

/-- The change of coordinates between two rational origins is rational.
It accounts for the change of both the endpoint and the automorphism. -/
private theorem change_origin (n : A.OrbitalData D q) (a b : AdelicGroupPoints F A.M.group)
    (h : A.chart D (A.diagonalPoint D q) b = A.chart D (A.diagonalPoint D p) a) :
    ∃ t : rationalPoints A.M.group, b = a * adelicPoint t ∧
      m.origin.φ.hom = n.origin.φ.hom ≫ (A.M.group.innerIso t).hom := by
  let := A.M.reductive.isAffineHom
  let := A.M.reductive.smooth
  let : IsAffine A.M.group.X.left := isAffine_of_isAffineHom A.M.group.X.hom
  have hfix : ∀ σ : Gal F, σ • (p.val * q.val⁻¹) = p.val * q.val⁻¹ := by
    intro σ
    rw [smul_mul', smul_inv', point_descent p, point_descent q,
      (commute_of_mem_center (A.M.z_central D σ) p.val).eq,
      (commute_of_mem_center (A.M.z_central D σ) q.val).eq, mul_inv_rev,
      ← mul_assoc, mul_inv_cancel_right]
  obtain ⟨t, ht⟩ := StableIndexCount.exists_geometricPoint hfix
  refine ⟨t, ?_, ?_⟩
  · have he := congrArg Subtype.val h
    change extend A.M.group b * diagonal A.M.group q.val =
      extend A.M.group a * diagonal A.M.group p.val at he
    apply TensorGaloisPoint.extend_injective F (AlgebraicClosure F) 𝔸[F] A.M.group
    change extend A.M.group b = extend A.M.group (a * adelicPoint t)
    rw [map_mul, extend_adelicPoint, ht, map_mul, map_inv, ← mul_assoc, ← he,
      mul_inv_cancel_right]
  · apply EllipticTransport.hom_ext_geom
    intro z
    rw [EllipticTransport.onPoints_comp, m.origin.adjoint, n.origin.adjoint]
    change _ = (q.val * z * q.val⁻¹) ≫ (A.M.group.innerIso t).hom.hom.hom
    rw [comp_innerIso_hom, ← StableIndexCount.geometricPoint_eq_constantPoint, ht]
    group

end OrbitalData

open GroupScheme.GaloisPointComparison

section LocalSign

variable {K : Type u} [Field K] {H : GroupScheme (Spec (CommRingCat.of K))}

private theorem projected_adjoint [Algebra F K] {a b : G ≅ G} (δ : AdelicGroupPoints F G)
    (t : rationalPoints G) (ht : a.hom = b.hom ≫ (G.innerIso t).hom) (φ : 𝔸[F] →ₐ[F] K) :
    (adjointAt ((GroupScheme.baseChange (baseMap F K)).mapIso b)
      ((baseChangeCoeffEquiv F K G).symm (Lie.affineMap G φ (δ * adelicPoint t)))).hom =
    (adjointAt ((GroupScheme.baseChange (baseMap F K)).mapIso a)
      ((baseChangeCoeffEquiv F K G).symm (Lie.affineMap G φ δ))).hom := by
  rw [map_mul, map_mul, OrbitalSign.projected_adelicPoint, adjointAt, adjointAt,
    Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom, ht,
    Functor.map_comp, baseChange_innerIso_hom, rationalExtend_eq_baseChangeBasePoint,
    innerIso_mul_hom, Category.assoc]

variable {a b : H ≅ H} {x y : rationalPoints H}

private theorem component_congr {H' : GroupScheme (Spec (CommRingCat.of K))}
    [Smooth H.X.hom] [IsAffineHom H.X.hom] [Smooth H'.X.hom] [IsAffineHom H'.X.hom]
    (h : H = H') : identityComponent H = identityComponent H' := by
  subst H'
  rfl

private theorem same_neutral [CharZero K] (h : (adjointAt b y).hom = (adjointAt a x).hom)
    (hH : IsConnectedReductive H) : OrbitalSign.neutral b y hH = OrbitalSign.neutral a x hH := by
  let := hH.isAffineHom
  apply component_congr
  exact congrArg (fun f : H ⟶ H =>
    (SubgroupFunctor.ClosedRepresentative.ofIsClosedRepresentable
      (endomorphismFixedSubgroup_isClosedRepresentable f)).group) h

private theorem same_finite [CharZero K] (h : (adjointAt b y).hom = (adjointAt a x).hom)
    (e : ℤˣ) : OrbitalSign.HasFiniteSign b y e = OrbitalSign.HasFiniteSign a x e := by
  have hq : IsQuasiSemisimple b y = IsQuasiSemisimple a x := by
    simp only [IsQuasiSemisimple, h]
  unfold OrbitalSign.HasFiniteSign
  apply congrArg Exists
  funext hH
  rw [hq, same_neutral h hH]

private theorem same_real [CharZero K] (h : (adjointAt b y).hom = (adjointAt a x).hom)
    (φ : K ≃+* ℝ) (e : ℤˣ) : OrbitalSign.HasRealSign b y φ e = OrbitalSign.HasRealSign a x φ e := by
  have hq : IsQuasiSemisimple b y = IsQuasiSemisimple a x := by
    simp only [IsQuasiSemisimple, h]
  unfold OrbitalSign.HasRealSign
  apply congrArg Exists
  funext hH
  rw [hq]
  apply congrArg (And (IsQuasiSemisimple a x))
  exact congrArg (fun N : GroupScheme (Spec (CommRingCat.of K)) =>
    ∃ (hN : IsConnectedReductive N) (q : QuasiSplitInnerForm N)
      (hq : IsAffineHom q.model.X.hom),
      letI := hN.isAffineHom
      letI := hq
      e = (-1) ^ (((killingPositiveIndex q.model K φ.toRingHom : ℤ) -
        (killingPositiveIndex N K φ.toRingHom : ℤ)) / 2)) (same_neutral h hH)

end LocalSign

private theorem same_value {a b : G ≅ G} (δ : AdelicGroupPoints F G) (t : rationalPoints G)
    (ht : a.hom = b.hom ≫ (G.innerIso t).hom) :
    OrbitalSign.value b (δ * adelicPoint t) = OrbitalSign.value a δ := by
  have hf : OrbitalSign.finite b (δ * adelicPoint t) = OrbitalSign.finite a δ := by
    funext v e
    let : CharZero (FiniteCompletion F v) :=
      charZero_of_injective_algebraMap (algebraMap F (FiniteCompletion F v)).injective
    exact same_finite (projected_adjoint (K := FiniteCompletion F v) δ t ht
      (adeleProjection F (.inr v))) e
  have hr : OrbitalSign.real b (δ * adelicPoint t) = OrbitalSign.real a δ := by
    funext w e
    let : CharZero w.val.Completion :=
      charZero_of_injective_algebraMap (algebraMap F w.val.Completion).injective
    exact same_real (projected_adjoint (K := w.val.Completion) δ t ht
      (adeleProjection F (.inl w.val)))
      (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal w.property) e
  have hs : OrbitalSign.HasSign b (δ * adelicPoint t) = OrbitalSign.HasSign a δ := by
    funext e
    simp only [OrbitalSign.HasSign, hf, hr]
  classical
  exact congrArg (fun P : ℤˣ → Prop => if h : ∃ e, P e then h.choose else 1) hs

/-- Equality of the endpoints in the central form identifies all local
sign predicates and hence the global sign. -/
private theorem same_sign (m : A.OrbitalData D p) (n : A.OrbitalData D q)
    (c : Kappa.Space m.unitPoint) (d : Kappa.Space n.unitPoint)
    (h : A.chart D (A.diagonalPoint D q) (Kappa.endpoint n.unitPoint d) =
      A.chart D (A.diagonalPoint D p) (Kappa.endpoint m.unitPoint c)) :
    Kappa.sign n.unitPoint d = Kappa.sign m.unitPoint c := by
  obtain ⟨t, he, ht⟩ := m.change_origin n _ _ h
  unfold Kappa.sign
  rw [he]
  exact same_value _ t ht

end EllipticEndoscopy

theorem endoscopicStableTransport_of_specialMeasure :
    EndoscopicStableTransportReductionStatement.{u} := by
  intro hm F _ _ L G _ θ D A p q h m n
  obtain ⟨e, he, hc⟩ := m.measured hm n h
  exact ⟨e, he, fun c => ⟨EllipticEndoscopy.same_sign m n c (e c) (hc c), hc c⟩⟩

end Langlands.Stabilization.TwistedElliptic
