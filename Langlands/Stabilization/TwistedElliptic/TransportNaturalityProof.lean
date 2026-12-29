import Langlands.Stabilization.TwistedElliptic.AdmissibleTripleInputs
import Langlands.Stabilization.TwistedElliptic.ClosureTestIso
import Langlands.Stabilization.TwistedElliptic.CorrectionConjugates
import Langlands.Stabilization.TwistedElliptic.EndoscopicRestrictionReduction
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylFaithful
import Langlands.Stabilization.TwistedElliptic.GeometricCoverSquare
import Langlands.Stabilization.TwistedElliptic.InnerComparisonSubgroup
import Langlands.Stabilization.TwistedElliptic.PreCharacterProof
import Langlands.Stabilization.TwistedElliptic.ResolutionKernel
import Langlands.Stabilization.TwistedElliptic.SpecialInnerComparison
import Langlands.Stabilization.TwistedElliptic.SpecialTorusProof
import Langlands.Stabilization.TwistedElliptic.TorusResolutionExact

/-! # Naturality of transport from special to pre-endoscopic complexes -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot TorusResolution Adelic EndoscopicTorus
  InnerFormTransport StableIndexCount

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace TransportNaturality

variable {F : Type u} [Field F]

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

section Covers

variable {G H I J : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
    {i : I ⟶ G} {j : J ⟶ H} {R : TorusResolution i} {S : TorusResolution j}

/-- A point in the stable cover above the kernel of the torus quotient lies in
its distinguished maximal torus. -/
private theorem mem_stable (S : TorusResolution j) (p : Geom S.CI) (t : Geom S.T.toGrp)
    (h : onPoints j (onPoints S.derivedMap p) = onPoints S.t t)
    (hv : onPoints S.v t = 1) : p ∈ (onPoints S.s).range := by
  have hm := ((S.geometricExact (AlgebraicClosure F)).2 t).mp hv
  rw [← S.toralPart_range] at hm
  obtain ⟨z,hz⟩ := SubgroupFunctor.mem_range.mp hm
  have he : onPoints S.toralPartι z = onPoints S.derivedMap p := by
    have : Mono j.hom.hom := S.closed.mono_overHom
    apply onPoints_injective j
    rw [h, onPoints_comp_apply, S.toralPartι_comp]
    exact hz
  have hp : p ∈ ((SubgroupFunctor.range S.toralPartι).comap S.derivedMap).carrier
      ((algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F (AlgebraicClosure F)))) :=
    ⟨z,he⟩
  rw [S.toralPart_comap_derived] at hp
  exact SubgroupFunctor.mem_range.mp hp

private theorem stable_projection (R : TorusResolution i) (z : Geom R.Ssc.toGrp) :
    onPoints i (onPoints R.derivedMap (onPoints R.s z)) =
      onPoints R.t (onPoints R.r (onPoints R.f z)) := by
  simp only [derivedMap, ← onPoints_comp, Category.assoc]
  rw [← R.square, ← Category.assoc, ← R.f_spec, Category.assoc, ← R.r_spec]

private theorem locallyFinite_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] :
    LocallyOfFiniteType f := inferInstance

private theorem restrict_maximal [Smooth G.X.hom] [IsAffineHom G.X.hom]
    {U V : CommGroupScheme (Spec (CommRingCat.of F))}
    {s : U.toGrp ⟶ G} {t : V.toGrp ⟶ H} (hs : IsMaximalTorus s) (ht : IsMaximalTorus t)
    (e : overClosure G ≅ overClosure H)
    (h : ∀ z, geomIso e (onPoints s z) ∈ (onPoints t).range) :
    ∃ a : overClosure U.toGrp ≅ overClosure V.toGrp,
      a.hom ≫ (bc).map t = (bc).map s ≫ e.hom := by
  have hm : IsMaximalTorus (T := geometric U) ((bc).map s) :=
    (maximalTorusBaseChange F (AlgebraicClosure F) G U s hs.1 hs.2.1).mp hs
  have : Smooth (overClosure U.toGrp).X.hom := hm.1.smooth
  have : LocallyOfFiniteType (overClosure U.toGrp).X.hom :=
    locallyFinite_of_smooth (overClosure U.toGrp).X.hom
  have : IsReduced (overClosure U.toGrp).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      (AlgebraicClosure F) _ (overClosure U.toGrp).X.hom
  have hc := ht.2.1.baseChange (toAlgebraicClosure F)
  obtain ⟨a,ha⟩ := SubgroupFunctor.exists_factor_of_algClosed_points
    (H := overClosure U.toGrp) (i := (bc).map s ≫ e.hom) hc (by
      rintro _ ⟨z,rfl⟩
      apply (WeylPoints.mem_range_carrier_iff t _).mpr
      have hz := h (geomEquiv U.toGrp z)
      rw [WeylPoints.geomIso_eq_atGeom, WeylPoints.onPoints_eq_atGeom,
        ← WeylPoints.atGeom_comp', atGeom, MulEquiv.symm_apply_apply] at hz
      exact hz)
  have : IsIso a := (hm.comp_iso e).2.2 (geometric V) _ a
    (ht.1.baseChange (K := AlgebraicClosure F)) hc ha
  exact ⟨asIso a, ha⟩

/-- A comparison on the three common tori of the resolutions extends to the
stable covering torus if the ambient isomorphism respects the stable groups. -/
private theorem stable_iso (e : overClosure G ≅ overClosure H)
    (d : overClosure I ≅ overClosure J) (hd : d.hom ≫ (bc).map j = (bc).map i ≫ e.hom)
    (t : overClosure R.T.toGrp ≅ overClosure S.T.toGrp)
    (b : overClosure R.Tsc.toGrp ≅ overClosure S.Tsc.toGrp)
    (c : overClosure R.V.toGrp ≅ overClosure S.V.toGrp)
    (ht : ∀ z, onPoints S.t (geomIso t z) = geomIso e (onPoints R.t z))
    (hb : ∀ z, onPoints S.r (geomIso b z) = geomIso t (onPoints R.r z))
    (hc : ∀ z, onPoints S.v (geomIso t z) = geomIso c (onPoints R.v z)) :
    ∃ a : overClosure R.Ssc.toGrp ≅ overClosure S.Ssc.toGrp,
      ∀ z, onPoints S.f (geomIso a z) = geomIso b (onPoints R.f z) := by
  obtain ⟨E⟩ := GeometricCovers.exists_of_square R S hd
  have he : ∀ z, geomIso E.stable (onPoints R.s z) ∈ (onPoints S.s).range := by
    intro z
    apply mem_stable S _ (geomIso t (onPoints R.r (onPoints R.f z)))
    · have hI : E.stable.hom ≫ (bc).map S.derivedMap = (bc).map R.derivedMap ≫ d.hom := E.squareI
      rw [InnerComparison.square hI, InnerComparison.square hd, stable_projection, ht]
    · have hz : onPoints R.v (onPoints R.r (onPoints R.f z)) = 1 := by
        rw [onPoints_comp_apply R.r]
        change (z ≫ R.f.hom.hom) ≫ (R.r ≫ R.v).hom.hom = 1
        rw [Category.assoc]
        exact R.complex _ z
      rw [hc, hz, map_one]
  have hCI := R.coverI.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have : Smooth R.CI.X.hom := hCI.smooth
  have : IsAffineHom R.CI.X.hom := hCI.isAffineHom
  obtain ⟨a,ha⟩ := restrict_maximal R.maxSsc S.maxSsc E.stable he
  have : Smooth R.T.toGrp.X.hom := R.maxT.1.smooth
  have : Smooth R.Tsc.toGrp.X.hom := R.maxTsc.1.smooth
  have : IsAffineHom H.X.hom := S.coverG.isConnectedReductive.isAffineHom
  have : IsAffineHom S.T.toGrp.X.hom := S.maxT.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  have hT := E.onT (TestIso.closure_square_of_points e t ht)
    (TestIso.closure_square_of_points t b hb)
  refine ⟨a, fun z => ?_⟩
  have : Mono S.tsc.hom.hom := S.maxTsc.2.1.mono_overHom
  apply onPoints_injective S.tsc
  rw [InnerComparison.square hT, onPoints_comp_apply S.f, S.f_spec, onPoints_comp,
    InnerComparison.square ha, InnerComparison.square E.square, onPoints_comp_apply R.f,
    R.f_spec, onPoints_comp]

end Covers

section Coordinates

variable {P Q U V : GroupScheme (Spec (CommRingCat.of F))}

private theorem cancel_points (a : P ≅ U) (z : Geom P) :
    onPoints a.inv (onPoints a.hom z) = z := by
  rw [onPoints_comp_apply, a.hom_inv_id]
  exact Category.comp_id z

private theorem onto_points (a : P ≅ U) : Function.Surjective (onPoints a.hom) :=
  fun z => ⟨onPoints a.inv z, cancel_points a.symm z⟩

private def changeIso (a : P ≅ U) (b : Q ≅ V) (t : overClosure P ≅ overClosure Q) :
    overClosure U ≅ overClosure V := (bc).mapIso a.symm ≪≫ t ≪≫ (bc).mapIso b

private theorem change_points (a : P ≅ U) (b : Q ≅ V) (t : overClosure P ≅ overClosure Q)
    (z : Geom P) : geomIso (changeIso a b t) (onPoints a.hom z) = onPoints b.hom (geomIso t z) := by
  rw [changeIso, geomIso_trans, geomIso_trans]
  change atGeom ((bc).map b.hom) (geomIso t (atGeom ((bc).map a.inv) (onPoints a.hom z))) = _
  rw [← WeylPoints.onPoints_eq_atGeom, ← WeylPoints.onPoints_eq_atGeom, cancel_points]

end Coordinates

variable [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}
    {X Y : SpecialData D} {I J : PreIndex L} {w : I.TorusMap J} {x : Geom L.group}

omit [NumberField F] in
private theorem same_conj (hI : I.Good) (p : I.Lift J w) (hx : I.T.Carries J.T x⁻¹ w)
    (z : I.T.Points) : J.T.incl (geomIso p.t z) = x⁻¹ * I.T.incl z * x := by
  have hh := p.carries.trans hx.symm
  rw [inv_inv, MulEquiv.self_trans_symm] at hh
  obtain ⟨u,hu⟩ := (carries_refl_iff hI.2.1 hI.2.2.1 (x * p.x)).mp hh
  have hc := ((Commute.all u z).map I.T.incl).eq
  rw [hu] at hc
  rw [p.ambient]
  calc
    _ = x⁻¹ * (x * p.x * I.T.incl z) * p.x⁻¹ := by group
    _ = _ := by rw [hc]; group

section Align

variable (a : I.T.Alignment X) (b : J.T.Alignment Y) (p : I.Lift J w)

private theorem on_torus {T : EndoscopicTorus L} (a : T.Alignment X) (z : T.Points) :
    onPoints X.R.t (onPoints a.torus.hom z) = T.incl z := by
  rw [onPoints_comp_apply, a.overTorus]
  rfl

private theorem on_cover {T : EndoscopicTorus L} (a : T.Alignment X) (z : Geom T.R.Tsc.toGrp) :
    onPoints X.R.r (onPoints a.sc.hom z) = onPoints a.torus.hom (onPoints T.R.r z) := by
  rw [onPoints_comp_apply, ← a.square, onPoints_comp]

private theorem on_quotient {T : EndoscopicTorus L} (a : T.Alignment X) (z : T.Points) :
    onPoints X.R.v (onPoints a.torus.hom z) = onPoints a.quotient.hom (onPoints T.R.v z) := by
  rw [onPoints_comp_apply, ← a.overQuotient, onPoints_comp]

private abbrev Comparison (X Y : SpecialData D) (x : Geom L.group) :=
  X.R.Alignment Y.R (fun g => x⁻¹ * g * x)

private structure Fits (q : Comparison X Y x) : Prop where
  torus : q.t = changeIso a.torus b.torus p.t
  cover : q.b = changeIso a.sc b.sc p.b
  quotient : q.c = changeIso a.quotient b.quotient p.c

/-- The given conjugation already takes one ambient torus to the other, so the
adjusting element of the target stable group can be the identity. -/
private theorem exists_fitting (hI : I.Good) (h : D.Identifies X.point Y.point x)
    (hx : I.T.Carries J.T x⁻¹ w) : ∃ q : Comparison X Y x, Fits a b p q := by
  let e := (overClosure L.group).innerIso ((geomEquiv L.group).symm x⁻¹)
  obtain ⟨d,hd,-⟩ := (h.innerComparison X.model Y.model).subgroupIso X.R.closed Y.model
  let t := changeIso a.torus b.torus p.t
  let u := changeIso a.sc b.sc p.b
  let v := changeIso a.quotient b.quotient p.c
  have ht (z) : onPoints Y.R.t (geomIso t z) = geomIso e (onPoints X.R.t z) := by
    obtain ⟨z,rfl⟩ := onto_points a.torus z
    unfold t e
    rw [change_points, on_torus, on_torus, same_conj hI p hx]
    rw [geomIso_innerIso, inv_inv]
  have hu (z) : onPoints Y.R.r (geomIso u z) = geomIso t (onPoints X.R.r z) := by
    obtain ⟨z,rfl⟩ := onto_points a.sc z
    unfold u t
    rw [change_points, on_cover, p.cover, on_cover, change_points]
  have hv (z) : onPoints Y.R.v (geomIso t z) = geomIso v (onPoints X.R.v z) := by
    obtain ⟨z,rfl⟩ := onto_points a.torus z
    unfold t v
    rw [change_points, on_quotient, p.quotient, on_quotient, change_points]
  obtain ⟨f,hf⟩ := stable_iso (R := X.R) (S := Y.R) e d hd t u v ht hu hv
  refine ⟨⟨1,t,f,u,v,?_,hu,hf,hv⟩,rfl,rfl,rfl⟩
  intro z
  rw [ht]
  unfold e
  rw [geomIso_innerIso, inv_inv, map_one, one_mul, inv_one, mul_one]

end Align

section Corrections

variable {P Q U V : GroupScheme (Spec (CommRingCat.of F))}

/-- Extend a geometric correction by the source and target identifications. -/
private def through (a : P ⟶ U) (f : overClosure U ⟶ overClosure V) (b : V ⟶ Q) :
    overClosure P ⟶ overClosure Q := (bc).map a ≫ f ≫ (bc).map b

omit [NumberField F] in
private theorem through_geom (a : P ⟶ U) (f : overClosure U ⟶ overClosure V) (b : V ⟶ Q)
    (z : Geom P) : atGeom (through a f b) z = onPoints b (atGeom f (onPoints a z)) := by
  rw [through, WeylPoints.atGeom_comp', WeylPoints.atGeom_comp',
    ← WeylPoints.onPoints_eq_atGeom, ← WeylPoints.onPoints_eq_atGeom]

private theorem through_wide (a : P ⟶ U) (f : overClosure U ⟶ overClosure V) (b : V ⟶ Q)
    (z : WidePoints P) : atWide (through a f b) z = wideMap b (atWide f (wideMap a z)) := by
  rw [through, atWide_comp, atWide_comp, atWide_baseChange, atWide_baseChange]

variable {a : I.T.Alignment X} {b : J.T.Alignment Y} {p : I.Lift J w}
    {q : Comparison X Y x}

section Identities

variable (h : Fits a b p q) (l : b.Lift J.P) (r : q.Correction)

private theorem on_lift (z : Geom Y.R.Ssc.toGrp) :
    onPoints (J.P.i ≫ J.T.j) (onPoints l.j z) = onPoints b.sc.inv (onPoints Y.R.f z) := by
  rw [onPoints_comp_apply, ← l.square, onPoints_comp]

private theorem inv_cover (z : Geom Y.R.Tsc.toGrp) :
    onPoints J.T.R.r (onPoints b.sc.inv z) = onPoints b.torus.inv (onPoints Y.R.r z) := by
  rw [onPoints_comp_apply, ← iso_inv_square' b.sc b.torus b.square, onPoints_comp]

include h in
private theorem displacement (σ : Gal F) (z : I.T.Points) :
    σ • geomIso p.t z / geomIso p.t (σ • z) =
      onPoints J.T.R.r (onPoints (J.P.i ≫ J.T.j)
        (atGeom (through a.torus.hom (r.Z σ) l.j) (σ • z)) *
        atGeom (through a.quotient.hom (r.V σ) b.sc.inv) (σ • onPoints I.T.R.v z)) := by
  have hd := congrArg (onPoints b.torus.inv) (r.discrepancy σ (onPoints a.torus.hom z))
  rw [h.torus, change_points, ← onPoints_smul a.torus.hom, change_points, map_div,
    onPoints_smul b.torus.inv,
    cancel_points, cancel_points, on_quotient, onPoints_smul a.torus.hom] at hd
  rw [through_geom, through_geom, on_lift l, ← map_mul, inv_cover, onPoints_smul,
    onPoints_smul]
  exact hd

end Identities

/-- Push the stable part of the correction through the target factorization.
Both of the higher corrections have source the quotient torus. -/
private def pushCorrection (h : Fits a b p q) (l : b.Lift J.P) (r : q.Correction) :
    p.Correction where
  Z σ := through a.torus.hom (r.Z σ) l.j
  V σ := through a.quotient.hom (r.V σ) b.sc.inv
  W σ τ := through a.quotient.hom (r.W σ τ) l.j
  lcZ := r.lcZ.comp fun f => through a.torus.hom f l.j
  lcV := r.lcV.comp fun f => through a.quotient.hom f b.sc.inv
  lcW := r.lcW.comp fun f => through a.quotient.hom f l.j
  center σ z hv hz := by
    rw [through_geom, r.center, map_one]
    · rw [on_quotient, hv, map_one]
    · rw [on_torus]
      exact hz
  displacement := displacement h l r
  second σ τ z := by
    have hs := congrArg (onPoints b.sc.inv) (r.second σ τ (onPoints a.quotient.hom z))
    rw [map_div, map_mul, onPoints_smul] at hs
    simp only [through_geom, on_lift, onPoints_smul]
    exact hs

end Corrections

section Classes

private theorem cancel_wide {P U : GroupScheme (Spec (CommRingCat.of F))}
    (a : P ≅ U) (z : WidePoints P) : wideMap a.inv (wideMap a.hom z) = z := by
  rw [wideMap_comp_apply, a.hom_inv_id]
  exact Category.comp_id z

private theorem change_wide {P Q U V : GroupScheme (Spec (CommRingCat.of F))}
    (a : P ≅ U) (b : Q ≅ V) (t : overClosure P ≅ overClosure Q) (z : WidePoints P) :
    wideMap b.inv (atWide (changeIso a b t).hom (wideMap a.hom z)) = atWide t.hom z := by
  change wideMap b.inv (atWide (through a.inv t.hom b.hom) (wideMap a.hom z)) = _
  rw [through_wide, cancel_wide, cancel_wide]

private theorem class_proj {P Q : CommGroupScheme (Spec (CommRingCat.of F))}
    (a : P.toGrp ⟶ Q.toGrp) (z : WidePoints P.toGrp) :
    classMap a (proj P z) = proj Q (wideMap a z) := rfl

variable {a : I.T.Alignment X} {b : J.T.Alignment Y} {p : I.Lift J w}
    {q : Comparison X Y x} {h : Fits a b p q} {l : b.Lift J.P} {r : q.Correction}
    {φ : X.R.tori.classes.Transport Y.R.tori.classes}
    {ψ : (preClasses I.P).Transport (preClasses J.P)}
    (hφ : q.Induces r φ) (hψ : p.Induces (pushCorrection h l r) ψ)

include hφ hψ

private theorem compare_b (z : Classes I.T.R.Tsc) :
    ψ.b z = classMap b.sc.inv (φ.b (classMap a.sc.hom z)) := by
  induction z using QuotientGroup.induction_on with
  | _ y =>
    change ψ.b (proj I.T.R.Tsc y) = classMap b.sc.inv (φ.b (classMap a.sc.hom (proj I.T.R.Tsc y)))
    rw [hψ.2.1, class_proj, hφ.2.1, class_proj, h.cover, change_wide]

private theorem compare_c (z : Classes I.T.R.V) :
    ψ.c z = classMap b.quotient.inv (φ.c (classMap a.quotient.hom z)) := by
  induction z using QuotientGroup.induction_on with
  | _ y =>
    change ψ.c (proj I.T.R.V y) =
      classMap b.quotient.inv (φ.c (classMap a.quotient.hom (proj I.T.R.V y)))
    rw [hψ.2.2.1, class_proj, hφ.2.2.1, class_proj, h.quotient, change_wide]

private theorem compare_U (σ : Gal F) (z : Classes I.T.R.Tsc) :
    ψ.U σ z = classMap l.j (φ.U σ (classMap a.sc.hom z)) := by
  induction z using QuotientGroup.induction_on with
  | _ y =>
    change ψ.U σ (proj I.T.R.Tsc y) = classMap l.j (φ.U σ (classMap a.sc.hom (proj I.T.R.Tsc y)))
    rw [hψ.2.2.2.1, class_proj, hφ.2.2.2.1, class_proj]
    dsimp only [pushCorrection]
    rw [through_wide, ← Adelic.wideMap_action, wideMap_comp_apply I.T.R.r, a.square,
      ← wideMap_comp_apply]

private theorem compare_V (σ : Gal F) (z : Classes I.T.R.V) :
    ψ.V σ z = classMap b.sc.inv (φ.V σ (classMap a.quotient.hom z)) := by
  induction z using QuotientGroup.induction_on with
  | _ y =>
    change ψ.V σ (proj I.T.R.V y) =
      classMap b.sc.inv (φ.V σ (classMap a.quotient.hom (proj I.T.R.V y)))
    rw [hψ.2.2.2.2.1, class_proj, hφ.2.2.2.2.1, class_proj]
    dsimp only [pushCorrection]
    rw [through_wide, Adelic.wideMap_action]

private theorem compare_W (σ τ : Gal F) (z : Classes I.T.R.V) :
    ψ.W σ τ z = classMap l.j (φ.W σ τ (classMap a.quotient.hom z)) := by
  induction z using QuotientGroup.induction_on with
  | _ y =>
    change ψ.W σ τ (proj I.T.R.V y) =
      classMap l.j (φ.W σ τ (classMap a.quotient.hom (proj I.T.R.V y)))
    rw [hψ.2.2.2.2.2, class_proj, hφ.2.2.2.2.2, class_proj]
    dsimp only [pushCorrection]
    rw [through_wide, Adelic.wideMap_action]

/-- The corrected triples agree on the image of the fixed torus complex.
The input in degree `-2` is trivial, but the two corrections into that degree remain. -/
private theorem compare_on_torus (z : I.T.R.ClassH0) :
    ψ.onH0 (toPre I.P z) = l.toEndoscopic (φ.onH0 (a.toSpecial z)) := by
  induction z using QuotientGroup.induction_on with
  | _ y =>
    apply congrArg (preClasses J.P).classOf
    apply Subtype.ext
    refine Prod.ext (funext fun st => ?_) (Prod.ext (funext fun σ => ?_) ?_)
    · change ψ.a 1 * ψ.U st.1 (y.val.2.1 st.2) * ψ.W st.1 st.2 y.val.2.2 =
        classMap l.j (φ.a 1 * φ.U st.1 (classMap a.sc.hom (y.val.2.1 st.2)) *
          φ.W st.1 st.2 (classMap a.quotient.hom y.val.2.2))
      rw [map_one, map_one, one_mul, one_mul, map_mul, compare_U hφ hψ, compare_W hφ hψ]
    · change ψ.b (y.val.2.1 σ) * ψ.V σ y.val.2.2 =
        classMap b.sc.inv (φ.b (classMap a.sc.hom (y.val.2.1 σ)) *
          φ.V σ (classMap a.quotient.hom y.val.2.2))
      rw [map_mul, compare_b hφ hψ, compare_V hφ hψ]
    · exact compare_c hφ hψ y.val.2.2

end Classes

private theorem naturality (hI : I.Good) (a : I.T.Alignment X) (b : J.T.Alignment Y)
    (la : a.Lift I.P) (lb : b.Lift J.P)
    {C' : X.R.ClassH0 ≃ₜ* Y.R.ClassH0} {C : I.Space ≃ₜ* J.Space}
    (hX : X.Transports Y x C') (hx : I.T.Carries J.T x⁻¹ w) (hC : I.Transports J w C)
    (z : X.R.ClassH0) : C (la.toEndoscopic z) = lb.toEndoscopic (C' z) := by
  obtain ⟨p⟩ := hC.2.1
  obtain ⟨q,h⟩ := exists_fitting a b p hI hX.1 hx
  obtain ⟨r⟩ := (hX.2.2 q).1
  obtain ⟨⟨φ,hφ⟩,hφ'⟩ := (hX.2.2 q).2 r
  obtain ⟨⟨ψ,hψ⟩,hψ'⟩ := (hC.2.2 p).2 (pushCorrection h lb r)
  obtain ⟨g,hg⟩ := a.exists_fixed_map
  have hs := a.anisotropic_of_fixed_map hI.1 g hg
  obtain ⟨t,rfl⟩ := a.surjective_toSpecial adelicCoefficient.{u}
    (preCharacter X.R.Ssc X.R.maxSsc.1 hs).1 z
  rw [la.factor, ← hψ' ψ hψ, ← hφ' φ hφ]
  exact compare_on_torus hφ hψ t

end TransportNaturality

set_option maxHeartbeats 2000000 in
/-- The canonical transports for a common conjugation commute with both
special-to-pre-endoscopic maps on degree-zero adelic classes. -/
theorem transportNaturality : TransportNaturalityStatement.{u} := by
  intro F _ _ L G _ θ D X Y A B a b la lb x C' w C hX hx hC z
  exact TransportNaturality.naturality (I := A.I) (J := B.I) (X := X) (Y := Y)
    (w := w) (x := x) (C := C) (C' := C') A.good a b la lb hX hx hC z

end Langlands.Stabilization.TwistedElliptic
