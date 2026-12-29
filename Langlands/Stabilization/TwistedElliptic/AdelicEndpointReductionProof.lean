import Langlands.Stabilization.TwistedElliptic.AdelicEndpointReduction
import Langlands.Stabilization.TwistedElliptic.AdelicComparisonReductionProof
import Langlands.Stabilization.TwistedElliptic.KappaOrbitGeometryProof
import Langlands.GroupScheme.HomogeneousQuotientSchemeAction
import Langlands.GroupScheme.GeometricConnectedness
import Langlands.AlgebraicGeometry.GeometricallyConnectedDescent
import Langlands.AlgebraicGeometry.PointTopology.AffineGroupProofs
import Langlands.GroupScheme.AffinePointRingPointComparison
import Langlands.Global.AdelicSpreadAffineTopologyProof
import Langlands.Global.AdelicSpreadExistenceProof
import Langlands.Global.AdelicSpreadSmoothOpenProof
import Langlands.Global.AdelicSpreadProperMapProof
import Langlands.Stabilization.TwistedElliptic.ComponentCompactProof

/-! # Properness of the adelic endpoint from a finite morphism -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer HomogeneousQuotientFromEmbedding
open Langlands.AlgebraicGeometry.PointTopology

universe u

namespace EndpointGeometry

section Relation

variable {S : Scheme.{u}} {H A : GroupScheme S} {a : A ⟶ H}
    (Q : HomogeneousQuotient a)

/-- The pair consisting of the translated point and the initial point. -/
def relation : H.X ⊗ Q.scheme ⟶ Q.scheme ⊗ Q.scheme :=
  lift Q.action.hom (snd H.X Q.scheme)

theorem relation_comp {V : Over S} (u : V ⟶ H.X ⊗ Q.scheme) :
    u ≫ relation Q =
      lift (Q.action.act (u ≫ fst _ _) (u ≫ snd _ _)) (u ≫ snd _ _) := by
  rw [relation, comp_lift, SchemeAction.act, ← comp_lift u (fst _ _) (snd _ _),
    lift_fst_snd, Category.comp_id]

theorem transporter_iff {V : Over S} (g h k : V ⟶ H.X) :
    g ≫ Q.projection = Q.action.act k (h ≫ Q.projection) ↔
      ∃ t : V ⟶ A.X, g * (t ≫ a.hom.hom) * h⁻¹ = k := by
  rw [Q.action_act_lift, Q.fibers, SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, by rw [ht]; group⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, by group⟩

set_option maxHeartbeats 600000 in
/-- After lifting both quotient points the transporter is a copy of the subgroup. -/
theorem relation_pullback [Mono a.hom.hom] :
    ∃ r : (H.X ⊗ H.X) ⊗ A.X ⟶ H.X ⊗ Q.scheme,
      IsPullback (fst (H.X ⊗ H.X) A.X) r (Q.projection ⊗ₘ Q.projection) (relation Q) := by
  let V := H.X ⊗ H.X
  let p := fst V A.X
  let t := snd V A.X
  let g := fst H.X H.X
  let h := snd H.X H.X
  let r := lift ((p ≫ g) * (t ≫ a.hom.hom) * (p ≫ h)⁻¹) (p ≫ h ≫ Q.projection)
  have he : p ≫ (Q.projection ⊗ₘ Q.projection) = r ≫ relation Q := by
    rw [relation_comp]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [r, lift_fst, lift_snd, Category.assoc, tensorHom_fst]
      rw [← Category.assoc, ← Category.assoc p h]
      exact (transporter_iff Q _ _ _).mpr ⟨t, rfl⟩
    · simp only [r, h, lift_snd, Category.assoc, tensorHom_snd]
  have kr {Z : Over S} (m : Z ⟶ V ⊗ A.X) :
      m ≫ r ≫ fst _ _ =
        ((m ≫ p) ≫ g) * ((m ≫ t) ≫ a.hom.hom) * ((m ≫ p) ≫ h)⁻¹ := by
    simp only [r, lift_fst, MonObj.comp_mul, GrpObj.comp_inv, Category.assoc]
  refine ⟨r, IsPullback.of_isLimit (c := PullbackCone.mk _ _ he) ?_⟩
  apply PullbackCone.isLimitAux'
  intro s
  have h₁ := congrArg (fun q => q ≫ fst Q.scheme Q.scheme) s.condition
  have h₂ := congrArg (fun q => q ≫ snd Q.scheme Q.scheme) s.condition
  simp only [relation_comp, lift_fst, lift_snd, Category.assoc, tensorHom_fst,
    tensorHom_snd] at h₁ h₂
  rw [← h₂, ← Category.assoc, ← Category.assoc s.fst (snd _ _)] at h₁
  have haux := (transporter_iff Q _ _ _).mp h₁
  let u := haux.choose
  have hu := haux.choose_spec
  refine ⟨lift s.fst u, lift_fst _ _, ?_, ?_⟩
  · change lift s.fst u ≫ r = s.snd
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, kr, show lift s.fst u ≫ p = _ from lift_fst _ _,
        show lift s.fst u ≫ t = _ from lift_snd _ _]
      exact hu
    · simp only [r, p, h, Category.assoc, lift_snd, lift_fst_assoc, h₂]
  · intro m hm hn
    change m ≫ p = s.fst at hm
    change m ≫ r = s.snd at hn
    apply CartesianMonoidalCategory.hom_ext
    · exact hm.trans (lift_fst _ _).symm
    rw [lift_snd]
    apply (cancel_mono a.hom.hom).mp
    have hk := kr m
    rw [← Category.assoc, hn, hm, ← hu] at hk
    exact mul_left_cancel (mul_right_cancel hk.symm)

theorem relation_properties [Mono a.hom.hom] [GeometricallyConnected A.X.hom] :
    Surjective (relation Q).left ∧ GeometricallyConnected (relation Q).left := by
  have := Q.surjective_projection
  have hsurj : Surjective (Q.projection ⊗ₘ Q.projection).left := by
    have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
      (inferInstance : MorphismProperty.IsMultiplicative @Surjective.{u}).toIsStableUnderComposition
    rw [Over.tensorHom_left]
    exact MorphismProperty.pullbackMap (P := @Surjective) inferInstance inferInstance
      (Over.w _).symm (Over.w _).symm
  obtain ⟨r, hr⟩ := relation_pullback Q
  have sq := hr.map (Over.forget S)
  simp only [Over.forget_map] at sq
  let V := H.X ⊗ H.X
  have hc : GeometricallyConnected (fst V A.X).left :=
    inferInstanceAs (GeometricallyConnected (pullback.fst V.hom A.X.hom))
  have ht : Surjective (fst V A.X).left := by
    have hsec : (lift (𝟙 V) (1 : V ⟶ A.X)).left ≫ (fst V A.X).left = 𝟙 V.left :=
      congrArg Over.Hom.left (lift_fst _ _)
    have : Surjective ((lift (𝟙 V) (1 : V ⟶ A.X)).left ≫ (fst V A.X).left) := by
      rw [hsec]
      infer_instance
    exact Surjective.of_comp (lift (𝟙 V) (1 : V ⟶ A.X)).left _
  refine ⟨?_, Langlands.AlgebraicGeometry.geometricallyConnected_of_surjective_isPullback
    _ _ sq.flip⟩
  have : Surjective (r.left ≫ (relation Q).left) := by
    rw [← sq.w]
    infer_instance
  exact Surjective.of_comp r.left _

theorem slice_image {V : Over S} (d : V ⟶ Q.scheme) (U : Set (V ⟶ H.X)) :
    (fun h => Q.action.act h d) '' U =
      (fun y => lift y d) ⁻¹'
        ((fun z : V ⟶ H.X ⊗ Q.scheme => z ≫ relation Q) ''
          ((fun z => z ≫ fst H.X Q.scheme) ⁻¹' U)) := by
  ext y
  constructor
  · rintro ⟨h, hh, rfl⟩
    refine ⟨lift h d, ?_, ?_⟩
    · change lift h d ≫ fst _ _ ∈ U
      rwa [lift_fst]
    · change lift h d ≫ relation Q = lift (Q.action.act h d) d
      rw [relation_comp, lift_fst, lift_snd]
  · rintro ⟨z, hz, he⟩
    change z ≫ relation Q = lift y d at he
    rw [relation_comp] at he
    have h₁ := congrArg (fun v => v ≫ fst Q.scheme Q.scheme) he
    have h₂ := congrArg (fun v => v ≫ snd Q.scheme Q.scheme) he
    simp only [lift_fst, lift_snd] at h₁ h₂
    exact ⟨z ≫ fst _ _, hz, by rw [← h₂]; exact h₁⟩

end Relation

variable {F : Type u} [Field F] [NumberField F]
  {X Y : Over (Spec (CommRingCat.of F))}

section Topology

variable [IsAffine X.left] [IsAffine Y.left]
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]

theorem proper_postcomp (p : X ⟶ Y) [IsProper p.left] [IsSeparated Y.hom] :
    IsProperMap (X := RingPoint F X 𝔸[F]) (Y := RingPoint F Y 𝔸[F]) (fun x => x ≫ p) := by
  obtain ⟨S, X', hX, hXc, ⟨e⟩⟩ := numberFieldSpreadExistence F ∅ X
  obtain ⟨T, Y', hY, hYc, ⟨e'⟩⟩ := numberFieldSpreadExistence F ∅ Y
  have hpr := adelicSpreadProperMap.2 F S.val T.val X' Y' X Y e e' p
  rw [numberFieldSpreadAffineTopology F S.val X' X e,
    numberFieldSpreadAffineTopology F T.val Y' Y e'] at hpr
  exact hpr

omit [NumberField F] [IsAffine X.left] [IsAffine Y.left] in
theorem tensor_lft : LocallyOfFiniteType (X ⊗ Y).hom := by
  have hp : IsPullback (fst X Y).left (snd X Y).left X.hom Y.hom :=
    Over.isPullback_of_binaryFan_isLimit
      (BinaryFan.mk (fst X Y) (snd X Y)) (tensorProductIsBinaryProduct X Y)
  have : LocallyOfFiniteType (snd X Y).left :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hp inferInstance
  rw [← (snd X Y).w]
  infer_instance

end Topology

section Orbit

variable {H A : GroupScheme (Spec (CommRingCat.of F))} {a : A ⟶ H}
  (Q : HomogeneousQuotient a) [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
  [IsAffine Q.scheme.left]

set_option maxHeartbeats 800000 in
theorem continuous_orbit (d : RingPoint F Q.scheme 𝔸[F]) :
    Continuous (X := RingPoint F H.X 𝔸[F]) (Y := RingPoint F Q.scheme 𝔸[F])
      (fun h => Q.action.act h d) := by
  have := Q.locallyOfFiniteType
  have : IsAffine (H.X ⊗ Q.scheme).left := tensor_isAffine F H.X Q.scheme
  have hc : Continuous (fun x : RingPoint F H.X 𝔸[F] => (x, d)) :=
    continuous_id.prodMk continuous_const
  have hc' := (continuous_affineSchemePointPair F 𝔸[F] H.X Q.scheme).comp hc
  exact (continuous_affineSchemePointMap F 𝔸[F] Q.action.hom).comp hc'

set_option maxHeartbeats 1000000 in
/-- Slice the open action relation at a fixed second coordinate. -/
theorem open_orbit [Mono a.hom.hom] [GeometricallyConnected A.X.hom]
    (d : RingPoint F Q.scheme 𝔸[F]) :
    IsOpenMap (X := RingPoint F H.X 𝔸[F]) (Y := RingPoint F Q.scheme 𝔸[F])
      (fun h => Q.action.act h d) := by
  have := Q.locallyOfFiniteType
  have : IsAffine (H.X ⊗ Q.scheme).left := tensor_isAffine F H.X Q.scheme
  have : IsAffine (Q.scheme ⊗ Q.scheme).left := tensor_isAffine F Q.scheme Q.scheme
  have : LocallyOfFiniteType (H.X ⊗ Q.scheme).hom := tensor_lft
  have : LocallyOfFiniteType (Q.scheme ⊗ Q.scheme).hom := tensor_lft
  have : Smooth (relation Q).left := Q.smooth_action_relation
  obtain ⟨hs, hg⟩ := relation_properties Q
  intro U hU
  have hV := hU.preimage (continuous_affineSchemePointMap F 𝔸[F] (fst H.X Q.scheme))
  have hc : Continuous (fun x : RingPoint F Q.scheme 𝔸[F] => (x, d)) :=
    continuous_id.prodMk continuous_const
  have hk := (continuous_affineSchemePointPair F 𝔸[F] Q.scheme Q.scheme).comp hc
  have ho := (ComponentCompactProof.adelic_open (relation Q) _ hV).preimage hk
  exact (show _ = _ from slice_image Q d U).symm ▸ ho

end Orbit

open AdelicPair _root_.Topology

variable {I G : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
  {i : I ⟶ G} {R : TorusResolution i} {P : AdelicPair R} (Q : HomogeneousQuotient P.a)

/-- The quotient projection after inversion uses left cosets. -/
abbrev leftProjection : P.H.X ⟶ Q.scheme := (𝟙 P.H.X)⁻¹ ≫ Q.projection

omit [NumberField F] in
theorem leftPresentation : Presentation P.a (leftProjection Q) := by
  have := Q.smooth_projection
  have := Q.surjective_projection
  constructor
  · intro U x y
    rw [leftProjection, ← Category.assoc, ← Category.assoc y, GrpObj.comp_inv,
      GrpObj.comp_inv, Category.comp_id, Category.comp_id, Q.fibers, inv_inv]
  · intro U d
    obtain ⟨V, a, x, hf, hs, hl, e⟩ :=
      pull_cover d Q.projection inferInstance inferInstance inferInstance
    refine ⟨V, a, x⁻¹, hf, hs, hl, ?_⟩
    rw [leftProjection, ← Category.assoc, GrpObj.comp_inv, Category.comp_id, inv_inv, e]

theorem quotient_equiv :
    ∃ d : AdelicCoset i ≃ RingPoint F Q.scheme 𝔸[F],
      ∀ c, HasValue (P.j.hom.hom ≫ leftProjection Q) c (d c) := by
  have hr := P.restrict_presentation (leftPresentation Q)
  choose d hd using hr.exists_value
  have hi : Function.Injective d := by
    intro c c' h
    exact (hd c).coset_eq (h.symm ▸ hd c' : HasValue _ c' (d c))
  have hs : Function.Surjective d := by
    intro y
    obtain ⟨c, hc⟩ := hr.exists_coset y
    exact ⟨c, (hd c).unique hc⟩
  exact ⟨Equiv.ofBijective d ⟨hi, hs⟩, hd⟩

variable {d : AdelicCoset i → RingPoint F Q.scheme 𝔸[F]}
    (hd : ∀ c, HasValue (P.j.hom.hom ≫ leftProjection Q) c (d c))

include hd in
/-- The right action on representatives gives the inverse left action on the quotient. -/
theorem orbit_value (x : P.Rep) (φ : AdelicGroupPoints F P.H → AdelicCoset i)
    (hφ : ∀ g, P.Presents (φ g) (x.val * extend P.H g)) (g : AdelicGroupPoints F P.H) :
    d (φ g) = Q.action.act g⁻¹ (d (φ 1)) := by
  have h (k : AdelicGroupPoints F P.H) :
      scalarExtension F ≫ d (φ k) = (x.val * extend P.H k)⁻¹ ≫ Q.projection := by
    have he := (P.presents_iff_value (leftPresentation Q) (hd (φ k)) _).mp (hφ k)
    rw [leftProjection, ← Category.assoc, GrpObj.comp_inv, Category.comp_id] at he
    exact he
  have h₁ := h 1
  rw [map_one, mul_one] at h₁
  have : EffectiveEpi (scalarExtension F).left := scalarExtension_effectiveEpi F
  apply AdelicCoset.cancel_left_epi (scalarExtension F)
  erw [h, SchemeAction.naturality, h₁, Q.action_act_lift, mul_inv_rev, GrpObj.comp_inv]
  rfl

theorem open_of_measures {dx : CosetMeasure i} (hm : P.Measures dx)
    {Y : Type*} [TopologicalSpace Y] (f : AdelicCoset i → Y)
    (hf : ∀ (x : P.Rep) (φ : AdelicGroupPoints F P.H → AdelicCoset i),
      (∀ g, P.Presents (φ g) (x.val * extend P.H g)) → IsOpenMap (f ∘ φ)) :
    letI := dx.topology
    IsOpenMap f := by
  let := dx.topology
  have := P.reductive.isAffineHom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  obtain ⟨-, ⟨S, -, hS⟩, dh, m, -, -, hm⟩ := hm
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨x, -, g, hg⟩ := hS c
  obtain ⟨e, _, _, he, hp, -, -⟩ := hm x
  let φ := e ∘ P.project x
  have hq : IsQuotientMap (P.project x) := isQuotientMap_quotient_mk'
  have hφ : Continuous φ := he.continuous.comp hq.continuous
  have ho := hf x φ (fun k => (hp k _).mpr rfl) _ (hU.preimage hφ)
  have hg' : φ g = c := (hp g c).mp hg
  have hu : φ g ∈ U := hg'.symm ▸ hc
  refine Filter.mem_of_superset (ho.mem_nhds ⟨g, hu, congrArg f hg'⟩) ?_
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨φ k, hk, rfl⟩

include hd in
set_option maxHeartbeats 800000 in
/-- The topology defined by the measured charts agrees with the affine adelic topology. -/
theorem quotient_topology [IsAffine Q.scheme.left] {dx : CosetMeasure i} (hm : P.Measures dx) :
    letI := dx.topology
    Continuous d ∧ IsOpenMap d := by
  let := dx.topology
  have := P.reductive.smooth
  have := P.reductive.isAffineHom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have := P.connected.smooth
  have := P.connected.isAffineHom
  have := P.connected.connectedSpace
  have : GeometricallyConnected P.A.X.hom := P.A.geometricallyConnected_of_connected
  have : Mono P.a.hom.hom := P.closedA.mono_overHom
  let e := P.H.affinePointsRingPointHomeomorph (CommAlgCat.of F 𝔸[F])
  have hchart (x : P.Rep) (φ : AdelicGroupPoints F P.H → AdelicCoset i)
      (hφ : ∀ g, P.Presents (φ g) (x.val * extend P.H g)) :
      d ∘ φ = (fun y : RingPoint F P.H.X 𝔸[F] => Q.action.act y (d (φ 1))) ∘
        e ∘ (fun g : AdelicGroupPoints F P.H => g⁻¹) := by
    funext g
    change d (φ g) = Q.action.act (e g⁻¹) (d (φ 1))
    rw [show e g⁻¹ = (g⁻¹ : AdelicGroupPoints F P.H) from
      P.H.affinePointsRingPointHomeomorph_apply (CommAlgCat.of F 𝔸[F]) g⁻¹]
    exact orbit_value Q hd x φ hφ g
  constructor
  · apply Kappa.continuous_of_measures hm
    intro x φ hφ
    rw [hchart x φ hφ]
    exact (continuous_orbit Q _).comp (e.continuous.comp continuous_inv)
  · apply open_of_measures hm
    intro x φ hφ
    rw [hchart x φ hφ]
    exact (open_orbit Q _).comp (e.isOpenMap.comp (isOpenMap_inv _))

end EndpointGeometry

open EndpointGeometry

set_option maxHeartbeats 800000 in
/-- Transport the proper map of adelic points through the measured coset charts. -/
theorem adelicEndpoint_of_finite : AdelicEndpointReductionStatement.{u} := by
  intro h F _ _ G hG θ p hp dx hdx e he
  obtain ⟨R, P, hm⟩ := hdx
  obtain ⟨Q, f, hfin, hf⟩ := h hG θ p hp R P
  have := hG.isAffineHom
  have := hG.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffine Q.scheme.left := isAffine_of_isAffineHom f.left
  have := Q.locallyOfFiniteType
  obtain ⟨d, hd⟩ := quotient_equiv Q
  let := dx.topology
  obtain ⟨hc, ho⟩ := quotient_topology Q hd hm
  let D := d.toHomeomorphOfContinuousOpen hc ho
  let E := G.affinePointsRingPointHomeomorph (CommAlgCat.of F 𝔸[F])
  have eq : e = E.symm ∘ (fun y : RingPoint F Q.scheme 𝔸[F] => (y ≫ f : RingPoint F G.X 𝔸[F])) ∘ D := by
    funext c
    change e c = E.symm (d c ≫ f)
    refine Eq.trans ?_ (G.affinePointsRingPointHomeomorph_symm_apply
      (CommAlgCat.of F 𝔸[F]) (d c ≫ f)).symm
    obtain ⟨U, u, hfl, hsu, hl, x, hx⟩ := c.localSection
    apply AdelicCoset.cancel_left_epi u
    erw [(AdelicCoset.hasEndpoint_iff c _).mp (he c) U u x hx, ← Category.assoc,
      ← (hd c U u x).mp hx, ← Category.assoc x, leftProjection, ← Category.assoc,
      GrpObj.comp_inv, Category.comp_id, Category.assoc, hf]
  rw [eq]
  exact E.symm.isProperMap.comp ((proper_postcomp f).comp D.isProperMap)

end Langlands.Stabilization.TwistedElliptic
