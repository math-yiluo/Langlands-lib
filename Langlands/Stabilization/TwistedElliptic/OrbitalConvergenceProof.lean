import Langlands.Stabilization.TwistedElliptic.OrbitalConvergenceReductionProof
import Langlands.Stabilization.TwistedElliptic.AdelicEndpointReductionProof
import Langlands.Stabilization.TwistedElliptic.AdelicCosetEndpointProof
import Langlands.Stabilization.TwistedElliptic.StableCentralizerProof
import Langlands.Stabilization.TwistedElliptic.OrbitalNeutralComparison
import Langlands.Endoscopy.SimultaneousTransfer.TwistedClassZariskiClosed
import Langlands.GroupScheme.BaseChangeReflection
import Langlands.GroupScheme.RelativeIdentityComponent.BaseChange
import Langlands.GroupScheme.AffineClosedOrbit
import Langlands.GroupScheme.Absolute.CentralizerProductClosedness
import Langlands.GroupScheme.HomogeneousQuotientTower
import Langlands.GroupScheme.HomogeneousQuotientBaseChange
import Langlands.AlgebraicGeometry.Morphisms.FpqcFiniteDescent

/-! # Convergence on the adelic rational twisted orbit -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer HomogeneousQuotientFromEmbedding
open Endoscopy.SimultaneousTransfer Endoscopy.SimultaneousTransfer.TwistedClassClosed
open Langlands.AlgebraicGeometry.PointTopology

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace RationalOrbit

section Geometric

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}

/-- Use the left action, with the inverse of the conjugator in the rational expansion. -/
abbrev coboundary (a : G ≅ G) : G.X ⟶ G.X :=
  (twistedSubgroupSchemeAction (𝟙 G) a.hom).orbitMap 1

theorem comp_coboundary (a : G ≅ G) {T : Over (Spec (CommRingCat.of k))} (g : T ⟶ G.X) :
    g ≫ coboundary a = g * (g ≫ a.hom.hom.hom)⁻¹ := by
  have h := comp_twistedSubgroupSchemeAction_orbit (𝟙 G) a.hom g
  rw [Grp.id_hom_hom, Category.comp_id, Category.id_comp] at h
  exact h

theorem fibers (a : G ≅ G) {T : Over (Spec (CommRingCat.of k))} (g h : T ⟶ G.X) :
    g ≫ coboundary a = h ≫ coboundary a ↔
      g⁻¹ * h ∈ (endomorphismFixedSubgroup a.hom).carrier T := by
  rw [comp_coboundary, comp_coboundary, mem_endomorphismFixedSubgroup, MonObj.mul_comp,
    GrpObj.inv_comp, eq_mul_inv_iff_mul_eq, mul_assoc, eq_inv_mul_iff_mul_eq]

private theorem restrict_iso {H : GroupScheme (Spec (CommRingCat.of k))}
    (i : H ⟶ G) (hi : IsClosedSubgroup i) (a : G ≅ G)
    (h : SubgroupFunctor.range (i ≫ a.hom) = SubgroupFunctor.range i) :
    ∃ e : H ≅ H, i ≫ a.hom = e.hom ≫ i := by
  have : IsClosedImmersion i.hom.hom.left := hi
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  have h₁ : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨inferInstance, rfl⟩
  have h₂ : (SubgroupFunctor.range i).IsRepresentedBy (i ≫ a.hom) :=
    ⟨by rw [Grp.comp_hom_hom]; infer_instance, h⟩
  exact ⟨h₂.isoOfIsRepresentedBy h₁, (h₂.isoOfIsRepresentedBy_hom_comp h₁).symm⟩

open BorelPointContainment

/-- Saturation of the Borel orbit of the identity, allowing arbitrary outer order. -/
theorem closed_coboundary [IsAlgClosed k] (hG : IsConnectedReductive G) (a : G ≅ G)
    {B : GroupScheme (Spec (CommRingCat.of k))} {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {i : B ⟶ G} {j : T.toGrp ⟶ G} (hij : IsBorelPair i j)
    (hb : SubgroupFunctor.range (i ≫ a.hom) = SubgroupFunctor.range i)
    (ht : SubgroupFunctor.range (j ≫ a.hom) = SubgroupFunctor.range j) :
    IsClosed (Set.range (coboundary a).left) := by
  obtain ⟨hi, hj, f, hfj⟩ := hij
  obtain ⟨e, he⟩ := restrict_iso i hi.isClosedSubgroup a hb
  obtain ⟨d, hd⟩ := restrict_iso j hj.2.1 a ht
  have : Smooth G.X.hom := hG.smooth
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : ConnectedSpace G.X.left := hG.connectedSpace
  have : Smooth B.X.hom := hi.smooth
  have : ConnectedSpace B.X.left := hi.connectedSpace
  have : IsClosedImmersion i.hom.hom.left := hi.isClosedSubgroup
  have : IsAffineHom B.X.hom := (Over.w i.hom.hom) ▸ inferInstance
  have : LocallyOfFiniteType B.X.hom := (Over.w i.hom.hom) ▸ inferInstance
  have hf : IsMaximalTorus f :=
    IsMaximalTorus.of_comp hi.isClosedSubgroup (by rw [hfj]; exact hj)
  have hfe : f ≫ e.hom = d.hom ≫ f := by
    have h : (f ≫ e.hom) ≫ i = (d.hom ≫ f) ≫ i := by
      rw [Category.assoc, ← he, ← Category.assoc, hfj, hd, ← hfj, Category.assoc]
    apply Grp.hom_ext
    apply Over.OverMorphism.ext
    exact (cancel_mono i.hom.hom.left).mp
      (congrArg (fun q : T.toGrp ⟶ G => q.hom.hom.left) h)
  obtain ⟨Y, hY, hm⟩ :=
    exists_isClosed_twistedOrbit_of_solvable hi.isSolvableGroupScheme hf e d.hom hfe
  have hci (c : rationalPoints B) : (c * (c ≫ e.hom.hom.hom)⁻¹) ≫ i.hom.hom =
      (c ≫ i.hom.hom) * (c ≫ i.hom.hom ≫ a.hom.hom.hom)⁻¹ := by
    rw [MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, ← Grp.comp_hom_hom, ← he,
      Grp.comp_hom_hom]
  have hmem (y : rationalPoints G) :
      y.left (IsLocalRing.closedPoint k) ∈ i.hom.hom.left '' Y ↔
        ∃ c : rationalPoints B, y = (c ≫ i.hom.hom) * (c ≫ i.hom.hom ≫ a.hom.hom.hom)⁻¹ := by
    constructor
    · intro h
      obtain ⟨w, hw, rfl⟩ := exists_rationalPoint_of_mem_image i.hom.hom hY y h
      obtain ⟨c, rfl⟩ := (hm w).mp hw
      exact ⟨c, hci c⟩
    · rintro ⟨c, hc⟩
      refine ⟨_, (hm _).mpr ⟨c, rfl⟩, ?_⟩
      rw [← comp_left_apply, hci, hc]
  obtain ⟨Z, hZ, hz⟩ := exists_isClosed_twisted_saturation hi a.hom
    (i.hom.hom.left.isClosedEmbedding.isClosedMap _ hY) (by
      intro b y hy
      obtain ⟨c, rfl⟩ := (hmem y).mp hy
      apply (hmem _).mpr
      refine ⟨b⁻¹ * c, ?_⟩
      simp only [MonObj.mul_comp, GrpObj.inv_comp, ← Category.assoc]
      group)
  have h1 : (1 : rationalPoints G).left (IsLocalRing.closedPoint k) ∈ i.hom.hom.left '' Y := by
    apply (hmem _).mpr
    exact ⟨1, by rw [← Category.assoc, MonObj.one_comp, MonObj.one_comp, inv_one, mul_one]⟩
  have hsub : Set.range (coboundary a).left ⊆ Z := by
    have : JacobsonSpace G.X.left := LocallyOfFiniteType.jacobsonSpace G.X.hom
    rintro _ ⟨x, rfl⟩
    by_contra hx
    obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints
      (show ((coboundary a).left ⁻¹' Zᶜ).Nonempty from ⟨x, hx⟩)
      (hZ.isOpen_compl.preimage (coboundary a).left.continuous).isLocallyClosed
    let g : rationalPoints G := Over.homMk (pointOfClosedPoint G.X.hom y hyc) (by simp)
    apply hy
    have hg := (hz (g ≫ coboundary a)).mpr ⟨g, by
      rw [comp_coboundary, inv_mul_cancel_left, inv_mul_cancel]; exact h1⟩
    change (coboundary a).left (pointOfClosedPoint G.X.hom y hyc (IsLocalRing.closedPoint k)) ∈ Z at hg
    rwa [pointOfClosedPoint_apply] at hg
  apply CentralizerProduct.isClosed_range_of_rational_closure_points
  intro y hy
  obtain ⟨g, hg⟩ := (hz y).mp (closure_minimal hsub hZ (hy ⟨IsLocalRing.closedPoint k, rfl⟩))
  obtain ⟨c, hc⟩ := (hmem _).mp hg
  refine ⟨g * (c ≫ i.hom.hom), ?_⟩
  rw [comp_coboundary, MonObj.mul_comp, Category.assoc, mul_inv_rev, mul_assoc,
    ← mul_assoc (c ≫ i.hom.hom), ← hc]
  group

end Geometric

section Finite

variable {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))} {i : H ⟶ G}

/-- The projection of a homogeneous quotient is an effective epimorphism. -/
private theorem projection_epi (Q : HomogeneousQuotient i) : EffectiveEpi Q.projection.left := by
  have := Q.smooth_projection
  have := Q.surjective_projection
  have := Q.quasiCompact_projection
  infer_instance

private theorem geometric_finite [IsAlgClosed k] (hG : IsConnectedReductive G) (a : G ≅ G)
    (hi : (endomorphismFixedSubgroup a.hom).IsRepresentedBy i)
    (Q : HomogeneousQuotient i) (r : Q.scheme ⟶ G.X) (hr : Q.projection ≫ r = coboundary a)
    (hc : IsClosed (Set.range (coboundary a).left)) : IsFinite r.left := by
  have : Smooth G.X.hom := hG.smooth
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsReduced G.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k G.X.left G.X.hom
  let A := twistedSubgroupSchemeAction (𝟙 G) a.hom
  have hff := A.orbitImageProjection_faithfullyFlat 1 hc
  have : Flat (A.orbitImageProjection 1).left := hff.1
  have : Surjective (A.orbitImageProjection 1).left := hff.2.1
  have : QuasiCompact (A.orbitImageProjection 1).left := hff.2.2
  have := projection_epi Q
  have hcomp (T : Over (Spec (CommRingCat.of k))) (g h : T ⟶ G.X) :
      g ≫ Q.projection = h ≫ Q.projection ↔
      g ≫ A.orbitImageProjection 1 = h ≫ A.orbitImageProjection 1 := by
    rw [Q.fibers, hi.2, A.orbitImageProjection_comp_eq_iff]
    exact (fibers a g h).symm
  let e := HomogeneousQuotientComparison.iso Q.projection (A.orbitImageProjection 1) hcomp
  have he : Q.projection ≫ e.hom = A.orbitImageProjection 1 :=
    HomogeneousQuotientComparison.comp_iso_hom _ _ hcomp
  have : Epi Q.projection := Over.epi_of_epi_left _
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have heq : r = e.hom ≫ A.orbitImageInclusion 1 := by
    apply (cancel_epi Q.projection).mp
    rw [hr, ← Category.assoc, he, A.orbitImageProjection_comp]
  rw [heq, Over.comp_left]
  infer_instance

private theorem baseChange_coboundary {L : Type u} [Field L]
    (b : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of k)) (a : G ≅ G) :
    (Over.pullback b).map (coboundary a) = coboundary ((GroupScheme.baseChange b).mapIso a) := by
  let T := ((GroupScheme.baseChange b).obj G).X
  have he (x : T ⟶ T) : baseChangePointsEquiv b G T (x ≫ (Over.pullback b).map (coboundary a)) =
      baseChangePointsEquiv b G T x ≫ coboundary a :=
    Adjunction.homEquiv_naturality_right_symm _ _ _
  apply (baseChangePointsEquiv b G T).injective
  rw [← Category.id_comp ((Over.pullback b).map _), he, comp_coboundary,
    ← Category.id_comp (coboundary _), comp_coboundary, map_mul, map_inv]
  exact congrArg (fun v => baseChangePointsEquiv b G T (𝟙 T) * v⁻¹)
    (baseChangePointsEquiv_comp b a.hom T (𝟙 T)).symm

/-- The full stabilizer quotient maps finitely to the ambient group. -/
theorem finite_full (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G)
    (hp : IsQuasiSemisimple θ p) (Q : HomogeneousQuotient (full hG θ p).hom) :
    ∃ r : Q.scheme ⟶ G.X, IsFinite r.left ∧ Q.projection ≫ r = coboundary (adjointAt θ p) := by
  let a := adjointAt θ p
  have := projection_epi Q
  have hdes (T : Over (Spec (CommRingCat.of k))) (g h : T ⟶ G.X)
      (he : g ≫ Q.projection = h ≫ Q.projection) : g ≫ coboundary a = h ≫ coboundary a := by
    rw [fibers, ← (full hG θ p).represents.2]
    exact (Q.fibers _ g h).mp he
  let r := HomogeneousQuotientComparison.desc Q.projection (coboundary a) hdes
  have hr : Q.projection ≫ r = coboundary a := HomogeneousQuotientComparison.fac_desc _ _ _
  refine ⟨r, ?_, hr⟩
  let b := toAlgebraicClosure k
  obtain ⟨hs, hf, hq⟩ := fieldExtension_fpqc k (AlgebraicClosure k)
  have : Surjective b := hs
  have : Flat b := hf
  have : QuasiCompact b := hq
  have hπ : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})
      (pullback.fst G.X.hom b) := ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  apply MorphismProperty.of_isPullback_of_descendsAlong (P := @IsFinite)
    (RelativeIdentityComponent.overPullback_isPullback b r) hπ
  obtain ⟨B, T, i, j, hij, hb, ht⟩ := hp
  have hG' := hG.baseChange_fieldPoint b
  have hc := closed_coboundary hG' ((GroupScheme.baseChange b).mapIso a) hij hb ht
  refine geometric_finite hG' ((GroupScheme.baseChange b).mapIso a)
    (OrbitalSign.full_represents_baseChange hG θ p (AlgebraicClosure k)) (Q.baseChange b)
    ((Over.pullback b).map r) ?_ hc
  change (Over.pullback b).map Q.projection ≫ _ = _
  rw [← Functor.map_comp, hr, baseChange_coboundary]

open HomogeneousQuotientTower ComponentCompactProof

/-- The change from the neutral to the full stabilizer is finite, by pulling back
along the full quotient projection. -/
theorem finite_tower [Mono i.hom.hom] [Smooth H.X.hom] [IsAffineHom H.X.hom]
    (D : HomogeneousQuotient (identityComponentι H ≫ i)) (Q : HomogeneousQuotient i) :
    IsFinite (towerMap (identityComponentι H) D Q).left := by
  let j := identityComponentι H
  let R := componentQuotient H
  let P : HomogeneousQuotient j := ⟨R.quotient.X, R.projection.hom.hom, R.separated,
    R.locallyOfFiniteType, R.quasiCompact, R.smooth_projection, R.surjective_projection,
    R.quasiCompact_projection, ComponentCompactProof.fibers H⟩
  have := Q.smooth_projection
  have hπ : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})
      Q.projection.left := ⟨⟨Q.surjective_projection, inferInstance⟩, Q.quasiCompact_projection⟩
  let m := towerMap j D Q
  have hp : IsPullback (pullback.snd m Q.projection).left (pullback.fst m Q.projection).left
      Q.projection.left m.left := (IsPullback.of_hasPullback m Q.projection).flip.map (Over.forget _)
  apply MorphismProperty.of_isPullback_of_descendsAlong (P := @IsFinite) hp hπ
  let e := towerPullbackIso j D Q P
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have he : towerArrow j D Q ≫ e.hom = 𝟙 G.X ⊗ₘ P.projection := by
    have := effectiveEpi_towerArrow j D Q
    have := effectiveEpi_tensorHom (G := G) j P
    exact HomogeneousQuotientComparison.comp_iso_hom _ _
      (fun _ x y => towerArrow_eq_iff j D Q P x y)
  have : EffectiveEpi (towerArrow j D Q).left := effectiveEpi_towerArrow j D Q
  have : Epi (towerArrow j D Q) := Over.epi_of_epi_left _
  have heq : pullback.snd m Q.projection = e.hom ≫ fst G.X P.scheme := by
    apply (cancel_epi (towerArrow j D Q)).mp
    rw [towerArrow_snd, ← Category.assoc, he]
    simp [HomogeneousCosetRelation.source]
  have : IsFinite P.scheme.hom := isFinite_quotient H
  have hfst : IsFinite (fst G.X P.scheme).left := by
    change IsFinite (pullback.fst G.X.hom P.scheme.hom)
    infer_instance
  rw [heq, Over.comp_left]
  infer_instance

end Finite

open EndpointGeometry QuotientIntegration _root_.Topology Adelic

variable {F : Type u} [Field F] [NumberField F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}

/-- The adelic orbit in an affine homogeneous space with connected stabilizer
is open and closed. Inversion identifies its parametrization with left cosets. -/
theorem proper_projection {i : H ⟶ G} [Mono i.hom.hom] [GeometricallyConnected H.X.hom]
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (D : HomogeneousQuotient i) [IsAffine D.scheme.left] :
    ∃ ψ : Orbit i → RingPoint F D.scheme 𝔸[F], IsProperMap ψ ∧
      ∀ x : AdelicGroupPoints F G, ψ (toOrbit i x) = x⁻¹ ≫ D.projection := by
  let φ : AdelicGroupPoints F G → RingPoint F D.scheme 𝔸[F] := fun x => x⁻¹ ≫ D.projection
  let E := G.affinePointsRingPointHomeomorph (CommAlgCat.of F 𝔸[F])
  let d : RingPoint F D.scheme 𝔸[F] := (1 : adelicSpec F ⟶ G.X) ≫ D.projection
  have he : φ = (fun g : RingPoint F G.X 𝔸[F] => D.action.act g d) ∘ E ∘
      (fun x : AdelicGroupPoints F G => x⁻¹) := by
    funext x
    change x⁻¹ ≫ D.projection = D.action.act (E x⁻¹) ((1 : adelicSpec F ⟶ G.X) ≫ D.projection)
    rw [show E x⁻¹ = (x⁻¹ : AdelicGroupPoints F G) from
      G.affinePointsRingPointHomeomorph_apply (CommAlgCat.of F 𝔸[F]) x⁻¹,
      D.action_act_lift, mul_one]
  have hc : Continuous φ := by
    rw [he]
    exact (continuous_orbit D d).comp (E.continuous.comp continuous_inv)
  have ho : IsOpenMap φ := by
    rw [he]
    exact (open_orbit D d).comp (E.isOpenMap.comp (isOpenMap_inv _))
  have hcl : IsClosed (Set.range φ) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro y hy
    refine ⟨_, ?_, (open_orbit D y).isOpen_range,
      (show y ∈ Set.range (fun g : RingPoint F G.X 𝔸[F] => D.action.act g y) from
        ⟨(1 : adelicSpec F ⟶ G.X), D.action.act_one _⟩)⟩
    rintro _ ⟨g, rfl⟩ ⟨x, hx⟩
    apply hy
    let a : AdelicGroupPoints F G := g
    refine ⟨(a⁻¹ * x⁻¹)⁻¹, ?_⟩
    change ((a⁻¹ * x⁻¹)⁻¹)⁻¹ ≫ D.projection = y
    change x⁻¹ ≫ D.projection = D.action.act a y at hx
    rw [inv_inv, ← D.action_act_lift, hx, ← D.action.act_mul, inv_mul_cancel, D.action.act_one]
  have hrel (x y : AdelicGroupPoints F G) :
      QuotientGroup.rightRel (adelicImage i) x y ↔ φ x = φ y := by
    change _ ↔ x⁻¹ ≫ D.projection = y⁻¹ ≫ D.projection
    rw [QuotientGroup.rightRel_apply, eq_comm, D.fibers, inv_inv, SubgroupFunctor.mem_range]
    rfl
  let ψ : Orbit i → RingPoint F D.scheme 𝔸[F] :=
    Quotient.lift φ (fun x y h => (hrel x y).mp h)
  have hi : Function.Injective ψ := by
    intro x y h
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    exact Quotient.sound ((hrel _ _).mpr h)
  have hq := leftQuotient_isOpenQuotientMap (adelicImage i)
  have hemb : IsOpenEmbedding ψ :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap (hc.quotient_lift _) hi
      (IsOpenMap.of_comp hq.continuous hq.surjective ho)
  have hclosed : IsClosedEmbedding ψ := ⟨hemb.isEmbedding, by
    rw [← hq.surjective.range_comp ψ]
    exact hcl⟩
  exact ⟨ψ, hclosed.isProperMap, fun _ => rfl⟩

variable (hG : IsConnectedReductive G) (θ : G ≅ G) (p : EllipticPoint hG θ)

theorem constant_adelic (g : rationalPoints G) :
    G.constantPoint g (adelicSpec F) = adelicPoint g := by
  rw [← AdelicCoset.comp_adelicPoint g (𝟙 (adelicSpec F)), Category.id_comp]

theorem coboundary_endpoint (g : rationalPoints G) (x : AdelicGroupPoints F G) :
    (x⁻¹ ≫ coboundary (adjointAt θ g)) * adelicPoint g = adelicEndpoint θ g x := by
  rw [comp_coboundary, GrpObj.inv_comp, inv_inv, adjointAt, Iso.trans_hom,
    Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constant_adelic,
    adelicEndpoint, AdelicGroupPoints.map_apply, affinePointsTarget_apply]
  group

open HomogeneousQuotientTower

omit [NumberField F] in
private theorem quotient_exists [Smooth G.X.hom] [IsAffineHom G.X.hom]
    [Smooth H.X.hom] (i : H ⟶ G) (hi : IsClosedSubgroup i) :
    Nonempty (HomogeneousQuotient i) := by
  obtain ⟨X, q, hsep, hlft, hqc, hsm, hsur, hqqc, hfib⟩ :=
    smoothSubgroupQuotientExistence F G H i hi inferInstance
  exact ⟨⟨X, q, hsep, hlft, hqc, hsm, hsur, hqqc, hfib⟩⟩

/-- Properness before passage from the neutral to the stable centralizer. -/
theorem proper_neutral :
    let C := full hG θ p.val
    let i := identityComponentι C.group ≫ C.hom
    ∃ e : Orbit i → AdelicGroupPoints F G, IsProperMap e ∧
      ∀ x, e (toOrbit i x) = adelicEndpoint θ p.val x := by
  let C := full hG θ p.val
  let i := identityComponentι C.group ≫ C.hom
  have := hG.isAffineHom
  have := hG.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hi : IsClosedSubgroup i := by
    have : IsClosedImmersion (identityComponentι C.group).hom.hom.left :=
      IdentityComponent.isClosedSubgroup_identityComponentι C.group
    have : IsClosedImmersion C.hom.hom.hom.left := C.closed
    change IsClosedImmersion ((identityComponentι C.group).hom.hom.left ≫ C.hom.hom.hom.left)
    infer_instance
  obtain ⟨D⟩ := quotient_exists i hi
  obtain ⟨Q⟩ := quotient_exists C.hom C.closed
  have : Mono C.hom.hom.hom := C.closed.mono_overHom
  have : Mono i.hom.hom := hi.mono_overHom
  obtain ⟨r, hr, hpr⟩ := finite_full hG θ p.val p.property.1 Q
  let m := towerMap (identityComponentι C.group) D Q
  have : IsFinite m.left := finite_tower D Q
  let f := m ≫ r
  have : IsFinite f.left := by
    change IsFinite (m.left ≫ r.left)
    infer_instance
  have hf : D.projection ≫ f = coboundary (adjointAt θ p.val) := by
    exact (Category.assoc D.projection m r).symm.trans
      ((congrArg (· ≫ r) (projection_towerMap (identityComponentι C.group) D Q)).trans hpr)
  have : IsAffine D.scheme.left := isAffine_of_isAffineHom f.left
  have := D.locallyOfFiniteType
  obtain ⟨ψ, hψ, hψx⟩ := proper_projection D
  let E := G.affinePointsRingPointHomeomorph (CommAlgCat.of F 𝔸[F])
  let e := (Homeomorph.mulRight (adelicPoint p.val)) ∘ E.symm ∘
    (fun y : RingPoint F D.scheme 𝔸[F] => (y ≫ f : RingPoint F G.X 𝔸[F])) ∘ ψ
  refine ⟨e, (Homeomorph.mulRight _).isProperMap.comp
    (E.symm.isProperMap.comp ((proper_postcomp f).comp hψ)), ?_⟩
  intro x
  change E.symm (ψ (toOrbit i x) ≫ f) * adelicPoint p.val = _
  rw [hψx, Category.assoc, hf]
  exact (congrArg (· * adelicPoint p.val)
    (G.affinePointsRingPointHomeomorph_symm_apply (CommAlgCat.of F 𝔸[F])
      (x⁻¹ ≫ coboundary (adjointAt θ p.val)))).trans (coboundary_endpoint θ p.val x)

theorem endpoint_out (x : AdelicGroupPoints F G) :
    adelicEndpoint θ p.val (toOrbit (stableι hG θ p.val) x).out =
      adelicEndpoint θ p.val x := by
  let q := toOrbit (stableι hG θ p.val) x
  have h : QuotientGroup.rightRel (adelicImage (stableι hG θ p.val)) x q.out :=
    Quotient.exact (Quotient.out_eq q).symm
  have hm : q.out * x⁻¹ ∈
      (SubgroupFunctor.range (stableι hG θ p.val)).carrier (adelicSpec F) :=
    QuotientGroup.rightRel_apply.mp h
  have he := AdelicCoset.twistedConjugate_mul_of_mem hG θ p.val x hm
  rw [inv_mul_cancel_right, AdelicCoset.twistedConjugate, AdelicCoset.twistedConjugate,
    constant_adelic] at he
  exact he

/-- Properness passes along the continuous surjection to the stable quotient. -/
theorem proper_endpoint :
    IsProperMap (fun q : RationalOrbit p => adelicEndpoint θ p.val q.out) ∧
      ∀ x, adelicEndpoint θ p.val (toOrbit (stableι hG θ p.val) x).out =
        adelicEndpoint θ p.val x := by
  refine ⟨?_, endpoint_out hG θ p⟩
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let C := full hG θ p.val
  let i := identityComponentι C.group ≫ C.hom
  let j := stableι hG θ p.val
  have hle : adelicImage i ≤ adelicImage j := by
    intro x hx
    exact neutral_le_stable hG θ p.val (adelicSpec F) hx
  let π : Orbit i → RationalOrbit p := Quotient.lift (toOrbit j) (by
    intro x y h
    exact Quotient.sound (QuotientGroup.rightRel_apply.mpr
      (hle (QuotientGroup.rightRel_apply.mp h))))
  have hπ : Continuous π := (leftQuotient_isOpenQuotientMap (adelicImage j)).continuous.quotient_lift _
  have hsurj : Function.Surjective π := by
    intro q
    induction q using Quotient.inductionOn with
    | h x => exact ⟨toOrbit i x, rfl⟩
  let g : RationalOrbit p → AdelicGroupPoints F G := fun q => adelicEndpoint θ p.val q.out
  have hg : Continuous g := by
    apply (leftQuotient_isOpenQuotientMap (adelicImage j)).isQuotientMap.continuous_iff.mpr
    rw [show g ∘ leftQuotientMap (adelicImage j) = adelicEndpoint θ p.val from
      funext (endpoint_out hG θ p)]
    exact (continuous_inv.mul continuous_const).mul (AdelicGroupPoints.map F G G θ.hom).continuous
  obtain ⟨e, he, hex⟩ := proper_neutral hG θ p
  have heq : g ∘ π = e := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => exact (endpoint_out hG θ p x).trans (hex x).symm
  exact isProperMap_of_comp_of_surj hπ hg (heq.symm ▸ he) hsurj

end RationalOrbit

/-- Descent and absolute convergence of the elliptic orbital integrals of §V.1. -/
theorem orbitalConvergence : OrbitalConvergenceStatement.{u} :=
  orbitalConvergence_of_proper RationalOrbit.proper_endpoint

end Langlands.Stabilization.TwistedElliptic
