import Langlands.Stabilization.TwistedElliptic.AdelicEndpointReductionProof
import Langlands.Stabilization.TwistedElliptic.StableCentralizerProof
import Langlands.Stabilization.TwistedElliptic.ComponentCompactProof
import Langlands.GroupScheme.HomogeneousQuotientTower
import Langlands.AlgebraicGeometry.FiniteInvariantFactorization
import Langlands.AlgebraicGeometry.Morphisms.FpqcFiniteDescent
import Langlands.Stabilization.TwistedElliptic.ClosedTwistedOrbit
import Langlands.GroupScheme.HomogeneousQuotientBaseChange
import Langlands.GroupScheme.HomogeneousQuotientMonomorphism
import Langlands.GroupScheme.HomogeneousQuotientSchemeAction
import Langlands.GroupScheme.HomogeneousClosedImmersion
import Langlands.GroupScheme.RelativeIdentityComponent.BaseChange
import Langlands.GroupScheme.Absolute.AlgebraicClosureBaseChange
import Langlands.GroupScheme.FlagCoreQuotient
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # Finiteness through the neutral and full centralizer quotients -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Centralizer HomogeneousQuotientFromEmbedding HomogeneousQuotientTower
open HomogeneousQuotientComparison AdelicPair AdelicCoset

universe u

namespace EndpointGeometry

section Tower

variable {S : Scheme.{u}} {G H M : GroupScheme S} {i : H ⟶ G} (j : M ⟶ H)
    (QM : HomogeneousQuotient (j ≫ i)) (QH : HomogeneousQuotient i)
    (D : HomogeneousQuotient j)

/-- Finiteness of the intermediate homogeneous space gives finiteness
of the map between the two ambient quotients. -/
theorem finite_tower [Mono i.hom.hom] (hD : IsFinite D.scheme.hom) :
    IsFinite (towerMap j QM QH).left := by
  let e := towerPullbackIso j QM QH D
  have he : towerArrow j QM QH ≫ e.hom = 𝟙 G.X ⊗ₘ D.projection := by
    have := effectiveEpi_towerArrow j QM QH
    have := effectiveEpi_tensorHom (G := G) j D
    exact comp_iso_hom _ _ _
  have hp : e.hom ≫ fst G.X D.scheme = pullback.snd (towerMap j QM QH) QH.projection := by
    have := effectiveEpi_towerArrow j QM QH
    have : Epi (towerArrow j QM QH) := Over.epi_of_epi_left _
    apply (cancel_epi (towerArrow j QM QH)).mp
    rw [← Category.assoc, he, tensorHom_fst, Category.comp_id, towerArrow_snd]
    rfl
  have hfin : IsFinite (pullback.snd (towerMap j QM QH) QH.projection).left := by
    have : IsIso e.hom.left := (Over.forget _).map_isIso e.hom
    have : IsFinite (fst G.X D.scheme).left :=
      inferInstanceAs (IsFinite (pullback.fst G.X.hom D.scheme.hom))
    rw [← hp, Over.comp_left]
    infer_instance
  have := QH.smooth_projection
  have := QH.surjective_projection
  have := QH.quasiCompact_projection
  have sq := (IsPullback.of_hasPullback (towerMap j QM QH) QH.projection).map (Over.forget S)
  simp only [Over.forget_map] at sq
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := @IsFinite)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) sq.flip
    ⟨⟨QH.surjective_projection, inferInstance⟩, QH.quasiCompact_projection⟩ hfin

end Tower

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}

theorem quotient_exists [Smooth G.X.hom] [IsAffineHom G.X.hom] {i : H ⟶ G}
    (hi : IsClosedSubgroup i) [Smooth H.X.hom] : Nonempty (HomogeneousQuotient i) := by
  obtain ⟨Y, p, hs, hl, hc, hsm, hsurj, hqc, hf⟩ :=
    smoothSubgroupQuotientExistence F G H i hi inferInstance
  exact ⟨⟨Y, p, hs, hl, hc, hsm, hsurj, hqc, hf⟩⟩

open ComponentCompactProof in
theorem finite_neutral [Smooth H.X.hom] [IsAffineHom H.X.hom] {i : H ⟶ G}
    (hi : IsClosedSubgroup i) (D : HomogeneousQuotient (identityComponentι H ≫ i))
    (Q : HomogeneousQuotient i) : IsFinite (towerMap (identityComponentι H) D Q).left := by
  have := hi.mono_overHom
  let C := componentQuotient H
  let B : HomogeneousQuotient (identityComponentι H) :=
    ⟨C.quotient.X, C.projection.hom.hom, C.separated, C.locallyOfFiniteType, C.quasiCompact,
      C.smooth_projection, C.surjective_projection, C.quasiCompact_projection, fibers H⟩
  exact finite_tower (identityComponentι H) D Q B (isFinite_quotient H)

variable [NumberField F] {hG : IsConnectedReductive G} {θ : G ≅ G} {p : rationalPoints G}

theorem twisted_eq_of_fiber {Y : Over (Spec (CommRingCat.of F))} {q : G.X ⟶ Y}
    (hq : Presentation (stableι hG θ p) q)
    (T : Over (Spec (CommRingCat.of F))) (x y : T ⟶ G.X) (he : x ≫ q = y ≫ q) :
    twistedConjugate θ p x = twistedConjugate θ p y := by
  have h := twistedConjugate_mul_of_mem hG θ p y ((hq.fiber T x y).mp he)
  rwa [inv_mul_cancel_right] at h

/-- Descend the endpoint along any left coset presentation, without
requiring the presentation morphism itself to be smooth. -/
theorem desc_endpoint {Y : Over (Spec (CommRingCat.of F))} {q : G.X ⟶ Y}
    (hq : Presentation (stableι hG θ p) q) :
    ∃ f : Y ⟶ G.X, ∀ (T : Over (Spec (CommRingCat.of F))) (x : T ⟶ G.X),
      (x ≫ q) ≫ f = twistedConjugate θ p x := by
  obtain ⟨V, b, y, hfl, hs, hl, hy⟩ := hq.cover Y (𝟙 Y)
  rw [Category.comp_id] at hy
  have hh : ∀ (T : Over (Spec (CommRingCat.of F))) (s t : T ⟶ V), s ≫ b = t ≫ b →
      s ≫ twistedConjugate θ p y = t ≫ twistedConjugate θ p y := by
    intro T s t he
    rw [comp_twistedConjugate, comp_twistedConjugate]
    apply twisted_eq_of_fiber hq
    rw [Category.assoc, Category.assoc, hy, he]
  let f := HomogeneousQuotientComparison.desc b (twistedConjugate θ p y) hh
  have hf : b ≫ f = twistedConjugate θ p y := fac_desc _ _ _
  refine ⟨f, ?_⟩
  intro T x
  obtain ⟨Z, a, c, ha, hs', hl', he⟩ := pull_cover (x ≫ q) b hfl hs hl
  apply cancel_left_epi a
  rw [← Category.assoc, he, Category.assoc, hf, comp_twistedConjugate, comp_twistedConjugate]
  apply twisted_eq_of_fiber hq
  rw [Category.assoc, Category.assoc, hy, he]

variable {R : TorusResolution (stableι hG θ p)} {P : AdelicPair R}

/-- The quotient by the neutral centralizer covers the enlarged quotient. -/
theorem cover_quotient
    (D : HomogeneousQuotient
      (identityComponentι (full hG θ p).group ≫ (full hG θ p).hom))
    (Q : HomogeneousQuotient P.a) :
    ∃ d : D.scheme ⟶ Q.scheme, Surjective d.left ∧
      D.projection ≫ d = P.j.hom.hom ≫ Q.projection := by
  have := D.smooth_projection
  have := D.surjective_projection
  have hp := P.restrict_presentation (leftPresentation Q)
  have hh : ∀ (T : Over (Spec (CommRingCat.of F))) (s t : T ⟶ G.X),
      s ≫ D.projection = t ≫ D.projection →
      s ≫ P.j.hom.hom ≫ Q.projection = t ≫ P.j.hom.hom ≫ Q.projection := by
    intro T s t hst
    have hr := neutral_le_stable hG θ p T ((D.fibers _ _ _).mp hst)
    have he := (hp.fiber T s⁻¹ t⁻¹).mpr (by rwa [inv_inv])
    simp only [leftProjection, ← Category.assoc, GrpObj.comp_inv, GrpObj.inv_comp,
      Category.comp_id, inv_inv] at he
    simpa only [Category.assoc] using he
  let d := HomogeneousQuotientComparison.desc D.projection (P.j.hom.hom ≫ Q.projection) hh
  have he : D.projection ≫ d = P.j.hom.hom ≫ Q.projection := fac_desc _ _ _
  refine ⟨d, ?_, he⟩
  obtain ⟨V, b, y, _, hs, _, hy⟩ := hp.cover Q.scheme (𝟙 _)
  have hy' : (y⁻¹ ≫ D.projection) ≫ d = b := by
    rw [Category.assoc, he, ← Category.assoc, GrpObj.inv_comp]
    simpa only [leftProjection, ← Category.assoc, GrpObj.comp_inv,
      Category.comp_id] using hy
  have : Surjective ((y⁻¹ ≫ D.projection).left ≫ d.left) := by
    rwa [← Over.comp_left, hy']
  exact Surjective.of_comp (y⁻¹ ≫ D.projection).left d.left

set_option maxHeartbeats 600000 in
/-- A closed immersion for the full twisted orbit suffices for the finite
endpoint morphism on every enlargement. -/
theorem finite_of_full (C : HomogeneousQuotient (full hG θ p).hom)
    (r : C.scheme ⟶ G.X) (hr : IsClosedImmersion r.left)
    (horbit : ∀ (T : Over (Spec (CommRingCat.of F))) (x : T ⟶ G.X),
      x ≫ C.projection ≫ r = twistedConjugate θ p x⁻¹)
    (Q : HomogeneousQuotient P.a) :
    ∃ f : Q.scheme ⟶ G.X, IsFinite f.left ∧
      ∀ (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ G.X),
        (x ≫ P.j.hom.hom)⁻¹ ≫ Q.projection ≫ f = twistedConjugate θ p x := by
  have := hG.smooth
  have := hG.isAffineHom
  let J := (full hG θ p).group
  obtain ⟨D⟩ := quotient_exists
    ((IdentityComponent.isClosedSubgroup_identityComponentι J).comp (full hG θ p).closed)
  obtain ⟨d, hd, hproj⟩ := cover_quotient D Q
  obtain ⟨f, hf⟩ := desc_endpoint (P.restrict_presentation (leftPresentation Q))
  have he (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ G.X) :
      (x ≫ P.j.hom.hom)⁻¹ ≫ Q.projection ≫ f = twistedConjugate θ p x := by
    have h := hf U x
    simp only [leftProjection, ← Category.assoc, GrpObj.comp_inv, Category.comp_id] at h
    exact (Category.assoc _ _ _).symm.trans h
  refine ⟨f, ?_, he⟩
  have := D.smooth_projection
  have := D.surjective_projection
  have ht := finite_neutral (full hG θ p).closed D C
  have hcomp : d ≫ f = towerMap (identityComponentι J) D C ≫ r := by
    have : Epi D.projection := Over.epi_of_epi_left _
    apply (cancel_epi D.projection).mp
    rw [← Category.assoc, hproj, Category.assoc, projection_towerMap_assoc]
    have h := he G.X (𝟙 G.X)⁻¹
    rw [GrpObj.inv_comp (𝟙 G.X) P.j.hom.hom, inv_inv, Category.id_comp] at h
    exact h.trans (by rw [← horbit G.X (𝟙 _), Category.id_comp])
  have : IsFinite (d.left ≫ f.left) := by
    rw [← Over.comp_left, hcomp, Over.comp_left]
    infer_instance
  have : IsSeparated (f.left ≫ G.X.hom) := by rw [Over.w]; exact Q.separated
  have : LocallyOfFiniteType (f.left ≫ G.X.hom) := by rw [Over.w]; exact Q.locallyOfFiniteType
  have : IsSeparated f.left := IsSeparated.of_comp f.left G.X.hom
  have : LocallyOfFiniteType f.left := locallyOfFiniteType_of_comp f.left G.X.hom
  exact Langlands.AlgebraicGeometry.isFinite_of_surjective_precomp d.left f.left

section Full

open EndpointOrbit Endoscopy.SimultaneousTransfer

lemma comp_delta_id {S : Scheme.{u}} {L : GroupScheme S} (σ : L ⟶ L)
    {T : Over S} (x : T ⟶ L.X) :
    x ≫ delta σ (𝟙 L) = x * (x ≫ σ.hom.hom)⁻¹ := by
  rw [comp_delta]
  simp

set_option maxHeartbeats 800000 in
lemma delta_baseChange {S S' : Scheme.{u}} (b : S' ⟶ S) {L : GroupScheme S} (σ : L ⟶ L) :
    (Over.pullback b).map (delta σ (𝟙 L)) =
      delta ((GroupScheme.baseChange b).map σ) (𝟙 _) := by
  let G' := (GroupScheme.baseChange b).obj L
  let σ' : G' ⟶ G' := (GroupScheme.baseChange b).map σ
  have aux (T : Over S') (g : T ⟶ G'.X) :
      g ≫ (Over.pullback b).map (delta σ (𝟙 L)) = g ≫ delta σ' (𝟙 G') := by
    apply (baseChangePointsEquiv b L T).injective
    refine (ParabolicQuotient.baseChangePointsEquiv_comp_map b L (delta σ (𝟙 L)) T g).trans ?_
    rw [comp_delta_id, comp_delta_id σ', map_mul, map_inv]
    exact congrArg (fun a => baseChangePointsEquiv b L T g * a⁻¹)
      (baseChangePointsEquiv_comp b σ T g).symm
  exact (Category.id_comp _).symm.trans ((aux _ (𝟙 _)).trans (Category.id_comp _))

omit [NumberField F] in
lemma closed_immersion_of_closed [IsAlgClosed F] [Smooth G.X.hom]
    {i : H ⟶ G} (C : HomogeneousQuotient i)
    (σ : G ⟶ G) (r : C.scheme ⟶ G.X) [Mono r.left]
    (hr : C.projection ≫ r = delta σ (𝟙 G))
    (hc : IsClosed (Set.range (delta σ (𝟙 G)).left)) :
    IsClosedImmersion r.left := by
  have := C.smooth_projection
  have := C.surjective_projection
  have := C.quasiCompact_projection
  have := C.smooth_structure
  have := C.quasiCompact
  have : IsReduced C.scheme.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field F
      C.scheme.left C.scheme.hom
  apply HomogeneousClosedImmersion.isClosedImmersion_of_closed_range C.action
    (EndpointOrbit.action σ (𝟙 G)) r _ (1 ≫ C.projection)
  · intro y
    obtain ⟨g, hg⟩ := HomogeneousClosedImmersion.exists_rational_lift C.projection y
      (C.projection.left.surjective (y.left (IsLocalRing.closedPoint F)))
    exact ⟨g, by rw [C.action_act_lift, mul_one, hg]⟩
  · rw [← hr] at hc
    change IsClosed (Set.range (r.left ∘ C.projection.left)) at hc
    rwa [Set.range_comp, C.projection.left.surjective.range_eq, Set.image_univ] at hc
  · intro T g x
    apply hom_ext_of_local_lift C.projection x
    intro V a m ham
    rw [← Category.assoc, SchemeAction.naturality, ham, C.action_act_lift,
      Category.assoc, hr, SchemeAction.naturality, ← Category.assoc a x, ham, Category.assoc,
      hr, comp_delta_id, comp_delta_id, EndpointOrbit.act, MonObj.mul_comp]
    change _ = ((a ≫ g) ≫ 𝟙 _) * _ * (((a ≫ g) ≫ 𝟙 _) ≫ σ.hom.hom)⁻¹
    rw [Category.comp_id]
    group

omit [NumberField F] in
lemma full_immersion (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G)
    (hp : IsQuasiSemisimple θ p) (C : HomogeneousQuotient (full hG θ p).hom)
    (r : C.scheme ⟶ G.X) [Mono r.left]
    (hr : C.projection ≫ r = delta (adjointAt θ p).hom (𝟙 G)) :
    IsClosedImmersion r.left := by
  let b := toAlgebraicClosure F
  let σ := (GroupScheme.baseChange b).mapIso (adjointAt θ p)
  have hG' := hG.baseChange_toAlgebraicClosure
  have := hG'.smooth
  have sq := RelativeIdentityComponent.overPullback_isPullback b r
  let r' : (C.baseChange b).scheme ⟶ ((GroupScheme.baseChange b).obj G).X :=
    (Over.pullback b).map r
  have : Mono r'.left := sq.mono_fst_of_mono
  obtain ⟨B, T, j, t, hpair, hj, ht⟩ := hp
  have hc := closed_delta hG' σ hpair hj ht
  have hfac : (C.baseChange b).projection ≫ (Over.pullback b).map r = delta σ.hom (𝟙 _) := by
    change (Over.pullback b).map C.projection ≫ _ = _
    rw [← Functor.map_comp, hr, delta_baseChange]
    rfl
  have hi := closed_immersion_of_closed (C.baseChange b) σ.hom r' hfac hc
  have : IsFinite r.left := MorphismProperty.of_isPullback_of_descendsAlong (P := @IsFinite)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) sq
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ (inferInstanceAs (IsFinite r'.left))
  exact (IsClosedImmersion.iff_isProper_and_mono _).mpr ⟨inferInstance, inferInstance⟩

omit [NumberField F] in
theorem full_orbit (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G)
    (hp : IsQuasiSemisimple θ p) (C : HomogeneousQuotient (full hG θ p).hom) :
    ∃ r : C.scheme ⟶ G.X, IsClosedImmersion r.left ∧
      ∀ (T : Over (Spec (CommRingCat.of F))) (x : T ⟶ G.X),
        x ≫ C.projection ≫ r = twistedConjugate θ p x⁻¹ := by
  let σ := (adjointAt θ p).hom
  have := C.smooth_projection
  have := C.surjective_projection
  have := C.quasiCompact_projection
  have hf (T : Over (Spec (CommRingCat.of F))) (x y : T ⟶ G.X) :
      x ≫ C.projection = y ≫ C.projection ↔
        x ≫ delta σ (𝟙 G) = y ≫ delta σ (𝟙 G) := by
    rw [C.fibers, (full hG θ p).represents.2, mem_endomorphismFixedSubgroup, comp_delta_id,
      comp_delta_id, MonObj.mul_comp, GrpObj.inv_comp]
    change (x ≫ σ.hom.hom)⁻¹ * (y ≫ σ.hom.hom) = x⁻¹ * y ↔ _
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← eq_mul_inv_iff_mul_eq]
  let r := desc C.projection (delta σ (𝟙 G)) (fun T x y h => (hf T x y).mp h)
  have hr : C.projection ≫ r = delta σ (𝟙 G) := fac_desc _ _ _
  have : Mono r.left := mono_desc_of_fiber_iff C.projection _ hf
  have := full_immersion hG θ p hp C r hr
  let e := GrpObj.mulRight (A := G.X) p
  have : IsIso e.hom.left := (Over.forget _).map_isIso e.hom
  refine ⟨r ≫ e.hom, by rw [Over.comp_left]; infer_instance, ?_⟩
  intro T x
  rw [← Category.assoc C.projection, hr, ← Category.assoc, comp_delta_id,
    FlagCore.comp_mulRight_hom]
  dsimp only [σ, twistedConjugate, adjointAt, Iso.trans_hom, Grp.comp_hom_hom]
  rw [← Category.assoc, comp_innerIso_hom, GrpObj.inv_comp]
  group

end Full

end EndpointGeometry

theorem finiteTwistedEndpoint : FiniteTwistedEndpointStatement.{u} := by
  intro F _ _ G hG θ p hp R P
  have := hG.smooth
  have := hG.isAffineHom
  obtain ⟨C⟩ := EndpointGeometry.quotient_exists (full hG θ p).closed
  obtain ⟨r, hr, ho⟩ := EndpointGeometry.full_orbit hG θ p hp C
  have := P.reductive.smooth
  have := P.reductive.isAffineHom
  have := P.connected.smooth
  obtain ⟨Q⟩ := EndpointGeometry.quotient_exists P.closedA
  exact ⟨Q, EndpointGeometry.finite_of_full C r hr ho Q⟩

end Langlands.Stabilization.TwistedElliptic
