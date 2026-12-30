import Langlands.Stabilization.TwistedElliptic.ResolutionConjugacyInput
import Langlands.Stabilization.TwistedElliptic.FixedCoverTorus
import Langlands.Stabilization.TwistedElliptic.FixedDiagram
import Langlands.Stabilization.TwistedElliptic.AmbientPairLift

/-! # Constructing the comparison diagram for a preserved Borel pair -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution

open GroupScheme GaloisH1 StableIndexCount


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 110000

variable {F : Type u} [Field F]

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

namespace FixedCover

private theorem restricts_of_range {S G : GroupScheme (Spec (CommRingCat.of F))}
    (i : S ⟶ G) (hi : IsClosedSubgroup i) (a : G ≅ G)
    (h : SubgroupFunctor.range (i ≫ a.hom) = SubgroupFunctor.range i) :
    ∃ e : S ≅ S, e.hom ≫ i = i ≫ a.hom := by
  have : IsClosedImmersion i.hom.hom.left := hi
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  have h₁ : (SubgroupFunctor.range i).IsRepresentedBy (i ≫ a.hom) :=
    ⟨by rw [Grp.comp_hom_hom]; infer_instance, h⟩
  have h₂ : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨inferInstance,rfl⟩
  exact ⟨h₁.isoOfIsRepresentedBy h₂, h₁.isoOfIsRepresentedBy_hom_comp h₂⟩

private theorem restricts_to_preimage {A B P Q : GroupScheme (Spec (CommRingCat.of F))}
    (i : P ⟶ A) (j : Q ⟶ B) (hj : IsClosedSubgroup j) (f : B ⟶ A)
    (hpre : SubgroupFunctor.range j = (SubgroupFunctor.range i).comap f)
    (a : A ≅ A) (b : B ≅ B) (e : P ≅ P)
    (he : e.hom ≫ i = i ≫ a.hom) (hb : b.hom ≫ f = f ≫ a.hom) :
    ∃ d : Q ≅ Q, d.hom ≫ j = j ≫ b.hom := by
  apply restricts_of_range j hj b
  rw [SubgroupFunctor.range_comp_iso, hpre]
  have ha : (SubgroupFunctor.range i).comap a.inv = SubgroupFunctor.range i := by
    rw [← SubgroupFunctor.range_comp_iso, ← he, SubgroupFunctor.range_iso_comp]
  have hb' : b.inv ≫ f = f ≫ a.inv := by
    rw [← cancel_epi b.hom, Iso.hom_inv_id_assoc, ← Category.assoc, hb]
    simp
  ext U x
  rw [SubgroupFunctor.mem_comap, SubgroupFunctor.mem_comap, Category.assoc,
    ← Grp.comp_hom_hom, hb', Grp.comp_hom_hom, ← Category.assoc,
    ← SubgroupFunctor.mem_comap, ha]
  rfl

variable [CharZero F]

private theorem lift_twist {G D C : GroupScheme (Spec (CommRingCat.of F))}
    {d : D ⟶ G} {π : C ⟶ D} (hc : IsSimplyConnectedDerivedCover d π) (θ : G ≅ G) :
    ∃ e : C ≅ C, e.hom ≫ π ≫ d = (π ≫ d) ≫ θ.hom := by
  obtain ⟨a,ha⟩ := derivedCoverLift F G G D C D C d π d π hc hc θ.hom
  obtain ⟨b,hb⟩ := derivedCoverLift F G G D C D C d π d π hc hc θ.inv
  have hC := hc.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have : IsClosedImmersion d.hom.hom.left := hc.isDerivedSubgroup.1
  have : Mono d.hom.hom := Over.mono_of_mono_left _
  have inj : ∀ {f g : C ⟶ C}, f ≫ π ≫ d = g ≫ π ≫ d → f = g := by
    intro f g h
    apply hc.isSimplyConnectedCover.isCentralIsogeny.cancel_of_connectedReductive hC
    apply hom_ext_points
    intro U x
    apply (cancel_mono d.hom.hom).mp
    rw [Category.assoc, Category.assoc x, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom,
      Category.assoc, Category.assoc g, h]
  refine ⟨⟨a,b,inj ?_,inj ?_⟩,by rw [ha, Category.assoc]⟩
  · rw [Category.assoc, hb, ← Category.assoc π, ← Category.assoc a, ha]
    simp
  · rw [Category.assoc, ha, ← Category.assoc π, ← Category.assoc b, hb]
    simp

variable {I G : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} (R : TorusResolution i)

/-- Restrict the automorphism and its lift to the two rational maximal tori. -/
theorem restrict (α : G ≅ G)
    (ht : SubgroupFunctor.range ((bc).map R.t ≫ (bc).map α.hom) =
      SubgroupFunctor.range ((bc).map R.t)) :
    ∃ (u : R.T.toGrp ≅ R.T.toGrp) (w : R.Tsc.toGrp ≅ R.Tsc.toGrp),
      u.hom ≫ R.t = R.t ≫ α.hom ∧ w.hom ≫ R.r = R.r ≫ u.hom := by
  have : Mono R.t.hom.hom := R.maxT.2.1.mono_overHom
  have h : SubgroupFunctor.range (R.t ≫ α.hom) = SubgroupFunctor.range R.t := by
    have : Mono (R.t ≫ α.hom).hom.hom := by rw [Grp.comp_hom_hom]; infer_instance
    have := (fieldExtension_fpqc F (AlgebraicClosure F)).1
    have := (fieldExtension_fpqc F (AlgebraicClosure F)).2.1
    have := (fieldExtension_fpqc F (AlgebraicClosure F)).2.2
    apply SubgroupFunctor.range_eq_of_baseChange_eq (toAlgebraicClosure F)
    rw [SubgroupFunctor.range_baseChange, SubgroupFunctor.range_baseChange,
      Functor.map_comp, ht]
  obtain ⟨u,hu⟩ := restricts_of_range R.t R.maxT.2.1 α h
  obtain ⟨c,hc⟩ := lift_twist R.coverG α
  obtain ⟨w,hw⟩ := restricts_to_preimage R.t R.tsc R.maxTsc.2.1 (R.πG ≫ R.dG)
    R.preimage α c u hu hc
  refine ⟨u,w,hu,?_⟩
  have : Mono R.t := (Grp.forget _).mono_of_mono_map (f := R.t) ‹Mono R.t.hom.hom›
  rw [← cancel_mono R.t, Category.assoc, R.r_spec, ← Category.assoc, hw,
    Category.assoc, hc, Category.assoc R.r, hu, ← Category.assoc R.r, R.r_spec]
  simp only [Category.assoc]

omit [CharZero F] in
/-- The fixed group of the covering torus is a torus over the ground
field, as may be checked after passage to the algebraic closure. -/
theorem torus (α : G ≅ G) {B : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure F)))}
    {b : B ⟶ overClosure G}
    (hp : IsBorelPair (T := (CommGroupScheme.baseChange (toAlgebraicClosure F)).obj R.T)
      b ((bc).map R.t))
    (hb : SubgroupFunctor.range (b ≫ (bc).map α.hom) = SubgroupFunctor.range b)
    (ht : SubgroupFunctor.range ((bc).map R.t ≫ (bc).map α.hom) =
      SubgroupFunctor.range ((bc).map R.t))
    {u : R.T.toGrp ≅ R.T.toGrp} {w : R.Tsc.toGrp ≅ R.Tsc.toGrp}
    (hu : u.hom ≫ R.t = R.t ≫ α.hom) (hw : w.hom ≫ R.r = R.r ≫ u.hom) :
    ∃ (K : CommGroupScheme (Spec (CommRingCat.of F))) (k : K.toGrp ⟶ R.Tsc.toGrp),
      IsTorus K.toGrp ∧ IsClosedSubgroup k ∧ SubgroupFunctor.range k = endomorphismFixedSubgroup w.hom := by
  have := R.maxTsc.1.isRelativeTorus.isAffineHom
  obtain ⟨H,k,hr,hk⟩ := endomorphismFixedSubgroup_isClosedRepresentable w.hom
  have h : w.hom ≫ R.tsc ≫ R.πG ≫ R.dG = R.tsc ≫ R.πG ≫ R.dG ≫ α.hom := by
    rw [← R.r_spec, ← Category.assoc, hw, Category.assoc, hu, ← Category.assoc R.r,
      R.r_spec, Category.assoc, Category.assoc]
  have hH : IsTorus H := by
    apply IsTorus.of_baseChange (K := AlgebraicClosure F)
    apply IsSplitTorus.isTorus
    refine fixedCoverTorus (T := (CommGroupScheme.baseChange (toAlgebraicClosure F)).obj R.T)
      (R.coverG.fieldBaseChange (AlgebraicClosure F)) ((bc).mapIso α) hp hb ht
      ((bc).map R.tsc) (R.maxTsc.2.1.baseChange _) ?_ ((bc).mapIso w) ?_
      ((bc).map k) (hk.baseChange _) ?_
    · rw [← SubgroupFunctor.range_baseChange, R.preimage, SubgroupFunctor.comap_baseChange,
        SubgroupFunctor.range_baseChange, Functor.map_comp]
    · simp only [Functor.mapIso_hom, ← Functor.map_comp, h]
    · rw [← SubgroupFunctor.range_baseChange, hr.2,
        FiniteOrderFixedComponent.endomorphismFixedSubgroup_baseChange, Functor.mapIso_hom]
  exact ⟨{ H with comm := hH.isCommMonObj },k,hH,hk,hr.2⟩

end FixedCover

variable [NumberField F] {I G J : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
  {i : I ⟶ G} {j : J ⟶ G} (R : TorusResolution i) (S : TorusResolution j)

variable {R S}

theorem HasFixedData.diagram {α : G ≅ G} (h : R.HasFixedData α) :
    ∃ (u : R.T.toGrp ≅ R.T.toGrp) (w : R.Tsc.toGrp ≅ R.Tsc.toGrp),
      u.hom ≫ R.t = R.t ≫ α.hom ∧ Nonempty (R.FixedDiagram w.hom u.hom) := by
  obtain ⟨⟨B,b,hp,hb,ht⟩,hf,ha⟩ := h
  obtain ⟨u,w,hu,hw⟩ := FixedCover.restrict R α ht
  obtain ⟨K,k,hK,hk,he⟩ := FixedCover.torus R α hp hb ht hu hw
  exact ⟨u,w,hu,FixedDiagram.exists_of_fixed hu hf hw ha hK hk he⟩

/-- Compare two resolutions by a geometric conjugation that intertwines
the two automorphisms on the chosen maximal tori. -/
theorem d_eq_of_conjugation {α β : G ≅ G} (hR : R.HasFixedData α) (hS : S.HasFixedData β)
    (ha : IsAnisotropic R.Ssc.toGrp) (ha' : IsAnisotropic S.Ssc.toGrp)
    (g : Geom G) (b : overClosure R.T.toGrp ≅ overClosure S.T.toGrp)
    (hc : ∀ x, onPoints S.t (atGeom b.hom x) = g * onPoints R.t x * g⁻¹)
    (ht : ∀ x, onPoints β.hom (onPoints S.t (atGeom b.hom x)) =
      g * onPoints α.hom (onPoints R.t x) * g⁻¹) : R.d = S.d := by
  obtain ⟨u,w,hu,⟨P⟩⟩ := hR.diagram
  obtain ⟨v,w',hv,⟨P'⟩⟩ := hS.diagram
  obtain ⟨M,rfl⟩ := ambientPairLift R S g b hc
  refine P.d_eq P' M ?_ ha ha'
  intro x
  have : Mono S.t.hom.hom := S.maxT.2.1.mono_overHom
  apply onPoints_injective S.t
  rw [hc, ← onPoints_comp, hu, onPoints_comp, ← onPoints_comp v.hom S.t,
    hv, onPoints_comp, ht]

end Langlands.Stabilization.TwistedElliptic.TorusResolution

namespace Langlands.Stabilization.TwistedElliptic

/-- Geometric conjugation respecting the restrictions of the automorphisms
identifies the degree-one cokernel orders under the fixed-subgroup hypotheses. -/
theorem resolutionConjugacy : ResolutionConjugacyStatement.{u} := by
  intro F _ _ I G J _ _ _ _ i j R S α β hR hS ha ha' g b hc ht
  exact TorusResolution.d_eq_of_conjugation hR hS ha ha' g b hc ht

end Langlands.Stabilization.TwistedElliptic
