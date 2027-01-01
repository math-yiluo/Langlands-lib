import Langlands.Stabilization.TwistedElliptic.ProjectionRestriction
import Langlands.Stabilization.TwistedElliptic.InnerStabilizerLocal
import Langlands.Stabilization.TwistedElliptic.EnlargementIndependenceReductionProof
import Langlands.GroupScheme.AffinePointClosedImmersion

/-! # The two local restrictions of a special projection -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic AdelicGroupPoints Centralizer TraceDensity

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {F : Type u} [Field F] [NumberField F]
  {B H : GroupScheme (Spec (CommRingCat.of F))}

namespace TraceDensity

/-- Evaluation on the subgroup supported at a single place. -/
def atOnlyEvaluation (S : Subgroup (AdelicGroupPoints F B)) (p : Place F) :
    atOnly S p →* PlaceGroupPoints F B p :=
  (atPlace F B p).toMonoidHom.comp (atOnly S p).subtype

variable [IsAffine B.X.left] [IsAffine H.X.left]

theorem insert_evaluation {S : Subgroup (AdelicGroupPoints F B)} {p : Place F}
    (x : atOnly S p) : ofPlace F B p (atOnlyEvaluation S p x) = x.val := by
  obtain ⟨t, ht⟩ := (mem_range_ofPlace_iff F B p _).mpr ((mem_atOnly _ _ _).mp x.property).2
  change ofPlace F B p (atPlace F B p x.val) = x.val
  rw [← ht, atPlace_ofPlace_same]

theorem embedding_evaluation (S : Subgroup (AdelicGroupPoints F B)) (p : Place F) :
    IsEmbedding (atOnlyEvaluation S p) := by
  apply IsEmbedding.of_comp (g := ofPlace F B p) _ (continuous_ofPlace F B p)
  · rw [show ofPlace F B p ∘ atOnlyEvaluation S p = Subtype.val from funext insert_evaluation]
    exact IsEmbedding.subtypeVal
  · exact (atPlace F B p).continuous.comp continuous_subtype_val

theorem mem_evaluation (S : Subgroup (AdelicGroupPoints F B)) (p : Place F)
    (x : PlaceGroupPoints F B p) : x ∈ (atOnlyEvaluation S p).range ↔ ofPlace F B p x ∈ S := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [insert_evaluation]
    exact g.property.1
  · intro h
    exact ⟨⟨_, (mem_atOnly _ _ _).mpr ⟨h, fun q hq => atPlace_ofPlace_of_ne F B p q hq x⟩⟩,
      atPlace_ofPlace_same F B p x⟩

theorem evaluation_comap {S : Subgroup (AdelicGroupPoints F B)}
    {T : Subgroup (AdelicGroupPoints F H)} (π : B ⟶ H)
    (h : S = T.comap (AdelicGroupPoints.map F B H π).toMonoidHom) (p : Place F) :
    (atOnlyEvaluation S p).range =
      (atOnlyEvaluation T p).range.comap (B.affinePointsTarget π (placeCompletion F p)) := by
  ext x
  rw [Subgroup.mem_comap, mem_evaluation, mem_evaluation, h, Subgroup.mem_comap]
  have he : AdelicGroupPoints.map F B H π (ofPlace F B p x) =
      ofPlace F H p (B.affinePointsTarget π (placeCompletion F p) x) := by
    apply ext_atPlace F H
    intro q
    rw [atPlace_map]
    by_cases hq : q = p
    · subst q
      rw [atPlace_ofPlace_same, atPlace_ofPlace_same]
    · rw [atPlace_ofPlace_of_ne _ _ _ _ hq, atPlace_ofPlace_of_ne _ _ _ _ hq, map_one]
  exact iff_of_eq (congrArg (· ∈ T) he)

theorem exists_imageEvaluation (i : B ⟶ H) (hi : IsClosedSubgroup i) (p : Place F) :
    ∃ a : atOnly (adelicImage i) p →* PlaceGroupPoints F B p,
      IsEmbedding a ∧ Function.Surjective a ∧ ∀ g,
        B.affinePointsTarget i (placeCompletion F p) (a g) = atOnlyEvaluation (adelicImage i) p g := by
  have : IsClosedImmersion i.hom.hom.left := hi
  let j := B.affinePointsTarget i (placeCompletion F p)
  have hj : IsEmbedding j := B.isEmbedding_affinePointsTarget H _ i
  let e := (adelicImage_isPlacewise i hi).atOnlyEquiv p
  let b := e.symm.toMulEquiv.trans (MonoidHom.ofInjective (f := j) hj.injective).symm
  have he (g) : j (b g) = atOnlyEvaluation (adelicImage i) p g :=
    congrArg Subtype.val ((MonoidHom.ofInjective (f := j) hj.injective).apply_symm_apply (e.symm g))
  refine ⟨b.toMonoidHom, ?_, b.surjective, he⟩
  rw [← hj.of_comp_iff, show j ∘ b.toMonoidHom = atOnlyEvaluation (adelicImage i) p from funext he]
  exact embedding_evaluation _ _

end TraceDensity

namespace Enlargement.InnerProjection.Comparison

variable {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q r y : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {N : StableModel L r} {S : TorusResolution N.i}
  {D : TwistedInnerForm θ L} {P : Enlargement M R} {Q : Enlargement N S}
  {Y : P.Inner D} {Z : Q.Inner D} {x : WidePoints P.H} {z : WidePoints Q.H}
  {f : InnerProjection Y Z} {a : P.Space D} {b : Q.Space D}

theorem inner_restriction (c : f.Comparison y) (hy : D.Identifies q r y)
    (h : Related D P Q y a b) (hx : Quotient.mk _ x = a.val) (hz : Quotient.mk _ z = b.val)
    (p : Place F) : Nonempty (RestrictedProjection
      (GroupScheme.affinePointsTarget c.K.toGrp c.k (placeCompletion F p))
      (Y.B.affinePointsTarget f.hom (placeCompletion F p)) (atOnlyEvaluation (Y.stabilizer x) p)
      (atOnlyEvaluation (Z.stabilizer z) p)) := by
  have := Y.reductive.isAffineHom
  have := Z.reductive.isAffineHom
  have := c.torus.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have : IsAffine Z.B.X.left := isAffine_of_isAffineHom Z.B.X.hom
  have : IsAffine c.K.toGrp.X.left := isAffine_of_isAffineHom c.K.toGrp.X.hom
  have : IsClosedImmersion c.k.hom.hom.left := c.ambient.1
  let hf := f.projection hy h hx hz
  exact exists_restrictedProjection _ _ _ _
    (GroupScheme.isEmbedding_affinePointsTarget _ _ _ c.k)
    (Y.B.continuous_affinePointsTarget _ f.hom) (isOpenMap_placeMap f.hom hf.isOpenMap p)
    (c.ambient.points_exact _) (embedding_evaluation _ _) (embedding_evaluation _ _)
    (evaluation_comap _ hf.comap p)

theorem stable_restriction (c : f.Comparison y) (p : Place F) :
    ∃ (s : atOnly (adelicImage P.i) p →* PlaceGroupPoints F P.I p)
      (t : atOnly (adelicImage c.j) p →* PlaceGroupPoints F c.J p),
      (∀ g, P.I.affinePointsTarget P.i (placeCompletion F p) (s g) = atOnlyEvaluation (adelicImage P.i) p g) ∧
      (∀ g, c.J.affinePointsTarget c.j (placeCompletion F p) (t g) = atOnlyEvaluation (adelicImage c.j) p g) ∧
      Nonempty (RestrictedProjection
        (GroupScheme.affinePointsTarget c.K.toGrp c.l (placeCompletion F p))
        (P.I.affinePointsTarget c.π (placeCompletion F p)) s t) := by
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
  obtain ⟨s, hs, h₁, es⟩ := exists_imageEvaluation P.i P.closedI p
  obtain ⟨t, ht, h₂, et⟩ := exists_imageEvaluation c.j c.closed p
  refine ⟨s, t, es, et, exists_restrictedProjection _ _ _ _
    (GroupScheme.isEmbedding_affinePointsTarget _ _ _ c.l)
    (P.I.continuous_affinePointsTarget _ c.π)
    (isOpenMap_placeMap c.π (c.stable.isOpenMap c.torus P.connected c.reductive) p)
    (c.stable.points_exact _) hs ht ?_⟩
  ext u
  exact ⟨fun _ => h₂ _, fun _ => h₁ _⟩

end Enlargement.InnerProjection.Comparison

end Langlands.Stabilization.TwistedElliptic
