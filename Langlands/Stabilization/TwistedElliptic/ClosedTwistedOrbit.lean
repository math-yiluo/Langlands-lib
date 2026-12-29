import Langlands.GroupScheme.Absolute.CentralizerProductQuotient
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.SchemeActionOfPointLaws
import Langlands.GroupScheme.ParabolicQuotientProperProof
import Langlands.GroupScheme.Absolute.CentralizerProductClosedness
import Langlands.GroupScheme.Absolute.BruhatCoveringSteps
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.Endoscopy.SimultaneousTransfer.TwistedClassBorelOrbit

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.EndpointOrbit

open GroupScheme

universe u

section Descent
variable {S : Scheme.{u}} {X Y Z V U W D : Over S}

lemma preimage_range_le (f : X ⟶ Y) (h : U ⟶ Y) (s : V ⟶ Z) (r : U ⟶ Z)
    (H : ∀ (T : Over S) (a : T ⟶ U), (∃ x : T ⟶ X, x ≫ f = a ≫ h) →
      ∃ v : T ⟶ V, v ≫ s = a ≫ r) : h.left ⁻¹' Set.range f.left ⊆ r.left ⁻¹' Set.range s.left := by
  have he := CentralizerProduct.range_eq_preimage_of_isPullback
    ((IsPullback.of_hasPullback f h).map (Over.forget S))
  simp only [Over.forget_map] at he
  rw [← he]
  obtain ⟨v, hv⟩ := H _ (pullback.snd f h) ⟨pullback.fst f h, pullback.condition⟩
  rintro _ ⟨p, rfl⟩
  exact ⟨v.left p, congrArg (fun e => e.left p) hv⟩

/-- Closedness of a paired image can be checked after an fppf cover of its second factor. -/
lemma closed_pair (f : X ⟶ Y) (g : X ⟶ D) (q : W ⟶ D)
    [Flat q.left] [Surjective q.left] [LocallyOfFinitePresentation q.left]
    (s : V ⟶ Z) (r : Y ⊗ W ⟶ Z) (hs : IsClosed (Set.range s.left))
    (H : ∀ (T : Over S) (y : T ⟶ Y) (w : T ⟶ W),
      (∃ x : T ⟶ X, x ≫ f = y ∧ x ≫ g = w ≫ q) ↔
      ∃ v : T ⟶ V, v ≫ s = lift y w ≫ r) :
    IsClosed (Set.range (lift f g).left) := by
  have hf : Flat (Y ◁ q).left := by
    change Flat (𝟙 Y ⊗ₘ q).left
    rw [Over.tensorHom_left]
    exact MorphismProperty.pullbackMap (P := @Flat) inferInstance inferInstance
      (Over.w _).symm (Over.w _).symm
  have hl : LocallyOfFinitePresentation (Y ◁ q).left := by
    change LocallyOfFinitePresentation (𝟙 Y ⊗ₘ q).left
    rw [Over.tensorHom_left]
    exact MorphismProperty.pullbackMap (P := @LocallyOfFinitePresentation) inferInstance
      inferInstance (Over.w _).symm (Over.w _).symm
  have hu : Surjective (Y ◁ q).left := by
    have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
      (inferInstance : MorphismProperty.IsMultiplicative @Surjective.{u}).toIsStableUnderComposition
    change Surjective (𝟙 Y ⊗ₘ q).left
    rw [Over.tensorHom_left]
    exact MorphismProperty.pullbackMap (P := @Surjective) inferInstance inferInstance
      (Over.w _).symm (Over.w _).symm
  have he (T : Over S) (a : T ⟶ Y ⊗ W) :
      (∃ x : T ⟶ X, x ≫ lift f g = a ≫ Y ◁ q) ↔ ∃ v : T ⟶ V, v ≫ s = a ≫ r := by
    have ha : lift (a ≫ fst Y W) (a ≫ snd Y W) = a := by ext <;> simp
    have h := H T (a ≫ fst Y W) (a ≫ snd Y W)
    rw [ha] at h
    rw [← h]
    apply exists_congr
    intro x
    constructor
    · intro hx
      exact ⟨by simpa using congrArg (· ≫ fst Y D) hx,
        by simpa using congrArg (· ≫ snd Y D) hx⟩
    · rintro ⟨h₁, h₂⟩
      apply CartesianMonoidalCategory.hom_ext <;> simp [h₁, h₂]
  have heq : (Y ◁ q).left ⁻¹' Set.range (lift f g).left = r.left ⁻¹' Set.range s.left :=
    Set.Subset.antisymm (preimage_range_le _ _ _ _ fun T a => (he T a).mp)
      (preimage_range_le _ _ _ _ fun T a => (he T a).mpr)
  apply (((Y ◁ q).left.isOpenMap.isQuotientMap (Y ◁ q).left.continuous
    (Y ◁ q).left.surjective).isClosed_preimage).mp
  rw [heq]
  exact hs.preimage r.left.continuous

end Descent

section Action
variable {S : Scheme.{u}} {G H : GroupScheme S} (σ : G ⟶ G) (j : H ⟶ G)

/-- Twisted conjugation restricted along a homomorphism. -/
@[instance_reducible]
def action : SchemeAction H G.X :=
  schemeActionOfPointLaws ((fst H.X G.X ≫ j.hom.hom) * snd H.X G.X *
    (fst H.X G.X ≫ j.hom.hom ≫ σ.hom.hom)⁻¹)
    (by intros; simp [MonObj.comp_mul, GrpObj.comp_inv, MonObj.one_comp])
    (by intros; simp only [MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd,
      ← Category.assoc, MonObj.mul_comp]; group)

def delta : H.X ⟶ G.X := j.hom.hom * (j.hom.hom ≫ σ.hom.hom)⁻¹

theorem comp_delta {T : Over S} (g : T ⟶ H.X) :
    g ≫ delta σ j = (g ≫ j.hom.hom) * ((g ≫ j.hom.hom) ≫ σ.hom.hom)⁻¹ := by
  simp only [delta, MonObj.comp_mul, GrpObj.comp_inv, Category.assoc]

theorem act {T : Over S} (h : T ⟶ H.X) (x : T ⟶ G.X) :
    (action σ j).act h x = (h ≫ j.hom.hom) * x * ((h ≫ j.hom.hom) ≫ σ.hom.hom)⁻¹ := by
  change lift h x ≫ ((fst H.X G.X ≫ j.hom.hom) * snd H.X G.X *
    (fst H.X G.X ≫ j.hom.hom ≫ σ.hom.hom)⁻¹) = _
  simp only [MonObj.comp_mul, GrpObj.comp_inv, lift_fst_assoc, lift_snd, Category.assoc]

end Action

variable {k : Type u} [Field k] [IsAlgClosed k]
  {G H : GroupScheme (Spec (CommRingCat.of k))}

open Langlands.Endoscopy.SimultaneousTransfer.TwistedClassClosed

lemma solvable_closed [Smooth H.X.hom] [IsAffineHom H.X.hom] [ConnectedSpace H.X.left]
    (hH : IsSolvableGroupScheme H) {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {f : T.toGrp ⟶ H} (hf : IsMaximalTorus f) (e : H ≅ H) (d : T.toGrp ⟶ T.toGrp)
    (hfe : f ≫ e.hom = d ≫ f) : IsClosed (Set.range (delta e.hom (𝟙 H)).left) := by
  obtain ⟨Y, hY, hmem⟩ := exists_isClosed_twistedOrbit_of_solvable hH hf e d hfe
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have : JacobsonSpace H.X.left := LocallyOfFiniteType.jacobsonSpace H.X.hom
  let r := delta e.hom (𝟙 H)
  have hr (x : rationalPoints H) : x ≫ r = x * (x ≫ e.hom.hom.hom)⁻¹ := by
    dsimp only [r]
    rw [comp_delta]
    simp
  have hsub : Set.range r.left ⊆ Y := by
    have hpre : closedPoints H.X.left ⊆ r.left ⁻¹' Y := by
      intro z hz
      change IsClosed ({z} : Set H.X.left) at hz
      let x : rationalPoints H := Over.homMk (pointOfClosedPoint H.X.hom z hz)
        (pointOfClosedPoint_comp H.X.hom z hz)
      have hx := (hmem (x ≫ r)).mpr ⟨x, hr x⟩
      change r.left (pointOfClosedPoint H.X.hom z hz (IsLocalRing.closedPoint k)) ∈ Y at hx
      change r.left z ∈ Y
      rw [← pointOfClosedPoint_apply H.X.hom z hz (IsLocalRing.closedPoint k)]
      exact hx
    have hall := closure_minimal hpre (hY.preimage r.left.continuous)
    rw [closure_closedPoints] at hall
    rintro _ ⟨z, rfl⟩
    exact hall (Set.mem_univ z)
  apply CentralizerProduct.isClosed_range_of_rational_closure_points r
  intro y hy
  obtain ⟨x, hx⟩ := (hmem y).mp (closure_minimal hsub hY (hy ⟨IsLocalRing.closedPoint k, rfl⟩))
  exact ⟨x, (hr x).trans hx.symm⟩

omit [IsAlgClosed k] in
lemma induce [Smooth G.X.hom] [IsAffineHom G.X.hom] [ConnectedSpace G.X.left]
    (σ : G ⟶ G) (j : H ⟶ G) (hj : IsParabolicSubgroup j)
    (hc : IsClosed (Set.range (delta σ j).left)) :
    IsClosed (Set.range (delta σ (𝟙 G)).left) := by
  obtain ⟨Q, q, hsep, hft, hqc, hsm, hsurj, hqqc, hfib⟩ :=
    smoothSubgroupQuotientExistence k G H j hj.isClosedSubgroup hj.smooth
  have : IsProper Q.hom := parabolicSubgroupQuotientProper k G inferInstance H j hj Q q
    hsep hft hqc hsm hsurj hqqc hfib
  have := hsm
  have := hsurj
  let r := (snd G.X G.X)⁻¹ * fst G.X G.X * (snd G.X G.X ≫ σ.hom.hom)
  have hpair : IsClosed (Set.range (lift (delta σ (𝟙 G)) q).left) := by
    apply closed_pair _ _ q (delta σ j) r hc
    intro T y w
    have hr : lift y w ≫ r = w⁻¹ * y * (w ≫ σ.hom.hom) := by
      simp only [r, MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd, lift_snd_assoc]
    rw [hr]
    constructor
    · rintro ⟨x, rfl, hx⟩
      obtain ⟨v, hv⟩ := SubgroupFunctor.mem_range.mp ((hfib T w x).mp hx.symm)
      refine ⟨v, ?_⟩
      rw [comp_delta, hv, MonObj.mul_comp, GrpObj.inv_comp, comp_delta]
      change _ = w⁻¹ * ((x ≫ 𝟙 _) * ((x ≫ 𝟙 _) ≫ σ.hom.hom)⁻¹) * _
      rw [Category.comp_id]
      group
    · rintro ⟨v, hv⟩
      refine ⟨w * (v ≫ j.hom.hom), ?_, ((hfib _ _ _).mpr
        (SubgroupFunctor.mem_range.mpr ⟨v, inv_mul_cancel_left _ _ |>.symm⟩)).symm⟩
      rw [comp_delta] at hv
      rw [comp_delta]
      change ((_ ≫ 𝟙 G.X) * ((_ ≫ 𝟙 G.X) ≫ σ.hom.hom)⁻¹) = y
      rw [Category.comp_id, MonObj.mul_comp, mul_inv_rev, ← mul_assoc, mul_assoc w, hv]
      group
  have hp := (pullback.fst G.X.hom Q.hom).isClosedMap _ hpair
  change IsClosed ((fst G.X Q).left '' Set.range (lift (delta σ (𝟙 G)) q).left) at hp
  rw [← Set.range_comp] at hp
  change IsClosed (Set.range (lift (delta σ (𝟙 G)) q ≫ fst G.X Q).left) at hp
  rwa [lift_fst] at hp

omit [IsAlgClosed k] in
lemma restrict_iso (σ : G ≅ G) (j : H ⟶ G) (hj : IsClosedSubgroup j)
    (he : SubgroupFunctor.range (j ≫ σ.hom) = SubgroupFunctor.range j) :
    ∃ e : H ≅ H, j ≫ σ.hom = e.hom ≫ j := by
  have h₁ : (SubgroupFunctor.range j).IsRepresentedBy j := ⟨hj.mono_overHom, rfl⟩
  have h₂ : (SubgroupFunctor.range j).IsRepresentedBy (j ≫ σ.hom) :=
    ⟨(h₁.comp_iso σ).1, he⟩
  exact ⟨h₂.isoOfIsRepresentedBy h₁, (h₂.isoOfIsRepresentedBy_hom_comp h₁).symm⟩

theorem closed_delta (hG : IsConnectedReductive G) (σ : G ≅ G)
    {T : CommGroupScheme (Spec (CommRingCat.of k))} {j : H ⟶ G} {t : T.toGrp ⟶ G}
    (hp : IsBorelPair j t)
    (hj : SubgroupFunctor.range (j ≫ σ.hom) = SubgroupFunctor.range j)
    (ht : SubgroupFunctor.range (t ≫ σ.hom) = SubgroupFunctor.range t) :
    IsClosed (Set.range (delta σ.hom (𝟙 G)).left) := by
  obtain ⟨hH, hT, f, hf⟩ := hp
  have := hG.smooth
  have := hG.isAffineHom
  have := hG.connectedSpace
  have := hH.smooth
  have := hH.connectedSpace
  have := hH.isClosedSubgroup.isAffineHom
  obtain ⟨e, he⟩ := restrict_iso σ j hH.isClosedSubgroup hj
  obtain ⟨d, hd⟩ := restrict_iso σ t hT.2.1 ht
  have hf' : IsMaximalTorus f :=
    IsMaximalTorus.of_comp hH.isClosedSubgroup (by rw [hf]; exact hT)
  have hfe : f ≫ e.hom = d.hom ≫ f := by
    have : Mono j.hom.hom := hH.isClosedSubgroup.mono_overHom
    apply Grp.hom_ext
    apply (cancel_mono j.hom.hom).mp
    rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, Category.assoc, ← he, ← Category.assoc,
      hf, hd, ← hf, Category.assoc]
  have hc := solvable_closed hH.isSolvableGroupScheme hf' e d.hom hfe
  apply induce _ j (BruhatCovering.isParabolicSubgroup_of_isBorelSubgroup hH)
  have : IsClosedImmersion j.hom.hom.left := hH.isClosedSubgroup
  have hfac : delta σ.hom j = delta e.hom (𝟙 H) ≫ j.hom.hom := by
    change _ = (𝟙 H.X * (𝟙 H.X ≫ e.hom.hom.hom)⁻¹) ≫ j.hom.hom
    rw [MonObj.mul_comp, GrpObj.inv_comp, Category.id_comp, Category.id_comp,
      ← Grp.comp_hom_hom, ← he, Grp.comp_hom_hom]
    rfl
  rw [hfac]
  change IsClosed (Set.range (j.hom.hom.left ∘ (delta e.hom (𝟙 H)).left))
  rw [Set.range_comp]
  exact j.hom.hom.left.isClosedEmbedding.isClosedMap _ hc

end Langlands.Stabilization.TwistedElliptic.EndpointOrbit
