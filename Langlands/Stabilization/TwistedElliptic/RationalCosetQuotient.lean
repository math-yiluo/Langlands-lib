import Langlands.Stabilization.TwistedElliptic.RationalCosetEndpointProof
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormInner
import Langlands.Stabilization.TwistedElliptic.AdelicComparisonReductionProof
import Langlands.GroupScheme.RelativeSelfNormalizerProof

/-! # The geometric coset correspondence via scheme quotients -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic
open GroupScheme Adelic Enlargement Centralizer AdelicPair
universe u
namespace CosetChart

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L}
  {U V Q Y : Over (Spec (CommRingCat.of F))}
  {w : Geom L.group} {hG : IsConnectedReductive G} {p : rationalPoints G}
  {r : G.X ⟶ Q} {s : P.H.X ⟶ Y}
local notation "B" => toAlgebraicClosure F

omit [NumberField F] in
theorem presentation {A H : GroupScheme (Spec (CommRingCat.of F))}
    (hH : IsConnectedReductive H) {i : A ⟶ H} (hi : IsClosedSubgroup i) (hA : Smooth A.X.hom) :
    ∃ (Q : Over (Spec (CommRingCat.of F))) (r : H.X ⟶ Q), Presentation i r := by
  have := hH.smooth
  have := hH.isAffineHom
  obtain ⟨Y, f, _, _, _, hsm, hs, _, hp⟩ :=
    smoothSubgroupQuotientExistence F H A i hi hA
  refine ⟨Y, (𝟙 H.X)⁻¹ ≫ f, ?_, ?_⟩
  · intro U x y
    rw [← Category.assoc, ← Category.assoc y, GrpObj.comp_inv, GrpObj.comp_inv,
      Category.comp_id, Category.comp_id, hp, inv_inv]
  · intro U d
    obtain ⟨V, a, x, hf, hs', hl, e⟩ := pull_cover d f inferInstance hs inferInstance
    refine ⟨V, a, x⁻¹, hf, hs', hl, ?_⟩
    rw [← Category.assoc, GrpObj.comp_inv, Category.comp_id, inv_inv, e]

theorem stable_forget (hG : IsConnectedReductive G)
    (hw : D.translate w (geometricPoint p) = q)
    {T : Over (Spec (CommRingCat.of (AlgebraicClosure F)))} (u : T ⟶ wideTest F)
    (y : (Over.map B).obj T ⟶ G.X) :
    y ∈ (SubgroupFunctor.range (stableι hG θ p)).carrier _ ↔
      (forgetTest u ≫ diagonal L.group w) * psi D y * (forgetTest u ≫ diagonal L.group w)⁻¹ ∈
        (SubgroupFunctor.range M.i).carrier _ := by
  let t := (baseChangePointsEquiv B G T).symm y
  have h := SubgroupFunctor.mem_range_comp_iso_iff
    ((GroupScheme.baseChange B).map (stableι hG θ p)) (SpecialPrenormInner.transport D w) t
  rw [SpecialPrenormInner.range_transport_eq hG p D hw, ← M.geometric,
    SubgroupFunctor.range_baseChangeHom, SubgroupFunctor.range_baseChangeHom,
    SubgroupFunctor.mem_baseChange, SubgroupFunctor.mem_baseChange] at h
  simp only [SpecialPrenormInner.transport, Iso.trans_hom, Grp.comp_hom_hom] at h
  rw [← Category.assoc t, comp_innerIso_hom, map_mul, map_mul, map_inv, chart_constant u] at h
  simp only [t, MulEquiv.apply_symm_apply] at h
  exact h.symm

theorem stable_chart (hG : IsConnectedReductive G) (M : StableModel L q)
    (hw : D.translate w (geometricPoint p) = q)
    (v : U ⟶ geomAdelicSpec F) (y : U ⟶ G.X) :
    y ∈ (SubgroupFunctor.range (stableι hG θ p)).carrier U ↔
      (v ≫ diagonal L.group w) * chart D v y * (v ≫ diagonal L.group w)⁻¹ ∈
        (SubgroupFunctor.range M.i).carrier U := by
  obtain ⟨T, u, e, he⟩ := rebase v
  have h := stable_forget (M := M) hG hw u (e.hom ≫ y)
  rw [← chart_forget D u, ← he, chart_pull, Category.assoc, ← GrpObj.comp_inv,
    ← MonObj.comp_mul, ← MonObj.comp_mul] at h
  constructor
  · intro hy
    have hh := (SubgroupFunctor.range M.i).comp_mem e.inv
      (h.mp ((SubgroupFunctor.range _).comp_mem e.hom hy))
    rwa [Iso.inv_hom_id_assoc] at hh
  · intro hy
    have hh := (SubgroupFunctor.range (stableι hG θ p)).comp_mem e.inv
      (h.mpr ((SubgroupFunctor.range _).comp_mem e.hom hy))
    rwa [Iso.inv_hom_id_assoc] at hh

/-- The translated chart on local sections. -/
def image (P : Enlargement M R) (D : TwistedInnerForm θ L) (w : Geom L.group)
    (v : U ⟶ geomAdelicSpec F) (y : U ⟶ G.X) : U ⟶ P.H.X :=
  (v ≫ P.constantPoint w) * (chart D v y ≫ P.j.hom.hom)

theorem image_pull (v : U ⟶ geomAdelicSpec F) (y : U ⟶ G.X) (a : V ⟶ U) :
    image P D w (a ≫ v) (a ≫ y) = a ≫ image P D w v y := by
  rw [image, image, chart_pull, MonObj.comp_mul, Category.assoc, Category.assoc]

theorem fiber_iff (hr : Presentation (stableι hG θ p) r) (hs : Presentation P.i s)
    (hw : D.translate w (geometricPoint p) = q)
    (v : U ⟶ geomAdelicSpec F) (x y : U ⟶ G.X) :
    x ≫ r = y ≫ r ↔ image P D w v x ≫ s = image P D w v y ≫ s := by
  rw [hr.fiber, hs.fiber, stable_chart hG M hw v, ← P.restrict]
  change ((v ≫ diagonal L.group w) * chart D v (x * y⁻¹) *
    (v ≫ diagonal L.group w)⁻¹) ≫ P.j.hom.hom ∈ (SubgroupFunctor.range P.i).carrier U ↔ _
  rw [chart_mul, chart_inv, MonObj.mul_comp, MonObj.mul_comp, MonObj.mul_comp,
    GrpObj.inv_comp, GrpObj.inv_comp, Category.assoc v (diagonal _ _), image, image,
    mul_inv_rev]
  simp only [mul_assoc]
  rfl

/-- Descent of a quotient value tested on pairs of maps in the over category. -/
theorem glue (v : U ⟶ geomAdelicSpec F) [Flat v.left] [Surjective v.left]
    [LocallyOfFinitePresentation v.left] (t : U ⟶ Q)
    (h : ∀ (Z : Over (Spec (CommRingCat.of F))) (a b : Z ⟶ U), a ≫ v = b ≫ v →
      a ≫ t = b ≫ t) : ∃ d : geomAdelicSpec F ⟶ Q, t = v ≫ d := by
  refine (over_desc v t ?_).imp fun _ h => h.symm
  intro Z a b hab
  let W : Over (Spec (CommRingCat.of F)) := Over.mk (a ≫ U.hom)
  let a' : W ⟶ U := Over.homMk a rfl
  have hw : b ≫ U.hom = a ≫ U.hom := by
    rw [← Over.w v, ← Category.assoc, ← hab, Category.assoc]
  let b' : W ⟶ U := Over.homMk b hw
  have e : a' ≫ v = b' ≫ v := Over.OverMorphism.ext (by simpa [a',b'] using hab)
  exact congrArg CommaMorphism.left (h W a' b' e)

/-- A point of the rational quotient over the geometric adeles and a point
of the enlargement have matching fibres on every test. -/
def Match (P : Enlargement M R) (D : TwistedInnerForm θ L) (w : Geom L.group)
    (r : G.X ⟶ Q) (d : geomAdelicSpec F ⟶ Q) (x : WidePoints P.H) : Prop :=
  ∀ (U : Over (Spec (CommRingCat.of F))) (v : U ⟶ geomAdelicSpec F) (y : U ⟶ G.X),
    y ≫ r = v ≫ d ↔ image P D w v y * (v ≫ x)⁻¹ ∈ (SubgroupFunctor.range P.i).carrier U

variable {d : geomAdelicSpec F ⟶ Q} {x : WidePoints P.H}

theorem match_of_section (hr : Presentation (stableι hG θ p) r) (hs : Presentation P.i s)
    (hw : D.translate w (geometricPoint p) = q)
    {v : U ⟶ geomAdelicSpec F} [Flat v.left] [Surjective v.left]
    [LocallyOfFinitePresentation v.left] {y : U ⟶ G.X}
    (hy : y ≫ r = v ≫ d) (hx : image P D w v y ≫ s = v ≫ x ≫ s) : Match P D w r d x := by
  intro V u z
  rw [← hs.fiber, Category.assoc u]
  obtain ⟨Z, a, b, hf, hsu, hp, e⟩ := pull_cover u v inferInstance inferInstance inferInstance
  have h := fiber_iff hr hs hw (a ≫ u) (a ≫ z) (b ≫ y)
  rw [image_pull, e, image_pull, Category.assoc, Category.assoc b y, hy, ← Category.assoc b v,
    ← e, Category.assoc a u, Category.assoc, Category.assoc b, hx, ← Category.assoc b v,
    ← e, Category.assoc a u] at h
  exact ⟨fun hz => AdelicCoset.cancel_left_epi a (h.mp (by rw [hz])),
    fun hz => AdelicCoset.cancel_left_epi a (h.mpr (by rw [hz]))⟩

theorem match_of_value (hr : Presentation (stableι hG θ p) r) (hs : Presentation P.i s)
    (hw : D.translate w (geometricPoint p) = q)
    (hl : ∀ f : geomAdelicSpec F ⟶ Y, ∃ x : WidePoints P.H, x ≫ s = f)
    (d : geomAdelicSpec F ⟶ Q) : ∃ x, Match P D w r d x := by
  obtain ⟨U, v, y, hf, hsu, hp, hy⟩ := hr.cover _ d
  have he : ∀ (Z : Over (Spec (CommRingCat.of F))) (a b : Z ⟶ U), a ≫ v = b ≫ v →
      a ≫ image P D w v y ≫ s = b ≫ image P D w v y ≫ s := by
    intro Z a b hab
    rw [← Category.assoc, ← Category.assoc b, ← image_pull, ← image_pull, hab,
      ← fiber_iff hr hs hw, Category.assoc, Category.assoc, hy, ← Category.assoc a, hab,
      Category.assoc]
  obtain ⟨f, hf⟩ := glue v _ he
  obtain ⟨x, rfl⟩ := hl f
  exact ⟨x, match_of_section hr hs hw hy hf⟩

theorem match_of_point (hr : Presentation (stableι hG θ p) r) (hs : Presentation P.i s)
    (hw : D.translate w (geometricPoint p) = q)
    (x : WidePoints P.H) : ∃ d, Match P D w r d x := by
  obtain ⟨U, v, z, y, hf, hsu, hp, he⟩ := local_translate P D w x
  have hx : image P D w v y ≫ s = v ≫ x ≫ s := by
    rw [← Category.assoc v x, hs.fiber, he, image, mul_assoc (z ≫ P.z.hom.hom),
      mul_inv_rev, mul_inv_cancel_left]
    exact ((SubgroupFunctor.range P.i).carrier U).inv_mem (P.contains _ ⟨z, rfl⟩)
  have hy : ∀ (Z : Over (Spec (CommRingCat.of F))) (a b : Z ⟶ U), a ≫ v = b ≫ v →
      a ≫ y ≫ r = b ≫ y ≫ r := by
    intro Z a b hab
    rw [← Category.assoc, ← Category.assoc b, fiber_iff hr hs hw (a ≫ v),
      image_pull, hab, image_pull, Category.assoc, Category.assoc b, hx,
      ← Category.assoc a v, hab, Category.assoc]
  obtain ⟨d, hd⟩ := glue v _ hy
  exact ⟨d, match_of_section hr hs hw hd hx⟩

theorem match_iff {I : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
    {c : AdelicCoset i} {t : adelicSpec F ⟶ Q} (ht : HasValue r c t) :
    Match P D w r (scalarExtension F ≫ t) x ↔ P.Corresponds D w c x := by
  rw [corresponds_iff D]
  unfold HasValue at ht
  simp only [Match, ht, Category.assoc, image]

theorem coset_unique (hr : Presentation (stableι hG θ p) r)
    {c c' : AdelicCoset (stableι hG θ p)}
    (hc : P.Corresponds D w c x) (hc' : P.Corresponds D w c' x) : c = c' := by
  obtain ⟨t, ht⟩ := hr.exists_value c
  obtain ⟨t', ht'⟩ := hr.exists_value c'
  obtain ⟨U, v, z, y, hf, hsu, hp, he⟩ := local_translate P D w x
  have h := ((ht _ _ _).mp (local_section hc he)).symm.trans
    ((ht' _ _ _).mp (local_section hc' he))
  rw [Category.assoc, Category.assoc] at h
  have : EffectiveEpi (scalarExtension F).left := scalarExtension_effectiveEpi F
  have heq := AdelicCoset.cancel_left_epi (scalarExtension F) (AdelicCoset.cancel_left_epi v h)
  exact ht.coset_eq (heq.symm ▸ ht')

theorem corresponds_iff_mk (hs : Presentation P.i s)
    {I : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G} {c : AdelicCoset i}
    (x' : WidePoints P.H) (hc : P.Corresponds D w c x) :
    P.Corresponds D w c x' ↔ Quotient.mk (QuotientGroup.rightRel (wideMap P.i).range) x' =
      Quotient.mk _ x := by
  have hm : Quotient.mk (QuotientGroup.rightRel (wideMap P.i).range) x' =
      Quotient.mk _ x ↔ x' ≫ s = x ≫ s := by
    rw [Quotient.eq, QuotientGroup.rightRel_apply, eq_comm (a := x' ≫ s), hs.fiber]
    rfl
  rw [hm, corresponds_iff D]
  have h := (corresponds_iff D).mp hc
  constructor
  · intro h'
    obtain ⟨U, v, z, y, hf, hsu, hp, he⟩ := local_translate P D w x
    have hy := local_section hc he
    have hx := (hs.fiber _ _ _).mpr ((h U v y).mp hy)
    have hx' := (hs.fiber _ _ _).mpr ((h' U v y).mp hy)
    apply AdelicCoset.cancel_left_epi v
    rw [← Category.assoc, ← Category.assoc v x, ← hx, hx']
  · intro he U v y
    rw [h U v y, ← hs.fiber, ← hs.fiber, Category.assoc v x, Category.assoc v x', he]

private theorem disc_shift {H : Type*} [Group H] (z a g u a' x' : H)
    (hc : Commute z (a * u * a'⁻¹)⁻¹) :
    a' * (u⁻¹ * g * u) * x'⁻¹ =
      z⁻¹ * ((a * u * a'⁻¹)⁻¹ * (z * a * g * u * x'⁻¹)) := by
  apply (eq_inv_mul_iff_mul_eq).mpr
  simp only [← mul_assoc]
  rw [← hc.eq]
  group

theorem fixed_of_match (hG : IsConnectedReductive G) (h : Match P D w r d x)
    (hm : ∀ σ, (P.discrepancy D (P.constantPoint w) σ)⁻¹ * P.discrepancy D x σ ∈
      (wideMap P.i).range) (σ : Gal F) : sigmaSpec σ ≫ d = d := by
  obtain ⟨U, v, z, y, hf, hsu, hp, he⟩ := local_translate P D w x
  have hz : z ≫ P.z.hom.hom ∈ (center P.H).carrier U := P.central _ ⟨z, rfl⟩
  have hzi : (z ≫ P.z.hom.hom)⁻¹ ∈ (SubgroupFunctor.range P.i).carrier U :=
    ((SubgroupFunctor.range P.i).carrier U).inv_mem (P.contains _ ⟨z, rfl⟩)
  have hy : y ≫ r = v ≫ d := by
    rw [h U v y, image, he, mul_assoc (z ≫ P.z.hom.hom), mul_inv_rev, mul_inv_cancel_left]
    exact hzi
  apply AdelicCoset.cancel_left_epi v
  rw [← hy, ← Category.assoc v (sigmaSpec σ), eq_comm, h U _ y]
  have hl := (SubgroupFunctor.range P.i).comp_mem v (show
    (P.discrepancy D (P.constantPoint w) σ)⁻¹ * P.discrepancy D x σ ∈
      (SubgroupFunctor.range P.i).carrier (geomAdelicSpec F) from hm σ)
  rw [MonObj.comp_mul, GrpObj.comp_inv, pull_discrepancy, pull_discrepancy, he] at hl
  rw [image, chart_galois D hG, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp,
    disc_shift (z ≫ P.z.hom.hom) (v ≫ P.constantPoint w) _ _ _ _ (commute_of_mem_center hz _)]
  exact ((SubgroupFunctor.range P.i).carrier U).mul_mem hzi hl

end CosetChart
end Langlands.Stabilization.TwistedElliptic
