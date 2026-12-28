import Langlands.Stabilization.TwistedElliptic.SpecialSpaceInputs
import Langlands.Stabilization.TwistedElliptic.AdelicQuotientPoint
import Langlands.Stabilization.TwistedElliptic.CriterionTransporter

/-! # The chart on local sections over the geometric adeles -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic
open GroupScheme Adelic Enlargement
universe u
namespace CosetChart

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} (D : TwistedInnerForm θ L)
local notation "B" => toAlgebraicClosure F
local notation "ι" => Lie.affineBaseTestIso F (AlgebraicClosure F) (GeomAdeles F)
variable {U V : Over (Spec (CommRingCat.of F))}
  {T : Over (Spec (CommRingCat.of (AlgebraicClosure F)))}

/-- The underlying test over the ground field. -/
abbrev forgetTest (u : T ⟶ wideTest F) : (Over.map B).obj T ⟶ geomAdelicSpec F :=
  (Over.map B).map u ≫ (ι).hom

/-- Regard a test over the geometric adeles as a test over the algebraic closure. -/
theorem rebase (v : U ⟶ geomAdelicSpec F) :
    ∃ (T : Over (Spec (CommRingCat.of (AlgebraicClosure F)))) (u : T ⟶ wideTest F)
      (e : (Over.map B).obj T ≅ U), e.hom ≫ v = forgetTest u := by
  let W := Over.mk (v.left ≫ (wideTest F).hom)
  let u : W ⟶ wideTest F := Over.homMk v.left rfl
  have hv : 𝟙 U.left ≫ U.hom = (v.left ≫ (wideTest F).hom) ≫ B := by
    have h : (geomAdelicSpec F).hom = (wideTest F).hom ≫ B := by
      exact (Category.id_comp _).symm.trans (Over.w (ι).hom)
    rw [Category.id_comp, Category.assoc, ← h, Over.w v]
  refine ⟨W, u, Over.isoMk (Iso.refl _) hv, Over.OverMorphism.ext ?_⟩
  change 𝟙 _ ≫ v.left = v.left ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- The point over the algebraic closure determined by a section and a test map. -/
def lift (v : U ⟶ geomAdelicSpec F) (y : U ⟶ G.X) : U.left ⟶ (overClosure G).X.left :=
  pullback.lift y.left (v.left ≫ (wideTest F).hom) (by
    have h : (geomAdelicSpec F).hom = (wideTest F).hom ≫ B :=
      (Category.id_comp _).symm.trans (Over.w (ι).hom)
    rw [Over.w y, Category.assoc, ← h, Over.w v])

@[reassoc]
theorem lift_fst (v : U ⟶ geomAdelicSpec F) (y : U ⟶ G.X) :
    (lift v y) ≫ pullback.fst G.X.hom B = y.left := pullback.lift_fst _ _ _

@[reassoc]
theorem lift_snd (v : U ⟶ geomAdelicSpec F) (y : U ⟶ G.X) :
    (lift v y) ≫ pullback.snd G.X.hom B = v.left ≫ (wideTest F).hom := pullback.lift_snd _ _ _

/-- Apply the geometric chart using the scalar structure supplied by the test map. -/
def chart (v : U ⟶ geomAdelicSpec F) (y : U ⟶ G.X) : U ⟶ L.group.X :=
  Over.homMk (lift v y ≫ D.groupIso.hom.hom.hom.left ≫ pullback.fst L.group.X.hom B) (by
    have h : D.groupIso.hom.hom.hom.left ≫ pullback.snd L.group.X.hom B =
        pullback.snd G.X.hom B := Over.w _
    rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% h,
      ← pullback.condition, lift_fst_assoc, Over.w y])

theorem chart_pull (v : U ⟶ geomAdelicSpec F) (y : U ⟶ G.X) (a : V ⟶ U) :
    chart D (a ≫ v) (a ≫ y) = a ≫ chart D v y := by
  have he : lift (a ≫ v) (a ≫ y) = a.left ≫ lift v y := by
    apply pullback.hom_ext
    · rw [lift_fst, Category.assoc, lift_fst, Over.comp_left]
    · rw [lift_snd, Category.assoc, lift_snd, Over.comp_left, Category.assoc]
  apply Over.OverMorphism.ext
  simp only [chart, Over.homMk_left, Over.comp_left, he, Category.assoc]

theorem lift_forget (u : T ⟶ wideTest F) (y : (Over.map B).obj T ⟶ G.X) :
    lift (forgetTest u) y = ((baseChangePointsEquiv B G T).symm y).left := by
  apply pullback.hom_ext
  · rw [lift_fst]
    have h := baseChangePointsEquiv_left B G T ((baseChangePointsEquiv B G T).symm y)
    rw [MulEquiv.apply_symm_apply] at h
    exact h
  · rw [lift_snd]
    change (u.left ≫ 𝟙 _) ≫ (wideTest F).hom = _
    rw [Category.comp_id, Over.w u]
    exact (Over.w ((baseChangePointsEquiv B G T).symm y)).symm

theorem chart_forget (u : T ⟶ wideTest F) (y : (Over.map B).obj T ⟶ G.X) :
    chart D (forgetTest u) y = psi D y := by
  apply Over.OverMorphism.ext
  rw [psi, baseChangePointsEquiv_left, Over.comp_left]
  simp only [chart, Over.homMk_left, lift_forget, Category.assoc]

theorem chart_surjective (v : U ⟶ geomAdelicSpec F) (g : U ⟶ L.group.X) :
    ∃ y, chart D v y = g := by
  obtain ⟨T, u, e, he⟩ := rebase v
  let t := (baseChangePointsEquiv B L.group T).symm (e.hom ≫ g)
  let y := baseChangePointsEquiv B G T (t ≫ D.groupIso.inv.hom.hom)
  refine ⟨e.inv ≫ y, (cancel_epi e.hom).mp ?_⟩
  rw [← chart_pull, he, Iso.hom_inv_id_assoc, chart_forget, psi]
  simp only [y, MulEquiv.symm_apply_apply, Category.assoc, ← Grp.comp_hom_hom,
    Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id, t, MulEquiv.apply_symm_apply]

theorem chart_constant (u : T ⟶ wideTest F) (b : Geom G) :
    baseChangePointsEquiv B G T ((overClosure G).constantPoint ((geomEquiv G).symm b) T) =
      forgetTest u ≫ diagonal G b := by
  have h := affineBaseChangeEquiv_constantPoint G b
  rw [← h, forgetTest, Category.assoc]
  change _ = _ ≫ (ι).hom ≫ (ι).inv ≫ _
  rw [Iso.hom_inv_id_assoc]
  change _ = (Over.map B).map u ≫ baseChangePointsEquiv B G (wideTest F)
    ((overClosure G).constantPoint ((geomEquiv G).symm b) (wideTest F))
  rw [← baseChangePointsEquiv_naturality, constantPoint_naturality]

theorem chart_mul (v : U ⟶ geomAdelicSpec F) (x y : U ⟶ G.X) :
    chart D v (x * y) = chart D v x * chart D v y := by
  obtain ⟨T, u, e, he⟩ := rebase v
  apply (cancel_epi e.hom).mp
  rw [← chart_pull, MonObj.comp_mul, MonObj.comp_mul, ← chart_pull, ← chart_pull, he]
  simp only [chart_forget, psi, map_mul, MonObj.mul_comp]

theorem chart_inv (v : U ⟶ geomAdelicSpec F) (x : U ⟶ G.X) :
    chart D v x⁻¹ = (chart D v x)⁻¹ := by
  obtain ⟨T, u, e, he⟩ := rebase v
  apply (cancel_epi e.hom).mp
  rw [← chart_pull, GrpObj.comp_inv, GrpObj.comp_inv, ← chart_pull, he]
  simp only [chart_forget, psi, map_inv, GrpObj.inv_comp]

set_option maxHeartbeats 600000 in
theorem chart_wide (v : U ⟶ geomAdelicSpec F) (x : WidePoints G) :
    chart D v (v ≫ x) = v ≫ D.psiAdelic x := by
  have h : chart D (𝟙 (geomAdelicSpec F)) x = D.psiAdelic x := by
    apply (cancel_epi (ι).hom).mp
    rw [← chart_pull, Category.comp_id]
    have hι : (ι).hom = forgetTest (𝟙 (wideTest F)) := by
      rw [forgetTest, CategoryTheory.Functor.map_id, Category.id_comp]
    rw [hι, chart_forget, ← hι, D.psiAdelic_apply]
    change psi D ((ι).hom ≫ x) = (ι).hom ≫ (ι).inv ≫ psi D ((ι).hom ≫ x)
    rw [Iso.hom_inv_id_assoc]
  rw [← h, ← chart_pull, Category.comp_id]

theorem chart_twist (v : U ⟶ geomAdelicSpec F) (x : U ⟶ G.X) :
    chart D v (x ≫ θ.hom.hom.hom) = (v ≫ diagonal L.group D.origin) *
      (chart D v x ≫ L.twist.hom.hom.hom) * (v ≫ diagonal L.group D.origin)⁻¹ := by
  obtain ⟨T, u, e, he⟩ := rebase v
  apply (cancel_epi e.hom).mp
  rw [← chart_pull, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv,
    ← Category.assoc e.hom (chart D v x), ← chart_pull, ← Category.assoc e.hom v, he,
    chart_forget, chart_forget, ← Category.assoc e.hom x]
  let t := (baseChangePointsEquiv B G T).symm (e.hom ≫ x)
  have h1 : (baseChangePointsEquiv B G T).symm ((e.hom ≫ x) ≫ θ.hom.hom.hom) =
      t ≫ ((GroupScheme.baseChange B).map θ.hom).hom.hom := by
    apply (baseChangePointsEquiv B G T).injective
    rw [MulEquiv.apply_symm_apply, baseChangePointsEquiv_comp]
    simp only [t, MulEquiv.apply_symm_apply]
  have h2 : ((GroupScheme.baseChange B).map θ.hom).hom.hom ≫ D.groupIso.hom.hom.hom =
      D.groupIso.hom.hom.hom ≫ ((GroupScheme.baseChange B).map L.twist.hom).hom.hom ≫
        ((overClosure L.group).innerIso ((geomEquiv L.group).symm D.origin)).hom.hom.hom := by
    have h := congrArg (fun i => i.hom.hom.hom) D.compatible
    simp only [Iso.trans_hom, Functor.mapIso_hom] at h
    exact h
  rw [psi, psi, h1, Category.assoc t, h2, ← Category.assoc t, ← Category.assoc,
    comp_innerIso_hom, map_mul, map_mul, map_inv, chart_constant u, baseChangePointsEquiv_comp]

theorem chart_galois (hG : IsConnectedReductive G) (σ : Gal F)
    (v : U ⟶ geomAdelicSpec F) (y : U ⟶ G.X) :
    chart D (v ≫ sigmaSpec σ) y = (v ≫ diagonal L.group (D.u σ))⁻¹ *
      chart D v y * (v ≫ diagonal L.group (D.u σ)) := by
  obtain ⟨T, u, e, he⟩ := rebase v
  apply (cancel_epi e.hom).mp
  rw [← chart_pull, ← Category.assoc, he, MonObj.comp_mul, MonObj.comp_mul,
    GrpObj.comp_inv, ← Category.assoc, he, ← chart_pull, he, chart_forget]
  let t := (baseChangePointsEquiv B G T).symm (e.hom ≫ y)
  have ha : lift (forgetTest u ≫ sigmaSpec σ) (e.hom ≫ y) = t.left ≫ galPullback G σ := by
    unfold t
    rw [← lift_forget u]
    apply pullback.hom_ext
    · rw [lift_fst, Category.assoc, galPullback_fst, lift_fst]
    · rw [lift_snd, Category.assoc _ (galPullback G σ), galPullback_snd, lift_snd_assoc,
        Over.comp_left, Category.assoc (forgetTest u).left]
      exact congrArg (fun a => (forgetTest u).left ≫ a) (TwistedInnerForm.specSigma_structure σ)
  have hc : baseChangePointsEquiv B L.group T
      ((overClosure L.group).constantPoint ((geomEquiv L.group).symm (D.u σ))⁻¹ T) =
      (forgetTest u ≫ diagonal L.group (D.u σ))⁻¹ := by
    rw [← map_inv (geomEquiv L.group).symm, chart_constant u, map_inv, GrpObj.comp_inv]
  have hb : baseChangePointsEquiv B L.group T (t ≫ galConj σ D.groupIso.hom.hom.hom) =
      (forgetTest u ≫ diagonal L.group (D.u σ))⁻¹ * psi D (e.hom ≫ y) *
        (forgetTest u ≫ diagonal L.group (D.u σ)) := by
    rw [D.galConj_groupIso hG, ← Category.assoc, comp_innerIso_hom,
      map_mul, map_mul, map_inv, hc, inv_inv]
    rfl
  rw [← hb]
  apply Over.OverMorphism.ext
  rw [baseChangePointsEquiv_left, Over.comp_left, Category.assoc t.left, galConj_fst]
  simp only [chart, Over.homMk_left, ha]
  rw [Category.assoc t.left]

theorem corresponds_iff {I : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
    {w : Geom L.group} {c : AdelicCoset i} {x : WidePoints P.H} :
    P.Corresponds D w c x ↔ ∀ (U : Over (Spec (CommRingCat.of F))) (v : U ⟶ geomAdelicSpec F)
      (y : U ⟶ G.X), y ∈ c.sections _ (v ≫ AdelicPair.scalarExtension F) ↔
        (v ≫ P.constantPoint w) * (chart D v y ≫ P.j.hom.hom) * (v ≫ x)⁻¹ ∈
          (SubgroupFunctor.range P.i).carrier U := by
  constructor
  · intro h U v y
    obtain ⟨T, u, e, he⟩ := rebase v
    have hv := h T u (e.hom ≫ y)
    change _ ∈ c.sections _ (forgetTest u ≫ _) ↔ (forgetTest u ≫ _) * _ * (forgetTest u ≫ _)⁻¹ ∈ _ at hv
    rw [← chart_forget D u, ← he, chart_pull, Category.assoc, Category.assoc,
      Category.assoc, Category.assoc, ← GrpObj.comp_inv, ← MonObj.comp_mul, ← MonObj.comp_mul] at hv
    constructor
    · intro hy
      have hh := (SubgroupFunctor.range P.i).comp_mem e.inv (hv.mp (c.pull _ e.hom y hy))
      rwa [Iso.inv_hom_id_assoc] at hh
    · intro hy
      have hh := c.pull _ e.inv _ (hv.mpr ((SubgroupFunctor.range P.i).comp_mem e.hom hy))
      rwa [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc] at hh
  · intro h T u y
    have hh := h _ (forgetTest u) y
    rw [chart_forget] at hh
    exact hh

end CosetChart
end Langlands.Stabilization.TwistedElliptic
