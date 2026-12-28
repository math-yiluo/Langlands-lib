import Langlands.Stabilization.TwistedElliptic.MatchedSubgroups
import Langlands.Stabilization.TwistedElliptic.RationalCosetChart
import Langlands.Stabilization.TwistedElliptic.RationalTransport
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormInner
import Langlands.Stabilization.TwistedElliptic.CorrectionClasses

/-! # Geometric isomorphisms on tests over the geometric adeles -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TestIso

open GroupScheme Adelic Global Enlargement CosetChart TorusResolution

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type u} [Field F] [NumberField F]
  {G H I J : GroupScheme (Spec (CommRingCat.of F))}
  {U V : Over (Spec (CommRingCat.of F))}
  {T : Over (Spec (CommRingCat.of (AlgebraicClosure F)))}

local notation "B" => toAlgebraicClosure F
local notation "ι" => Lie.affineBaseTestIso F (AlgebraicClosure F) (GeomAdeles F)

variable (e : overClosure G ≅ overClosure H)

/-- Apply a geometric isomorphism with the scalar structure given by `v`. -/
def applyClosure (v : U ⟶ geomAdelicSpec F) (x : U ⟶ G.X) : U ⟶ H.X :=
  Over.homMk (CosetChart.lift v x ≫ e.hom.hom.hom.left ≫ pullback.fst H.X.hom B) (by
    have h : e.hom.hom.hom.left ≫ pullback.snd H.X.hom B = pullback.snd G.X.hom B := Over.w _
    rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% h,
      ← pullback.condition, lift_fst_assoc, Over.w x])

theorem pull_applyClosure (v : U ⟶ geomAdelicSpec F) (p : V ⟶ U) (x : U ⟶ G.X) :
    p ≫ applyClosure e v x = applyClosure e (p ≫ v) (p ≫ x) := by
  have he : CosetChart.lift (p ≫ v) (p ≫ x) = p.left ≫ CosetChart.lift v x := by
    apply pullback.hom_ext
    · rw [lift_fst, Category.assoc, lift_fst, Over.comp_left]
    · rw [lift_snd, Category.assoc, lift_snd, Over.comp_left, Category.assoc]
  apply Over.OverMorphism.ext
  simp only [applyClosure, Over.homMk_left, Over.comp_left, he, Category.assoc]

theorem applyClosure_forget (u : T ⟶ wideTest F) (x : (Over.map B).obj T ⟶ G.X) :
    applyClosure e (forgetTest u) x = baseChangePointsEquiv B H T
      ((baseChangePointsEquiv B G T).symm x ≫ e.hom.hom.hom) := by
  apply Over.OverMorphism.ext
  rw [baseChangePointsEquiv_left, Over.comp_left]
  simp only [applyClosure, Over.homMk_left, lift_forget, Category.assoc]

theorem symm_applyClosure (v : U ⟶ geomAdelicSpec F) (x : U ⟶ G.X) :
    applyClosure e.symm v (applyClosure e v x) = x := by
  obtain ⟨T, u, a, ha⟩ := rebase v
  apply (cancel_epi a.hom).mp
  rw [pull_applyClosure, pull_applyClosure, ha, applyClosure_forget, applyClosure_forget]
  simp only [MulEquiv.symm_apply_apply, Category.assoc, Iso.symm_hom, ← Grp.comp_hom_hom,
    Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id, MulEquiv.apply_symm_apply]

theorem applyClosure_mul (v : U ⟶ geomAdelicSpec F) (x y : U ⟶ G.X) :
    applyClosure e v (x * y) = applyClosure e v x * applyClosure e v y := by
  obtain ⟨T, u, a, ha⟩ := rebase v
  apply (cancel_epi a.hom).mp
  simp only [MonObj.comp_mul, pull_applyClosure, ha, applyClosure_forget, map_mul, MonObj.mul_comp]

/-- A geometric isomorphism induces compatible group isomorphisms on every test. -/
def ofClosure : TestIso G H where
  atTest v :=
    { toFun := applyClosure e v
      invFun := applyClosure e.symm v
      left_inv := symm_applyClosure e v
      right_inv := symm_applyClosure e.symm v
      map_mul' := applyClosure_mul e v }
  natural := pull_applyClosure e

theorem ofClosure_forget (u : T ⟶ wideTest F) (x : (Over.map B).obj T ⟶ G.X) :
    (ofClosure e).atTest (forgetTest u) x = baseChangePointsEquiv B H T
      ((baseChangePointsEquiv B G T).symm x ≫ e.hom.hom.hom) := applyClosure_forget e u x

theorem ofClosure_wide (x : WidePoints G) : (ofClosure e).wide x = atWide e.hom x := by
  apply (cancel_epi (ι).hom).mp
  rw [pull_wide]
  have hι : (ι).hom = forgetTest (𝟙 (wideTest F)) := by
    rw [forgetTest, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [hι, ofClosure_forget, ← hι]
  change _ = (ι).hom ≫ (ι).inv ≫ _
  rw [Iso.hom_inv_id_assoc]
  rfl

theorem ofClosure_square {i : I ⟶ G} {j : J ⟶ H} (f : overClosure I ≅ overClosure J)
    (h : f.hom ≫ (GroupScheme.baseChange B).map j = (GroupScheme.baseChange B).map i ≫ e.hom) :
    (ofClosure f).Square (ofClosure e) i j := by
  intro U v x
  obtain ⟨T, u, a, ha⟩ := rebase v
  apply (cancel_epi a.hom).mp
  rw [natural, ← Category.assoc a.hom _ j.hom.hom, natural, ha, ofClosure_forget, ofClosure_forget,
    ← Category.assoc a.hom x]
  obtain ⟨y, hy⟩ := (baseChangePointsEquiv B I T).surjective (a.hom ≫ x)
  rw [← hy, ← baseChangePointsEquiv_comp, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply,
    ← baseChangePointsEquiv_comp, Category.assoc, Category.assoc, ← Grp.comp_hom_hom,
    ← Grp.comp_hom_hom, h]

open GaloisH1 SpecialPrenormInner

omit [NumberField F] in
theorem closure_square_of_points [Smooth I.X.hom] [IsAffineHom H.X.hom]
    {i : I ⟶ G} {j : J ⟶ H} (f : overClosure I ≅ overClosure J)
    (h : ∀ x, onPoints j (geomIso f x) = geomIso e (onPoints i x)) :
    f.hom ≫ (GroupScheme.baseChange B).map j = (GroupScheme.baseChange B).map i ≫ e.hom := by
  have : IsReduced (overClosure I).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      (AlgebraicClosure F) _ (overClosure I).X.hom
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro x
  have hx := h (geomEquiv I x)
  simp only [WeylPoints.onPoints_eq_atGeom, WeylPoints.geomIso_eq_atGeom,
    atGeom, MulEquiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] at hx
  exact hx

variable {θ : G ≅ G} {L : QuasiSplitChart F} (D : TwistedInnerForm θ L) (h : Geom L.group)

theorem transport_forget (u : T ⟶ wideTest F) (x : (Over.map B).obj T ⟶ G.X) :
    (ofClosure (transport D h)).atTest (forgetTest u) x =
      (forgetTest u ≫ diagonal L.group h) * psi D x * (forgetTest u ≫ diagonal L.group h)⁻¹ := by
  rw [ofClosure_forget, transport, Iso.trans_hom, Grp.comp_hom_hom, ← Category.assoc,
    comp_innerIso_hom, map_mul, map_mul, map_inv, chart_constant u]
  rfl

theorem transport_atTest (v : U ⟶ geomAdelicSpec F) (x : U ⟶ G.X) :
    (ofClosure (transport D h)).atTest v x =
      (v ≫ diagonal L.group h) * chart D v x * (v ≫ diagonal L.group h)⁻¹ := by
  obtain ⟨T, u, a, ha⟩ := rebase v
  apply (cancel_epi a.hom).mp
  rw [natural, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, ← chart_pull, ← Category.assoc,
    ha, chart_forget, transport_forget]

theorem transport_gal (hG : IsConnectedReductive G) (σ : Gal F)
    (v : U ⟶ geomAdelicSpec F) (x : U ⟶ G.X) :
    let d := v ≫ diagonal L.group (D.translatedCochain h σ)
    (ofClosure (transport D h)).atTest v x =
      d * (ofClosure (transport D h)).atTest (v ≫ sigmaSpec σ) x * d⁻¹ := by
  have hσ : sigmaSpec σ ≫ diagonal L.group h = diagonal L.group (σ • h) :=
    action_diagonal_smul σ h
  dsimp only
  rw [transport_atTest, transport_atTest, chart_galois D hG, Category.assoc v (sigmaSpec σ), hσ,
    TwistedInnerForm.translatedCochain, map_mul, map_mul, map_inv,
    MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv]
  group

end Langlands.Stabilization.TwistedElliptic.TestIso
