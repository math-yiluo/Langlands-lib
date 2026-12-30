import Langlands.Stabilization.TwistedElliptic.InnerPairs

/-! # Small torus representatives for inner abelianization -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing Topology

universe u

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} (R : TorusResolution M.i)
  (D : TwistedInnerForm θ L)

namespace InnerDescent

local notation "baseMap" => toAlgebraicClosure F
local notation "ψ" => D.groupIso.hom.hom.hom.left
local notation "ρ" => D.groupIso.inv.hom.hom.left

/-- The cover times torus map, after base change. -/
def geometricProduct : (space R).left ⟶ (overClosure L.group).X.left :=
  pullback.lift (product R).left (coeff R).left
    ((Over.w (product R)).trans (Over.w (coeff R)).symm)

@[reassoc]
theorem geometricProduct_fst :
    geometricProduct R ≫ pullback.fst L.group.X.hom baseMap = (product R).left :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem geometricProduct_snd :
    geometricProduct R ≫ pullback.snd L.group.X.hom baseMap = (coeff R).left :=
  pullback.lift_snd _ _ _

/-- The map to the original group over the algebraic closure. -/
def original : (space R).left ⟶ (overClosure G).X.left := geometricProduct R ≫ ρ

@[reassoc]
theorem original_snd : original R D ≫ pullback.snd G.X.hom baseMap = (coeff R).left := by
  have h : ρ ≫ pullback.snd G.X.hom baseMap = pullback.snd L.group.X.hom baseMap := Over.w _
  rw [original, Category.assoc, h, geometricProduct_snd]

@[reassoc]
theorem original_chart :
    original R D ≫ ψ ≫ pullback.fst L.group.X.hom baseMap = (product R).left := by
  have hi : ρ ≫ ψ = 𝟙 _ := congrArg (fun f => f.hom.hom.left) D.groupIso.inv_hom_id
  rw [original, Category.assoc, ← Category.assoc ρ, hi, Category.id_comp, geometricProduct_fst]

def projection : space R ⟶ G.X :=
  Over.homMk (original R D ≫ pullback.fst G.X.hom baseMap) (by
    rw [Category.assoc, pullback.condition, original_snd_assoc]
    exact Over.w (coeff R))

theorem projection_unit : unit R ≫ projection R D = 1 := by
  let z : rationalPoints (overClosure G) := Over.homMk ((unit R).left ≫ original R D) (by
    change _ ≫ pullback.snd G.X.hom baseMap = 𝟙 _
    rw [Category.assoc, original_snd]
    exact congrArg (fun f => f.left) (unit_coeff R))
  have h : geomIso D.groupIso (geomEquiv G z) = 1 := by
    change geomEquiv L.group ((geomEquiv G).symm (geomEquiv G z) ≫ D.groupIso.hom.hom.hom) = 1
    rw [MulEquiv.symm_apply_apply]
    apply Over.OverMorphism.ext
    rw [geomEquiv, GaloisPointComparison.baseChangeCoeffEquiv_left, Over.comp_left]
    change (((unit R).left ≫ original R D) ≫ ψ) ≫ _ = _
    rw [Category.assoc, Category.assoc, original_chart]
    exact congrArg (fun f => f.left) (product_unit R)
  have hz := (map_eq_one_iff (geomIso D.groupIso) (geomIso D.groupIso).injective).mp h
  suffices unit R ≫ projection R D = geomEquiv G z by rw [this, hz]
  apply Over.OverMorphism.ext
  rw [geomEquiv, GaloisPointComparison.baseChangeCoeffEquiv_left]
  exact (Category.assoc _ _ _).symm

/-- Evaluate the chart descent law at the original projection of the universal pair. -/
theorem chart_galois (hG : IsConnectedReductive G) (σ : Gal F) :
    original R D ≫ galPullback G σ ≫ ψ ≫ pullback.fst L.group.X.hom baseMap =
      ((coeff R ≫ D.u σ)⁻¹ * product R * (coeff R ≫ D.u σ)).left := by
  let V := Over.mk (coeff R).left
  let j : space R ⟶ (Over.map baseMap).obj V := Over.homMk (𝟙 _) (by
    rw [Category.id_comp]; exact Over.w (coeff R))
  let z : V ⟶ (overClosure G).X := Over.homMk (original R D) (original_snd R D)
  let E := baseChangePointsEquiv baseMap L.group V
  have hz : j ≫ E (z ≫ D.groupIso.hom.hom.hom) = product R := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, show j.left = 𝟙 _ from rfl, Category.id_comp]
    unfold E
    rw [baseChangePointsEquiv_left, Over.comp_left, Category.assoc]
    exact original_chart R D
  have hu (a : Geom L.group) : j ≫ E ((overClosure L.group).constantPoint
      ((geomEquiv L.group).symm a) V) = coeff R ≫ a := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, show j.left = 𝟙 _ from rfl, Category.id_comp]
    unfold E
    rw [baseChangePointsEquiv_left, constantPoint, Over.comp_left, Category.assoc]
    have h : ((geomEquiv L.group).symm a).left ≫
        pullback.fst L.group.X.hom baseMap = a.left := by
      rw [← GaloisPointComparison.baseChangeCoeffEquiv_left]
      exact congrArg (fun e => e.left) ((geomEquiv L.group).apply_symm_apply a)
    rw [h]
    rfl
  have hu' : j ≫ E ((overClosure L.group).constantPoint
      ((geomEquiv L.group).symm (D.u σ))⁻¹ V) = (coeff R ≫ D.u σ)⁻¹ := by
    rw [← map_inv (geomEquiv L.group).symm, hu, GrpObj.comp_inv]
  have he : j ≫ E (z ≫ galConj σ D.groupIso.hom.hom.hom) =
      (coeff R ≫ D.u σ)⁻¹ * product R * (coeff R ≫ D.u σ) := by
    rw [D.galConj_groupIso hG, ← Category.assoc, comp_innerIso_hom,
      map_mul, map_mul, map_inv, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv,
      hz, hu', inv_inv]
  rw [← he, Over.comp_left, show j.left = 𝟙 _ from rfl, Category.id_comp]
  unfold E
  rw [baseChangePointsEquiv_left, Over.comp_left, Category.assoc, galConj_fst]
  rfl

/-- The map to `G` is invariant under the twisted descent action. -/
theorem twist_projection (hG : IsConnectedReductive G) {U : Gal F → Geom R.CG}
    (hU : R.IsInnerLift D U) (σ : Gal F) : twist R U σ ≫ projection R D = projection R D := by
  have hs : ψ ≫ pullback.snd L.group.X.hom baseMap = pullback.snd G.X.hom baseMap := Over.w _
  have he : (twist R U σ).left ≫ original R D = original R D ≫ galPullback G σ := by
    have : IsIso ψ := (Over.forget _).map_isIso D.groupIso.hom.hom.hom
    apply (cancel_mono ψ).mp
    apply pullback.hom_ext
    · simp only [Category.assoc, original_chart, chart_galois R D hG]
      exact congrArg (fun e => e.left) (twist_product R hU σ)
    · simp only [Category.assoc, hs, original_snd, galPullback_snd, original_snd_assoc]
      exact congrArg (fun e => e.left) (twist_coeff R U σ)
  apply Over.OverMorphism.ext
  change (twist R U σ).left ≫ original R D ≫ pullback.fst G.X.hom baseMap =
    original R D ≫ pullback.fst G.X.hom baseMap
  rw [← Category.assoc, he, Category.assoc, galPullback_fst]

/-- The first projection is geometrically a smooth surjection with connected fibers. -/
theorem original_properties : Smooth (original R D) ∧ Surjective (original R D) ∧
    GeometricallyConnected (original R D) := by
  let f := subgroupProductMap (R.πG ≫ R.dG) R.t
  have hs : Smooth f.left := derivedCoverTorusProductSmooth F L.group R.DG R.CG R.T
    R.dG R.πG R.t R.coverG R.maxT
  have hu : Surjective f.left := surjective_subgroupProductMap_of_surjective_first R.πG R.dG R.t
    R.coverG.isSimplyConnectedCover.isCentralIsogeny.surjective
    (derivedMaximalTorusProductSurjectivity F L.group R.DG R.T R.dG R.t
      R.coverG.isConnectedReductive R.coverG.isDerivedSubgroup R.maxT)
  have hE := derivedCoverMaximalTorusPreimage F L.group R.DG R.CG R.T R.dG R.πG R.t R.coverG R.maxT
  have : IsAffineHom L.group.X.hom := R.coverG.isConnectedReductive.isAffineHom
  have : IsAffineHom R.T.toGrp.X.hom := R.maxT.2.1.isAffineHom
  have hc : GeometricallyConnected f.left := geometricallyConnected_subgroupProductMap
    (R.πG ≫ R.dG) R.t R.maxT.2.1 hE.isRelativeTorus.geometricallyConnected hu
  have houter : IsPullback (geometricProduct R ≫ pullback.snd L.group.X.hom baseMap)
      (pair R).left baseMap (f.left ≫ L.group.X.hom) := by
    rw [geometricProduct_snd, Over.w f]
    exact (IsPullback.of_hasPullback (pairs R).hom baseMap).flip
  have h := houter.of_right ((geometricProduct_fst R).trans
    (congrArg (fun e => e.left) (product_eq R)))
    (IsPullback.of_hasPullback L.group.X.hom baseMap).flip
  have : IsIso ρ := (Over.forget _).map_isIso D.groupIso.inv.hom.hom
  exact ⟨(MorphismProperty.cancel_right_of_respectsIso @Smooth (geometricProduct R) ρ).mpr
      (MorphismProperty.of_isPullback (P := @Smooth) h.flip hs),
    (MorphismProperty.cancel_right_of_respectsIso @Surjective (geometricProduct R) ρ).mpr
      (MorphismProperty.of_isPullback (P := @Surjective) h.flip hu),
    (MorphismProperty.cancel_right_of_respectsIso @GeometricallyConnected (geometricProduct R) ρ).mpr
      (MorphismProperty.of_isPullback (P := @GeometricallyConnected) h.flip hc)⟩

/-- The first projection in geometric adelic coordinates recovers the product. -/
theorem product_adelic (z : geomAdelicSpec F ⟶ space R) (hz : z ≫ coeff R = geometric F) :
    D.psiAdelic (z ≫ projection R D) = z ≫ product R := by
  let E := Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)
  have he : (E.symm (z ≫ projection R D)).left = z.left ≫ original R D := by
    apply pullback.hom_ext
    · have h := Lie.affineBaseChangeEquiv_left F (AlgebraicClosure F) G (GeomAdeles F)
        (E.symm (z ≫ projection R D))
      change (E (E.symm (z ≫ projection R D))).left = _ at h
      rw [MulEquiv.apply_symm_apply] at h
      rw [Category.assoc z.left]
      exact h.symm
    · rw [Category.assoc, original_snd]
      exact (Over.w (E.symm (z ≫ projection R D))).trans (congrArg (fun v => v.left) hz).symm
  apply Over.OverMorphism.ext
  rw [D.psiAdelic_apply, Lie.affineBaseChangeEquiv_left, Over.comp_left]
  change ((E.symm (z ≫ projection R D)).left ≫ ψ) ≫ _ = _
  rw [he, Category.assoc, Category.assoc, original_chart]
  rfl

/-- A fixed pair solves the abelianization equations with trivial cochain. -/
theorem innerAb_of_pair {U : Gal F → Geom R.CG} (hU : R.IsInnerLift D U)
    {g : AdelicGroupPoints F G} {s : Points R.T 𝔸[F]}
    (z : geomAdelicSpec F ⟶ space R) (hz : z ≫ coeff R = geometric F)
    (hg : z ≫ projection R D = extend G g) (ht : z ≫ tor R = extend R.T.toGrp s)
    (hσ : ∀ σ : Gal F, Adelic.sigmaSpec σ ≫ z = z ≫ twist R U σ) :
    R.HasInnerAb D g (R.ambientEdge s) := by
  let X : WidePoints R.CG := z ≫ cov R
  let t := extend R.T.toGrp s
  have hx : D.linearPart g = wideMap (R.πG ≫ R.dG) X * wideMap R.t t := by
    rw [TwistedInnerForm.linearPart, D.phiAdelic_eq, mul_inv_cancel_right, ← hg,
      product_adelic R D z hz, product, MonObj.comp_mul, ← Category.assoc z (cov R),
      ← Category.assoc z (tor R), ht]
    rfl
  have hcycle : (1, 1, t) ∈ R.ambient.cycles := by
    refine ⟨IsLocallyConstant.one, IsLocallyConstant.one, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro σ
      change R.ambient.γ σ t = R.ambient.g 1 * (show R.ambient.C from t)
      rw [map_one, one_mul]
      exact action_extend R.T.toGrp σ s
  refine ⟨X, t, 1, U, hx, hU.1, hU.2, fun σ => ?_, hcycle, rfl⟩
  let a := diagonal R.CG (U σ)
  let h := wideMap R.t t
  refine ⟨conj R h a, conj_wide R h a, ?_⟩
  have he : action R.CG σ X = shift R h X a := by
    change Adelic.sigmaSpec σ ≫ z ≫ cov R = _
    rw [← Category.assoc, hσ, Category.assoc, twist_cov, shift_pull,
      ← Category.assoc z (tor R), ht, ← Category.assoc z (coeff R), hz]
    rfl
  change X * conj R h a = a * action R.CG σ X * wideMap R.tsc 1
  rw [he, map_one, mul_one, shift, ← mul_assoc a, mul_inv_cancel_left]

/-- Small pairs exist without any special-point condition. -/
theorem smallNearOne (hG : IsConnectedReductive G) : R.SmallNearOne D := by
  have H := R.innerLaws hG D
  obtain ⟨U, hU⟩ := TorusResolution.exists_isInnerLift H
  have hC := R.coverG.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have : IsAffineHom L.group.X.hom := R.coverG.isConnectedReductive.isAffineHom
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth G.X.hom := hG.smooth
  have hT : IsAffineHom R.T.toGrp.X.hom := R.maxT.2.1.isAffineHom
  have : IsAffine R.T.toGrp.X.left := isAffine_of_isAffineHom R.T.toGrp.X.hom
  have : IsAffineHom (pairs R).hom :=
    prop_tensor_hom (@IsAffineHom) R.CG.X R.T.toGrp.X hC.isAffineHom hT
  have : IsAffine (pairs R).left := isAffine_of_isAffineHom (pairs R).hom
  obtain ⟨hs, hu, hc⟩ := original_properties R D
  intro g₀ W hW
  have hn := lift_near_one (G := G) (T := R.T.toGrp) (coeff R) (pair R)
    (IsPullback.of_hasPullback (pairs R).hom baseMap).flip (twist R U)
    (twist_one R H hU) (twist_mul R H hU) (twist_coeff R U) (twist_lc R hU)
    (projection R D) (tor R) (twist_projection R D hG hU) (twist_tor R U)
    (unit R) (twist_unit R U) (projection_unit R D) (unit_tor R)
    (original R D) (original_snd R D) rfl hs hu hc W hW
  have hcont : Continuous (fun g : AdelicGroupPoints F G => g₀⁻¹ * g) :=
    continuous_const.mul continuous_id
  have htend : Filter.Tendsto (fun g => g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) := by
    simpa only [inv_mul_cancel] using (hcont.continuousAt (x := g₀)).tendsto
  refine ⟨_, htend hn, fun g hg => ?_⟩
  obtain ⟨s, hs', z, hz, hg', ht, hσ⟩ := hg
  exact ⟨s, hs', innerAb_of_pair R D hU z hz hg' ht hσ⟩

end InnerDescent

/-- Local representatives of the inner abelianization in the quasi-split torus. -/
theorem innerSmallNearOne : InnerSmallNearOneStatement.{u} := by
  intro F _ _ G hG θ L D q M R _
  exact InnerDescent.smallNearOne R D hG

end Langlands.Stabilization.TwistedElliptic
