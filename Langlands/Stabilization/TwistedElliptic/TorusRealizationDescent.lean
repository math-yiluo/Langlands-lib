import Langlands.Stabilization.TwistedElliptic.QuasiSplitTorusTransferProof
import Langlands.Stabilization.TwistedElliptic.SpecialCentralDescent
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylPoints
import Langlands.GroupScheme.Torus.ConnectedReductive

/-! # Descent of a geometric maximal torus embedding by conjugation -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusRealization

open GroupScheme TorusResolution GeometricRoot TorusTransfer

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F]
  {S U : CommGroupScheme (Spec (CommRingCat.of F))}
  {H : GroupScheme (Spec (CommRingCat.of F))}

local notation "B" => GroupScheme.baseChange (toAlgebraicClosure F)

private theorem conjugate_eq_of_commute {M : Type*} [Group M] {g x z a b : M}
    (ha : a = g * b * g⁻¹) (hc : Commute (g * z⁻¹ * x) a) :
    x * a * x⁻¹ = z * b * z⁻¹ := by
  calc
    _ = z * g⁻¹ * ((g * z⁻¹ * x) * a) * x⁻¹ := by group
    _ = z * b * z⁻¹ := by rw [hc.eq, ha]; group

private theorem commute_image (t : U.toGrp ⟶ H) (s v : rationalPoints (geometric U).toGrp) :
    Commute (geomEquiv H (rationalPoints.map ((B).map t) s))
      (geomEquiv H (rationalPoints.map ((B).map t) v)) := by
  have h : Commute s v := mul_comm s v
  exact (h.map (rationalPoints.map ((B).map t))).map (geomEquiv H).toMonoidHom

set_option maxHeartbeats 1500000 in
/-- An embedding through a rational maximal torus of a quasi-split group descends up
to an ambient automorphism if its geometric conjugacy class is Galois stable.
The automorphism used in the proof is conjugation by a geometric point. -/
theorem descend_embedding [NumberField F] (hH : IsQuasiSplit H) (hS : IsTorus S.toGrp)
    (t : U.toGrp ⟶ H) (ht : IsMaximalTorus t) (φ : geometric S ≅ geometric U)
    (hw : ∀ σ : Gal F, ∃ g : Geom H, ∀ y : Geom S.toGrp,
      atGeom (CommGroupScheme.groupHom φ.hom ≫ (B).map t) (σ • y) =
        g * (σ • atGeom (CommGroupScheme.groupHom φ.hom ≫ (B).map t) y) * g⁻¹) :
    ∃ (i : S.toGrp ⟶ H) (e : overClosure H ≅ overClosure H),
      (B).map i = (CommGroupScheme.groupHom φ.hom ≫ (B).map t) ≫ e.hom := by
  have : Smooth H.X.hom := hH.isConnectedReductive.smooth
  have : IsAffineHom H.X.hom := hH.isConnectedReductive.isAffineHom
  have : Smooth S.toGrp.X.hom := hS.smooth
  have : IsAffineHom S.toGrp.X.hom := hS.isConnectedReductive_of_fieldSplitting.isAffineHom
  let K := AlgebraicClosure F
  have htK := (maximalTorusBaseChange F K H U t ht.1 ht.2.1).mp ht
  let f : overClosure S.toGrp ⟶ overClosure U.toGrp := CommGroupScheme.groupHom φ.hom
  let j : overClosure S.toGrp ⟶ overClosure H := f ≫ (B).map t
  have hj (y : Geom S.toGrp) : atGeom j y = geomEquiv H (rationalPoints.map ((B).map t)
      (rationalPoints.map f ((geomEquiv S.toGrp).symm y))) := by
    simp only [j, atGeom, rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  -- Choose a rational point after fixing the exponent required by Steinberg rationality.
  obtain ⟨N, hN, hrat⟩ := exists_fixed_power hH
  obtain ⟨p, hp⟩ := exists_rationalPoint_pow_stronglyRegular hH.isConnectedReductive ht S hS φ N hN
  let p₀ := baseChangeSectionHom (toAlgebraicClosure F) S.toGrp p
  let w := atGeom j (geomEquiv S.toGrp p₀)
  choose g hg using hw
  have hw' (σ : Gal F) : w = g σ * (σ • w) * (g σ)⁻¹ :=
    (congrArg (atGeom j) (fixed_section p σ).symm).trans (hg σ _)
  have hstable (σ : Gal F) : ∃ a : Geom H, σ • w = a * w * a⁻¹ := by
    refine ⟨(g σ)⁻¹, ?_⟩
    calc
      _ = (g σ)⁻¹ * (g σ * (σ • w) * (g σ)⁻¹) * ((g σ)⁻¹)⁻¹ := by group
      _ = _ := by rw [← hw' σ]
  have hreg : (geomEquiv H).symm (w ^ N) =
      (rationalPoints.map ((B).map t) (rationalPoints.map f p₀)) ^ N := by
    rw [map_pow, show w = atGeom j (geomEquiv S.toGrp p₀) from rfl, hj,
      MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  have hcent : ∀ {Z : Over (Spec (CommRingCat.of K))} (c : Z ⟶ (overClosure H).X),
      c * (toUnit Z ≫ (geomEquiv H).symm (w ^ N)) =
        (toUnit Z ≫ (geomEquiv H).symm (w ^ N)) * c →
      ∃ s : Z ⟶ (geometric U).X, s ≫ ((B).map t).hom.hom = c := by
    rw [hreg]
    exact hp
  obtain ⟨x, hx⟩ := hrat w hstable (geometric U) ((B).map t) htK hcent
  let e := (overClosure H).innerIso ((geomEquiv H).symm x)
  have he (y : Geom S.toGrp) : atGeom (j ≫ e.hom) y = x * atGeom j y * x⁻¹ := by
    rw [WeylPoints.atGeom_comp']
    exact InnerFormTransport.geomIso_innerIso x _
  -- The same conjugator works on the whole torus because the discrepancy lies in it.
  have heq (σ : Gal F) (y : Geom S.toGrp) :
      atGeom (j ≫ e.hom) (σ • y) = σ • atGeom (j ≫ e.hom) y := by
    let c := g σ * (σ • x)⁻¹ * x
    have hwN : w ^ N = g σ * (σ • (w ^ N)) * (g σ)⁻¹ := by
      have h := congrArg (· ^ N) (hw' σ)
      rw [conj_pow] at h
      have hs : σ • (w ^ N) = (σ • w) ^ N :=
        map_pow (MulDistribMulAction.toMonoidHom (Geom H) σ) w N
      rw [hs, ← h]
    have hc : Commute c (w ^ N) := commute_discrepancy _ _ _ σ hwN (hx σ)
    obtain ⟨s, hs⟩ := hcent (Z := 𝟙_ (Over (Spec (CommRingCat.of K)))) ((geomEquiv H).symm c) (by
      rw [toUnit_unit, Category.id_comp]
      exact (hc.map (geomEquiv H).symm.toMonoidHom).eq)
    have hc' : c = geomEquiv H (rationalPoints.map ((B).map t) s) := by
      rw [rationalPoints.map_apply, hs, MulEquiv.apply_symm_apply]
    have hcomm : Commute c (atGeom j (σ • y)) := by
      rw [hc', hj]
      exact commute_image t _ _
    rw [he, he, smul_mul', smul_mul', smul_inv']
    exact conjugate_eq_of_commute (hg σ y) hcomm
  obtain ⟨i, hi⟩ := descends_of_geom_equivariant (j ≫ e.hom) heq
  exact ⟨i, e, hi⟩

end Langlands.Stabilization.TwistedElliptic.TorusRealization
