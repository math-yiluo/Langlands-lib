import Langlands.Stabilization.TwistedElliptic.SpecialAmbientGeometry
import Langlands.Stabilization.TwistedElliptic.SpecialBracketReductionProof

/-! # The Galois discrepancy on the ambient simply connected cover -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 Adelic

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {F : Type u} [Field F] {G C D : GroupScheme (Spec (CommRingCat.of F))}

/-- Lifted conjugation is preserved by a homomorphism between covers over the group. -/
theorem LiftedConjugation.map_cover [NumberField F] {ρ : C ⟶ G} {π : D ⟶ G}
    {c : C ⟶ D} (hc : c ≫ π = ρ) {h : WidePoints G} {x y : WidePoints C}
    (hxy : LiftedConjugation ρ (GroupScheme.center G) h x y) :
    LiftedConjugation π (GroupScheme.center G) h (wideMap c x) (wideMap c y) := by
  obtain ⟨U, f, k, hf, hs, hl, hz, he⟩ := hxy
  refine ⟨U, f, k ≫ c.hom.hom, hf, hs, hl, ?_, ?_⟩
  · rw [Category.assoc, ← Grp.comp_hom_hom, hc]
    exact hz
  · rw [wideMap_apply, wideMap_apply, ← Category.assoc, he, MonObj.mul_comp,
      MonObj.mul_comp, GrpObj.inv_comp, Category.assoc]

namespace TorusResolution.Alignment.Correction

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

variable {I J : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
  {i : I ⟶ G} {j : J ⟶ G} {R : TorusResolution i} {S : TorusResolution j}
  {e : Geom G → Geom G} {A : R.Alignment S e} (B : A.Correction)

/-- The sum of the two terms of the correction on the ambient torus. -/
def delta (σ : Gal F) : overClosure R.T.toGrp ⟶ overClosure S.Tsc.toGrp :=
  (B.Z σ ≫ (bc).map S.f) * ((bc).map R.v ≫ B.V σ)

theorem delta_wide [NumberField F] (σ : Gal F) (x : WidePoints R.T.toGrp) :
    atWide (B.delta σ) (action R.T.toGrp σ x) =
      wideMap S.f (atWide (B.Z σ) (action R.T.toGrp σ x)) *
        atWide (B.V σ) (action R.V.toGrp σ (wideMap R.v x)) := by
  simp only [delta, atWide_mul, atWide_comp, atWide_baseChange, wideMap_action]

private theorem rearrange {K : Type*} [Group K] {s p u d : K}
    (h : s * u * s⁻¹ = d * (p * u * p⁻¹)) :
    u * (s⁻¹ * p) * u⁻¹ = s⁻¹ * p * (p⁻¹ * d * p) := by
  calc
    _ = s⁻¹ * (s * u * s⁻¹) * p * u⁻¹ := by group
    _ = _ := by rw [h]; group

variable {p : Geom S.CG}
  (hp : ∀ x, onPoints S.t (geomIso A.t x) =
    onPoints (S.πG ≫ S.dG) p * onPoints R.t x * (onPoints (S.πG ≫ S.dG) p)⁻¹)

include hp in
theorem projected_delta (σ : Gal F) (x : Geom R.T.toGrp) :
    onPoints R.t x * onPoints (S.πG ≫ S.dG) ((σ • p)⁻¹ * p) * (onPoints R.t x)⁻¹ =
      onPoints (S.πG ≫ S.dG) ((σ • p)⁻¹ * p *
        (p⁻¹ * onPoints S.tsc (atGeom (B.delta σ) x) * p)) := by
  obtain ⟨z, rfl⟩ := (MulAction.bijective σ).surjective x
  simp only [map_mul, map_inv]
  apply rearrange
  have h := congrArg (fun a => σ • a) (hp z)
  rw [smul_mul', smul_mul', smul_inv', ← onPoints_smul, ← onPoints_smul,
    ← onPoints_smul, (div_eq_iff_eq_mul.mp (B.discrepancy σ z)), map_mul, hp] at h
  rw [← StableIndexCount.onPoints_comp S.tsc, ← S.r_spec, StableIndexCount.onPoints_comp S.r]
  simp only [delta, atGeom_mul, WeylPoints.atGeom_comp', ← WeylPoints.onPoints_eq_atGeom,
    onPoints_smul, map_mul] at h ⊢
  exact h.symm

include hp in
theorem lifted_delta [NumberField F] (σ : Gal F) (t : WidePoints R.T.toGrp) :
    LiftedConjugation (S.πG ≫ S.dG) (GroupScheme.center G) (wideMap R.t t)
      ((diagonal S.CG (σ • p))⁻¹ * diagonal S.CG p)
      ((diagonal S.CG (σ • p))⁻¹ * wideMap S.tsc (atWide (B.delta σ) t) * diagonal S.CG p) := by
  let f := (B.delta σ ≫ (bc).map S.tsc) ≫
    ((overClosure S.CG).innerIso ((geomEquiv S.CG).symm p⁻¹)).hom
  have h := LiftedConjugation.of_commutator R.maxT.1.isConnectedReductive_of_fieldSplitting
    S.coverG ((bc).map R.t) ((σ • p)⁻¹ * p) f (by
      intro x
      dsimp only [f]
      rw [atGeom_conj, inv_inv, WeylPoints.atGeom_comp', ← WeylPoints.onPoints_eq_atGeom,
        ← WeylPoints.onPoints_eq_atGeom]
      exact B.projected_delta hp σ x) t
  dsimp only [f] at h
  rw [atWide_baseChange, atWide_conj, atWide_comp, atWide_baseChange,
    map_mul, map_inv, map_inv, inv_inv, mul_assoc, ← mul_assoc (diagonal S.CG p),
    ← mul_assoc (diagonal S.CG p), mul_inv_cancel, one_mul, ← mul_assoc] at h
  exact h

end TorusResolution.Alignment.Correction
end Langlands.Stabilization.TwistedElliptic
