import Langlands.Stabilization.TwistedElliptic.ToralConjugate
import Langlands.Stabilization.TwistedElliptic.ToralDifference
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylPoints

/-! # Comparing corrected alignments on geometric points -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution.Alignment

open GroupScheme GaloisH1 Centralizer Endoscopy.SimultaneousTransfer GeometricEvaluation

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

variable {F : Type u} [Field F] [NumberField F]
  {G I : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
  {i : I ⟶ G} {L : QuasiSplitChart F} {q : Geom L.group} {M : StableModel L q}
  {T : TorusResolution i} {R : TorusResolution M.i} {e : overClosure G ≅ overClosure L.group}

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

/-- A lift of the change on the ambient torus, normalized on the central
part of the kernel of the quotient map. -/
structure ToralShift (A A' : T.Alignment R (geomIso e)) where
  Z : overClosure T.T.toGrp ⟶ overClosure R.Ssc.toGrp
  K : overClosure T.V.toGrp ⟶ overClosure R.Tsc.toGrp
  center : ∀ x, onPoints T.v x = 1 → IsCentralPoint (onPoints T.t x) → atGeom Z x = 1
  changeT : ∀ x, geomIso A'.t x = geomIso A.t x *
    onPoints R.r (onPoints R.f (atGeom Z x) * atGeom K (onPoints T.v x))

namespace ToralShift

variable {A A' : T.Alignment R (geomIso e)} (P : ToralShift A A')

def H : overClosure T.Tsc.toGrp ⟶ overClosure R.Ssc.toGrp := (bc).map T.r ≫ P.Z

theorem applyH (x : Geom T.Tsc.toGrp) : atGeom P.H x = atGeom P.Z (onPoints T.r x) := by
  rw [H, WeylPoints.atGeom_comp', WeylPoints.onPoints_eq_atGeom]

omit [NumberField F] in
private theorem complex_one (T : TorusResolution i) (x : Geom T.Ssc.toGrp) :
    onPoints T.v (onPoints T.r (onPoints T.f x)) = 1 := by
  rw [← StableIndexCount.onPoints_comp, ← StableIndexCount.onPoints_comp]
  exact T.complex _ x

theorem changeB (x : Geom T.Tsc.toGrp) :
    geomIso A'.b x = geomIso A.b x * onPoints R.f (atGeom P.H x) *
      atGeom P.K (onPoints T.v (onPoints T.r x)) := by
  obtain ⟨n, hn, hk⟩ := pow_eq_one_of_r_eq_one R
  obtain ⟨y, rfl⟩ := geom_divisible T.maxTsc.1 hn x
  have he : onPoints R.r (geomIso A'.b y / (geomIso A.b y * onPoints R.f (atGeom P.H y) *
      atGeom P.K (onPoints T.v (onPoints T.r y)))) = 1 := by
    rw [map_div, div_eq_one, A'.cover, mul_assoc, map_mul, A.cover, P.changeT, P.applyH]
  have h := hk _ he
  rw [div_pow, div_eq_one, mul_pow, mul_pow] at h
  simpa only [atGeom, map_pow] using h

theorem changeA (x : Geom T.Ssc.toGrp) :
    geomIso A'.a x = geomIso A.a x * atGeom P.H (onPoints T.f x) := by
  obtain ⟨n, hn, hk⟩ := pow_eq_one_of_rf_eq_one R
  obtain ⟨y, rfl⟩ := geom_divisible T.maxSsc.1 hn x
  have he : onPoints R.r (onPoints R.f
      (geomIso A'.a y / (geomIso A.a y * atGeom P.H (onPoints T.f y)))) = 1 := by
    rw [map_div, map_mul, A'.stable, A.stable, P.changeB, complex_one,
      show atGeom P.K 1 = 1 by simp [atGeom], mul_one, div_self', map_one]
  have h := hk _ he
  rw [div_pow, div_eq_one, mul_pow] at h
  simpa only [atGeom, map_pow] using h

theorem changeC (x : Geom T.V.toGrp) : geomIso A'.c x =
    geomIso A.c x * onPoints R.v (onPoints R.r (atGeom P.K x)) := by
  obtain ⟨y, hy⟩ := (T.geometricExact (AlgebraicClosure F)).1 x
  change onPoints T.v y = x at hy
  rw [← hy, ← A'.quotient, P.changeT, map_mul, A.quotient, map_mul, map_mul,
    complex_one, one_mul]

variable (B : A.Correction) (B' : A'.Correction)

/-- Residual difference after allowing for the Galois coboundary of `Z`. -/
def residual (σ : Gal F) : overClosure T.T.toGrp ⟶ overClosure R.Ssc.toGrp :=
  B'.Z σ / B.Z σ * P.Z / conjugate σ P.Z

theorem lcResidual : IsLocallyConstant (P.residual B B') :=
  ((B'.lcZ.div B.lcZ).comp (fun f => f * P.Z)).div
    (lc_conjugate T.maxT.1 R.maxSsc.1 P.Z)

theorem applyResidual (σ : Gal F) (x : Geom T.T.toGrp) :
    atGeom (P.residual B B' σ) (σ • x) =
      atGeom (B'.Z σ) (σ • x) / atGeom (B.Z σ) (σ • x) * atGeom P.Z (σ • x) /
        (σ • atGeom P.Z x) := by
  rw [residual, atGeom_div, atGeom_mul, atGeom_div, atGeom_conjugate]

private theorem residualCenter (σ : Gal F) (x : Geom T.T.toGrp) (hx : onPoints T.v x = 1)
    (hc : IsCentralPoint (onPoints T.t x)) : atGeom (P.residual B B' σ) x = 1 := by
  have hσ : IsCentralPoint (onPoints T.t (σ⁻¹ • x)) := by
    rw [onPoints_smul]
    exact InnerFormCochain.isCentralPoint_of_commute T.coverG.isConnectedReductive
      (InnerFormCochain.commute_smul (commute_of_mem_center hc))
  have hz : atGeom (conjugate σ P.Z) x = 1 := by
    have h := atGeom_conjugate σ P.Z (σ⁻¹ • x)
    rwa [smul_inv_smul, P.center _ (by rw [onPoints_smul, hx, smul_one]) hσ, smul_one] at h
  rw [residual, atGeom_div, atGeom_mul, atGeom_div, B'.center σ x hx hc,
    B.center σ x hx hc, P.center x hx hc, hz, div_one, mul_one, div_one]

/-- Subtract the two Galois discrepancy equations after identifying their
ambient tori. -/
private theorem residualRelation (σ : Gal F) (x : Geom T.T.toGrp) :
    onPoints R.r (onPoints R.f (atGeom (P.residual B B' σ) (σ • x)) *
      (atGeom (B'.V σ) (σ • onPoints T.v x) / atGeom (B.V σ) (σ • onPoints T.v x) *
        atGeom P.K (σ • onPoints T.v x) / (σ • atGeom P.K (onPoints T.v x)))) = 1 := by
  have h := B'.actT σ x
  rw [P.changeT, smul_mul', B.actT, P.changeT, onPoints_smul] at h
  rw [P.applyResidual]
  simp only [map_mul, map_div, ← onPoints_smul, smul_mul'] at h ⊢
  apply Additive.ofMul.injective
  replace h := congrArg Additive.ofMul h
  simp only [ofMul_mul, ofMul_div, ofMul_one] at h ⊢
  convert sub_eq_zero.mpr h.symm using 1
  abel

private theorem residualKernel (σ : Gal F) (x : Geom T.T.toGrp) (hx : onPoints T.v x = 1) :
    onPoints R.r (onPoints R.f (atGeom (P.residual B B' σ) x)) = 1 := by
  have h := P.residualRelation B B' σ (σ⁻¹ • x)
  rw [smul_inv_smul, onPoints_smul, hx, smul_one, smul_one] at h
  simpa only [atGeom, map_one, smul_one, div_one, mul_one] using h

/-- The factorization written at Galois translates of source points. -/
def Factors (l : Gal F → (overClosure T.V.toGrp ⟶ overClosure R.Ssc.toGrp)) : Prop :=
  ∀ (σ : Gal F) (x : Geom T.T.toGrp),
    atGeom (l σ) (σ • onPoints T.v x) = atGeom (P.residual B B' σ) (σ • x)

theorem existsFactors : ∃ l, IsLocallyConstant l ∧ P.Factors B B' l := by
  choose l hl using fun σ => A.factor_difference (P.residual B B' σ)
    (P.residualCenter B B' σ) (P.residualKernel B B' σ)
  refine ⟨l, ?_, ?_⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [(P.lcResidual B B').eventually_eq σ] with τ ht
    apply FppfQuotientComparison.hom_ext (T.quotient.baseChange (toAlgebraicClosure F))
    rw [hl, hl]
    exact ht
  · intro σ x
    rw [← hl, WeylPoints.atGeom_comp', ← WeylPoints.onPoints_eq_atGeom, onPoints_smul]

variable {l : Gal F → (overClosure T.V.toGrp ⟶ overClosure R.Ssc.toGrp)}

private theorem formulaL (hl : P.Factors B B' l) (σ : Gal F) (x : Geom T.T.toGrp) :
    atGeom (l σ) (σ • onPoints T.v x) =
      atGeom (B'.Z σ) (σ • x) / atGeom (B.Z σ) (σ • x) * atGeom P.Z (σ • x) /
        (σ • atGeom P.Z x) := (hl σ x).trans (P.applyResidual B B' σ x)

theorem changeU (hl : P.Factors B B' l) (σ : Gal F) (x : Geom T.Tsc.toGrp) :
    atGeom (B'.Z σ) (onPoints T.r (σ • x)) =
      atGeom (B.Z σ) (onPoints T.r (σ • x)) * (σ • atGeom P.H x) / atGeom P.H (σ • x) *
        atGeom (l σ) (σ • onPoints T.v (onPoints T.r x)) := by
  rw [P.formulaL B B' hl, P.applyH, P.applyH, onPoints_smul]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  abel

theorem changeV (hl : P.Factors B B' l) (σ : Gal F) (x : Geom T.V.toGrp) :
    atGeom (B'.V σ) (σ • x) = atGeom (B.V σ) (σ • x) * (σ • atGeom P.K x) /
      atGeom P.K (σ • x) / onPoints R.f (atGeom (l σ) (σ • x)) := by
  obtain ⟨n, hn, hk⟩ := pow_eq_one_of_r_eq_one R
  obtain ⟨y, rfl⟩ := geom_divisible T.torusV hn x
  obtain ⟨z, hz⟩ := (T.geometricExact (AlgebraicClosure F)).1 y
  change onPoints T.v z = y at hz
  have h := P.residualRelation B B' σ z
  rw [← hl σ z, hz] at h
  have he : atGeom (B'.V σ) (σ • y) / (atGeom (B.V σ) (σ • y) * (σ • atGeom P.K y) /
      atGeom P.K (σ • y) / onPoints R.f (atGeom (l σ) (σ • y))) =
      onPoints R.f (atGeom (l σ) (σ • y)) * (atGeom (B'.V σ) (σ • y) / atGeom (B.V σ) (σ • y) *
        atGeom P.K (σ • y) / (σ • atGeom P.K y)) := by
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel
  rw [← he] at h
  have hh := hk _ h
  rw [div_pow, div_eq_one, div_pow, div_pow, mul_pow] at hh
  simpa only [atGeom, map_pow, smul_pow'] using hh

theorem changeW (hl : P.Factors B B' l) (σ τ : Gal F) (x : Geom T.V.toGrp) :
    atGeom (B'.W σ τ) ((σ * τ) • x) = atGeom (B.W σ τ) ((σ * τ) • x) *
      atGeom (l (σ * τ)) ((σ * τ) • x) /
        ((σ • atGeom (l τ) (τ • x)) * atGeom (l σ) (σ • τ • x)) := by
  obtain ⟨y, hy⟩ := (T.geometricExact (AlgebraicClosure F)).1 x
  change onPoints T.v y = x at hy
  rw [← hy, P.formulaL B B' hl, P.formulaL B B' hl τ, ← onPoints_smul T.v τ,
    P.formulaL B B' hl σ]
  simp only [smul_div', smul_mul', B.secondZ, B'.secondZ, ← mul_smul]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  abel

end ToralShift
end Langlands.Stabilization.TwistedElliptic.TorusResolution.Alignment
