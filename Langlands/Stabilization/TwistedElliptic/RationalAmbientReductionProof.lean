import Langlands.Stabilization.TwistedElliptic.RationalAmbientReduction

/-! # Right translation in the comparison of rational prenorms -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer

universe u

namespace Enlargement

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} (D : TwistedInnerForm θ L)
  {U : Over (Spec (CommRingCat.of (AlgebraicClosure F)))}

local notation "B" => toAlgebraicClosure F
local notation "ι" => Lie.affineBaseTestIso F (AlgebraicClosure F) (GeomAdeles F)

omit [NumberField F] in
private theorem psi_div (y z : (Over.map B).obj U ⟶ G.X) :
    psi D (y * z⁻¹) = psi D y * (psi D z)⁻¹ := by
  unfold psi
  rw [map_mul, map_inv, MonObj.mul_comp, GrpObj.inv_comp, map_mul, map_inv]

private theorem psi_comp (u : U ⟶ wideTest F)
    (x : (Over.map B).obj (wideTest F) ⟶ G.X) :
    psi D ((Over.map B).map u ≫ x) = (Over.map B).map u ≫ psi D x := by
  have h : (baseChangePointsEquiv B G U).symm ((Over.map B).map u ≫ x) =
      u ≫ (baseChangePointsEquiv B G (wideTest F)).symm x := by
    apply (baseChangePointsEquiv B G U).injective
    rw [MulEquiv.apply_symm_apply, baseChangePointsEquiv_naturality, MulEquiv.apply_symm_apply]
  unfold psi
  rw [h, Category.assoc, baseChangePointsEquiv_naturality]

private theorem psi_extend (g : AdelicGroupPoints F G) :
    psi D ((ι).hom ≫ extend G g) = (ι).hom ≫ D.linearPart g := by
  unfold TwistedInnerForm.linearPart TwistedInnerForm.phiAdelic
  dsimp only
  rw [mul_inv_cancel_right]
  change _ = (ι).hom ≫ (ι).inv ≫ psi D ((ι).hom ≫ extend G g)
  rw [Iso.hom_inv_id_assoc]

/-- The local test for a translated coset is the local test for the original
coset after translating the section back by the same adelic point. -/
theorem Corresponds.rightTranslate {I : GroupScheme (Spec (CommRingCat.of F))}
    {i : I ⟶ G} {w : Geom L.group} {c c' : AdelicCoset i} {x : WidePoints P.H}
    {g : AdelicGroupPoints F G} (hx : P.Corresponds D w c x)
    (hc : c.IsTranslate g c') :
    P.Corresponds D w c' (x * wideMap P.j (D.linearPart g)) := by
  intro U u y
  let v := (Over.map B).map u ≫ (ι).hom
  let z := (v ≫ AdelicPair.scalarExtension F) ≫ g
  have hz : psi D z = v ≫ D.linearPart g := by
    change psi D (v ≫ extend G g) = _
    dsimp only [v]
    rw [Category.assoc, psi_comp, psi_extend, Category.assoc]
  have h := (hc _ (v ≫ AdelicPair.scalarExtension F) (y * z⁻¹)).symm.trans (hx U u (y * z⁻¹))
  change y * z⁻¹ * z ∈ c'.sections _ _ ↔ _ at h
  rw [inv_mul_cancel_right, psi_div, hz, MonObj.mul_comp, GrpObj.inv_comp] at h
  dsimp only
  rw [MonObj.comp_mul, mul_inv_rev]
  change _ ↔ (v ≫ P.constantPoint w) * (psi D y ≫ P.j.hom.hom) *
    ((v ≫ D.linearPart g ≫ P.j.hom.hom)⁻¹ * (v ≫ x)⁻¹) ∈ _
  simpa only [v, Category.assoc, mul_assoc] using h

end Enlargement

set_option maxHeartbeats 700000 in
theorem rationalAmbientReduction : RationalAmbientReductionStatement.{u} := by
  intro hEnl hAb hSpace hBr hClass F _ _ G hG θ L D q M p w h T R A B φ hφ g z z' hz hz'
  have hq : D.IsSpecialPoint q := by
    obtain ⟨A₀, he, hs, _⟩ := h.2.1
    exact ⟨A₀, he, hs⟩
  obtain ⟨P⟩ := ((hEnl D q hq).2 M).2 R
  obtain ⟨⟨a, _⟩, e, he, _⟩ := (hSpace hG D P hq).2 p w h.2.2.1 h.1 h.2.1
  let c := e.symm a
  have hab := hAb hG θ p h.2.2.1 T
  obtain ⟨y, hy⟩ := (hab.2.1 c).exists
  obtain ⟨c', hc'⟩ := (hab.2.2.2.1 c g).exists
  have hy' := hab.2.2.2.2 c c' g y z hc' hy hz
  have htr : P.RightTranslate D (e c) g (e c') := by
    intro x hx
    exact (he c' _).mpr (Enlargement.Corresponds.rightTranslate D ((he c x).mp hx) hc')
  have hbr := ((hBr hG D R hq).2.2 P (e c) g).2 (e c') z' htr hz'
  have cmp := hClass hG D M p w h T R A B φ hφ P
  have hmul := cmp c' (e c') _ (he c') hy'
  rw [map_mul, map_mul, cmp c (e c) y (he c) hy, hbr] at hmul
  exact mul_left_cancel hmul

end Langlands.Stabilization.TwistedElliptic
