import Langlands.TraceFormula.Ordinary.OutsideIntertwining

/-! Transport of adjoint weights and central twists by an ambient matrix algebra equivalence. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Classical
open scoped CategoryTheory.MonObj Matrix.Norms.Operator
open Langlands.Global Langlands.Stabilization.Global Langlands.Endoscopy.Data
open Langlands.Endoscopy.Parameter Langlands.Stabilization.Local.WeightedCharacters

namespace Langlands.TraceFormula.Ordinary.OutsideRatios

namespace Adjoint
variable {W : Type*} [Group W] {R S : TwistedMatrixLGroup W}

/-- An ambient algebra equivalence transporting the dual group, fixed centre and weight. -/
structure WeightEquiv (A : AdjointTest R) (B : AdjointTest S) where
  matrix : Mat R.n ≃ₐ[ℂ] Mat S.n
  ambient : ∀ g : ComplexGL R.n, Units.mapEquiv matrix.toMulEquiv g ∈ B.G ↔ g ∈ A.G
  center : twistFixed R ≃* twistFixed S
  fixed_apply : ∀ z, Units.mapEquiv matrix.toMulEquiv z.val = (center z).val
  weight : ∀ z, B.α (center z) = A.α z

variable {n m : ℕ}

theorem map_ad (e : Mat n ≃ₐ[ℂ] Mat m) (g : ComplexGL n) (X : Mat n) :
    e (matrixAd g X) = matrixAd (Units.mapEquiv e.toMulEquiv g) (e X) := by
  change e (g.val * (X * g⁻¹.val)) = e g.val * (e X * e g⁻¹.val)
  rw [map_mul, map_mul]

theorem map_lie (e : Mat n ≃ₐ[ℂ] Mat m) {G : Subgroup (ComplexGL n)} {H : Subgroup (ComplexGL m)}
    (h : ∀ g ∈ G, Units.mapEquiv e.toMulEquiv g ∈ H) {X : Mat n} (hx : X ∈ matrixLie G) :
    e X ∈ matrixLie H := by
  obtain ⟨c, hc, h0, hd⟩ := hx
  refine ⟨fun t => Units.mapEquiv e.toMulEquiv (c t), fun t => h _ (hc t),
    by simp only [h0, map_one], ?_⟩
  exact e.toLinearEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd

namespace WeightEquiv
variable {A : AdjointTest R} {B : AdjointTest S} (e : WeightEquiv A B)

def symm : WeightEquiv B A where
  matrix := e.matrix.symm
  ambient g := by
    rw [← e.ambient]
    change Units.mapEquiv e.matrix.toMulEquiv ((Units.mapEquiv e.matrix.toMulEquiv).symm g) ∈ B.G ↔ _
    rw [MulEquiv.apply_symm_apply]
  center := e.center.symm
  fixed_apply z := by
    apply (Units.mapEquiv e.matrix.toMulEquiv).injective
    exact ((Units.mapEquiv e.matrix.toMulEquiv).apply_symm_apply z.val).trans
      (by rw [e.fixed_apply, MulEquiv.apply_symm_apply])
  weight z := by rw [← e.weight, MulEquiv.apply_symm_apply]

theorem maps {X : Mat R.n} (hX : X ∈ A.space) : e.matrix X ∈ B.space := by
  refine ⟨map_lie e.matrix (fun g hg => (e.ambient g).mpr hg) hX.1,
    (Submodule.mem_iInf _).mpr fun z => Module.End.mem_eigenspace_iff.mpr ?_⟩
  obtain ⟨z, rfl⟩ := e.center.surjective z
  have hx : matrixAd z.val X = (A.α z : ℂ) • X :=
    Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hX.2 z)
  rw [← e.fixed_apply, ← map_ad, hx, e.weight, map_smul]

/-- Restriction to the two Lie algebra weight spaces. -/
def onSpace : A.space ≃ₗ[ℂ] B.space where
  toLinearMap := e.matrix.toLinearMap.restrict (fun _ => e.maps)
  invFun Y := ⟨e.matrix.symm Y.val, e.symm.maps Y.property⟩
  left_inv X := Subtype.ext (e.matrix.symm_apply_apply X.val)
  right_inv Y := Subtype.ext (e.matrix.apply_symm_apply Y.val)

theorem central_action (z : twistFixed R) (X : A.space) :
    matrixAd z.val X.val = (A.α z : ℂ) • X.val :=
  Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp X.property.2 z)

theorem intertwines {g : ComplexGL R.n} {g' : ComplexGL S.n} {w : W}
    (hg : (g, w) ∈ R.group) (hg' : (g', w) ∈ S.group)
    (z : twistFixed R) (z' : twistFixed S)
    (he : Units.mapEquiv e.matrix.toMulEquiv (g * z.val) = g' * z'.val) (X : A.space) :
    e.onSpace ((A.α z : ℂ) • Adjoint.action A g hg X) =
      (B.α z' : ℂ) • Adjoint.action B g' hg' (e.onSpace X) := by
  apply Subtype.ext
  have hc := map_ad e.matrix (g * z.val) X.val
  rw [he, ad_mul, ad_mul, central_action z X] at hc
  have hb : matrixAd z'.val (e.matrix X.val) = (B.α z' : ℂ) • e.matrix X.val :=
    central_action z' (e.onSpace X)
  rw [hb, (matrixAd g).map_smul, (matrixAd g').map_smul] at hc
  exact hc

end WeightEquiv
end Adjoint

namespace Satake

variable {F : Type} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} {U : HeckeSpectrum F G} {W : HeckeSpectrum F H}
  {V : Finset (FinitePlace F)} {p : U.Family V} {q : W.Family V}

theorem intertwines_of_weightEquiv {D : Weight U} {D' : Weight W} {t s : ℝ} {v : Outside V}
    {g : FrobeniusLift (U.L v.val).toMatrixLGroup} {g' : FrobeniusLift (W.L v.val).toMatrixLGroup}
    (hg : Quotient.mk _ g = p.value v.val v.property)
    (hg' : Quotient.mk _ g' = q.value v.val v.property)
    (e : Adjoint.WeightEquiv (D.test v.val (fun hb => v.property (p.good hb)))
      (D'.test v.val (fun hb => v.property (q.good hb))))
    (z : twistFixed (U.L v.val)) (z' : twistFixed (W.L v.val))
    (hz : ((D.test v.val (fun hb => v.property (p.good hb))).α z : ℂ) =
      (block D p v.val).argument 0 t)
    (hz' : ((D'.test v.val (fun hb => v.property (q.good hb))).α z' : ℂ) =
      (block D' q v.val).argument 0 s)
    (he : Units.mapEquiv e.matrix.toMulEquiv (g.val * z.val) = g'.val * z'.val) :
    Intertwines D D' p q t s v := by
  refine ⟨g, g', hg, hg', e.onSpace, fun X => ?_⟩
  simp only [twistedRoot, LinearMap.smul_apply, ← hz, ← hz']
  exact e.intertwines g.property.1 g'.property.1 z z' he X

end Satake
end Langlands.TraceFormula.Ordinary.OutsideRatios
