import Langlands.TraceFormula.Local.ConstantTerm.Archimedean
import Langlands.Endoscopy.SimultaneousTransfer.LeviDiscriminant
import Batteries.Tactic.OpenPrivate

/-! # Moving determinants for real and complex twisted Levi spaces

Use the field-independent exact sequence and differential lemmas of
`Langlands.Endoscopy.SimultaneousTransfer.LeviDiscriminant`.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
namespace Langlands.TraceFormula.Local.ConstantTerm

open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Transfer.Archimedean
open scoped Langlands.Endoscopy.Transfer.Archimedean
universe u

namespace ArchDiscriminant

/-- Convert the two radical determinants into the positive half modulus and
one full factor of the inverse-action Jacobian. -/
private theorem factor_abs {F : Type u} [RCLike F] {U : Type u} [AddCommGroup U] [Module F U]
    [FiniteDimensional F U] (g m : F) (A A' : Module.End F U) (hinv : ∀ x, A (A' x) = x)
    (h : g = m * LinearMap.det (LinearMap.id - A) * LinearMap.det (LinearMap.id - A')) :
    Real.sqrt (absF g) = Real.sqrt (absF m) * Real.sqrt (absF (LinearMap.det A)) *
      absF (LinearMap.det (LinearMap.id - A')) := by
  have e : LinearMap.id - A = (-1 : F) • (A ∘ₗ (LinearMap.id - A')) := by
    ext x
    change x - A x = (-1 : F) • A (x - A' x)
    rw [map_sub, hinv, neg_one_smul, neg_sub]
  rw [e, LinearMap.det_smul, LinearMap.det_comp] at h
  have habs : absF g = absF m * absF (LinearMap.det A) *
      absF (LinearMap.det (LinearMap.id - A')) ^ 2 := by
    rw [h]
    simp only [absF, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, mul_pow]
    ring
  have hn (x : F) : 0 ≤ absF x := by unfold absF; positivity
  rw [habs, Real.sqrt_mul (mul_nonneg (hn _) (hn _)), Real.sqrt_mul (hn _), Real.sqrt_sq (hn _)]

open scoped PointInstances

private theorem levi_square {F : Type u} [RCLike F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] {α : G ≅ G} {β : M ≅ M} (L : ArchLevi α β)
    (y : rationalPoints M) :
    (adjointAt β y).hom ≫ (L.levi ≫ L.incl) =
      (L.levi ≫ L.incl) ≫ (adjointAt α (L.j y)).hom := by
  rw [ArchLevi.j, ArchLevi.i, rationalPoints.map_apply, adjointAt, Iso.trans_hom, Category.assoc,
    innerIso_hom_comp, ← Category.assoc, L.twist]
  simp only [adjointAt, Iso.trans_hom, innerIso_mul_hom, Category.assoc]

end ArchDiscriminant

open ArchDiscriminant
open scoped Lie.FieldLie PointInstances

open private grading_exact movingDet_factor differential_inv differential_killing
  differential_square radical_injective from Langlands.Endoscopy.SimultaneousTransfer.LeviDiscriminant

set_option maxHeartbeats 1600000 in
/-- At a point regular in the ambient twisted space the radical has no fixed tangent
vectors. Its two determinant factors compare the discriminants at compatible points. -/
theorem ArchLevi.discriminant {F : Type u} [RCLike F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    {α : G ≅ G} {β : M ≅ M} (L : ArchLevi α β) (hG : IsConnectedReductive G)
    (p : Regular β) (q : Regular α) (he : L.j p.val = q.val) :
    Function.Injective (LinearMap.id - Lie.targetMapLinear (L.action p.val).hom F :
      Module.End F (Additive (lieKernel L.U F))) ∧
    targetRoot q = targetRoot p * Real.sqrt (L.modulus p.val : ℝ) * (L.jac p.val : ℝ) := by
  let y := p.val
  have hreg : Nonempty (RegularModel α (L.j y)) := he.symm ▸ q.property
  obtain ⟨g⟩ := hreg
  let : IsAffineHom L.P.X.hom := L.rational.isAffineHom
  have hM := L.rational.isClosedSubgroup.comp L.parabolic.isClosedSubgroup
  have hU := L.unipotent.1.isClosedSubgroup.comp L.parabolic.isClosedSubgroup
  let : Mono (L.levi ≫ L.incl).hom.hom := hM.mono_overHom
  let : Mono (L.radical ≫ L.incl).hom.hom := hU.mono_overHom
  obtain ⟨ψ, _, _, hzero, hpos, _⟩ := leviCocharacterLieWeights F G L.P M L.U
    L.incl L.radical L.levi hG L.parabolic L.unipotent L.rational
  let χ := ψ ≫ L.levi ≫ L.incl
  have := Lie.hasCentralRadical_of_isConnectedReductive G hG
  obtain ⟨hj, hq, hex⟩ := grading_exact (Lie.cocharacterLieVector χ)
    (fun n => weightSpace χ (Gm.powerHom _ n)) (Lie.mem_weightSpace_powerHom_iff χ)
    (Lie.iSup_weightSpace_powerHom_eq_top χ) _ _
    (Lie.targetMapLinear_injective (L.levi ≫ L.incl) F)
    (Lie.targetMapLinear_injective (L.radical ≫ L.incl) F) hzero hpos
  have hinj := radical_injective α (L.j y) g.toSemisimpleModel g.torus (L.action y) (L.radical ≫ L.incl)
    hU L.unipotent.1.isUnipotent (L.square y)
  have hdet := movingDet_factor (adjointDifferential α (L.j y)) (adjointDifferential β y)
    (Lie.targetMapLinear (L.action y).hom F) (Lie.targetMapLinear (L.action y).inv F)
    _ _ (killingForm F (Additive (lieKernel G F))) hj hq hex
    (differential_square _ _ _ (levi_square L y)) (differential_square _ _ _ (L.square y))
    (differential_killing (adjointAt α (L.j y))) (differential_inv (L.action y)) hinj
  refine ⟨hinj, ?_⟩
  unfold targetRoot ArchLevi.modulus ArchLevi.jac
  rw [← he, Real.coe_toNNReal _ (by unfold absF; positivity),
    Real.coe_toNNReal _ (by unfold absF; positivity)]
  exact factor_abs _ _ _ _ (differential_inv (L.action y)) hdet

end Langlands.TraceFormula.Local.ConstantTerm
