import Langlands.TraceFormula.Local.RaoLogarithmStatement
import Langlands.GroupScheme.Reductive.CharZeroSemisimplicity.NilpotentIdeal
import Langlands.GroupScheme.Rational.SubquotientSpectralIntegrality
import Langlands.GroupScheme.Dynamic.GeneralLinearRationalPoints
import Langlands.GroupScheme.Absolute.SolvableUnipotentAdapters
import Langlands.Endoscopy.Weighted.RaoExponentialProof
import Langlands.Endoscopy.Weighted.ExponentialNaturalityProof

/-! # Logarithms from intersections with unitriangular groups -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.TraceFormula.Local
open GroupScheme GroupScheme.MatrixRepresentation Endoscopy.Weighted

universe u
namespace RaoLog
variable {k : Type u} [Field k] {J : GroupScheme (Spec (CommRingCat.of k))}
    {n : Type} [Fintype n] [DecidableEq n]

theorem conjugate_entry (ρ : MatrixRepresentation J n) (z : rationalPoints J)
    (b : Module.Basis n k (n → k)) (i j : n) :
    (((ρ.conjugate (basisCoordinatePoint b)).rationalMatrix z : Matrix n n k) - 1) i j =
      b.repr (Matrix.toLin' ((ρ.rationalMatrix z : Matrix n n k) - 1) (b j)) i := by
  have hc := (intertwines_conjugate_basisCoordinatePoint ρ b).rationalMatrix z
  have hbj : (basisCoordinateGL b : Matrix n n k) *ᵥ b j = Pi.single j 1 := by
    rw [basisCoordinateGL_mulVec, b.repr_self, Finsupp.single_eq_pi_single]
  have hc' : (basisCoordinateGL b : Matrix n n k) * ((ρ.rationalMatrix z : Matrix n n k) - 1) =
      (((ρ.conjugate (basisCoordinatePoint b)).rationalMatrix z : Matrix n n k) - 1) *
        (basisCoordinateGL b : Matrix n n k) := by
    rw [mul_sub, sub_mul, hc, one_mul, mul_one]
  rw [Matrix.toLin'_apply, ← basisCoordinateGL_mulVec, Matrix.mulVec_mulVec, hc',
    ← Matrix.mulVec_mulVec, hbj, Matrix.mulVec_single_one, Matrix.col_apply]

theorem block_form (ρ : MatrixRepresentation J n) (hρ : IsClosedSubgroup ρ)
    (z : rationalPoints J) (hz : IsNilpotent ((ρ.rationalMatrix z : Matrix n n k) - 1)) :
    ∃ (σ : MatrixRepresentation J n) (w : n → ℤ), IsClosedSubgroup σ ∧
      z ∈ ((GroupScheme.GeneralLinear.blockUnipotent n (CommRingCat.of k) w).comap σ).carrier _ := by
  let f := Matrix.toLin' ((ρ.rationalMatrix z : Matrix n n k) - 1)
  have hn : IsNilpotent f := hz.map (Matrix.toLinAlgEquiv' (R := k) (n := n))
  obtain ⟨m, hm⟩ := hn
  let F (t : ℕ) := LinearMap.range (f ^ t)
  have hF : Antitone F := by
    apply antitone_nat_of_succ_le
    intro t v hv
    obtain ⟨x, rfl⟩ := hv
    exact ⟨f x, by rw [pow_succ, Module.End.mul_apply]⟩
  have h0 : F 0 = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    exact fun x => ⟨x, by rw [pow_zero, Module.End.one_apply]⟩
  have hbot : F m = ⊥ := by simp [F, hm]
  have hstep : ∀ t, ∀ v ∈ F t, f v ∈ F (t + 1) := by
    rintro t _ ⟨x, rfl⟩
    exact ⟨x, by rw [pow_succ', Module.End.mul_apply]⟩
  obtain ⟨b, e, hb⟩ := Langlands.LinearAlgebra.exists_basis_flag F hF h0 m hbot
  let σ := ρ.conjugate (basisCoordinatePoint b)
  let w (i : n) : ℤ := e i
  refine ⟨σ, w, hρ.comp_iso _, ?_⟩
  rw [SubgroupFunctor.mem_comap]
  apply (GroupScheme.GeneralLinear.glRingEquiv_mem_blockUnipotentSubgroup_iff w
    (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv).mp
  rw [GroupScheme.GeneralLinear.glRingEquiv_eq_map]
  change σ.rationalMatrix z ∈ GroupScheme.GeneralLinear.blockUnipotentSubgroup k w
  rw [GroupScheme.GeneralLinear.mem_blockUnipotentSubgroup]
  intro i j hij
  apply sub_eq_zero.mp
  rw [← Matrix.sub_apply, conjugate_entry]
  apply Langlands.LinearAlgebra.repr_apply_eq_zero_of_flag b e F hb f 1 hstep
  have : e i ≤ e j := Int.ofNat_le.mp hij
  omega

open GroupScheme.GeneralLinear in
theorem exists_subgroup [IsAffineHom J.X.hom] [LocallyOfFiniteType J.X.hom]
    (ρ : MatrixRepresentation J n) (hρ : IsClosedSubgroup ρ)
    (z : rationalPoints J) (hz : IsNilpotent ((ρ.rationalMatrix z : Matrix n n k) - 1)) :
    ∃ (U : GroupScheme (Spec (CommRingCat.of k))) (i : U ⟶ J),
      IsClosedSubgroup i ∧ IsUnipotent U ∧ ∃ u : rationalPoints U, rationalPoints.map i u = z := by
  obtain ⟨σ, w, hσ, hmem⟩ := block_form ρ hρ z hz
  let N := Fintype.card n
  let r := (reindexIso (antitoneEnumeration w).symm (CommRingCat.of k)).hom
  let τ := σ ≫ r
  have hτ : IsClosedSubgroup τ := hσ.comp_iso _
  let e (i : Fin N) := -(i.val : ℤ)
  let H := blockUnipotentScheme (Fin N) (CommRingCat.of k) e
  let j := blockUnipotentHom (Fin N) (CommRingCat.of k) e
  have hj : IsClosedSubgroup j := isClosedSubgroup_blockUnipotentHom _ _ _
  let U := subgroupIntersection τ j
  let i : U ⟶ J := subgroupIntersectionFst τ j
  have hi : IsClosedSubgroup i := isClosedSubgroup_subgroupIntersectionFst τ hj
  have hl : IsClosedSubgroup (subgroupIntersectionSnd τ j) := by
    apply IsClosedSubgroup.of_comp hj
    rw [← subgroupIntersection_condition]
    exact hi.comp hτ
  have : IsAffineHom H.X.hom := isAffineHom_blockUnipotentScheme _ _ _
  have : LocallyOfFiniteType H.X.hom := locallyOfFiniteType_blockUnipotentScheme _ _ _
  have hU : IsUnipotent U := unipotentClosedSubgroup k H U _ hl (unitriangularUnipotent k N)
  refine ⟨U, i, hi, hU, ?_⟩
  have hrep := (isRepresentedBy_blockUnipotent (Fin N) (CommRingCat.of k) e)
    |>.comap_subgroupIntersectionFst hj τ
  change z ∈ (SubgroupFunctor.range (subgroupIntersectionFst τ j)).carrier _
  rw [hrep.2, SubgroupFunctor.mem_comap]
  rw [SubgroupFunctor.mem_comap] at hmem
  change pointsEquiv (Fin N) (CommRingCat.of k) _ (z ≫ (σ ≫ r).hom.hom) ∈
    blockUnipotentSubgroup _ e
  rw [Grp.comp_hom_hom, ← Category.assoc, pointsEquiv_reindexIso]
  exact matrixReindex_mem_unitriangular _ w _ hmem

end RaoLog

theorem raoLogarithm : RaoLogarithmStatement.{u} := by
  intro F _ _ _ _ _ J G _ _ _ j hj z hz
  have : IsClosedImmersion j.hom.hom.left := hj
  have : LocallyOfFiniteType J.X.hom := by rw [← j.hom.hom.w]; infer_instance
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement F G inferInstance inferInstance
  have hnil : IsNilpotent (((ρ.restrict j).rationalMatrix z : Matrix (Fin n) (Fin n) F) - 1) := by
    rw [rationalMatrix_restrict]
    exact hz n ρ
  obtain ⟨U, i, hi, hu, v, hv⟩ := RaoLog.exists_subgroup (ρ.restrict j) (hj.comp hρ) z hnil
  have : IsClosedImmersion i.hom.hom.left := hi
  have : IsAffineHom U.X.hom := hi.isAffineHom
  have : LocallyOfFiniteType U.X.hom := by rw [← i.hom.hom.w]; infer_instance
  obtain ⟨Y, hY⟩ := Unramified.RaoExponentialProof.exists_isLieExponential hu v
  refine ⟨Lie.targetMapLinear i F Y, hv ▸ hY.map i, ?_⟩
  intro m σ
  change IsNilpotent (σ.tangentMatrix F (Lie.targetMap i F Y.toMul))
  rw [← σ.tangentMatrix_restrict]
  exact ⟨m, tangentMatrix_pow_eq_zero_of_isUnipotent hu (σ.restrict i) F Y.toMul⟩

end Langlands.TraceFormula.Local
