import Langlands.TraceFormula.CyclicInductionNormOneCentralizer
import Langlands.TraceFormula.AdelicGLCharacterTwistOperator
import Langlands.TraceFormula.DivisionAlgebraRationalConjugacy
import Langlands.Automorphic.CentralCharacterDeterminantMultiplier
import Langlands.Global.Arithmetic.NormKernelFieldContainment
import Langlands.Global.PrimitiveAdelicBounded
import Langlands.BaseChange.CyclicNormDeterminant
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Rational image detection for cyclic induction

An elliptic rational class with trivial determinant twist on its norm-one
centralizer is represented by restriction of scalars.
-/

noncomputable section

universe u

open NumberField Polynomial
open scoped CategoryTheory.MonObj NNReal
open Langlands.BaseChange Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Global.AdelicGroupPoints Langlands.GroupScheme Langlands.JacquetLanglands
open Langlands.QuotientIntegration

namespace Langlands.TraceFormula

attribute [local instance] generalLinearInductionMatchingIsAffine generalLinearInductionMatchingSmooth

set_option hygiene false in
local notation "G₁" => normOneSubgroup K (GeneralLinear.groupScheme (Fin n) (CommRingCat.of K))

set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type u} [Field K] [NumberField K]

omit [NumberField K] in
private theorem exists_intertwiner_of_charpoly_eq {n : ℕ} {x y : GL (Fin n) K}
    (hy : IsRegularSemisimple y) (h : x.val.charpoly = y.val.charpoly) :
    ∃ z : GL (Fin n) K, x * z = z * y := by
  have hx : x.val.charpoly.Separable := h.symm ▸ hy
  obtain ⟨z, hz⟩ := exists_generalLinear_conj_of_charpoly_eq hx h
  exact ⟨z, eq_mul_of_inv_mul_eq (by simpa only [mul_assoc] using hz)⟩

set_option maxHeartbeats 3500000 in
private theorem onIdeleNorm_eq_one_of_centralizer
    {E : Type u} [Field E] [NumberField E] [Algebra K E] [FiniteDimensional K E]
    {n : ℕ} (c : Module.Basis (Fin n) K E) (α : Eˣ) (κ : HeckeCharacter K)
    (hκ : κ.HasFiniteOrder) (q : G₁) (q' : GL (Fin n) K)
    (hq : GeneralLinearGroupPoints.adelicHomeomorph K n q.val = AdelicGL.rational K n q')
    (hqreg : IsRegularSemisimple q') (hpoly : (Algebra.leftMulMatrix c (α : E)).charpoly = q'.val.charpoly)
    (htriv : ∀ z ∈ twistedCentralizer (MonoidHom.id G₁) q,
      κ.adelicDeterminant n (GeneralLinearGroupPoints.adelicHomeomorph K n z.val) = 1)
    (a : Ideles E) : κ.onIdeles (ideleNorm (K := K) a) = 1 := by
  classical
  let e : Fin (1 * n) ≃ Fin n := finProdFinEquiv.symm.trans (Equiv.uniqueProd (Fin n) (Fin 1))
  let ρ : AdelicGL E 1 →* AdelicGL K n :=
    (Units.map (Matrix.reindexAlgEquiv (Adeles K) (Adeles K) e).toMonoidHom).comp
      (adelicRestriction K E c 1)
  let R : GL (Fin 1) E := Matrix.GeneralLinearGroup.scalar (Fin 1) α
  let x : GL (Fin n) K :=
    Units.map (Matrix.reindexAlgEquiv K K e).toMonoidHom (restrictionEmbedding c 1 R)
  have hx : x.val = Algebra.leftMulMatrix c (α : E) := by
    ext i j
    change (restrictionEmbedding c 1 R).val (finProdFinEquiv ((default : Fin 1), i))
      (finProdFinEquiv ((default : Fin 1), j)) = _
    rw [restrictionEmbedding_finProd]
    simp [R, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  have hρR : ρ (AdelicGL.rational E 1 R) = AdelicGL.rational K n x := by
    change Units.map _ (adelicRestriction K E c 1 (AdelicGL.rational E 1 R)) = _
    rw [adelicRestriction_rational]
    rfl
  have hρdet (t : Ideles E) :
      AdelicGL.determinant K n (ρ (AdelicGL.scalar E 1 t)) = ideleNorm (K := K) t := by
    calc
      _ = AdelicGL.determinant K (1 * n) (adelicRestriction K E c 1 (AdelicGL.scalar E 1 t)) := by
        apply Units.ext
        exact Matrix.det_reindex_self e _
      _ = _ := by rw [det_adelicRestriction, AdelicGL.determinant_scalar, pow_one]
  obtain ⟨y, hy⟩ := exists_intertwiner_of_charpoly_eq (x := x) (y := q') hqreg (hx ▸ hpoly)
  let Y := AdelicGL.rational K n y
  have hconj : Y⁻¹ * ρ (AdelicGL.rational E 1 R) * Y = AdelicGL.rational K n q' := by
    have h := congrArg (AdelicGL.rational K n) hy
    simp only [map_mul] at h
    change AdelicGL.rational K n x * Y = Y * AdelicGL.rational K n q' at h
    rw [hρR, mul_assoc, h, ← mul_assoc, inv_mul_cancel, one_mul]
  have hnorm (t : Ideles E) (ht : IdeleAbsoluteValue.full E t = 1) :
      κ.onIdeles (ideleNorm (K := K) t) = 1 := by
    let W := Y⁻¹ * ρ (AdelicGL.scalar E 1 t) * Y
    have hWdet : AdelicGL.determinant K n W = ideleNorm (K := K) t := by
      dsimp only [W]
      rw [map_mul, map_mul, map_inv, hρdet]
      rw [mul_comm _ (AdelicGL.determinant K n Y), ← mul_assoc, mul_inv_cancel, one_mul]
    have hc : Commute (AdelicGL.scalar E 1 t) (AdelicGL.rational E 1 R) :=
      Matrix.GeneralLinearGroup.scalar_commute _ _
    have hWcomm : Commute W (AdelicGL.rational K n q') := by
      rw [← hconj]
      simpa only [MulAut.conj_apply, inv_inv, W] using
        (hc.map ρ).map (MulAut.conj Y⁻¹)
    let Q := GeneralLinearGroupPoints.adelicHomeomorph K n
    let z : G₁ := ⟨Q.symm W, by
      rw [GeneralLinearGroupPoints.mem_normOneSubgroup_iff_determinantNorm]
      change IdeleAbsoluteValue.full K (AdelicGL.determinant K n (Q (Q.symm W))) = 1
      rw [Q.apply_symm_apply, hWdet, full_ideleNorm, ht]⟩
    have hz : z ∈ twistedCentralizer (MonoidHom.id G₁) q := by
      rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff]
      apply Subtype.ext
      apply Q.injective
      change Q (Q.symm W * q.val) = Q (q.val * Q.symm W)
      rw [map_mul Q (Q.symm W) q.val, map_mul Q q.val (Q.symm W), Q.apply_symm_apply,
        show Q q.val = _ from hq]
      exact hWcomm.eq
    have h := htriv z hz
    change κ.onIdeles (AdelicGL.determinant K n (Q (Q.symm W))) = 1 at h
    rwa [Q.apply_symm_apply, hWdet] at h
  let t := PrimitiveAdelicHeight.scalarRoot E (IdeleAbsoluteValue.full E a)
  let s := PositiveRealIdeles.full E t
  have hsa : IdeleAbsoluteValue.full E (s⁻¹ * a) = 1 := by
    rw [map_mul, map_inv, PrimitiveAdelicHeight.absoluteValue_scalarRoot, inv_mul_cancel]
  have hs : κ.onIdeles (ideleNorm (K := K) s) = 1 := by
    change κ.onIdeles (ideleNorm (K := K) (PositiveRealIdeles.full E t)) = 1
    rw [ideleNorm_positiveRealIdeles]
    have h := finiteOrderDeterminant_adelicPositiveScalar K 1 κ hκ (t ^ Module.finrank K E)
    change κ.onIdeles (AdelicGL.determinant K 1
      (AdelicGL.scalar K 1 (PositiveRealIdeles.full K (t ^ Module.finrank K E)))) = 1 at h
    rwa [AdelicGL.determinant_scalar, pow_one] at h
  have h := hnorm (s⁻¹ * a) hsa
  rwa [map_mul, map_inv, map_mul, map_inv, hs, inv_one, one_mul] at h

set_option maxHeartbeats 3600000 in
/-- Triviality of the determinant twist on the norm-one centralizer of a rational
regular elliptic point forces its rational conjugacy class to meet the induction image. -/
theorem exists_restrictionEmbedding_intertwiner
    {L : Type u} [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    {σ : L ≃ₐ[K] L} {l : ℕ} (hσ : IsCyclicAlgebra σ l)
    (b : Module.Basis (Fin l) K L) (m : ℕ) (κ : HeckeCharacter K) (hκ : κ.HasNormKernel L)
    (q : normOneSubgroup K (GeneralLinear.groupScheme (Fin (m * l)) (CommRingCat.of K)))
    (q' : GL (Fin (m * l)) K)
    (hq : GeneralLinearGroupPoints.adelicHomeomorph K (m * l) q.val = AdelicGL.rational K (m * l) q')
    (hqell : IsRegularElliptic q')
    (htriv : ∀ z ∈ twistedCentralizer (MonoidHom.id _) q,
      κ.adelicDeterminant (m * l) (GeneralLinearGroupPoints.adelicHomeomorph K (m * l) z.val) = 1) :
    ∃ (r' : GL (Fin m) L) (y : GL (Fin (m * l)) K), restrictionEmbedding b m r' * y = y * q' := by
  classical
  let p := q'.val.charpoly
  have hp : p.Monic := Matrix.charpoly_monic _
  let : Fact (Irreducible p) := ⟨hqell.2⟩
  let E := AdjoinRoot p
  let : Field E := inferInstanceAs (Field (AdjoinRoot p))
  let B := AdjoinRoot.powerBasis hp.ne_zero
  have hd : p.natDegree = m * l := by simp [p]
  let c : Module.Basis (Fin (m * l)) K E := B.basis.reindex (finCongr hd)
  let : FiniteDimensional K E := Module.Finite.of_basis c
  let : NumberField E := NumberField.of_module_finite K E
  have hα : (B.gen : E) ≠ 0 := by
    change AdjoinRoot.root p ≠ 0
    intro h
    have he : aeval (AdjoinRoot.root p) p = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    rw [h, ← Polynomial.coeff_zero_eq_aeval_zero'] at he
    have hcoeff : p.coeff 0 = 0 :=
      (algebraMap K E).injective (he.trans (map_zero _).symm)
    have hdet := Matrix.det_eq_sign_charpoly_coeff q'.val
    change q'.val.det = _ * p.coeff 0 at hdet
    rw [hcoeff, mul_zero] at hdet
    exact q'.det_ne_zero hdet
  let α : Eˣ := Units.mk0 B.gen hα
  have hpoly : (Algebra.lmul K E (α : E)).charpoly = p := by
    rw [← LinearMap.charpoly_toMatrix (Algebra.lmul K E (α : E)) B.basis,
      ← Algebra.leftMulMatrix_apply]
    exact (charpoly_leftMulMatrix B).trans (AdjoinRoot.minpoly_powerBasis_gen_of_monic hp)
  have hN (a : IdeleClasses E) : κ (ideleClassNorm (K := K) (L := E) a) = 1 := by
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective a
    rw [AdelicFunctoriality.ideleClassNorm_mk]
    exact onIdeleNorm_eq_one_of_centralizer c α κ hκ.hasFiniteOrder q q' hq hqell.1
      ((LinearMap.charpoly_toMatrix _ c).trans hpoly) htriv t
  let : IsGalois K L := hσ.isGalois
  let : IsCyclic (L ≃ₐ[K] L) := isCyclic_of_orderOf_eq_card σ (by
    rw [IsGalois.card_aut_eq_finrank, hσ.2.1, hσ.2.2.2.1])
  obtain ⟨f⟩ := exists_algHom_of_trivial_on_norm κ hκ hN
  let : Algebra L E := f.toRingHom.toAlgebra
  let : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  let : Module.Finite L E := Module.Finite.right K L E
  have hdim := Module.finrank_mul_finrank K L E
  rw [hσ.2.1, Module.finrank_eq_card_basis c, Fintype.card_fin, Nat.mul_comm m l] at hdim
  have hm : Module.finrank L E = m := Nat.eq_of_mul_eq_mul_left hσ.pos hdim
  let cL := Module.finBasisOfFinrankEq L E hm
  let r' : GL (Fin m) L := Units.map (Algebra.leftMulMatrix cL).toMonoidHom α
  have hrpoly : (restrictionEmbedding b m r').val.charpoly = p := by
    change (Matrix.reindex finProdFinEquiv finProdFinEquiv
      (((Algebra.leftMulMatrix cL (α : E)).map (Algebra.leftMulMatrix b)).comp
        (Fin m) (Fin m) (Fin l) (Fin l) K)).charpoly = p
    rw [Matrix.charpoly_reindex, Algebra.leftMulMatrix_apply cL,
      ← LinearMap.restrictScalars_toMatrix b cL, LinearMap.charpoly_toMatrix]
    exact hpoly
  obtain ⟨y, hy⟩ := exists_intertwiner_of_charpoly_eq hqell.1 hrpoly
  exact ⟨r', y, hy⟩

end Langlands.TraceFormula
