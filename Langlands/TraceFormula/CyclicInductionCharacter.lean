import Langlands.TraceFormula.CyclicInductionGlobalCentralizer
import Langlands.TraceFormula.GeneralLinearInductionGlobalMatchingStatement
import Langlands.TraceFormula.AdelicOrbitalSplit
import Langlands.Global.NumberFieldAdeleTensorNorm
import Langlands.Global.Arithmetic.ClassFieldProof
import Langlands.Global.FiniteAdelicGL.OpenSubgroupInduction
import Langlands.Global.GeneralLinearLocalInclusionComparison
import Langlands.Automorphic.LocalDeterminantCharacter

/-!
# The determinant character for cyclic automorphic induction

The block determinant of adelic restriction of scalars is the idele norm of the determinant.
Consequently the determinant twist associated to a Hecke character with norm kernel is trivial
on the image of adelic induction and on rational matrices. Its finite components are the local
Hecke characters composed with the local determinants. The open kernel of the Hecke character
also contains the determinant of the integral adelic group with identity components at a
suitable finite set of places.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.BaseChange

namespace Langlands.TraceFormula

open scoped Langlands.TraceFormula.PlaceCompletion

attribute [local instance] generalLinearInductionMatchingIsAffine generalLinearInductionMatchingSmooth

set_option linter.unusedSectionVars false
set_option maxRecDepth 4000

private theorem det_algebraRestrictionMatrixAlgHom {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] {l n : ℕ} (b : Module.Basis (Fin l) A B) (X : Matrix (Fin n) (Fin n) B) :
    (algebraRestrictionMatrixAlgHom b n X).det = Algebra.norm A X.det := by
  change (Matrix.reindex finProdFinEquiv finProdFinEquiv
    ((X.map (Algebra.leftMulMatrix b)).comp (Fin n) (Fin n) (Fin l) (Fin l) A)).det = _
  rw [Matrix.det_reindex_self]
  exact (Matrix.det_det X (Algebra.leftMulMatrix b).toRingHom).symm.trans
    (Algebra.norm_eq_matrix_det b X.det).symm

variable {K : Type u} [Field K] [NumberField K] {L : Type u} [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] {l : ℕ} (b : Module.Basis (Fin l) K L) {m : ℕ}

/-- The determinant of the adelic restriction is the idele norm of the original determinant. -/
theorem det_adelicRestriction (x : AdelicGL L m) :
    AdelicGL.determinant K (m * l) (adelicRestriction K L b m x) =
      AdelicFunctoriality.ideleNorm (K := K) (AdelicGL.determinant L m x) := by
  apply Units.ext
  change (adelicRestrictionMatrix K L b m x.val).det =
    AdelicFunctoriality.adeleNorm (K := K) x.val.det
  rw [adelicRestrictionMatrix, det_algebraRestrictionMatrixAlgHom]
  have hdet := ((adeleTensorSwap K L).toRingHom.map_det x.val).symm
  change (x.val.map (adeleTensorSwap K L)).det = adeleTensorSwap K L x.val.det at hdet
  rw [hdet]
  let z := (numberFieldAdeleTensorEquiv K L).symm x.val.det
  change numberFieldAdeleTensorNorm K L z = _
  rw [numberFieldAdeleTensorNorm_eq, show numberFieldAdeleTensorEquiv K L z = x.val.det from
    (numberFieldAdeleTensorEquiv K L).apply_symm_apply _]

set_option hygiene false in
local notation "Hₘ" => GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of L)
set_option hygiene false in
local notation "Gₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

variable {n : ℕ} (κ : HeckeCharacter K) (ω : AdelicGroupPoints K Gₙ →* Circle)
  (hω : ∀ g, (ω g : ℂ) = (κ.adelicDeterminant n
    (GeneralLinearGroupPoints.adelicHomeomorph K n g) : ℂ))

include hω in
/-- The determinant twist is trivial on a rational point. -/
theorem inductionCharacter_rational {a : AdelicGroupPoints K Gₙ} {a' : RationalGL K n}
    (ha : GeneralLinearGroupPoints.adelicHomeomorph K n a = AdelicGL.rational K n a') :
    ω a = 1 := by
  apply Subtype.ext
  rw [hω, ha, κ.adelicDeterminant_rational]
  rfl

/-- The determinant twist associated to the norm kernel kills every induced element. -/
theorem inductionCharacter_adelicInduction (hκ : κ.HasNormKernel L)
    (ω : AdelicGroupPoints K (GroupScheme.GeneralLinear.groupScheme (Fin (m * l)) (CommRingCat.of K)) →* Circle)
    (hω : ∀ g, (ω g : ℂ) = (κ.adelicDeterminant (m * l)
      (GeneralLinearGroupPoints.adelicHomeomorph K (m * l) g) : ℂ))
    (a : AdelicGroupPoints L Hₘ) : ω (adelicInduction K L b m a) = 1 := by
  apply Subtype.ext
  rw [hω, adelicHomeomorph_adelicInduction]
  let x := GeneralLinearGroupPoints.adelicHomeomorph L m a
  change (κ.onIdeles (AdelicGL.determinant K (m * l) (adelicRestriction K L b m x)) : ℂ) = 1
  rw [det_adelicRestriction]
  exact congrArg Units.val (hκ.isTrivialOnNorm (ideleClassMap L (AdelicGL.determinant L m x)))

include hω in
/-- The finite-place component of the determinant twist. -/
theorem inductionCharacter_ofPlace (v : FinitePlace K) (a : PlaceGroupPoints K Gₙ (.inr v)) :
    (ω (ofPlace K Gₙ (.inr v) a) : ℂ) =
      (κ.finiteComponent v (Matrix.GeneralLinearGroup.det (localGLHomeomorph K n (.inr v) a)) : ℂ) := by
  rw [hω]
  have he := GeneralLinearGroupPoints.adelicHomeomorph_ofPlace K n v a
  rw [he]
  exact congrArg Units.val (κ.finiteLocalDeterminant_eq_finiteComponent_det n v
    (localGLHomeomorph K n (.inr v) a))

set_option maxHeartbeats 1500000 in
include hω in
/-- The determinant twist is trivial on the integral group away from sufficiently many places. -/
theorem inductionCharacter_exists_awayUnit (hκ : κ.HasFiniteOrder) :
    ∃ C : Finset (Place K), ∀ (T : Finset (Place K)), C ⊆ T →
      (∀ w : InfinitePlace K, Sum.inl w ∈ T) →
      ∀ a ∈ awayUnitSubgroup (T := T) (glIntegralFamily K n), ω (a : AdelicGroupPoints K Gₙ) = 1 := by
  classical
  let d := (ideleClassMap K).comp ((AdelicGL.determinant K n).comp (AdelicGL.ofFinite K n))
  let U : OpenSubgroup (FiniteAdelicGL K n) :=
    ⟨κ.toMonoidHom.ker.comap d.toMonoidHom, (isOpen_ker_of_hasFiniteOrder κ hκ).preimage d.continuous⟩
  obtain ⟨B, hB⟩ := FiniteAdelicGL.exists_finset_forall_mem U
  let j : FinitePlace K ↪ Place K := ⟨Sum.inr, Sum.inr_injective⟩
  refine ⟨B.map j, fun T hT hinf a ha => ?_⟩
  let g := GeneralLinearGroupPoints.adelicHomeomorph K n (a : AdelicGroupPoints K Gₙ)
  have hproj (v : FinitePlace K) : FiniteAdelicGL.localProjection K n v (AdelicGL.finite K n g) =
      localGLHomeomorph K n (.inr v) (atPlace K Gₙ (.inr v) (a : AdelicGroupPoints K Gₙ)) :=
    map_adeleProjection_adelicHomeomorph K n (.inr v) _
  have hf : AdelicGL.finite K n g ∈ U := by
    apply hB
    · intro v hv
      rw [hproj, a.property (.inr v) (hT (Finset.mem_map.mpr ⟨v, hv, rfl⟩)), map_one]
      rfl
    · intro v
      rw [hproj]
      by_cases hv : (Sum.inr v : Place K) ∈ T
      · rw [a.property (.inr v) hv, map_one]
        exact (FiniteAdelicGL.localIntegral K n v).one_mem
      · exact ha (.inr v) hv
  have hI : AdelicGL.infinite K n g = 1 := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    funext w
    have hl := map_adeleProjection_adelicHomeomorph K n (.inl w) (a : AdelicGroupPoints K Gₙ)
    rw [a.property (.inl w) (hinf w), map_one] at hl
    have h := congrArg (fun z : GL (Fin n) (placeCompletion K (.inl w)) => z.val i j) hl
    change (g.val i j).1 w = (1 : Matrix (Fin n) (Fin n) w.Completion) i j at h
    change (g.val i j).1 w = ((1 : Matrix (Fin n) (Fin n) (NumberField.InfiniteAdeleRing K)) i j) w
    rw [h]
    by_cases hij : i = j <;> simp only [Matrix.one_apply, hij, ite_true, ite_false] <;> rfl
  have hg : AdelicGL.ofFinite K n (AdelicGL.finite K n g) = g := by
    apply AdelicGL.ext_infinite_finite
    · rw [AdelicGL.infinite_ofFinite, hI]
    · rw [AdelicGL.finite_ofFinite]
  have h : κ.adelicDeterminant n g = 1 := by
    rw [← hg]
    exact hf
  apply Subtype.ext
  rw [hω, h]
  rfl

end Langlands.TraceFormula
