import Langlands.BaseChange.CyclicInductionTransfer
import Langlands.Global.AdelicFunctoriality.UniquePlaceTensor
import Langlands.TraceFormula.GeneralLinearBaseChangePlaceData
import Langlands.TraceFormula.GeneralLinearOrdinaryOrbitIsolation
import Langlands.TraceFormula.GeneralLinearSimpleTraceFormulaProof

/-! # Vanishing on nonregular rational classes for cyclic induction -/

noncomputable section

universe uF uE

set_option autoImplicit false
set_option maxHeartbeats 1500000

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.BaseChange Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Global.AdelicFunctoriality Langlands.JacquetLanglands
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

attribute [local instance] generalLinearSimpleTraceIsAffine

section Restriction

variable {F : Type uF} [Field F] [NumberField F] {E : Type uE} [Field E] [NumberField E]
  [Algebra F E] {v : Langlands.Global.FinitePlace F} (w : FinitePlacesAbove E v)
  (hw : ∀ w' : FinitePlacesAbove E v, w' = w) {l m : ℕ}

/-- The basis obtained by completion when `w` is the only place above `v`. -/
def inductionBasisAtUniquePlace (b : Module.Basis (Fin l) F E) :
    Module.Basis (Fin l) (FiniteCompletion F v) (FiniteCompletion E w.1) :=
  (b.baseChange (FiniteCompletion F v)).map (uniquePlaceTensorEquiv w hw).toLinearEquiv

/-- Restricting scalars of a rational matrix commutes with completion in the completed basis. -/
theorem restrictionEmbedding_atUniquePlace (b : Module.Basis (Fin l) F E)
    (r : GeneralLinear m E) :
    restrictionEmbedding (inductionBasisAtUniquePlace w hw b) m
        (Matrix.GeneralLinearGroup.map (algebraMap E (FiniteCompletion E w.1)) r) =
      Matrix.GeneralLinearGroup.map (algebraMap F (FiniteCompletion F v))
        (restrictionEmbedding b m r) := by
  let e := uniquePlaceTensorEquiv w hw
  have he (z : E) : e (1 ⊗ₜ[F] z) = algebraMap E (FiniteCompletion E w.1) z :=
    (uniquePlaceTensorEquiv_apply w hw _).trans (finiteTensorMap_one_tmul v z w)
  apply Units.ext
  apply Matrix.ext
  intro a c
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨j, q⟩, rfl⟩ := finProdFinEquiv.surjective c
  change (restrictionEmbedding (inductionBasisAtUniquePlace w hw b) m
      (Matrix.GeneralLinearGroup.map (algebraMap E (FiniteCompletion E w.1)) r)).val
        (finProdFinEquiv (i, k)) (finProdFinEquiv (j, q)) =
    algebraMap F (FiniteCompletion F v)
      ((restrictionEmbedding b m r).val (finProdFinEquiv (i, k)) (finProdFinEquiv (j, q)))
  rw [restrictionEmbedding_finProd, restrictionEmbedding_finProd]
  simp only [Algebra.leftMulMatrix_apply, Algebra.coe_lmul_eq_mul, LinearMap.toMatrix_apply,
    LinearMap.mul_apply', inductionBasisAtUniquePlace, Module.Basis.map_repr,
    Module.Basis.map_apply, Module.Basis.baseChange_apply]
  change (b.baseChange (FiniteCompletion F v)).repr
    (e.symm (algebraMap E (FiniteCompletion E w.1) (r.val i j) * e (1 ⊗ₜ[F] b q))) k = _
  rw [← he, ← map_mul, AlgEquiv.symm_apply_apply, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]

end Restriction

set_option hygiene false in
local notation "Hₘ" => GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of E)

/-- The split-centre average of an upper test supported at a unique place on the regular
elliptic restriction locus vanishes along every norm-one conjugacy class with nonregular
rational restriction. -/
def CyclicInductionNonregularOrbitVanishingStatement : Prop :=
  ∀ (F : Type uF) [Field F] [NumberField F] (E : Type uE) [Field E] [NumberField E]
    [Algebra F E] (v : Langlands.Global.FinitePlace F) (w : FinitePlacesAbove E v)
    (hw : ∀ w' : FinitePlacesAbove E v, w' = w) (l m : ℕ) (b : Module.Basis (Fin l) F E),
    let proj := (FiniteAdelicGL.localProjection E m w.1).toMonoidHom.comp
      ((AdelicGL.finite E m).toMonoidHom.comp (GeneralLinearGroupPoints.adelicHomeomorph E m).toMonoidHom)
    ∀ (f : AdelicGroupPoints E Hₘ → ℂ),
      (∀ g, f g ≠ 0 →
        IsRegularElliptic (restrictionEmbedding (inductionBasisAtUniquePlace w hw b) m (proj g))) →
      ∀ (T : CommGroupScheme (Spec (CommRingCat.of E))) (i : T.toGrp ⟶ Hₘ),
        IsSplitTorus T.toGrp → ∀ (ν : Measure (intrinsicSubgroup E T))
        (r x : normOneSubgroup E Hₘ) (r' : GeneralLinear m E),
          GeneralLinearGroupPoints.adelicHomeomorph E m r.val = AdelicGL.rational E m r' →
          ¬ IsRegularSemisimple (restrictionEmbedding b m r') →
          (∫ a, f (positivePointMap E Hₘ T i a * (x⁻¹ * r * x).val) ∂ν) = 0

/-- Finite-place projection removes the positive-torus factor, after which restriction of
scalars takes the local conjugate to a conjugate of the completed rational restriction. -/
theorem cyclicInductionNonregularOrbitVanishing :
    CyclicInductionNonregularOrbitVanishingStatement.{uF, uE} := by
  intro F _ _ E _ _ _ v w hw l m b proj f hf T i hT ν r x r' hr hnr
  apply integral_eq_zero_of_ae
  exact ae_of_all _ fun a => by
    by_contra hne
    have h := hf _ hne
    let g : AdelicGroupPoints E Hₘ := (x⁻¹ * r * x).val
    have hp : proj (positivePointMap E Hₘ T i a * g) = proj g :=
      localProjection_finite_adelicHomeomorph_congr E m w.1 (by
        rw [map_mul, atPlace_positivePointMap_finite E T i hT, one_mul])
    change IsRegularElliptic
      (restrictionEmbedding (inductionBasisAtUniquePlace w hw b) m
        (proj (positivePointMap E Hₘ T i a * g))) at h
    rw [hp] at h
    have hc : proj r.val = Matrix.GeneralLinearGroup.map (algebraMap E (FiniteCompletion E w.1)) r' := by
      change FiniteAdelicGL.localProjection E m w.1
        (AdelicGL.finite E m (GeneralLinearGroupPoints.adelicHomeomorph E m r.val)) = _
      rw [hr, localProjection_finite_rational]
    have he := h.isRegularSemisimple
    dsimp only [g] at he
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hc,
      restrictionEmbedding_atUniquePlace] at he
    have hs := (isRegularSemisimple_conj_iff _ _).mp he
    apply hnr
    change ((restrictionEmbedding b m r').val.map (algebraMap F (FiniteCompletion F v))).charpoly.Separable at hs
    rw [Matrix.charpoly_map] at hs
    exact (Polynomial.separable_map _).mp hs

end Langlands.TraceFormula
