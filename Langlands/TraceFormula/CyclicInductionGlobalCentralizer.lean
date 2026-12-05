import Langlands.TraceFormula.CyclicInductionAdelicEmbedding
import Langlands.TraceFormula.GeneralLinearPositiveScalars
import Langlands.TraceFormula.GeneralLinearWeilAdelicLocalizationProof
import Langlands.BaseChange.WeightedOrbitalEquiv
import Langlands.Global.AdeleGaloisAction
import Langlands.Global.AdelicWeilPointTransport

/-!
# The adelic induction map on adelic group points: centralizers, positive points, local components

Let `L/K` be an extension of number fields, `b` a `K`-basis of `L` indexed by `Fin l`, `H = GL_m`
over `L` and `G = GL_{ml}` over `K`. Through the matrix comparisons of the adelic points, the
adelic restriction `adelicRestriction K L b m` of `CyclicInductionAdelicEmbedding` gives a
continuous injective homomorphism `adelicInduction : H(𝔸_L) → G(𝔸_K)`. This file proves:

* its components at the places of `K`, read on the Weil restriction `Res_{L/K} GL_m (𝔸_K)`, are the
  local embeddings `ι_i` of `GL_m(K_i ⊗_K L)` (`localGLEquiv_atPlace_adelicInduction`);
* it maps the rational point of `r' ∈ GL_m(L)` to the rational point of `ι_b(r')`;
* for `ι_b(r')` regular semisimple, it restricts to an isomorphism of topological groups between the
  centralizers of the two rational points (`adelicInductionCentralizerEquiv`);
* for central split tori `TH` of `H` and `TG` of `G` as in the trace formula, it maps the positive
  points of `TH` to those of `TG` through an isomorphism of topological groups
  (`positivePointInductionEquiv`, `adelicInduction_positivePointMap`).

See `CyclicInductionGlobalCentralizer.md`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.BaseChange Langlands.JacquetLanglands
open Langlands.TraceFormula.AdelicGroupAutomorphism

set_option linter.unusedSectionVars false

namespace Langlands.TraceFormula

open scoped Langlands.TraceFormula.PlaceCompletion

local instance globalCentralizerIsAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance globalCentralizerSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

set_option hygiene false in
local notation "GLₘ" => GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K)
set_option hygiene false in
local notation "Wₘ" => weilGroup K L GLₘ
set_option hygiene false in
local notation "Hₘ" => GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of L)
set_option hygiene false in
local notation "Gₘₗ" => GroupScheme.GeneralLinear.groupScheme (Fin (m * l)) (CommRingCat.of K)

variable (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
  [Algebra K L] {l : ℕ} (b : Module.Basis (Fin l) K L) (m : ℕ)

/-- The adelic induction map `H(𝔸_L) → G(𝔸_K)` on adelic group points. -/
def adelicInduction : AdelicGroupPoints L Hₘ →* AdelicGroupPoints K Gₘₗ :=
  (GeneralLinearGroupPoints.adelicHomeomorph K (m * l)).symm.toMulEquiv.toMonoidHom.comp
    ((adelicRestriction K L b m).comp
      (GeneralLinearGroupPoints.adelicHomeomorph L m).toMulEquiv.toMonoidHom)

theorem adelicHomeomorph_adelicInduction (g : AdelicGroupPoints L Hₘ) :
    GeneralLinearGroupPoints.adelicHomeomorph K (m * l) (adelicInduction K L b m g) =
      adelicRestriction K L b m (GeneralLinearGroupPoints.adelicHomeomorph L m g) :=
  (GeneralLinearGroupPoints.adelicHomeomorph K (m * l)).apply_symm_apply _

theorem continuous_adelicInduction : Continuous (adelicInduction K L b m) :=
  (GeneralLinearGroupPoints.adelicHomeomorph K (m * l)).symm.continuous.comp
    ((continuous_adelicRestriction K L b m).comp
      (GeneralLinearGroupPoints.adelicHomeomorph L m).continuous)

theorem adelicInduction_injective : Function.Injective (adelicInduction K L b m) := by
  intro g h hgh
  apply (GeneralLinearGroupPoints.adelicHomeomorph L m).injective
  apply adelicRestriction_injective K L b m
  rw [← adelicHomeomorph_adelicInduction, ← adelicHomeomorph_adelicInduction, hgh]

theorem adelicInduction_rational {r : AdelicGroupPoints L Hₘ} {r' : GL (Fin m) L}
    (hr : GeneralLinearGroupPoints.adelicHomeomorph L m r = AdelicGL.rational L m r') :
    GeneralLinearGroupPoints.adelicHomeomorph K (m * l) (adelicInduction K L b m r) =
      AdelicGL.rational K (m * l) (restrictionEmbedding b m r') := by
  rw [adelicHomeomorph_adelicInduction, hr, adelicRestriction_rational]

variable [FiniteDimensional K L]

/-- The comparison `Res_{L/K} GL_m (𝔸_K) ≃ GL_m(𝔸_L)` of the trace formula statements. -/
def weilAdelicComparison : AdelicGroupPoints K Wₘ ≃ₜ* AdelicGroupPoints L Hₘ :=
  (AdelicGaloisUnit.weilAdelicEquiv K L GLₘ).trans
    (AdelicGroupPoints.adelicPointsIso L
      (GroupScheme.GeneralLinear.baseChangeIso (Fin m) (Spec.algebraMap K L)))

theorem weilAdelicComparison_apply (g : AdelicGroupPoints K Wₘ) :
    weilAdelicComparison K L m g =
      AdelicGroupPoints.map L (AffineWeil.unitBaseChange K L GLₘ) Hₘ
        (GroupScheme.GeneralLinear.baseChangeIso (Fin m) (Spec.algebraMap K L)).hom
        (AdelicGaloisUnit.weilAdelicEquiv K L GLₘ g) := rfl

/-- The component at a place `i` of `K` of the adelic induction of a point of the Weil
restriction is the local embedding `ι_i` of its local point in `GL_m(K_i ⊗_K L)`. -/
theorem localGLEquiv_atPlace_adelicInduction (g : AdelicGroupPoints K Wₘ) (i : Place K) :
    localGLEquiv K (m * l) i (atPlace K Gₘₗ i (adelicInduction K L b m (weilAdelicComparison K L m g))) =
      algebraRestrictionEmbedding
        (show Module.Basis (Fin l) (placeCompletion K i) (LocalBaseChangeAlgebra K L i) from
          b.baseChange (placeCompletion K i)) m
        (localPointsEquiv K L m i (atPlace K Wₘ i g)) := by
  rw [← map_adeleProjection_adelicHomeomorph, adelicHomeomorph_adelicInduction,
    map_adeleProjection_adelicRestriction]
  congr 1
  exact generalLinearWeilAdelicLocalization K L m g i

section Centralizer

variable {K L b m}

/-- `adelicRestrictionCentralizerEquiv` for elements equal to the two rational points. -/
def adelicRestrictionCentralizerEquiv' (r' : GL (Fin m) L)
    (hr : IsRegularSemisimple (restrictionEmbedding b m r')) (δ : GL (Fin m) (Adeles L))
    (δ' : GL (Fin (m * l)) (Adeles K)) (hδ : δ = AdelicGL.rational L m r')
    (hδ' : δ' = AdelicGL.rational K (m * l) (restrictionEmbedding b m r')) :
    twistedCentralizer (MonoidHom.id _) δ ≃ₜ* twistedCentralizer (MonoidHom.id _) δ' := by
  subst hδ hδ'
  exact adelicRestrictionCentralizerEquiv r' hr

theorem adelicRestrictionCentralizerEquiv'_apply (r' : GL (Fin m) L)
    (hr : IsRegularSemisimple (restrictionEmbedding b m r')) (δ : GL (Fin m) (Adeles L))
    (δ' : GL (Fin (m * l)) (Adeles K)) (hδ : δ = AdelicGL.rational L m r')
    (hδ' : δ' = AdelicGL.rational K (m * l) (restrictionEmbedding b m r'))
    (c : twistedCentralizer (MonoidHom.id _) δ) :
    (adelicRestrictionCentralizerEquiv' r' hr δ δ' hδ hδ' c : GL (Fin (m * l)) (Adeles K)) =
      adelicRestriction K L b m c := by
  subst hδ hδ'
  rfl

/-- For `ι_b(r')` regular semisimple, the adelic induction map restricts to an isomorphism of
topological groups between the centralizers of the rational points of `r'` and of `ι_b(r')`. -/
def adelicInductionCentralizerEquiv (r' : GL (Fin m) L)
    (hr : IsRegularSemisimple (restrictionEmbedding b m r')) (r : AdelicGroupPoints L Hₘ)
    (q : AdelicGroupPoints K Gₘₗ)
    (hr' : GeneralLinearGroupPoints.adelicHomeomorph L m r = AdelicGL.rational L m r')
    (hq : GeneralLinearGroupPoints.adelicHomeomorph K (m * l) q =
      AdelicGL.rational K (m * l) (restrictionEmbedding b m r')) :
    twistedCentralizer (MonoidHom.id _) r ≃ₜ* twistedCentralizer (MonoidHom.id _) q :=
  (WeightedOrbitalEquiv.centralizerEquiv (GeneralLinearGroupPoints.adelicHomeomorph L m) r).trans
    ((adelicRestrictionCentralizerEquiv' r' hr _ _ hr' hq).trans
      (WeightedOrbitalEquiv.centralizerEquiv
        (GeneralLinearGroupPoints.adelicHomeomorph K (m * l)) q).symm)

theorem adelicInductionCentralizerEquiv_apply (r' : GL (Fin m) L)
    (hr : IsRegularSemisimple (restrictionEmbedding b m r')) (r : AdelicGroupPoints L Hₘ)
    (q : AdelicGroupPoints K Gₘₗ)
    (hr' : GeneralLinearGroupPoints.adelicHomeomorph L m r = AdelicGL.rational L m r')
    (hq : GeneralLinearGroupPoints.adelicHomeomorph K (m * l) q =
      AdelicGL.rational K (m * l) (restrictionEmbedding b m r'))
    (c : twistedCentralizer (MonoidHom.id _) r) :
    (adelicInductionCentralizerEquiv r' hr r q hr' hq c : AdelicGroupPoints K Gₘₗ) =
      adelicInduction K L b m c := by
  apply (GeneralLinearGroupPoints.adelicHomeomorph K (m * l)).injective
  rw [adelicHomeomorph_adelicInduction]
  change GeneralLinearGroupPoints.adelicHomeomorph K (m * l)
      ((GeneralLinearGroupPoints.adelicHomeomorph K (m * l)).symm
        (adelicRestrictionCentralizerEquiv' r' hr _ _ hr' hq
          (WeightedOrbitalEquiv.centralizerEquiv
            (GeneralLinearGroupPoints.adelicHomeomorph L m) r c) : GL (Fin (m * l)) (Adeles K))) = _
  rw [ContinuousMulEquiv.apply_symm_apply, adelicRestrictionCentralizerEquiv'_apply]
  rfl

end Centralizer

section Positive

variable {K L b m}
variable (TH : CommGroupScheme (Spec (CommRingCat.of L))) (iH : TH.toGrp ⟶ Hₘ)
  (hiH : Function.Injective (characterRestrict iH)) [(characterRestrict iH).range.FiniteIndex]
  (IH : Type u) [Fintype IH] (eH : TH.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) IH)
  (hcH : IsCentral iH)
  (TG : CommGroupScheme (Spec (CommRingCat.of K))) (iG : TG.toGrp ⟶ Gₘₗ)
  (hiG : Function.Injective (characterRestrict iG)) [(characterRestrict iG).range.FiniteIndex]
  (IG : Type u) [Fintype IG] (eG : TG.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) IG)
  (hcG : IsCentral iG)

variable (b)

theorem mul_pos_of_basis (b : Module.Basis (Fin l) K L) (hm : 0 < m) : 0 < m * l :=
  Nat.mul_pos hm (Fin.pos_iff_nonempty.mpr b.index_nonempty)

/-- The isomorphism of the positive points of `TH` and `TG` that matches their scalars. -/
def positivePointInductionEquiv (hm : 0 < m) :
    intrinsicSubgroup L TH ≃ₜ* intrinsicSubgroup K TG :=
  (positiveScalarEquiv L m TH iH IH eH hiH hm hcH).trans
    (positiveScalarEquiv K (m * l) TG iG IG eG hiG (mul_pos_of_basis b hm) hcG).symm

/-- The adelic induction map sends the positive point `pH(a)` to `pG(Ψ a)`. -/
theorem adelicInduction_positivePointMap (hm : 0 < m) (a : intrinsicSubgroup L TH) :
    adelicInduction K L b m (positivePointMap L Hₘ TH iH a) =
      positivePointMap K Gₘₗ TG iG
        (positivePointInductionEquiv b TH iH hiH IH eH hcH TG iG hiG IG eG hcG hm a) := by
  apply (GeneralLinearGroupPoints.adelicHomeomorph K (m * l)).injective
  rw [adelicHomeomorph_adelicInduction,
    adelicHomeomorph_positivePointMap_eq L m TH iH IH eH hiH hm hcH,
    adelicHomeomorph_positivePointMap_eq K (m * l) TG iG IG eG hiG (mul_pos_of_basis b hm) hcG]
  simp only [positivePointInductionEquiv, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.apply_symm_apply]
  ext : 1
  rw [adelicRestriction_val]
  simp only [Matrix.GeneralLinearGroup.coe_scalar]
  rw [← AdeleGalois.adeleInclusion_positiveReal (F := K) (L := L)]
  exact adelicRestrictionMatrix_scalar K L b m _

end Positive

end Langlands.TraceFormula
