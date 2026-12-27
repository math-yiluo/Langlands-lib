import Langlands.TraceFormula.GeometricKernel.RadicalCoordinates
import Langlands.TraceFormula.GeometricKernel.GradedLaw

/-! # Dilation by a cocharacter on a dynamic unipotent subgroup -/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.RadicalCoordinates

open GroupScheme GroupScheme.RelativeRoot GroupScheme.Dynamic.GradedCoordinates
open GroupScheme.Corepresented GradedPolynomial

variable {k : Type} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  {χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G} [IsAffine G.X.left]
  [Smooth G.X.hom] [IsAffineHom G.X.hom] [CharZero k]
  (C : RadicalCoordinates χ) (A : CommAlgCat (CommRingCat.of k))

local notation "Rₖ" => CommRingCat.of k
local notation "M" => Gm (Spec Rₖ)

private theorem exists_two :
    ∃ t : GroupScheme.affinePoints (M).toGrp A, (Lie.characterValue (𝟙 M) t : A) = 2 := by
  let e := Gm.affinePointsEquiv (R := CommRingCat.of A) ((algSpec Rₖ).obj (op A)).hom
  let u := Units.map (algebraMap k A).toMonoidHom (Units.mk0 (2 : k) two_ne_zero)
  refine ⟨e.symm u, ?_⟩
  change (e (e.symm u ≫ 𝟙 _) : A) = _
  rw [Category.comp_id, MulEquiv.apply_symm_apply]
  exact map_ofNat (algebraMap k A) 2

omit [Smooth G.X.hom] [IsAffineHom G.X.hom] [CharZero k] in
private theorem onCut_dilate (u : PUnit → Aˣ)
    (hu : (splitTorus.exponentValue PUnit u
      (Multiplicative.ofAdd (idExponent (k := k))) : A) = 2)
    (v : (unipotentCut G χ).obj A) :
    C.onCut A ((radicalActionOnCut χ).act u v) = dilate C.d (C.onCut A v) := by
  funext i
  change coord (unipotentCorep G χ) _ (C.x i) =
    2 ^ C.d i * coord (unipotentCorep G χ) v (C.x i)
  rw [coord_act_of_isHomogeneous _ _ u v (C.hom i), ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val,
    hu, mul_comm]

set_option maxHeartbeats 800000 in
/-- On every test algebra a single conjugation realizes weighted dilation. -/
theorem exists_scaling :
    ∃ t : GroupScheme.affinePoints (M).toGrp A, ∀ x : Fin C.n → A,
      ((C.chart A).symm (dilate C.d x)).val =
        (t ≫ χ.hom.hom) * ((C.chart A).symm x).val * (t ≫ χ.hom.hom)⁻¹ := by
  obtain ⟨t, ht⟩ := exists_two A
  let φ := splitTorus.gmIso (Spec Rₖ)
  let e := splitTorus.algebraPointsEquiv (R := Rₖ) PUnit A
  let u := e (t ≫ φ.hom.hom.hom)
  rw [characterValue_eq_exponentValue φ] at ht
  refine ⟨t, fun x => ?_⟩
  let y := (C.chart A).symm x
  have heq : cut χ A ((C.chart A).symm (dilate C.d x)) =
      (radicalActionOnCut χ).act u (cut χ A y) := by
    apply (C.onCut A).injective
    rw [C.onCut_dilate A u ht]
    change C.chart A _ = dilate C.d (C.chart A ((C.chart A).symm x))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply modelPoint_injective G A
  have h := congrArg Subtype.val heq
  change modelPoint G A _ = (cocharModelAction G χ).act u (modelPoint G A y.val) at h
  rw [cocharModelAction, modelAction_act_modelPoint, AutomorphicAction.conjugation_act] at h
  have ht' : torusPt PUnit A u = t ≫ φ.hom.hom.hom := e.symm_apply_apply _
  rw [ht', Category.assoc t, iso_hom_inv_hom φ, Category.comp_id] at h
  exact h

/-- Multiplication transported by homogeneous coordinates. -/
def law : GradedLaw k (Fin C.n) C.d where
  mul A x y := C.chart A ((C.chart A).symm x * (C.chart A).symm y)
  natural := by
    intro A B f x y
    apply C.chart_natural
    rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, C.symm_natural, C.symm_natural]
  scale := by
    intro A x y
    obtain ⟨t, ht⟩ := C.exists_scaling A
    apply (C.chart A).symm.injective
    apply Subtype.ext
    rw [Equiv.symm_apply_apply, Subgroup.coe_mul, ht, ht, ht, Equiv.symm_apply_apply,
      Subgroup.coe_mul]
    group

variable (F : ∀ A : CommAlgCat (CommRingCat.of k), radicalPoints χ A → radicalPoints χ A)
  (hnat : ∀ {A B : CommAlgCat (CommRingCat.of k)} (f : A ⟶ B)
    (u : radicalPoints χ A) (v : radicalPoints χ B),
    v.val = G.affinePointMap f u.val → (F B v).val = G.affinePointMap f (F A u).val)
  (hconj : ∀ (A : CommAlgCat (CommRingCat.of k))
    (t : GroupScheme.affinePoints (Gm (Spec (CommRingCat.of k))).toGrp A)
    (u v : radicalPoints χ A), v.val = (t ≫ χ.hom.hom) * u.val * (t ≫ χ.hom.hom)⁻¹ →
    (F A v).val = (t ≫ χ.hom.hom) * (F A u).val * (t ≫ χ.hom.hom)⁻¹)

/-- Coordinates of a natural self-map commuting with conjugation by the cocharacter. -/
def dilationMap : DilationMap k (Fin C.n) C.d where
  op A x := C.chart A (F A ((C.chart A).symm x))
  natural := by
    intro A B f x
    exact C.chart_natural f _ _ (hnat f _ _ (C.symm_natural f x))
  scale := by
    intro A x
    obtain ⟨t, ht⟩ := C.exists_scaling A
    apply (C.chart A).symm.injective
    apply Subtype.ext
    rw [Equiv.symm_apply_apply, ht, Equiv.symm_apply_apply]
    exact hconj A t _ _ (ht x)

open MeasureTheory MeasureTheory.Measure Langlands.Global

section Adelic

variable [NumberField k]

local notation "Bₖ" => CommAlgCat.of Rₖ (Adeles k)
local notation "U" => radicalPoints χ Bₖ

private local instance : TopologicalSpace (G.affinePoints Bₖ) :=
  G.affinePointsTopologicalSpace Bₖ

include hnat hconj in
set_option maxHeartbeats 800000 in
/-- A natural self-map commuting with the cocharacter, surjective on rational points,
preserves every Haar measure on the adelic radical. -/
theorem measurePreserving [MeasurableSpace U] [BorelSpace U]
    (hs : Function.Surjective (F (CommAlgCat.of Rₖ k))) (ν : Measure U) [ν.IsHaarMeasure] :
    MeasurePreserving (F Bₖ) ν ν := by
  let C := Classical.choice (nonempty χ (inferInstance : Smooth G.X.hom))
  let Φ := C.homeomorph Bₖ
  let : LocallyCompactSpace (Adeles k) := adeles_locallyCompactSpace k
  let : LocallyCompactSpace U := Φ.isOpenEmbedding.locallyCompactSpace
  let : IsTopologicalGroup (G.affinePoints Bₖ) := G.affinePointsIsTopologicalGroup Bₖ
  have hmul : ∀ g h, Φ (g * h) = C.law.mul Bₖ (Φ g) (Φ h) := by
    intro g h
    change C.chart Bₖ (g * h) = C.chart Bₖ ((C.chart Bₖ).symm (C.chart Bₖ g) *
      (C.chart Bₖ).symm (C.chart Bₖ h))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  refine C.law.measurePreserving C.pos Φ hmul (C.dilationMap F hnat hconj) ?_ (F Bₖ) ?_ ν
  · let e := C.chart (CommAlgCat.of Rₖ k)
    exact e.surjective.comp (hs.comp e.symm.surjective)
  · intro x
    change C.chart Bₖ (F Bₖ x) = C.chart Bₖ (F Bₖ ((C.chart Bₖ).symm (C.chart Bₖ x)))
    rw [Equiv.symm_apply_apply]

end Adelic

end Langlands.TraceFormula.GeometricKernel.RadicalCoordinates
