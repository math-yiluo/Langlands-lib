import Langlands.TraceFormula.BaseChangeLocalTensorTest
import Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalOccurrence
import Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTensorProperties

/-! # Identification of the grouped finite cuspidal representation -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.TraceFormula

universe u uV uρ

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option Elab.async false

private local instance {F : Type u} [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance {F : Type u} [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

private local instance {F : Type u} [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
private local instance {F : Type u} [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
private local instance {F : Type u} [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
private local instance {F : Type u} [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
private local instance {F : Type u} [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (StableAutomorphicFunctions F n) := Submodule.addCommGroup _
attribute [local instance] weilLocalTensorTraceLocalSpaceAddCommGroup

section Coordinates

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (r : ℕ) (v : Global.FinitePlace K)

local notation "W" =>
  weilGroup K L (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K))

/-- Read the actual Weil-restricted points in upper finite completion coordinates. -/
def finiteWeilPointCoordinates :
    PlaceGroupPoints K W (.inr v) ≃ₜ*
      ∀ w : FinitePlacesAbove L v, FiniteLocalGL L (r + 1) w.1 :=
  (localPointsHomeomorph K L (r + 1) (.inr v)).trans (finiteTensorGLCoordinates K L v (r + 1))

@[simp]
theorem finiteWeilPointCoordinates_apply (y : PlaceGroupPoints K W (.inr v))
    (w : FinitePlacesAbove L v) :
    finiteWeilPointCoordinates K L r v y w =
      Matrix.GeneralLinearGroup.map (finiteWeilCoefficient K L v w)
        (localPointsEquiv K L (r + 1) (.inr v) y) :=
  finiteWeilMatrixCoordinates_apply K L (r + 1) v _ w

/-- In the upper completion coordinates, the tensor pullback acts by the
external product of the specified factor representations. -/
theorem tensorPullbackRepresentation_eq_external
    {V : FinitePlacesAbove L v → Type uV} [∀ w, AddCommGroup (V w)] [∀ w, Module ℂ (V w)]
    (τ : ∀ w : FinitePlacesAbove L v, Representation ℂ (FiniteLocalGL L (r + 1) w.1) (V w)) :
    tensorPullbackRepresentation (r + 1) (finiteWeilCoefficient K L v) τ =
      (FiniteTensor.external τ).comp (finiteTensorGLCoordinates K L v (r + 1)).toMonoidHom := by
  ext g : 1
  change PiTensorProduct.map (fun w => τ w (Matrix.GeneralLinearGroup.map (finiteWeilCoefficient K L v w) g)) =
    PiTensorProduct.map (fun w => τ w (finiteTensorGLCoordinates K L v (r + 1) g w))
  simp only [finiteWeilMatrixCoordinates_apply]

end Coordinates

section Cuspidal

set_option hygiene false in
local notation "Wₙ" =>
  weilGroup K L (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K))

/-- If irreducible smooth local occurrences in the summand are isotypic, its
grouped factor is equivalent to the external tensor of the given presentation. -/
def WeilCuspidalGroupedFactorEquivStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [CompactSpace (AdeleQuotient L)] (r : ℕ)
    (v : Global.FinitePlace K)
    (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive Wₙ)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ Wₙ)
    (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
    [(Measure.haar : Measure (normOneSubgroup K Wₙ)).IsMulRightInvariant],
    let S := fullAEL2CuspidalSubmodule K Wₙ hPD hG T i hi I e hc
    let πc := fullAEL2CuspidalBoundedRightAction K Wₙ hPD hG T i hi I e hc
    let G := PlaceGroupPoints K Wₙ (.inr v)
    ∀ (R : CuspidalOperatorRealization L r) (Ψ : R.Space →ₗ[ℂ] S),
      (∀ f : R.Space, IsWeilFormClass K L r T i (Ψ f).val (R.realization.toContinuous f)) →
      ∀ (P : Submodule ℂ S), (LinearMap.range Ψ).topologicalClosure = P →
      ∀ (D : CuspidalSpectralPresentation.{u, uV} R),
        (∀ w : FinitePlacesAbove L v, (D.localComponent w.1).IsAdmissible) →
        (∀ w : FinitePlacesAbove L v, (D.localComponent w.1).IsIrreducible) →
        ∀ (V : Type uρ) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V),
          (∀ (V' : Type u) [AddCommGroup V'] [Module ℂ V'] (ρ' : Representation ℂ G V'),
            IsSmooth ρ' → ρ'.IsIrreducible →
            ∀ j : V' →ₗ[ℂ] S, j ≠ 0 → LinearMap.range j ≤ P →
              (∀ y x, j (ρ' y x) = πc (ofPlace K Wₙ (.inr v) y) (j x)) →
              ∃ E : V' ≃ₗ[ℂ] V, ∀ y x, E (ρ' y x) = ρ y (E x)) →
          Nonempty (Representation.Equiv
            ((FiniteTensor.external (V := fun w : FinitePlacesAbove L v => (D.localComponent w.1).Space)
              (fun w => (D.localComponent w.1).representation)).comp
              (finiteWeilPointCoordinates K L r v).toMonoidHom) ρ)

private def differingStatementProofs (fuel : Nat) (src tgt : Lean.Expr) :
    List (Lean.Expr × Lean.Expr) :=
  match fuel with
  | 0 => []
  | f + 1 =>
    if src == tgt then []
    else if (match tgt.getAppFn with
        | .const (.str ``WeilCuspidalGroupedFactorEquivStatement n) _ =>
            n.startsWith "_proof_"
        | _ => false) then [(src, tgt)]
    else match src, tgt with
    | .app x y, .app x' y' => differingStatementProofs f x x' ++ differingStatementProofs f y y'
    | .proj _ _ x, .proj _ _ y => differingStatementProofs f x y
    | .lam _ d t _, .lam _ d' t' _ => differingStatementProofs f d d' ++ differingStatementProofs f t t'
    | .forallE _ d t _, .forallE _ d' t' _ =>
      differingStatementProofs f d d' ++ differingStatementProofs f t t'
    | _, _ => []

private theorem nonempty_repEquiv_of_covariance {G U V : Type*} [Monoid G]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (a : Representation ℂ G U) (b : Representation ℂ G V)
    (h : ∃ E : U ≃ₗ[ℂ] V, ∀ y x, E (a y x) = b y (E x)) :
    Nonempty (Representation.Equiv a b) := by
  obtain ⟨E, hE⟩ := h
  exact ⟨Representation.Equiv.mk E (fun y => LinearMap.ext (hE y))⟩

private theorem groupedFactorWeilAffine {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (r : ℕ) : IsAffine (Wₙ).X.left := inferInstance

private theorem groupedFactorWeilFiniteType {K L : Type u} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (r : ℕ) : LocallyOfFiniteType (Wₙ).X.hom :=
  inferInstance

attribute [local irreducible] normOneSubgroup fullAEL2CuspidalSubmodule
  fullAEL2CuspidalBoundedRightAction Global.AdelicGroupPoints.topologicalSpace
  positiveRationalQuotientHaarMeasure AffineWeil.corepresentableBy AffineWeil.tensorFunctor

set_option allowUnsafeReducibility true in
attribute [local irreducible] AffineWeil.groupScheme

attribute [local instance] groupedFactorWeilAffine groupedFactorWeilFiniteType

set_option backward.isDefEq.respectTransparency true in
set_option linter.auxLemma false in
/-- The occurrence of the actual upper tensor supplies the equivalence by isotypy. -/
theorem weilCuspidalGroupedFactorEquiv :
    WeilCuspidalGroupedFactorEquivStatement.{u, uV, uρ} := by
  intro K fK nK L fL nL aKL fKL cL r v hPD hG T i hi indexI I finI e hc rightHaar
    S πc G R Ψ hΨ P hP D hA hI V _ _ ρ hIso
  let c := localPointsHomeomorph K L (r + 1) (.inr v)
  let π : ∀ w : FinitePlacesAbove L v,
      Representation ℂ (FiniteLocalGL L (r + 1) w.1) (D.localComponent w.1).Space :=
    fun w => (D.localComponent w.1).representation
  let τ := tensorPullbackRepresentation (r + 1) (finiteWeilCoefficient K L v) π
  let τ₀ := τ.comp c.toMonoidHom
  have hτ : IsAdmissible τ ∧ τ.IsIrreducible := by
    let top := LocalBaseChangeAlgebra.topologicalSpace K L (.inr v)
    let : TopologicalSpace (v.adicCompletion K ⊗[K] L) := top
    have topI : IsModuleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] L) :=
      LocalBaseChangeAlgebra.isModuleTopology K L (.inr v)
    let A (w : FinitePlacesAbove L v) := weilLocalTensorTraceLocalSpaceAddCommGroup (D.localComponent w.1)
    exact @weilLocalTensor_admissible_irreducible K L fK nK fL nL aKL v top topI
      _ A _ (r + 1) π hA hI
  have hτ₀A := isAdmissible_comp_continuousMulEquiv τ c hτ.1
  have hτ₀I := (isIrreducible_comp_continuousMulEquiv_iff τ c).2 hτ.2
  have hOcc₂ := @weilCuspidalLocalTensorOccurrence K fK nK L fL nL aKL fKL cL r
    hPD hG T i hi indexI I finI e hc rightHaar R
  -- Align the proof arguments in the domain of the form-class map.
  run_tac
    Lean.Elab.Tactic.withMainContext do
      let ctx ← Lean.getLCtx
      let some occ := ctx.findFromUserName? `hOcc₂ | throwError "missing occurrence"
      let some s := ctx.findFromUserName? `S | throwError "missing cuspidal submodule"
      let some form := ctx.findFromUserName? `Ψ | throwError "missing form map"
      let target := form.type.replace fun t => if t == s.toExpr then s.value? else none
      let occT ← Lean.Meta.whnf occ.type
      let substitutions := (differingStatementProofs 100 occT.bindingDomain! target).eraseDups
      let aligned := occT.replace fun t => (substitutions.find? fun (a, _) => t == a).map Prod.snd
      let g ← Lean.Elab.Tactic.getMainGoal
      let g' ← g.assert `hOccAligned aligned occ.toExpr
      Lean.Elab.Tactic.replaceMainGoal [g']
  intro hOccAligned
  have hOcc₁ := hOccAligned Ψ
  have hOcc := hOcc₁ hΨ P hP v D τ₀ rfl
  obtain ⟨j, hj⟩ := hOcc
  have hjE := hj.2.2.2
  have hE₁ := hIso _ τ₀ hτ₀A.1 hτ₀I
  have hE₂ := hE₁ j
  have hE₂' := hE₂ hj.1
  have hE₂'' := hE₂' hj.2.2.1
  -- Use the covariance type already produced by the occurrence lemma.
  run_tac
    Lean.Elab.Tactic.withMainContext do
      let ctx ← Lean.getLCtx
      let some factor := ctx.findFromUserName? `hE₂'' | throwError "missing isotypy"
      let some covariance := ctx.findFromUserName? `hjE | throwError "missing covariance"
      let .forallE n _ body bi ← Lean.Meta.whnf factor.type | throwError "missing binder"
      let g ← Lean.Elab.Tactic.getMainGoal
      let g' ← g.assert `hEAligned (.forallE n covariance.type body bi) factor.toExpr
      Lean.Elab.Tactic.replaceMainGoal [g']
  intro hEAligned
  have hEquivData := hEAligned hjE
  have he : Nonempty (Representation.Equiv τ₀ ρ) := by
    with_reducible_and_instances
      exact nonempty_repEquiv_of_covariance τ₀ ρ hEquivData
  have hτ₀ : τ₀ =
      (FiniteTensor.external π).comp (finiteWeilPointCoordinates K L r v).toMonoidHom := by
    calc
      τ.comp c.toMonoidHom =
          ((FiniteTensor.external π).comp (finiteTensorGLCoordinates K L v (r + 1)).toMonoidHom).comp
            c.toMonoidHom :=
        congrArg (fun action => MonoidHom.comp action c.toMonoidHom)
          (tensorPullbackRepresentation_eq_external K L r v π)
      _ = _ := rfl
  change Nonempty (Representation.Equiv
    ((FiniteTensor.external π).comp (finiteWeilPointCoordinates K L r v).toMonoidHom) ρ)
  exact Eq.mp (congrArg (fun action => Nonempty (Representation.Equiv action ρ)) hτ₀) he

end Cuspidal

end Langlands.TraceFormula
