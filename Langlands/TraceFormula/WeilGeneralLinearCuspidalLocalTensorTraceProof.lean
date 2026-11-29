import Langlands.TraceFormula.GroupSchemeCuspidalIsotypicTraceFactorizationProof
import Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalOccurrence
import Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTensorProperties
import Langlands.TraceFormula.AdelicLocalTwistTransport
import Langlands.TraceFormula.LocalTraceGroupTransport
import Langlands.BaseChange.PseudoCoefficient

/-! # Identifying the local cuspidal trace factor of a Weil restriction -/

noncomputable section

universe u uV

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.HarmonicAnalysis Langlands.BaseChange
open Langlands.TraceFormula.AdelicGroupAutomorphism

namespace Langlands.TraceFormula

local instance (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance (K : Type u) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
local instance (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
attribute [local instance] weilLocalTensorTraceLocalSpaceAddCommGroup

set_option hygiene false in
local notation "GLᵣ" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)

set_option hygiene false in
local notation "Wᵣ" => weilGroup K L GLᵣ

private def transportTwistEquiv {G H U V : Type*} [Group G] [Group H]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (e : G ≃* H) (θ : G →* G) (κ : H →* H) (hθ : ∀ g, e (θ g) = κ (e g))
    (τ : Representation ℂ H U) (ρ : Representation ℂ G V) (E : U ≃ₗ[ℂ] V)
    (hE : ∀ g x, E (τ (e g) x) = ρ g (E x))
    (A : Module.End ℂ V) (hA : Function.Bijective A)
    (hAθ : ∀ g x, A (ρ g x) = ρ (θ g) (A x)) : τ.Equiv (τ.comp κ) := by
  let b := LinearEquiv.ofBijective A hA
  refine Representation.Equiv.mk ((E.trans b).trans E.symm) ?_
  intro y
  obtain ⟨g, rfl⟩ := e.surjective y
  apply LinearMap.ext
  intro x
  change E.symm (A (E (τ (e g) x))) = τ (κ (e g)) (E.symm (A (E x)))
  apply E.injective
  rw [E.apply_symm_apply, hE g x, hAθ g, ← hθ g, hE, E.apply_symm_apply]

private def diffAuxProofs (fuel : Nat) (src tgt : Lean.Expr) : List (Lean.Expr × Lean.Expr) :=
  match fuel with
  | 0 => []
  | f + 1 =>
    if src == tgt then []
    else if (match tgt.getAppFn with
        | .const (.str ``WeilGeneralLinearCuspidalLocalTensorTraceStatement n) _ =>
            n.startsWith "_proof_"
        | _ => false) then [(src, tgt)]
    else match src, tgt with
    | .app x y, .app x' y' => diffAuxProofs f x x' ++ diffAuxProofs f y y'
    | .proj _ _ x, .proj _ _ y => diffAuxProofs f x y
    | .lam _ d t _, .lam _ d' t' _ => diffAuxProofs f d d' ++ diffAuxProofs f t t'
    | .forallE _ d t _, .forallE _ d' t' _ => diffAuxProofs f d d' ++ diffAuxProofs f t t'
    | _, _ => []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
set_option linter.auxLemma false in
/-- The local twist trace factor is the actual tensor product over the places above `v`.
This reduction uses the generic isotypic factorization on the lower adelic quotient. -/
theorem weilGeneralLinearCuspidalLocalTensorTrace_of_isotypic
    (hIso : GroupSchemeCuspidalIsotypicTraceFactorizationStatement.{u}) :
    WeilGeneralLinearCuspidalLocalTensorTraceStatement.{u, uV} := by
  classical
  unfold GroupSchemeCuspidalIsotypicTraceFactorizationStatement at hIso
  unfold WeilGeneralLinearCuspidalLocalTensorTraceStatement
  intro K fK nfK L fL nfL algKL finKL compL σ r hPD hG T i hi indexI I finI e hc rightHaar ν hν
    S πc P hComplete hPne hPstable hPirr R Ψ hΨ hClosure v μv hμv σv Θ gv D hLocal ρv
  let _ : ValuativeRel (v.adicCompletion K) := (CompletionPadic.topologicalData v).valuativeRel
  have _ : IsNonarchimedeanLocalField (v.adicCompletion K) :=
    (CompletionPadic.topologicalData v).localField
  let top : TopologicalSpace (v.adicCompletion K ⊗[K] L) :=
    moduleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] L)
  have topI : IsModuleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] L) := ⟨rfl⟩
  have _ : IsTopologicalRing (v.adicCompletion K ⊗[K] L) :=
    IsModuleTopology.isTopologicalRing (v.adicCompletion K) _
  have _ := generalLinear_t2Space_of_finite (v.adicCompletion K) (v.adicCompletion K ⊗[K] L) (r + 1)
  have _ := generalLinear_locallyCompactSpace_of_finite (v.adicCompletion K)
    (v.adicCompletion K ⊗[K] L) (r + 1)
  have _ := generalLinear_totallyDisconnectedSpace_of_finite (v.adicCompletion K)
    (v.adicCompletion K ⊗[K] L) (r + 1)
  let _ : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L)) := borel _
  have _ : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L)) := ⟨rfl⟩
  let φ : PlaceGroupPoints K Wᵣ (.inr v) ≃ₜ*
      GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L) := localPointsHomeomorph K L (r + 1) (.inr v)
  have _ : LocallyCompactSpace (PlaceGroupPoints K Wᵣ (.inr v)) :=
    φ.toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  have _ : TotallyDisconnectedSpace (PlaceGroupPoints K Wᵣ (.inr v)) :=
    φ.toHomeomorph.symm.totallyDisconnectedSpace
  let μ₀ : Measure (PlaceGroupPoints K Wᵣ (.inr v)) := Measure.map φ.symm μv
  let _ : μ₀.IsHaarMeasure := φ.symm.isHaarMeasure_map μv
  have hφ : MeasurePreserving φ μ₀ μv := by
    refine ⟨φ.continuous.measurable, ?_⟩
    change Measure.map φ (Measure.map φ.symm μv) = μv
    have hmeas : Measurable (⇑φ) := φ.continuous.measurable
    have hmeas' : Measurable (⇑φ.symm) := φ.symm.continuous.measurable
    rw [Measure.map_map hmeas hmeas',
      show (φ ∘ φ.symm : _ → _) = id from funext φ.apply_symm_apply, Measure.map_id]
  let V (w : FinitePlacesAbove L v) : Type u := (D.localComponent w.1).Space
  let addV (w : FinitePlacesAbove L v) : AddCommGroup (V w) :=
    weilLocalTensorTraceLocalSpaceAddCommGroup (D.localComponent w.1)
  let modV (w : FinitePlacesAbove L v) : Module ℂ (V w) :=
    inferInstanceAs (Module ℂ (D.localComponent w.1).Space)
  let repV (w : FinitePlacesAbove L v) : Representation ℂ (GeneralLinear (r + 1) (w.1.adicCompletion L)) (V w) :=
    (D.localComponent w.1).representation
  have hMatrix := @weilLocalTensor_admissible_irreducible K L fK nfK fL nfL algKL v top topI
    V addV modV (r + 1) repV (fun w => (hLocal w).2) (fun w => (hLocal w).1)
  obtain ⟨hAdm, hIrr⟩ : Langlands.IsAdmissible ρv ∧ ρv.IsIrreducible := hMatrix
  let τ : Representation ℂ (PlaceGroupPoints K Wᵣ (.inr v))
      (⨂[ℂ] w : FinitePlacesAbove L v, (D.localComponent w.1).Space) := ρv.comp φ.toMonoidHom
  have hτ : Langlands.IsAdmissible τ := isAdmissible_comp_continuousMulEquiv ρv φ hAdm
  have hτI : τ.IsIrreducible :=
    CuspidalSupport.isIrreducible_comp_of_surjective ρv (hρ := hIrr) φ.toMonoidHom φ.surjective
  have hOcc0 := @weilCuspidalLocalTensorOccurrence K fK nfK L fL nfL algKL finKL compL r
    hPD hG T i hi indexI I finI e hc rightHaar R
  run_tac
    Lean.Elab.Tactic.withMainContext do
      let ctx ← Lean.getLCtx
      let some occ := ctx.findFromUserName? `hOcc0 | throwError "missing occurrence"
      let some s := ctx.findFromUserName? `S | throwError "missing submodule"
      let some form := ctx.findFromUserName? `Ψ | throwError "missing form map"
      let target := form.type.replace fun t => if t == s.toExpr then s.value? else none
      let occT ← Lean.Meta.whnf occ.type
      let source := occT.bindingDomain!
      let substitutions := (diffAuxProofs 100 source target).eraseDups
      let aligned := occT.replace fun t => (substitutions.find? fun (a, _) => t == a).map Prod.snd
      let g ← Lean.Elab.Tactic.getMainGoal
      let g' ← g.assert `hOccAligned aligned occ.toExpr
      Lean.Elab.Tactic.replaceMainGoal [g']
  intro hOccAligned
  have hOcc1 := hOccAligned Ψ
  have hOcc := hOcc1 hΨ P hClosure v D τ rfl
  obtain ⟨j, hj0, -, hjP, hjE⟩ := hOcc
  have hF0 := @hIso K fK nfK Wᵣ _ _ hPD hG T i hi indexI I finI e hc rightHaar
    v _ _ _ _ μ₀ _ ν hν
  run_tac
    Lean.Elab.Tactic.withMainContext do
      let ctx ← Lean.getLCtx
      let some factor := ctx.findFromUserName? `hF0 | throwError "missing factorization"
      let some s := ctx.findFromUserName? `S | throwError "missing submodule"
      let some p := ctx.findFromUserName? `P | throwError "missing summand"
      let target := p.type.replace fun t => if t == s.toExpr then s.value? else none
      let factorT ← Lean.Meta.whnf factor.type
      let source := factorT.bindingDomain!
      let substitutions := (diffAuxProofs 100 source target).eraseDups
      let aligned := factorT.replace fun t => (substitutions.find? fun (a, _) => t == a).map Prod.snd
      let g ← Lean.Elab.Tactic.getMainGoal
      let g' ← g.assert `hFAligned aligned factor.toExpr
      Lean.Elab.Tactic.replaceMainGoal [g']
  intro hFAligned
  have hF := @hFAligned P hComplete hPne hPstable hPirr
  obtain ⟨V, hVadd, hVmod, ρ, hρ, -, -, hIsotypy, hOrd, hTw⟩ := hF
  let _ := hVadd
  let _ := hVmod
  have hE0 := @hIsotypy _ _ _ τ hτ.1 hτI
  have hEJ := hE0 j
  have hEJ0 := hEJ hj0
  have hE1 := hEJ0 hjP
  obtain ⟨E, hE⟩ := hE1 hjE
  let pull (fv : SchwartzBruhat (GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L))) :=
    Hecke.TestFunction.pullback φ.toHomeomorph fv
  refine ⟨hAdm, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hOrd
    refine ⟨C, fun fv fw hinv hf htr => ?_⟩
    have h := hC (pull fv) fw hinv hf htr
    have hd := Character.distribution_eq_of_equivariant μ₀ τ hτ ρ hρ E hE
    rw [← hd, character_pullback_groupIso μ₀ μv φ hφ ρv hAdm hτ fv] at h
    exact h
  · intro hΘ hΘμ IΘ hStable
    let a := unitGaloisAut K L GLᵣ σ
    let θ := localAdelicAut K a (.inr v)
    have hθ (y : PlaceGroupPoints K Wᵣ (.inr v)) :
        φ (θ y) = entrywiseAut σv (r + 1) (φ y) := by
      change localPointsEquiv K L (r + 1) (.inr v)
        (atPlace K Wᵣ (.inr v) (Θ (ofPlace K Wᵣ (.inr v) y))) = _
      rw [localPointsEquiv_atPlace_adelicAut, atPlace_ofPlace_same]
      rfl
    obtain ⟨Av, hAv, hAvθ, C, hC⟩ := hTw Θ hΘ hΘμ θ
      (atPlace_adelicAut K a (.inr v)) (adelicAut_ofPlace K a (.inr v)) hStable
    let A : SigmaIntertwiner σv (r + 1) ρv :=
      transportTwistEquiv φ.toMulEquiv θ.toMonoidHom (entrywiseAut σv (r + 1)).toMonoidHom hθ
        ρv ρ E hE Av hAv hAvθ
    have hA (x) : E (A.toLinearMap x) = Av (E x) := by
      change E (E.symm (Av (E x))) = Av (E x)
      rw [E.apply_symm_apply]
    refine ⟨A, C, fun fv fw hinv hf htr => ?_⟩
    have h := hC (pull fv) fw hinv hf htr
    have hd := twistedDistribution_eq_of_equivariant μ₀ τ hτ ρ hρ A.toLinearMap Av E hE hA
    rw [← hd, twistedDistribution_pullback_groupIso μ₀ μv φ hφ ρv hAdm hτ A.toLinearMap fv] at h
    exact h

/-- The local ordinary and twisted trace factors of a cuspidal summand of the Weil restriction
of `GL_{r+1}` at a finite place `v` of `K` use the tensor product of its local components at all
places `w` of `L` above `v`. -/
theorem weilGeneralLinearCuspidalLocalTensorTrace :
    WeilGeneralLinearCuspidalLocalTensorTraceStatement.{u, uV} :=
  weilGeneralLinearCuspidalLocalTensorTrace_of_isotypic groupSchemeCuspidalIsotypicTraceFactorization

end Langlands.TraceFormula
