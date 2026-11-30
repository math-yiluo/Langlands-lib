import Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTwistedTraceStatement
import Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTensorTraceProof
import Langlands.BaseChange.PseudoCoefficient
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof

/-!
# The local trace factor at a place with one place above it (proof)

This module proves `WeilGeneralLinearCuspidalLocalTwistedTraceStatement`. When `w` is the only
place of `L` above the finite place `v` of `K`, the tensor product over the places above `v` in
`WeilGeneralLinearCuspidalLocalTensorTraceStatement` has the single factor at `w`, and
`PiTensorProduct.subsingletonEquiv w` is an equivariant linear equivalence from it onto `PiV`.
The theorem `weilGeneralLinearCuspidalLocalTensorTrace` then gives the conclusion, with the same
Haar measure, test functions and complementary functionals.
-/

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

namespace Langlands.TraceFormula

local instance rationalAddCommGroup (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
local instance continuousAddCommGroup (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
local instance smoothAddCommGroup (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
local instance formsAddCommGroup (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
local instance localSpaceAddCommGroup {F : Type u} [Field F] [NumberField F] {n : ℕ}
    {v : Langlands.Global.FinitePlace F} (A : LocalRealization F n v) : AddCommGroup A.Space :=
  Submodule.addCommGroup _

/-- For a subsingleton index type with element `j`, the tensor product of pulled-back
representations is equivalent to the pullback of its `j`-th factor, through
`PiTensorProduct.subsingletonEquiv j`. -/
private def singletonTensorRepresentationEquiv {B : Type*} [CommRing B] {J : Type*}
    [Subsingleton J] (j : J) {C : J → Type*} [∀ i, CommRing (C i)] (n : ℕ)
    (h : ∀ i, B →+* C i) {V : J → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] (ρ : ∀ i, Representation ℂ (GeneralLinear n (C i)) (V i)) :
    (tensorPullbackRepresentation n h ρ).Equiv
      ((ρ j).comp (Matrix.GeneralLinearGroup.map (h j))) :=
  Representation.Equiv.mk (PiTensorProduct.subsingletonEquiv j) fun g => by
    apply PiTensorProduct.ext
    ext t
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      tensorPullbackRepresentation, MonoidHom.comp_apply, MonoidHom.pi_apply,
      PiTensorProduct.mapMonoidHom_apply, PiTensorProduct.map_tprod,
      PiTensorProduct.subsingletonEquiv_apply_tprod]

/-- An equivalence of representations of `G` is an equivalence of their pullbacks along a
monoid homomorphism `θ : H →* G`. -/
private def compRepresentationEquiv {G H : Type*} [Monoid G] [Monoid H]
    {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]
    {ρ : Representation ℂ G V} {π : Representation ℂ G W}
    (e : ρ.Equiv π) (θ : H →* G) : Representation.Equiv (ρ.comp θ) (π.comp θ) :=
  Representation.Equiv.mk e.toLinearEquiv fun g => e.isIntertwining' (θ g)

set_option maxHeartbeats 1500000 in
set_option linter.auxLemma false in
/-- `WeilGeneralLinearCuspidalLocalTwistedTraceStatement` follows from
`WeilGeneralLinearCuspidalLocalTensorTraceStatement`: with one place `w` above `v`, the tensor
representation over the places above `v` is equivalent to `PiV`, and the equivalence carries the
admissibility, the character and, after conjugating the intertwiner, the twisted character. -/
theorem weilGeneralLinearCuspidalLocalTwistedTrace_of_tensor
    (hTensor : WeilGeneralLinearCuspidalLocalTensorTraceStatement.{u, uV}) :
    WeilGeneralLinearCuspidalLocalTwistedTraceStatement.{u, uV} := by
  classical
  unfold WeilGeneralLinearCuspidalLocalTensorTraceStatement at hTensor
  unfold WeilGeneralLinearCuspidalLocalTwistedTraceStatement
  intro K fK nfK L fL nfL algKL finKL compL σ r hPD hG T i hi indexI I finI e hc rightHaar ν hν
    S πc P hComplete hPne hPstable hPirr R Ψ hΨ hClosure v w hw μv hμv σv Θ gv D hIrr hAdm PiV
  let _ : ValuativeRel (v.adicCompletion K) := (CompletionPadic.topologicalData v).valuativeRel
  have _ : IsNonarchimedeanLocalField (v.adicCompletion K) :=
    (CompletionPadic.topologicalData v).localField
  let _ : TopologicalSpace (v.adicCompletion K ⊗[K] L) :=
    moduleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] L)
  have _ : IsModuleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] L) := ⟨rfl⟩
  have _ : IsTopologicalRing (v.adicCompletion K ⊗[K] L) :=
    IsModuleTopology.isTopologicalRing (v.adicCompletion K) _
  have _ := generalLinear_t2Space_of_finite (v.adicCompletion K) (v.adicCompletion K ⊗[K] L) (r + 1)
  have _ := generalLinear_locallyCompactSpace_of_finite (v.adicCompletion K)
    (v.adicCompletion K ⊗[K] L) (r + 1)
  have _ := generalLinear_totallyDisconnectedSpace_of_finite (v.adicCompletion K)
    (v.adicCompletion K ⊗[K] L) (r + 1)
  let _ : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L)) := borel _
  have _ : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L)) := ⟨rfl⟩
  let J := FinitePlacesAbove L v
  let V (q : J) : Type u := (D.localComponent q.1).Space
  let _ : ∀ q : J, AddCommGroup (V q) := fun q => localSpaceAddCommGroup (D.localComponent q.1)
  let _ : ∀ q : J, Module ℂ (V q) := fun q =>
    inferInstanceAs (Module ℂ (D.localComponent q.1).Space)
  let h (q : J) := (Pi.evalRingHom (fun q : J => q.1.adicCompletion L) q).comp
    (finiteTensorMap v).toRingHom
  let ρ (q : J) : Representation ℂ (GeneralLinear (r + 1) (q.1.adicCompletion L)) (V q) :=
    (D.localComponent q.1).representation
  let ρv := tensorPullbackRepresentation (r + 1) h ρ
  have _ : Subsingleton J := ⟨fun q s => (hw q).trans (hw s).symm⟩
  let E : ρv.Equiv PiV := singletonTensorRepresentationEquiv w (r + 1) h ρ
  have hLocal (q : FinitePlacesAbove L v) : (D.localComponent q.1).IsIrreducible ∧
      (D.localComponent q.1).IsAdmissible := by
    rw [hw q]
    exact ⟨hIrr, hAdm⟩
  have hF := @hTensor K fK nfK L fL nfL algKL finKL compL σ r hPD
  -- The two statements elaborate their common global and local data with separately
  -- generated auxiliary proof constants `_proof_N`. Re-assert the premise with each constant
  -- `WeilGeneralLinearCuspidalLocalTensorTraceStatement._proof_N` replaced by
  -- `WeilGeneralLinearCuspidalLocalTwistedTraceStatement._proof_N`, so that the large
  -- dependent quotient and operator types share syntax with the goal. The new type is
  -- definitionally equal to the old one by proof irrelevance, and the kernel checks this;
  -- no data are changed.
  run_tac
    Lean.Elab.Tactic.withMainContext do
      let lctx ← Lean.getLCtx
      let some h := lctx.findFromUserName? `hF | throwError "missing tensor premise"
      let t ← Lean.Meta.whnf h.type
      let t' := t.replace fun
        | .const (.str ``WeilGeneralLinearCuspidalLocalTensorTraceStatement n) ls =>
            if n.startsWith "_proof_" then
              some (.const (.str ``WeilGeneralLinearCuspidalLocalTwistedTraceStatement n) ls)
            else none
        | _ => none
      let g ← Lean.Elab.Tactic.getMainGoal
      let g' ← g.assert `hF' t' h.toExpr
      Lean.Elab.Tactic.replaceMainGoal [g']
  intro hF'
  have hTensorAt := @hF' hG T i hi indexI I finI e hc rightHaar ν hν P hComplete hPne
    hPstable hPirr R Ψ hΨ hClosure v μv hμv D hLocal
  obtain ⟨hρ, hOrd, hTw⟩ := hTensorAt
  have hπ : IsAdmissible PiV := isAdmissible_of_equiv E hρ
  have hE (g : GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L)) (x : ⨂[ℂ] q : J, V q) :
      E (ρv g x) = PiV g (E x) := LinearMap.congr_fun (E.isIntertwining' g) x
  refine ⟨hπ, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hOrd
    refine ⟨C, fun fv fw hinv hf htr => ?_⟩
    have hd := Character.distribution_eq_of_equivariant μv ρv hρ PiV hπ E.toLinearEquiv hE
    exact (hC fv fw hinv hf htr).trans (congrArg (fun d => d fv * C fw) hd)
  · intro hΘ hΘμ IΘ hStable
    obtain ⟨A, C, hC⟩ := hTw hΘ hΘμ hStable
    let A' : SigmaIntertwiner σv (r + 1) PiV :=
      E.symm.trans (A.trans (compRepresentationEquiv E (entrywiseAut σv (r + 1)).toMonoidHom))
    have hA (x : ⨂[ℂ] q : J, V q) : E (A.toLinearMap x) = A'.toLinearMap (E x) := by
      change E (A x) = E (A (E.toLinearEquiv.symm (E.toLinearEquiv x)))
      exact congrArg (fun y => E (A y)) (E.toLinearEquiv.symm_apply_apply x).symm
    refine ⟨A', C, fun fv fw hinv hf htr => ?_⟩
    have hd := twistedDistribution_eq_of_equivariant μv ρv hρ PiV hπ
      A.toLinearMap A'.toLinearMap E.toLinearEquiv hE hA
    exact (hC fv fw hinv hf htr).trans (congrArg (fun d => d fv * C fw) hd)

/-- **The local trace factor at a place with one place above it.** With `w` the only place of
`L` above `v`, the pullback `PiV` of the local component at `w` is admissible and gives the local
factor of the ordinary and twisted trace identities on the cuspidal summand. -/
theorem weilGeneralLinearCuspidalLocalTwistedTrace :
    WeilGeneralLinearCuspidalLocalTwistedTraceStatement.{u, uV} :=
  weilGeneralLinearCuspidalLocalTwistedTrace_of_tensor weilGeneralLinearCuspidalLocalTensorTrace

end Langlands.TraceFormula
