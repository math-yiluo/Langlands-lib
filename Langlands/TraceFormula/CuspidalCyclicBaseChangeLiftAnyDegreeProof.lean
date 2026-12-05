import Langlands.TraceFormula.CuspidalCyclicBaseChangeLiftAnyDegreeStatement
import Langlands.TraceFormula.CuspidalCyclicBaseChangeRegularLiftAnyDegreeStatement
import Langlands.TraceFormula.CuspidalCyclicBaseChangeRegularLiftAnyDegree
import Langlands.BaseChange.RegularSigmaLiftUpgradeProof
import Langlands.BaseChange.TwistedCharacterRegularValues
import Langlands.BaseChange.TwistedCharacterLocalIntegrabilityProof
import Langlands.BaseChange.SigmaLiftCharacterIdentity.Reduction
import Langlands.BaseChange.SigmaLiftCharacterIdentity.RegularOpen
import Langlands.BaseChange.CyclicAlgebraBaseChange
import Langlands.BaseChange.CyclicGlobalizationPlaceComparison
import Langlands.BaseChange.ConcordantIntegralComparison
import Langlands.BaseChange.RegularSetOpenConull
import Langlands.BaseChange.OrdinaryWeylHaarLocalPushforwards
import Langlands.BaseChange.TwistedWeylHaarLocalPushforwards
import Langlands.Representation.CuspidalSupport.AssociationReduction

/-!
# The global cuspidal cyclic lift of any degree

This file proves `CuspidalCyclicBaseChangeLiftAnyDegreeStatement` (Arthur–Clozel 1989,
Chapter 1, §6.3; Henniart–Lemaire 2011, II.6.13) as `cuspidalCyclicBaseChangeLiftAnyDegree`.
The global input is the lift with the regular σ-lift identity,
`cuspidalCyclicBaseChangeRegularLiftAnyDegree`. At each finite place with a single place above
it, `regularSigmaLiftUpgrade`, the two Weyl integration formulas and the local integrability of
twisted characters `twistedCharacterLocalIntegrability` extend that identity to all concordant
tests. See the paired Markdown.
-/

noncomputable section

universe u uV uW

open NumberField IsDedekindDomain
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic Langlands.BaseChange
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

local instance fromRegularRationalAddCommGroup (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (Langlands.Automorphic.RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
local instance fromRegularContinuousAddCommGroup (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (Langlands.Automorphic.ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance fromRegularSmoothAddCommGroup (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (Langlands.Automorphic.FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance fromRegularFormsAddCommGroup (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (Langlands.Automorphic.AutomorphicForms F n) :=
  Submodule.addCommGroup _
local instance fromRegularLocalSpaceAddCommGroup {F : Type u} [Field F] [NumberField F]
    {n : ℕ} {v : Langlands.Global.FinitePlace F} (A : LocalRealization F n v) :
    AddCommGroup A.Space :=
  Submodule.addCommGroup _

/-- With a single place `w` of `L` above `v`, every element of `GL_n(L_w)` comes from
`GL_n(K_v ⊗_K L)`. -/
private theorem generalLinear_map_tensorPlaceAboveHom_surjective {K L : Type u} [Field K]
    [Field L] [NumberField K] [NumberField L] [Algebra K L] (n : ℕ)
    (v : Langlands.Global.FinitePlace K) (w : FinitePlacesAbove L v)
    (hw : ∀ w' : FinitePlacesAbove L v, w' = w) :
    Function.Surjective
      (Matrix.GeneralLinearGroup.map (n := Fin n) (tensorPlaceAboveHom v w)) := by
  let e := tensorUniqueCompletion v w hw
  intro g
  refine ⟨Matrix.GeneralLinearGroup.map e.symm.toRingHom g,
    Matrix.GeneralLinearGroup.ext fun i j => ?_⟩
  exact e.apply_symm_apply (g i j)

set_option maxHeartbeats 400000 in
/-- The cuspidal cyclic lift of arbitrary degree follows from the regular lift, the local
upgrade from the regular σ-lift identity to the σ-lift identity, concordant integral
comparison and twisted-character local integrability. -/
theorem cuspidalCyclicBaseChangeLiftAnyDegree_of_regularLift
    (hG : CuspidalCyclicBaseChangeRegularLiftAnyDegreeStatement.{u, uV, uW})
    (hU : RegularSigmaLiftUpgradeStatement.{u, u, u, u})
    (hInt : ConcordantIntegrableIntegralEqualityStatement.{u, u})
    (hTw : TwistedCharacterLocalIntegrabilityStatement.{u, u, u}) :
    CuspidalCyclicBaseChangeLiftAnyDegreeStatement.{u, uV, uW} := by
  intro K L _ _ _ _ _ _ _ σ l hcyc hinf r S D hS hD v₁ v₂ hne h₁ h₂ hsc₁ hsc₂
  obtain ⟨T, P, c₁, c₂, c₃, c₄, c₅, c₆⟩ :=
    hG K L σ l hcyc hinf r S D hS hD v₁ v₂ hne h₁ h₂ hsc₁ hsc₂
  refine ⟨T, P, c₁, c₂, c₃, c₄, ?_, c₆⟩
  intro v w hw
  obtain ⟨hπ, hP, A, c, hreg⟩ := c₅ v w hw
  refine ⟨hπ, hP, A, c, ?_⟩
  let : ValuativeRel (v.adicCompletion K) :=
    (CompletionPadic.topologicalData v).valuativeRel
  have : IsNonarchimedeanLocalField (v.adicCompletion K) :=
    (CompletionPadic.topologicalData v).localField
  have : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  let : TopologicalSpace (v.adicCompletion K ⊗[K] L) :=
    moduleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] L)
  have : IsModuleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] L) := ⟨rfl⟩
  have : IsTopologicalRing (v.adicCompletion K ⊗[K] L) :=
    IsModuleTopology.isTopologicalRing (v.adicCompletion K) _
  have hE : IsCyclicAlgebra
      (Algebra.TensorProduct.congr AlgEquiv.refl σ :
        (v.adicCompletion K ⊗[K] L) ≃ₐ[v.adicCompletion K] (v.adicCompletion K ⊗[K] L)) l :=
    cyclicAlgebraBaseChange K L (v.adicCompletion K) σ l hcyc
  have hirr := (CuspidalSupport.isIrreducible_comp_iff (P.localComponent w.1).representation _
    (generalLinear_map_tensorPlaceAboveHom_surjective (r + 1) v w hw)).mpr (c₆ w.1).1
  exact hU twistedCharacterRegularValues twistedCharacterRegularValues regularTransfer
    (concordantIntegralEquality_of_integrable hInt)
    (SigmaLiftCharacterIdentity.sigmaRegularOpen_of_cyclicNormLemma cyclicNormLemma) hInt
    (characterLocalIntegrability_of_twisted hTw) hTw
    (v.adicCompletion K) (v.adicCompletion K ⊗[K] L) _ l (r + 1) hE
    (D.localComponent v).representation hπ _ hP (hD v).1 hirr A c hreg

/-- The global regular lift and local integrability of twisted characters imply the
global σ-lift for all concordant tests at every finite place with a single place above it. -/
theorem cuspidalCyclicBaseChangeLiftAnyDegree_of_regularLift_of_twistedIntegrability
    (hG : CuspidalCyclicBaseChangeRegularLiftAnyDegreeStatement.{u, uV, uW})
    (hTw : TwistedCharacterLocalIntegrabilityStatement.{u, u, u}) :
    CuspidalCyclicBaseChangeLiftAnyDegreeStatement.{u, uV, uW} :=
  cuspidalCyclicBaseChangeLiftAnyDegree_of_regularLift hG regularSigmaLiftUpgrade
    (concordantIntegralComparisonReduction ordinaryWeylHaarLocalPushforwards
      twistedWeylHaarLocalPushforwards regularSemisimpleOpenConull sigmaRegularOpenConull) hTw

/-- The global regular lift implies the global σ-lift for all concordant tests at every finite
place with a single place above it. -/
theorem cuspidalCyclicBaseChangeLiftAnyDegree_of_regularLiftAnyDegree
    (hG : CuspidalCyclicBaseChangeRegularLiftAnyDegreeStatement.{u, uV, uW}) :
    CuspidalCyclicBaseChangeLiftAnyDegreeStatement.{u, uV, uW} :=
  cuspidalCyclicBaseChangeLiftAnyDegree_of_regularLift_of_twistedIntegrability hG
    twistedCharacterLocalIntegrability

/-- **The global cuspidal cyclic lift of any degree.** Let `L/K` be a cyclic extension of number
fields with generator `σ`, split with cyclic shift action at every infinite place, with compact
adele quotients, and let `S` be a cuspidal operator realization of `GL_{r+1}` over `K` with
unitary central character and a spectral presentation `D` with irreducible admissible
components at every finite place, supercuspidal at two distinct finite places that split with
cyclic shift action. Then `S` has a cuspidal lift `T` with presentation `P` over `L`: an
arithmetic weak base change with the residue-degree Satake comparison at every finite place
outside the exceptional set of `D` all of whose places above are unramified, components
isomorphic to those of `D` at every place above a finite place that splits with cyclic shift
action, the σ-lift identity `IsSigmaLift` for all concordant tests at every finite place with a
single place above it, and irreducible admissible components at every finite place. The proof
applies `cuspidalCyclicBaseChangeLiftAnyDegree_of_regularLiftAnyDegree` to
`cuspidalCyclicBaseChangeRegularLiftAnyDegree`. -/
theorem cuspidalCyclicBaseChangeLiftAnyDegree :
    CuspidalCyclicBaseChangeLiftAnyDegreeStatement.{u, uV, uW} :=
  cuspidalCyclicBaseChangeLiftAnyDegree_of_regularLiftAnyDegree
    cuspidalCyclicBaseChangeRegularLiftAnyDegree.{u, uV, uW}

end Langlands.TraceFormula
