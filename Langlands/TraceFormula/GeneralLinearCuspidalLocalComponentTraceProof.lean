import Langlands.TraceFormula.GeneralLinearCuspidalLocalComponentTraceStatement
import Langlands.TraceFormula.GroupSchemeCuspidalIsotypicTraceFactorizationProof
import Langlands.Automorphic.PresentedLocalComponentHilbertOccurrence

/-!
# Proof that the local trace factor of a cuspidal summand of `GL_n` is the local component

`generalLinearCuspidalLocalComponentTrace` proves
`GeneralLinearCuspidalLocalComponentTraceStatement`. For `GLₙ = GL_{r+1}`,
`groupSchemeCuspidalIsotypicTraceFactorization` gives an irreducible admissible
representation `ρ` of `GLₙ(F_v)` that occurs in the summand `P` (clause 0) and whose
character splits off the traces on `P` with a functional `C` (part 1).
`presentedLocalComponentEquivOfHilbertOccurrence` shows that the transported local component
`localRealizationPlaceRepresentation (D.localComponent v)` is equivalent to `ρ`. Admissibility
pulls back through `localGLHomeomorph` (`isAdmissible_comp_continuousMulEquiv`), and equivalent
admissible representations have equal distribution characters
(`Character.distribution_eq_of_equivariant`), so part 1 gives the target with the same `C`.

The five `local instance`s of `AddCommGroup` are those of the statement's module, for the form
spaces and the carrier of a `LocalRealization`.
-/

noncomputable section

universe u uV

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis.OperatorIdeals Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis

namespace Langlands.TraceFormula

local instance localComponentTraceProofRationalAddCommGroup (F : Type u) [Field F]
    [NumberField F] (n : ℕ) : AddCommGroup (Langlands.Automorphic.RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
local instance localComponentTraceProofContinuousAddCommGroup (F : Type u) [Field F]
    [NumberField F] (n : ℕ) :
    AddCommGroup (Langlands.Automorphic.ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance localComponentTraceProofSmoothAddCommGroup (F : Type u) [Field F]
    [NumberField F] (n : ℕ) :
    AddCommGroup (Langlands.Automorphic.FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance localComponentTraceProofFormsAddCommGroup (F : Type u) [Field F]
    [NumberField F] (n : ℕ) : AddCommGroup (Langlands.Automorphic.AutomorphicForms F n) :=
  Submodule.addCommGroup _
local instance localComponentTraceProofLocalSpaceAddCommGroup {F : Type u} [Field F]
    [NumberField F] {n : ℕ} {v : Langlands.Global.FinitePlace F} (A : LocalRealization F n v) :
    AddCommGroup A.Space :=
  Submodule.addCommGroup _

/-- **The local trace factor of a cuspidal summand of `GL_{r+1}` is the local component.**
The character of `localRealizationPlaceRepresentation (D.localComponent v)` splits off the
traces on the summand `P`, with one functional `C` for all test-function pairs. -/
theorem generalLinearCuspidalLocalComponentTrace :
    GeneralLinearCuspidalLocalComponentTraceStatement.{u, uV} := by
  intro F _ _ _ r hPD T i hi _ I _ e hc _ v _ _ _ _ μv _ ν _ hG S πc P _ hP0 hPinv hPirr
    R Φ hΦ hcl D hI hA
  have : IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1))
      (CommRingCat.of F)).X.left :=
    GroupScheme.GeneralLinear.isAffine_groupScheme (Fin (r + 1)) (CommRingCat.of F)
  have : LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1))
      (CommRingCat.of F)).X.hom :=
    have := IsConnectedReductive.smooth hG
    inferInstance
  obtain ⟨V, _, _, ρ, hρ, hρI, ⟨j₀, h₀, h₀P, h₀e⟩, -, ⟨C, hC⟩, -⟩ :=
    groupSchemeCuspidalIsotypicTraceFactorization.{u} F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)) hPD hG T i hi I e
      hc v μv ν P hP0 hPinv hPirr
  have hP : LinearMap.range Φ ≤ P := hcl ▸ Submodule.le_topologicalClosure _
  obtain ⟨b⟩ := presentedLocalComponentEquivOfHilbertOccurrence F r hPD T i hi I e hc P hPinv
    hPirr R Φ hΦ hP D v hI ρ hρ hρI j₀ h₀ h₀P h₀e
  have hρ' : IsAdmissible (localRealizationPlaceRepresentation (D.localComponent v)) :=
    isAdmissible_comp_continuousMulEquiv _ _ hA
  refine ⟨hρ', C, ?_⟩
  intro fv fw hfw hf RPf htr
  rw [Character.distribution_eq_of_equivariant μv _ hρ' ρ hρ b.toLinearEquiv
    (fun g x => Representation.IntertwiningMap.isIntertwining _ _ b.toIntertwiningMap g x)]
  exact hC fv fw hfw hf htr

end Langlands.TraceFormula
