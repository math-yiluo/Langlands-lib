import Langlands.Automorphic.LocalComponentCentralCharacter
import Langlands.BaseChange.DistinguishedTensorLiftTransport
import Langlands.Global.Factors.RelativeWeilAssemblyCharacters
import Langlands.TraceFormula.CuspidalCyclicBaseChangeLiftStatement

/-! # Local comparisons for rank-one cuspidal norm pullback -/

noncomputable section

namespace Langlands.TraceFormula

open Langlands.Automorphic Langlands.BaseChange Langlands.Global
open Langlands.Global.AdelicFunctoriality
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

universe u uV uW

local instance rankOneComparisonRationalGroup (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
local instance rankOneComparisonContinuousGroup (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
local instance rankOneComparisonSmoothGroup (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
local instance rankOneComparisonFormsGroup (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
local instance rankOneComparisonLocalGroup {F : Type u} [Field F] [NumberField F]
    {n : ℕ} {v : FinitePlace F} (A : LocalRealization F n v) : AddCommGroup A.Space :=
  Submodule.addCommGroup _

/-- A pair of presented rank-one cuspidal realizations whose central characters are related by
norm pullback has equivalent components at split places and a distributional σ-lift at each
place with a single completion above it. -/
def CuspidalCyclicLiftRankOneLocalComparisonStatement : Prop :=
  ∀ (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
    (σ : L ≃ₐ[K] L) (l : ℕ), IsCyclicAlgebra σ l →
    ∀ (S : CuspidalOperatorRealization K 0) (T : CuspidalOperatorRealization L 0)
      (D : CuspidalSpectralPresentation.{u, uV} S) (P : CuspidalSpectralPresentation.{u, uW} T),
      (∀ v, (D.localComponent v).IsIrreducible ∧ (D.localComponent v).IsAdmissible) →
      (∀ w, (P.localComponent w).IsIrreducible ∧ (P.localComponent w).IsAdmissible) →
      ∀ χ : HeckeCharacter K, S.HasCentralCharacter χ →
      T.HasCentralCharacter (χ.normComp (L := L)) →
      (∀ v : FinitePlace K, IsCyclicShiftSplit K L (v.adicCompletion K) σ l →
        ∀ w : FinitePlacesAbove L v,
          Nonempty ((completionPlaceAboveRepresentation v w
            (P.localComponent w.1).representation).Equiv (D.localComponent v).representation)) ∧
      (∀ (v : FinitePlace K) (w : FinitePlacesAbove L v)
        (hw : ∀ w' : FinitePlacesAbove L v, w' = w),
        IsLiftAtDistinguishedTensor (r := 0) w hw σ l (D.localComponent v) (P.localComponent w.1))

end Langlands.TraceFormula
