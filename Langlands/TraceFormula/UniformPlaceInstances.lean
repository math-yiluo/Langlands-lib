import Langlands.TraceFormula.GeneralLinearBaseChangeGlobalMatchingStatement

/-! # Affine, smooth and Borel structures for the uniform local general linear groups -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField Langlands.Global Langlands.GroupScheme Langlands.BaseChange
open scoped Langlands.TraceFormula.PlaceCompletion

namespace Langlands.TraceFormula

local instance uniformIsAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance uniformSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local instance uniformPlaceMeasurable (K : Type u) [Field K] [NumberField K]
    (n : ℕ) (i : Place K) : MeasurableSpace (GeneralLinear n (placeCompletion K i)) := borel _

local instance uniformPlaceBorel (K : Type u) [Field K] [NumberField K]
    (n : ℕ) (i : Place K) : BorelSpace (GeneralLinear n (placeCompletion K i)) := ⟨rfl⟩

local instance uniformWeilPlaceMeasurable (K L : Type u) [Field K] [Field L] [NumberField K]
    [Algebra K L] [FiniteDimensional K L] (n : ℕ) (i : Place K) :
    MeasurableSpace (GeneralLinear n (LocalBaseChangeAlgebra K L i)) := borel _

local instance uniformWeilPlaceBorel (K L : Type u) [Field K] [Field L] [NumberField K]
    [Algebra K L] [FiniteDimensional K L] (n : ℕ) (i : Place K) :
    BorelSpace (GeneralLinear n (LocalBaseChangeAlgebra K L i)) := ⟨rfl⟩

end Langlands.TraceFormula
