import Langlands.Analysis.Local.CentralEquivariantBump
import Langlands.TraceFormula.DivisionRationalSeparation
import Langlands.Global.AdelicLocalCharacterNorm

/-! # A scalar-invariant cutoff at an auxiliary finite place -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open scoped CategoryTheory.MonObj Pointwise
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.QuotientIntegration

namespace Langlands.TraceFormula

variable (K A : Type) [Field K] [NumberField K] [DivisionRing A] [Algebra K A]
  [FiniteDimensional K A] [Algebra.IsCentral K A]

local notation "Gₐ" => FiniteAlgebraUnits.groupScheme (Module.finBasis K A)
local notation "G𝔸" => AdelicGroupPoints K Gₐ
local notation "R𝔸" => CommAlgCat.of K (Adeles K)

set_option maxHeartbeats 2000000 in
/-- The extra-place bump leaves only rational scalar units inside the
specified compact set modulo scalar ideles. -/
theorem exists_divisionScalarCutoff (v : Langlands.Global.FinitePlace K)
    {C : Set G𝔸} (hC : IsCompact C) :
    ∃ b : C(PlaceGroupPoints K Gₐ (.inr v), ℂ), b 1 = 1 ∧
      (∀ g t, b (g * algebraUnitsScalar K A (placeCompletion K (.inr v)) t) = b g) ∧
      ∀ q : RationalGroupPoints K Gₐ,
        rational K Gₐ q ∈ C * (algebraUnitsScalar K A R𝔸).range →
        b (atPlace K Gₐ (.inr v) (rational K Gₐ q)) ≠ 0 →
        ∃ t : Kˣ, q = algebraUnitsScalar K A (CommAlgCat.of K K) t := by
  let R := placeCompletion K (.inr v)
  let Z := algebraUnitsScalar K A R
  let H := Z.range
  have hH : IsClosed (H : Set (PlaceGroupPoints K Gₐ (.inr v))) :=
    (isClosedEmbedding_algebraUnitsScalar K A R).isClosed_range
  have hz (t : H) (g : PlaceGroupPoints K Gₐ (.inr v)) : Commute t.val g := by
    obtain ⟨u, hu⟩ := t.property
    rw [← hu]
    exact algebraUnitsScalar_commute K A R u g
  obtain ⟨U, hU, hU₁, hsat, hcut⟩ := exists_divisionScalarPeriodizationCutoff K A v hC
  obtain ⟨b, hb₁, hcov, _, hbs⟩ := exists_centralEquivariantBump H hH hz
    (1 : H →ₜ* ℂˣ) (IsLocallyConstant.const 1) hU hU₁
  refine ⟨b, hb₁, fun g t => ?_, fun q hq hbq => ?_⟩
  · simpa using hcov g ⟨Z t, t, rfl⟩
  · obtain ⟨g, hg, _, ⟨t, rfl⟩, he⟩ := Set.mem_mul.mp (hbs hbq)
    exact hcut q hq (he ▸ (hsat g t).mpr hg)

end Langlands.TraceFormula
