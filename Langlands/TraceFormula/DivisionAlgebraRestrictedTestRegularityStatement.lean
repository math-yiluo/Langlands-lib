import Langlands.TraceFormula.DivisionAlgebraProductTraceComparisonStatement

/-!
# Regularity of restricted product tests on the units of a finite-dimensional algebra

A restricted product, in the sense of `IsAdelicInfiniteFactorization`, of a smooth compactly
supported archimedean kernel read in a matrix chart of the algebra at infinity, of locally
constant compactly supported functions at finitely many finite places, and of the indicator
functions of a uniformly integral family of compact open subgroups at the other finite places
is a smooth compactly supported function on the adelic points of the unit group.
See `DivisionAlgebraRestrictedTestRegularityStatement.md`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme

namespace Langlands.TraceFormula

set_option hygiene false in
/-- The unit group scheme of `A`, for the bound variables `E` and `A`. -/
local notation "Gₐ" => FiniteAlgebraUnits.groupScheme (Module.finBasis E A)

/-- Let `A` be a finite-dimensional algebra over a number field `E` with a matrix chart
`sInf` of `E_∞ ⊗ A`, and let `U'` be a uniformly integral family of subgroups of the local
points of the unit group `G'` of `A`, compact and open at the finite places, such that every
adelic point lies in `U'` at almost all finite places. Let `f'` be the restricted product of a
smooth compactly supported kernel on `GL_n(E_∞)` read through `sInf`, of locally constant
compactly supported functions at the places of a finite set `S`, and of the indicator
functions of `U'` outside `S`. Then `f'` is an adelic test function on `G'(𝔸_E)`. -/
def DivisionAlgebraRestrictedTestRegularityStatement : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (A : Type) [Ring A] [Algebra E A]
    [FiniteDimensional E A] (n : ℕ)
    (sInf : InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
      Matrix (Fin n) (Fin n) (InfiniteAdeleRing E))
    (U' : ∀ i : Place E, Subgroup (PlaceGroupPoints E Gₐ i)),
    IsUniformlyIntegral E Gₐ U' →
    (∀ x : AdelicGroupPoints E Gₐ,
      ∀ᶠ p : Langlands.Global.FinitePlace E in Filter.cofinite,
        atPlace E Gₐ (.inr p) x ∈ U' (.inr p)) →
    (∀ p : Langlands.Global.FinitePlace E,
      IsOpen (U' (.inr p) : Set (PlaceGroupPoints E Gₐ (.inr p))) ∧
        IsCompact (U' (.inr p) : Set (PlaceGroupPoints E Gₐ (.inr p)))) →
    ∀ (S : Finset (Langlands.Global.FinitePlace E))
      (fInf : ArchimedeanGL.SmoothCompactKernel E n)
      (φ' : ∀ p : Langlands.Global.FinitePlace E, PlaceGroupPoints E Gₐ (.inr p) → ℂ),
      (∀ p ∈ S, IsLocallyConstant (φ' p) ∧ HasCompactSupport (φ' p)) →
    ∀ f' : AdelicGroupPoints E Gₐ → ℂ,
      IsAdelicInfiniteFactorization E Gₐ S
        (fun x => fInf.1.1
          (Units.mapEquiv sInf.toRingEquiv.toMulEquiv (finiteAlgebraInfiniteUnitEquiv E A x)))
        φ' (fun p => U' (.inr p)) f' →
      IsAdelicTestFunction E Gₐ f'

end Langlands.TraceFormula
