import Langlands.Representation.Archimedean.TriangularEigenline
import Langlands.TraceFormula.ArchimedeanPolynomialTensorModels

/-! # Cyclic compact subspaces of the polynomial tensor tests -/

noncomputable section

open scoped Classical Matrix.Norms.Operator

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace Langlands.TraceFormula.ArchimedeanUnitary

open Langlands.Global

universe uF

variable (F : Type uF) [Field F] [NumberField F] (n d : ℕ)

local notation "G" => InfiniteAdelicGL F n
local notation "K" => standardInfiniteCompact F n
local notation "J" => PolynomialTensorWord F n d
local notation "E" => EuclideanSpace ℂ J
local notation "ρ" => polynomialTensorRepresentation F n d

private theorem exists_triangularEigenvector (W : Submodule ℂ E) (hW : W ≠ ⊥)
    (hstable : ∀ (g : G) x, x ∈ W → ρ g x ∈ W) :
    ∃ v ∈ W, v ≠ 0 ∧ ∀ b : G, b.val.IsUpperTriangular → ∃ c : ℂ, ρ b v = c • v := by
  let B := {b : G // b.val.IsUpperTriangular}
  let A (b : B) := polynomialTensorMatrix F n d b.val
  let σ (b : B) := ρ b.val
  have htri (b : B) {i j : J} (hij : i ≠ j) (hne : A b i j ≠ 0) :
      tensorRowSum F n i < tensorRowSum F n j :=
    polynomialTensorMatrix_rowSum_lt F n b.val b.property hij hne
  obtain ⟨v, hv, hn, he⟩ := Langlands.Archimedean.exists_commonEigenvector_of_rowOrder
    (ι := J) (B := B) (tensorRowSum F n (d := d)) A σ htri
    (fun b => polynomialTensorRepresentation_apply_coord F n d b.val) W hW
    (fun b => hstable b.val)
  exact ⟨v, hv, hn, fun b hb => he ⟨b, hb⟩⟩

/-- Every nonzero invariant tensor subspace contains a vector whose compact orbit
span is nonzero and is invariant under the full group. -/
theorem exists_compactCyclic_invariant (W : Submodule ℂ E) (hW : W ≠ ⊥)
    (hstable : ∀ (g : G) x, x ∈ W → ρ g x ∈ W) :
    ∃ v ∈ W, v ≠ 0 ∧
      let C := Submodule.span ℂ (Set.range fun k : K => ρ k.val v)
      v ∈ C ∧ C ≤ W ∧ ∀ (g : G) x, x ∈ C → ρ g x ∈ C := by
  obtain ⟨v, hv, hn, he⟩ := exists_triangularEigenvector F n d W hW hstable
  refine ⟨v, hv, hn, ?_⟩
  exact Langlands.Archimedean.compact_orbit_span_invariant ρ (standardInfiniteCompact F n)
    {b : G | b.val.IsUpperTriangular} (exists_compact_mul_upperTriangular F n) v he W hv hstable

end Langlands.TraceFormula.ArchimedeanUnitary
