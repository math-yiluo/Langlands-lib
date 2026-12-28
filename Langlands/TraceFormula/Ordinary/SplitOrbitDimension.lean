import Langlands.Global.AdelicExponentOrbitSpan
import Langlands.Global.AdelicPolynomialOrbitContinuation
import Langlands.Representation.Jacquet.UniformInducedNilpotence

/-! Bounds on the number of exponents and the orbit degrees from one dimension bound. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4500

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.HarishChandraSchwartz Langlands.Global.StandardParabolicFamily

namespace Langlands.TraceFormula.Ordinary

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : Langlands.Global.StandardIndex F G fam.i fam.ν)

local notation "H" => AdelicGroupPoints F G
local notation "Param" => ComplexCharacterParameter F (fam.P J)
local notation "W" => fam.splitComponentOrbitSpan J
local notation "Tₛ" => fam.splitComponentRepresentation J
local notation "A" => fam.positiveSplitComponent J

attribute [local instance] positiveSplitComponentCommGroup

/-- Bound on the dimension of the linear span of the positive split translates
of a function, including finite dimensionality. -/
def SplitOrbitBound (d : ℕ) (ψ : H → ℂ) : Prop :=
  FiniteDimensional ℂ (W ψ) ∧ Module.finrank ℂ (W ψ) ≤ d

variable {fam J}

/-- The nilpotence order on the orbit span bounds the polynomial degree of
every vector of a single exponent in that span. -/
theorem SplitOrbitBound.degree {d : ℕ} {ψ φ : H → ℂ} {lam : Param}
    (h : SplitOrbitBound fam J d ψ) (hmem : φ ∈ W ψ)
    (hφ : fam.HasUnnormalizedExponent J lam φ) : fam.HasPolynomialOrbit J lam d φ := by
  have := h.1
  have hW (a : A) (x : H → ℂ) (hx : x ∈ W ψ) : Tₛ a x ∈ W ψ :=
    fam.splitComponentOrbitSpan_le_of_mem J hx (Submodule.subset_span ⟨a, rfl⟩)
  apply fam.hasPolynomialOrbit_of_exponentDifference_pow_apply_eq_zero J hφ
  intro a
  have heq : fam.unnormalizedExponentDifference J lam a.val =
      Tₛ a - parameterPower F (fam.P J) lam a.val • 1 := by
    ext f g
    rw [fam.unnormalizedExponentDifference_apply]
    rfl
  rw [heq]
  exact pow_eq_zero_of_mem_jointGenEigenspace_of_finrank_le (Tₛ) (W ψ) hW
    (h.2.trans (Nat.le_succ d)) hmem (fam.mem_jointGenEigenspace_of_hasUnnormalizedExponent J hφ) a

/-- In a decomposition indexed by distinct normalized parameters, count only
nonzero components. The same bound controls their polynomial degrees. -/
theorem SplitOrbitBound.components {d : ℕ} {ψ : H → ℂ} (h : SplitOrbitBound fam J d ψ)
    {s : Finset Param} {c : Param → H → ℂ}
    (hsum : ψ = ∑ l ∈ s, c l) (hc : ∀ l ∈ s, fam.HasExponent J l (c l)) :
    (s.filter fun l => c l ≠ 0).card ≤ d ∧
    ∀ l ∈ s, fam.HasPolynomialOrbit J (l + halfModulusParameter F (fam.P J)) d (c l) := by
  have := h.1
  have hm (l : Param) (hl : l ∈ s) : c l ∈ W ψ := by
    rw [hsum]
    exact fam.exponentComponent_mem_splitComponentOrbitSpan J hc l hl
  have hex (l : Param) (hl : l ∈ s) := (fam.hasExponent_iff J l _).mp (hc l hl)
  refine ⟨?_, fun l hl => h.degree (hm l hl) (hex l hl)⟩
  let t := s.filter fun l => c l ≠ 0
  let v (l : t) : W ψ := ⟨c l.val, hm _ (Finset.mem_filter.mp l.property).1⟩
  let r (l : t) := l.val + halfModulusParameter F (fam.P J)
  have hi : Function.Injective r := fun _ _ he => Subtype.ext (add_right_cancel he)
  have hv : LinearIndependent ℂ v := by
    apply LinearIndependent.of_comp (W ψ).subtype
    exact ((fam.iSupIndep_unnormalizedCharacterEigenspace J).comp hi).linearIndependent _
      (fun l => fam.mem_jointGenEigenspace_of_hasUnnormalizedExponent J
        (hex l.val (Finset.mem_filter.mp l.property).1))
      (fun l => (Finset.mem_filter.mp l.property).2)
  simpa only [Fintype.card_coe] using hv.fintype_card_le_finrank.trans h.2

end Langlands.TraceFormula.Ordinary
