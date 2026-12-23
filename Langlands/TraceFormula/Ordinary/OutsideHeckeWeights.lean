import Langlands.TraceFormula.Ordinary.OutsideQuotient
import Langlands.TraceFormula.Ordinary.OutsideHeckeOrder

/-! # Adjoint weights with Hecke character factors -/

noncomputable section
set_option autoImplicit false
open Classical CategoryTheory AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.CompletionPadic Langlands.Global.HeckeFunctionalEquation
open Langlands.LocalFactor Langlands.LocalFactor.PadicAbelian
open Langlands.Stabilization.Global Langlands.Stabilization.Local.WeightedCharacters

namespace Langlands.TraceFormula.Ordinary.OutsideRatios

variable {K : Type} [Field K] [NumberField K]

namespace Hecke
variable {I : Type*} [Fintype I] (χ : I → HeckeCharacter K) (k : ℝ) (hk : k ≠ 0)
  (V : Finset (FinitePlace K))

/-- A product of Tate denominators at a single place. -/
def productBlock (v : FinitePlace K) : EulerBlock where
  q := Ideal.absNorm v.asIdeal
  hq := by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  scale := k
  hs := hk
  poly := ∏ i, (block (χ i) k hk v).poly
  h0 := by simp [eval_prod, EulerBlock.h0]

def familyL : PartialL := PartialL.product k hk fun i => partialL (χ i) k hk V

theorem familyL_order : (familyL χ k hk V).FiniteOrder :=
  PartialL.finiteOrder_product k hk fun i => finiteOrder (χ i) k hk V

theorem familyL_product : HasEulerProduct (V : Set (FinitePlace K))ᶜ (productBlock χ k hk)
    (familyL χ k hk V).value :=
  HasEulerProduct.product k hk (fun i => product (χ i) k hk V)
    (fun _ _ _ => rfl) (fun _ _ => rfl)

end Hecke

namespace Satake
variable {G : GroupScheme (Spec (CommRingCat.of K))}
  {U : HeckeSpectrum K G} {V : Finset (FinitePlace K)}
  {J : Type*} {S : Finset J} {D : S → Weight U} {p : U.Family V}

/-- A local polynomial identity with fixed global characters on both sides.
Empty families and repetitions of characters are allowed. -/
def HeckeFactorization (A : Weight U) (p : U.Family V) : Prop :=
  ∃ (n m : ℕ) (χ : Fin n → HeckeCharacter K) (ξ : Fin m → HeckeCharacter K),
    ∀ v, ∀ hv : v ∉ V,
      (∏ i, (Hecke.block (χ i) A.scale A.nonzero v).poly) =
        polynomial (A.test v (fun hb => hv (p.good hb))) (p.value v hv) *
          ∏ j, (Hecke.block (ξ j) A.scale A.nonzero v).poly

theorem HeckeFactorization.hasL {A : Weight U} (h : HeckeFactorization A p) :
    ∃ L : PartialL, HasL A p L ∧ L.FiniteOrder := by
  obtain ⟨_, _, χ, ξ, he⟩ := h
  refine ⟨_, ⟨rfl, ?_⟩, (Hecke.familyL_order χ A.scale A.nonzero V).quotient
    (Hecke.familyL_order ξ A.scale A.nonzero V)⟩
  refine HasEulerProduct.quotient (Hecke.familyL_product χ A.scale A.nonzero V)
    (Hecke.familyL_product ξ A.scale A.nonzero V) (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro v hv
  rw [block_poly A p hv]
  exact he v hv

theorem finiteOrder_of_weights (h : ∀ β, ∃ L : PartialL, HasL (D β) p L ∧ L.FiniteOrder) :
    FiniteOrder D p := by
  choose L hL ho using h
  let f := fun β : J => if hβ : β ∈ S then L ⟨β, hβ⟩ else
    Hecke.partialL (1 : HeckeCharacter K) 1 one_ne_zero V
  have he (β : S) : f β.val = L β := dite_eq_left β.property
  refine ⟨f, fun β => ?_, fun β hβ => ?_⟩
  · rw [he β]
    exact hL β
  · rw [he ⟨β, hβ⟩]
    exact ho _

theorem finiteOrder_of_hecke (h : ∀ β, HeckeFactorization (D β) p) : FiniteOrder D p :=
  finiteOrder_of_weights fun β => (h β).hasL

theorem eulerPolynomial_line {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (hr : Module.finrank ℂ E = 1) (a : ℂ) :
    eulerPolynomial (a • (1 : Module.End ℂ E)) = 1 - C a * X := by
  apply Polynomial.funext
  intro z
  rw [eulerPolynomial_eval, smul_smul, eval_sub, eval_one, eval_mul, eval_C, eval_X]
  have he : 1 - (z * a) • (1 : Module.End ℂ E) = (1 - z * a) • (1 : Module.End ℂ E) := by
    rw [sub_smul, one_smul]
  rw [he, LinearMap.det_smul, hr, pow_one, map_one, mul_one, mul_comm z a]

/-- In a one-dimensional weight space it suffices to identify the Frobenius action
with the value of a single unramified character on a uniformizer. -/
def CharacterLine (A : Weight U) (p : U.Family V) (χ : HeckeCharacter K) : Prop :=
  ∀ v, ∀ hv : v ∉ V, χ.IsUnramifiedAt v ∧
    let T := A.test v (fun hb => hv (p.good hb))
    Module.finrank ℂ T.space = 1 ∧
      ∃ x : FrobeniusLift (U.L v).toMatrixLGroup, Quotient.mk _ x = p.value v hv ∧
        Adjoint.action T x.val x.property.1 =
          (χ.finiteComponent v (uniformizerUnit (topologicalData v)) : ℂ) •
            (1 : Module.End ℂ T.space)

theorem CharacterLine.block_eq {A : Weight U} {χ : HeckeCharacter K}
    (h : CharacterLine A p χ) {v : FinitePlace K} (hv : v ∉ V) :
    block A p v = Hecke.block χ A.scale A.nonzero v := by
  obtain ⟨hu, hr, x, hx, he⟩ := h v hv
  have hpoly : (block A p v).poly = (Hecke.block χ A.scale A.nonzero v).poly := by
    rw [block_poly A p hv, ← hx]
    change eulerPolynomial (Adjoint.action _ x.val x.property.1) = _
    rw [he, eulerPolynomial_line hr]
    simp [Hecke.block, HeckeEulerProduct.coeff, multiplicativeConductor_eq_zero_of_isUnramifiedAt
      χ v hu, spectralVariable]
  unfold block Hecke.block
  congr 1

theorem CharacterLine.hasL {A : Weight U} {χ : HeckeCharacter K}
    (h : CharacterLine A p χ) : HasL A p (Hecke.partialL χ A.scale A.nonzero V) :=
  ⟨rfl, (Hecke.product χ A.scale A.nonzero V).congr_blocks fun _ hv => (h.block_eq hv).symm⟩

theorem finiteOrder_of_lines (χ : S → HeckeCharacter K) (h : ∀ β, CharacterLine (D β) p (χ β)) :
    FiniteOrder D p :=
  finiteOrder_of_weights fun β =>
    ⟨_, (h β).hasL, Hecke.finiteOrder (χ β) (D β).scale (D β).nonzero V⟩

end Satake
end Langlands.TraceFormula.Ordinary.OutsideRatios
