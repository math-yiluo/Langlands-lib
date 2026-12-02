import Langlands.TraceFormula.DivisionAlgebraCuspidalProductTraceComparisonStatement
import Langlands.Global.AdelicOpenIwasawaCompact

/-!
# Translates of a restricted tensor product with a cuspidal factor

Let `f` be a restricted tensor product on `GL_n(𝔸_E)` whose factor `floc u` at a finite place
`u` has vanishing constant terms. Then for all `x y : GL_n(𝔸_E)` the function
`g ↦ f (x · ι_u(g) · y)` on `GL_n(E_u)` has vanishing constant terms, where `ι_u` inserts a
matrix at the place `u`. See the paired Markdown.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.BaseChange (HasVanishingConstantTerms)

namespace Langlands.Global.AdelicGroupPoints

variable (F : Type) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]

/-- A point inserted at a finite place has trivial archimedean part. -/
theorem infinite_ofPlace_finite (u : Langlands.Global.FinitePlace F)
    (g : PlaceGroupPoints F G (.inr u)) : infinite F G (ofPlace F G (.inr u) g) = 1 := by
  apply (InfiniteAdelicGroupPoints.completions F G).injective
  funext w
  rw [InfiniteAdelicGroupPoints.completions_apply, ← atInfinitePlace_eq_atPlace_infinite]
  change atPlace F G (.inl w) (ofPlace F G (.inr u) g) = _
  rw [atPlace_ofPlace_of_ne F G (.inr u) (.inl w) (by simp)]
  exact (map_one (InfiniteAdelicGroupPoints.atPlace F G w)).symm

end Langlands.Global.AdelicGroupPoints

namespace Langlands.TraceFormula

local instance factorizationCuspidalIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

set_option hygiene false in
/-- The `GL_n` group scheme over `E`, for the bound variables `E` and `n`. -/
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of E)

/-- **Translates of a restricted tensor product with a cuspidal factor are cuspidal at that
place.** Let `f` on `GL_n(𝔸_E)` be the restricted tensor product of `φInf`, of the functions
`floc p` at the places `p ∈ S` and of the indicator functions of subgroups `U p` at `p ∉ S`.
If `u ∈ S` and `floc u` has vanishing constant terms, then so has
`g ↦ f (x · ι_u(g) · y)` for all `x y : GL_n(𝔸_E)`. -/
theorem hasVanishingConstantTerms_translate_of_factorization
    (E : Type) [Field E] [NumberField E] (n : ℕ)
    (S : Finset (Langlands.Global.FinitePlace E))
    (φInf : InfiniteAdelicGroupPoints E GLₙ → ℂ)
    (floc : ∀ p : Langlands.Global.FinitePlace E, GeneralLinear n (FiniteCompletion E p) → ℂ)
    (U : ∀ p : Langlands.Global.FinitePlace E, Subgroup (PlaceGroupPoints E GLₙ (.inr p)))
    (f : AdelicGroupPoints E GLₙ → ℂ)
    (hf : IsAdelicInfiniteFactorization E GLₙ S φInf
      (fun p x => floc p (localGLEquiv E n (.inr p) x)) U f)
    (u : Langlands.Global.FinitePlace E) (hu : u ∈ S)
    (hcusp : HasVanishingConstantTerms (floc u)) (x y : AdelicGroupPoints E GLₙ) :
    HasVanishingConstantTerms (fun g : GeneralLinear n (FiniteCompletion E u) =>
      f (x * ofPlace E GLₙ (.inr u) ((localGLEquiv E n (.inr u)).symm g) * y)) := by
  classical
  have hat : ∀ p : Langlands.Global.FinitePlace E, p ≠ u →
      ∀ g : PlaceGroupPoints E GLₙ (.inr u),
        atPlace E GLₙ (.inr p) (x * ofPlace E GLₙ (.inr u) g * y) =
          atPlace E GLₙ (.inr p) (x * y) := by
    intro p hp g
    rw [map_mul, map_mul, map_mul,
      atPlace_ofPlace_of_ne E GLₙ (.inr u) (.inr p) (by simpa using hp), mul_one]
  have hinf : ∀ g : PlaceGroupPoints E GLₙ (.inr u),
      infinite E GLₙ (x * ofPlace E GLₙ (.inr u) g * y) = infinite E GLₙ (x * y) := by
    intro g
    rw [map_mul, map_mul, map_mul, infinite_ofPlace_finite, mul_one]
  have hatu : ∀ g : PlaceGroupPoints E GLₙ (.inr u),
      atPlace E GLₙ (.inr u) (x * ofPlace E GLₙ (.inr u) g * y) =
        atPlace E GLₙ (.inr u) x * g * atPlace E GLₙ (.inr u) y := by
    intro g
    rw [map_mul, map_mul, atPlace_ofPlace_same]
  obtain ⟨a, ha⟩ : ∃ a : GeneralLinear n (FiniteCompletion E u),
      a = localGLEquiv E n (.inr u) (atPlace E GLₙ (.inr u) x) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : GeneralLinear n (FiniteCompletion E u),
      b = localGLEquiv E n (.inr u) (atPlace E GLₙ (.inr u) y) := ⟨_, rfl⟩
  have hloc : ∀ g : GeneralLinear n (FiniteCompletion E u),
      localGLEquiv E n (.inr u) (atPlace E GLₙ (.inr u) x *
        (localGLEquiv E n (.inr u)).symm g * atPlace E GLₙ (.inr u) y) = a * g * b := by
    intro g
    have h1 : localGLEquiv E n (.inr u) ((localGLEquiv E n (.inr u)).symm g) = g :=
      (localGLEquiv E n (.inr u)).apply_symm_apply g
    rw [map_mul, map_mul, ha, hb, h1]
    rfl
  by_cases hmem : ∀ p ∉ S, atPlace E GLₙ (.inr p) (x * y) ∈ U p
  · have key : (fun g : GeneralLinear n (FiniteCompletion E u) =>
          f (x * ofPlace E GLₙ (.inr u) ((localGLEquiv E n (.inr u)).symm g) * y)) =
        fun g => (φInf (infinite E GLₙ (x * y)) *
            ∏ p ∈ S.erase u, floc p (localGLEquiv E n (.inr p)
              (atPlace E GLₙ (.inr p) (x * y)))) * floc u (a * g * b) := by
      funext g
      have hin : (x * ofPlace E GLₙ (.inr u) ((localGLEquiv E n (.inr u)).symm g) * y) ∈
          {z : AdelicGroupPoints E GLₙ | ∀ p ∉ S, atPlace E GLₙ (.inr p) z ∈ U p} := by
        intro p hp
        rw [hat p (fun h => hp (h ▸ hu))]
        exact hmem p hp
      have hprod : ∏ p ∈ S.erase u, floc p (localGLEquiv E n (.inr p)
            (atPlace E GLₙ (.inr p)
              (x * ofPlace E GLₙ (.inr u) ((localGLEquiv E n (.inr u)).symm g) * y))) =
          ∏ p ∈ S.erase u, floc p (localGLEquiv E n (.inr p)
            (atPlace E GLₙ (.inr p) (x * y))) :=
        Finset.prod_congr rfl fun p hp => by rw [hat p (Finset.ne_of_mem_erase hp)]
      rw [hf, Set.indicator_of_mem hin, hinf, ← Finset.mul_prod_erase S _ hu, hatu]
      beta_reduce
      rw [hloc, hprod]
      ring
    rw [key]
    exact ((hcusp.comp_mul_right b).comp_mul_left a).const_mul _
  · have key : (fun g : GeneralLinear n (FiniteCompletion E u) =>
          f (x * ofPlace E GLₙ (.inr u) ((localGLEquiv E n (.inr u)).symm g) * y)) =
        fun _ => 0 := by
      funext g
      rw [hf, Set.indicator_of_notMem]
      intro h
      refine hmem fun p hp => ?_
      rw [← hat p (fun h => hp (h ▸ hu)) ((localGLEquiv E n (.inr u)).symm g)]
      exact h p hp
    rw [key]
    exact Langlands.BaseChange.hasVanishingConstantTerms_zero

end Langlands.TraceFormula
