import Langlands.TraceFormula.Ordinary.LocalTrace.Invariant

/-! # The local trace formula for the Levi data of split `SL₂`

The expansions (6.1)–(6.4) of *A stable trace formula III*, §6, pp. 74–77, written out for a
Levi system whose Levi subgroups are those of split `SL₂`: the diagonal torus `T` and `G`. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped Classical

universe u v w z

namespace Langlands.TraceFormula.Ordinary.LocalTrace

variable {F : Type u} [Field F] {S : LeviSystem F}

/-- The Levi data of split `SL₂` and its diagonal torus `T`: the semistandard Levi subgroups are
`T` and `G`, with `|W_0^T| = 1`, `|W_0^G| = 2`, `dim 𝔞_T = 1` and `dim 𝔞_G = 0`. -/
structure SLTwoShape (D : Tests.{u, v} S) (T : S.Levi) : Prop where
  ne_ambient : T ≠ S.ambient
  eq_or_eq : ∀ M : S.Levi, M = T ∨ M = S.ambient
  weylOrder_torus : S.weylOrder T = 1
  weylOrder_ambient : S.weylOrder S.ambient = 2
  rank_torus : D.rank T = 1
  rank_ambient : D.rank S.ambient = 0

namespace SLTwoShape

variable {D : Tests.{u, v} S} {T : S.Levi} (h : SLTwoShape D T)
include h

theorem lt_ambient : T < S.ambient :=
  lt_of_le_of_ne (S.le_ambient T) h.ne_ambient

theorem not_lt_torus (M : S.Levi) : ¬ M < T := by
  rcases h.eq_or_eq M with rfl | rfl
  · exact lt_irrefl _
  · exact fun hlt => lt_irrefl _ (lt_of_lt_of_le hlt (S.le_ambient T))

theorem univ_eq : (Finset.univ : Finset S.Levi) = {T, S.ambient} := by
  ext M
  simpa using h.eq_or_eq M

/-- The coefficient `|W_0^T| |W_0^G|⁻¹ (-1)^{dim(A_T/A_G)} = -1/2`. -/
theorem coeff_torus : D.coeff S.ambient T = -1 / 2 := by
  simp only [Tests.coeff, Tests.sign, LeviSystem.weight, h.weylOrder_torus, h.weylOrder_ambient,
    h.rank_torus, h.rank_ambient]
  norm_num

/-- `I^T = J^T`: the torus has no proper Levi subgroup. -/
theorem invariant_torus (f : D.Test T) : D.invariant T f = D.J T f := by
  rw [D.invariant_eq]
  simp [h.not_lt_torus]

/-- `I^G(f) = J^G(f) + (1/2) J^T(φ_T(f))`. -/
theorem invariant_ambient (f : D.Test S.ambient) :
    D.invariant S.ambient f =
      D.J S.ambient f + 1 / 2 * D.J T (D.lift S.ambient T h.lt_ambient f) := by
  rw [D.invariant_eq, h.univ_eq, Finset.sum_pair h.ne_ambient, dite_eq_left h.lt_ambient,
    dite_eq_right (lt_irrefl _), h.coeff_torus, h.invariant_torus]
  ring

section Geometric

variable (G : Geometric.{u, v, w} D)

/-- `I^G_G(γ, f) = J^G_G(γ, f)`. -/
theorem invariantOrbital_ambient (γ : G.Class S.ambient) (f : D.Test S.ambient) :
    G.invariantOrbital S.ambient γ S.ambient f = G.orbital S.ambient S.ambient γ f := by
  rw [Geometric.invariantOrbital, D.invariantAt_eq, ite_eq_left le_rfl, h.univ_eq,
    Finset.sum_pair h.ne_ambient, dite_eq_left h.lt_ambient, dite_eq_right (lt_irrefl _),
    D.invariantAt_of_not_le _ _ T (fun hle => h.ne_ambient (le_antisymm (S.le_ambient T) hle))]
  simp

/-- `I^G_T(γ, f) = J^G_T(γ, f) - J^T_T(γ, φ_T(f))`. -/
theorem invariantOrbital_torus (γ : G.Class T) (f : D.Test S.ambient) :
    G.invariantOrbital T γ S.ambient f =
      G.orbital S.ambient T γ f - G.orbital T T γ (D.lift S.ambient T h.lt_ambient f) := by
  rw [Geometric.invariantOrbital, D.invariantAt_eq, ite_eq_left (S.le_ambient T), h.univ_eq,
    Finset.sum_pair h.ne_ambient, dite_eq_left h.lt_ambient, dite_eq_right (lt_irrefl _), D.invariantAt_eq,
    ite_eq_left le_rfl]
  simp [h.not_lt_torus]

/-- The right side of (6.3) for `G`:
`∫ J^G_G(γ, f) dγ - (1/2) ∫ J^G_T(γ, f) dγ`. -/
theorem side_ambient (f : D.Test S.ambient) :
    G.side S.ambient f = ∫ γ, G.orbital S.ambient S.ambient γ f ∂G.μ S.ambient -
      1 / 2 * ∫ γ, G.orbital S.ambient T γ f ∂G.μ T := by
  rw [Geometric.side, h.univ_eq, Finset.sum_pair h.ne_ambient, ite_eq_left (S.le_ambient T),
    ite_eq_left le_rfl, h.coeff_torus, D.coeff_self]
  ring

/-- The right side of (6.1) for `G`:
`∫ I^G_G(γ, f) dγ - (1/2) ∫ I^G_T(γ, f) dγ`. -/
theorem invariantSide_ambient (f : D.Test S.ambient) :
    G.invariantSide S.ambient f = ∫ γ, G.orbital S.ambient S.ambient γ f ∂G.μ S.ambient -
      1 / 2 * ∫ γ, G.invariantOrbital T γ S.ambient f ∂G.μ T := by
  rw [Geometric.invariantSide, h.univ_eq, Finset.sum_pair h.ne_ambient, ite_eq_left (S.le_ambient T),
    ite_eq_left le_rfl, h.coeff_torus, D.coeff_self]
  simp only [h.invariantOrbital_ambient G]
  ring

/-- (6.1) for `G`, given (6.3) and integrability:
`I^G(f) = ∫ I^G_G(γ, f) dγ - (1/2) ∫ (J^G_T(γ, f) - J^T_T(γ, φ_T(f))) dγ`. -/
theorem invariant_eq_geometric (hE : G.Expansion) (hI : G.Integrable) (f : D.Test S.ambient) :
    D.invariant S.ambient f = ∫ γ, G.orbital S.ambient S.ambient γ f ∂G.μ S.ambient -
      1 / 2 * ∫ γ, (G.orbital S.ambient T γ f -
        G.orbital T T γ (D.lift S.ambient T h.lt_ambient f)) ∂G.μ T := by
  rw [G.invariant_eq_invariantSide hE hI, h.invariantSide_ambient G]
  simp only [h.invariantOrbital_torus G]

end Geometric

section Spectral

variable (P : Spectral.{u, v, z} D)

/-- The right side of (6.4) for `G`:
`∫ i^G(τ) J^G_G(τ, f) dτ - (1/2) ∫ i^T(τ) J^G_T(τ, f) dτ`. -/
theorem spectral_side_ambient (f : D.Test S.ambient) :
    P.side S.ambient f = ∫ τ, P.index S.ambient τ * P.character S.ambient S.ambient f τ
        ∂P.μ S.ambient -
      1 / 2 * ∫ τ, P.index T τ * P.character S.ambient T f τ ∂P.μ T := by
  rw [Spectral.side, h.univ_eq, Finset.sum_pair h.ne_ambient, ite_eq_left (S.le_ambient T),
    ite_eq_left le_rfl, h.coeff_torus, D.coeff_self]
  ring

end Spectral

section Both

variable (G : Geometric.{u, v, w} D) (P : Spectral.{u, v, z} D)

/-- The noninvariant local trace formula for `G`, given (6.3) and (6.4):
`∫ J^G_G(γ, f) dγ - (1/2) ∫ J^G_T(γ, f) dγ =
∫ i^G(τ) J^G_G(τ, f) dτ - (1/2) ∫ i^T(τ) J^G_T(τ, f) dτ`. -/
theorem local_trace_formula (hG : G.Expansion) (hP : P.Expansion) (f : D.Test S.ambient) :
    ∫ γ, G.orbital S.ambient S.ambient γ f ∂G.μ S.ambient -
        1 / 2 * ∫ γ, G.orbital S.ambient T γ f ∂G.μ T =
      ∫ τ, P.index S.ambient τ * P.character S.ambient S.ambient f τ ∂P.μ S.ambient -
        1 / 2 * ∫ τ, P.index T τ * P.character S.ambient T f τ ∂P.μ T := by
  rw [← h.side_ambient G, ← h.spectral_side_ambient P, ← hG, ← hP]

/-- The invariant local trace formula (6.1) = (6.2) for `G`, given (6.3), (6.4), integrability
and the canonical normalization:
`∫ J^G_G(γ, f) dγ - (1/2) ∫ (J^G_T(γ, f) - J^T_T(γ, φ_T(f))) dγ = ∫ i^G(τ) f_G(τ) dτ`. -/
theorem invariant_local_trace_formula (hG : G.Expansion) (hI : G.Integrable)
    (hP : P.Expansion) (hC : P.Canonical) (f : D.Test S.ambient) :
    ∫ γ, G.orbital S.ambient S.ambient γ f ∂G.μ S.ambient -
        1 / 2 * ∫ γ, (G.orbital S.ambient T γ f -
          G.orbital T T γ (D.lift S.ambient T h.lt_ambient f)) ∂G.μ T =
      ∫ τ, P.index S.ambient τ * P.trace S.ambient f τ ∂P.μ S.ambient := by
  rw [← h.invariant_eq_geometric G hG hI f, P.invariant_eq_discrete hP hC, Spectral.discrete]

end Both

end SLTwoShape

end Langlands.TraceFormula.Ordinary.LocalTrace
