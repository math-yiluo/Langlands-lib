import Langlands.TraceFormula.Ordinary.OutsideSplitSpectrum
import Langlands.TraceFormula.Ordinary.OutsideHeckeWeights
import Langlands.TraceFormula.Ordinary.OutsideInverse
import Langlands.Global.Hecke.HeckeTrivialTwist

/-! # The two adjoint Euler products for split rank one -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Classical Langlands.Global Langlands.Global.CompletionPadic
open Langlands.Global.HeckeFunctionalEquation Langlands.LocalFactor.PadicAbelian
open Langlands.Stabilization.Global Langlands.Stabilization.Local.WeightedCharacters

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual

variable {K : Type} [Field K] [NumberField K] (χ : HeckeCharacter K)
  {V T : Finset (FinitePlace K)}

/-- The exact finite set of ramified places. -/
def ramified : Finset (FinitePlace K) :=
  Set.Finite.toFinset (s := {v | ¬ χ.IsUnramifiedAt v}) (by
    obtain ⟨S, hS⟩ := exists_finset_isUnramifiedAt K χ
    exact S.finite_toSet.subset fun v hv => byContradiction fun h => hv (hS v h))

theorem unramified (h : ramified χ ⊆ V) {v : FinitePlace K} (hv : v ∉ V) :
    χ.IsUnramifiedAt v := by
  by_contra hn
  apply hv
  apply h
  rw [ramified, Set.Finite.mem_toFinset]
  exact hn

/-- The family over the chosen Frobenius, with Tate's uniformizer convention. -/
def family (V : Finset (FinitePlace K)) (_h : ramified χ ⊆ V) : (spectrum K).Family V where
  good := Finset.empty_subset _
  value v _ := parameter (χ.finiteComponent v (uniformizerUnit (topologicalData v)))

theorem family_restrict (h : ramified χ ⊆ V) (i : V ⊆ T) :
    (family χ V h).restrict i = family χ T (h.trans i) := rfl

theorem eval_family (h : ramified χ ⊆ V) (v : FinitePlace K) (hv : v ∉ V) (x : Points v) :
    (spectrum K).eval v ((family χ V h).value v hv) x =
      (χ.finiteComponent v (coordinate v x) : ℂ) := by
  rw [HeckePoles.finiteComponent_eq_zpow χ v
    (multiplicativeConductor_eq_zero_of_isUnramifiedAt χ v (unramified χ h hv))]
  change (parameter.symm (parameter _) : ℂ) ^ (topologicalData v).ord
    (coordinate v x : FiniteCompletion K v) = _
  rw [Equiv.symm_apply_apply]

/-- Agreement on all the local characters determines the whole family. -/
theorem family_unique (h : ramified χ ⊆ V) (p : (spectrum K).Family V)
    (he : ∀ v (hv : v ∉ V) (x : Points v), (spectrum K).eval v (p.value v hv) x =
      (χ.finiteComponent v (coordinate v x) : ℂ)) : p = family χ V h := by
  have e : p.value = (family χ V h).value := by
    funext v hv
    apply (spectrum K).separates v (fun hb => hv (p.good hb))
    funext x
    exact (he v hv x).trans (eval_family χ h v hv x).symm
  cases p
  cases hf : family χ V h
  rw [hf] at e
  cases e
  rfl

variable (k : ℝ) (hk : k ≠ 0)

/-- Upper adjoint weight with the indicated imaginary twist scale. -/
def weight (K : Type) [Field K] [NumberField K] (k : ℝ) (hk : k ≠ 0) :
    Satake.Weight (spectrum K) where
  test _ _ := positive
  scale := k
  nonzero := hk

theorem upper_line (h : ramified χ ⊆ V) :
    Satake.CharacterLine (weight K k hk) (family χ V h) χ := by
  intro v hv
  let t := χ.finiteComponent v (uniformizerUnit (topologicalData v))
  refine ⟨unramified χ h hv, positive_finrank, lift t, rfl, ?_⟩
  have e := action_torus positive t frobenius
  rw [positive_fixed] at e
  exact e

theorem lower_line (h : ramified χ ⊆ V) :
    Satake.CharacterLine (weight K k hk).inverse (family χ V h) χ⁻¹ := by
  intro v hv
  let t := χ.finiteComponent v (uniformizerUnit (topologicalData v))
  refine ⟨?_, negative_finrank, lift t, rfl, ?_⟩
  · intro a ha
    change (χ.finiteComponent v a)⁻¹ = 1
    rw [unramified χ h hv a ha, inv_one]
  · have e := action_torus negative t frobenius
    rw [negative_fixed] at e
    exact e

theorem upper_L (h : ramified χ ⊆ V) :
    Satake.HasL (weight K k hk) (family χ V h) (Hecke.partialL χ k hk V) :=
  (upper_line χ k hk h).hasL

theorem lower_L (h : ramified χ ⊆ V) :
    Satake.HasL (weight K k hk).inverse (family χ V h)
      (Hecke.partialL χ⁻¹ (-k) (neg_ne_zero.mpr hk) V) :=
  (lower_line χ k hk h).hasL

theorem opposite (hχ : χ.IsUnitary) (h : ramified χ ⊆ V) {v : FinitePlace K} (hv : v ∉ V) :
    (Satake.block (weight K k hk) (family χ V h) v).Opposite
      (Satake.block (weight K k hk).inverse (family χ V h) v) := by
  rw [(upper_line χ k hk h).block_eq hv, (lower_line χ k hk h).block_eq hv]
  exact Hecke.opposite χ k hk hχ v

variable {J : Type*} (P : Finset J)

theorem finiteOrder (h : ramified χ ⊆ V) :
    Satake.FiniteOrder (fun _ : P => weight K k hk) (family χ V h) :=
  Satake.finiteOrder_of_lines (fun _ => χ) (fun _ => upper_line χ k hk h)

theorem finiteOrder_inverse (h : ramified χ ⊆ V) :
    Satake.FiniteOrder (fun _ : P => (weight K k hk).inverse) (family χ V h) :=
  Satake.finiteOrder_of_lines (fun _ => χ⁻¹) (fun _ => lower_line χ k hk h)

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
