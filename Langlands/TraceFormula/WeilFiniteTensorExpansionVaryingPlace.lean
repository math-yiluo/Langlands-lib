import Langlands.TraceFormula.WeilFiniteTensorExpansion
import Langlands.TraceFormula.CyclicInductionUniquePlaceTensorMatching

/-! # Finite tensor expansions with one varying factor at a unique place -/

noncomputable section

open IsDedekindDomain
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.HarmonicAnalysis Langlands.Hecke
open scoped NumberField FiniteExtension Classical

namespace Langlands.TraceFormula

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (n : ℕ) (s : Finset (FinitePlace K))

set_option hygiene false in local notation "SU" => numberFieldExceptionalPreimage (L := L) s
set_option hygiene false in local notation "Test[" w "]" => SchwartzBruhat (FiniteLocalGL L n w)
set_option hygiene false in local notation "GL[" p "]" => GeneralLinear n (LocalBaseChangeAlgebra K L (.inr p))

variable {K}

private def singletonCompletionTests {p : FinitePlace K} (w : FinitePlacesAbove L p)
    (hw : ∀ q : FinitePlacesAbove L p, q = w) (f : Test[w.1]) :
    ∀ q : FinitePlacesAbove L p, Test[q.1] := fun q => (hw q).symm ▸ f

omit [NumberField K] [FiniteDimensional K L] in
private theorem singletonCompletionTests_at {p : FinitePlace K} (w : FinitePlacesAbove L p)
    (hw : ∀ q : FinitePlacesAbove L p, q = w) (f : Test[w.1]) :
    singletonCompletionTests L n w hw f w = f := by
  simp only [singletonCompletionTests]

set_option maxHeartbeats 1300000 in
private theorem singletonCompletionTests_product {p : FinitePlace K} (w : FinitePlacesAbove L p)
    (hw : ∀ q : FinitePlacesAbove L p, q = w) (f : Test[w.1]) (x : GL[p]) :
    finiteWeilProductTest K L n p (singletonCompletionTests L n w hw f) x =
      f (finiteTensorUniqueMatrixEquiv p w hw n x) := by
  let : Unique (FinitePlacesAbove L p) := ⟨⟨w⟩, hw⟩
  change (∏ q : FinitePlacesAbove L p, singletonCompletionTests L n w hw f q
    (finiteTensorGLCoordinates K L p n x q)) = _
  rw [Fintype.prod_unique]
  change singletonCompletionTests L n w hw f w (finiteTensorGLCoordinates K L p n x w) = _
  rw [singletonCompletionTests_at, finiteTensorUniqueMatrixEquiv_apply]

variable (K)

variable (R : Finset s) (p₀ : R) (w : ∀ p : R, FinitePlacesAbove L p.1.1)
  (hw : ∀ (p : R) (q : FinitePlacesAbove L p.1.1), q = w p)

set_option hygiene false in local notation "c[" p "]" => finiteTensorUniqueMatrixEquiv p.1.1 (w p) (hw p) n
set_option hygiene false in local notation "q[" p "]" => finitePreimagePlace K L s p.1 (w p)
set_option hygiene false in local notation "pull[" p "]" => TestFunction.pullback (c[p]).toHomeomorph
set_option hygiene false in local notation "push[" p "]" => TestFunction.pullback (c[p]).symm.toHomeomorph

set_option maxHeartbeats 3200000 in
/-- Use one tensor term at each retained unique completion. Replacing the
factor at the distinguished one leaves all indices, coefficients, and
other individual extension-place factors fixed. -/
def WeilFiniteTensorExpansionVaryingPlaceStatement : Prop :=
  ∀ (B : ∀ p : s, SchwartzBruhat GL[p.1]),
  ∃ (d : s → ℕ) (a : (∀ p : s, Fin (d p)) → ℂ)
    (fL : Test[(w p₀).1] → (∀ p : s, Fin (d p)) → ∀ q : SU, Test[q.1]),
    (∀ f k, fL f k q[p₀] = f) ∧
    (∀ f f' k (q : SU), q ≠ q[p₀] → fL f k q = fL f' k q) ∧
    (∀ f k (p : R), p ≠ p₀ → fL f k q[p] = push[p] (B p.1)) ∧
    ∀ f (x : ∀ p : s, GL[p.1]),
      ∑ k, a k * ∏ p, finiteWeilLocalTensorTest K L n s (fL f k) p (x p) =
        ∏ p, (Function.update B p₀.1 (pull[p₀] f) p) (x p)

set_option maxHeartbeats 8000000 in
theorem weilFiniteTensorExpansionVaryingPlace :
    WeilFiniteTensorExpansionVaryingPlaceStatement K L n s R p₀ w hw := by
  classical
  intro B
  have exist (p : s) : ∃ (d : ℕ) (a : Fin d → ℂ)
      (g : Fin d → ∀ q : FinitePlacesAbove L p.1, Test[q.1]),
      (∀ x, ∑ k, a k * finiteWeilProductTest K L n p.1 (g k) x = B p x) ∧
      ∀ hp : p ∈ R, (∑ k, a k) = 1 ∧ ∀ k, g k (w ⟨p, hp⟩) = push[(⟨p, hp⟩ : R)] (B p) := by
    by_cases hp : p ∈ R
    · let q := w ⟨p, hp⟩
      let hq := hw ⟨p, hp⟩
      let f := push[(⟨p, hp⟩ : R)] (B p)
      refine ⟨1, fun _ => 1, fun _ => singletonCompletionTests L n q hq f, ?_, ?_⟩
      · intro x
        rw [Fin.sum_univ_one, one_mul, singletonCompletionTests_product]
        exact congrArg (B p) ((c[(⟨p, hp⟩ : R)]).symm_apply_apply x)
      · intro hp'
        exact ⟨Fin.sum_univ_one _, fun _ => singletonCompletionTests_at L n q hq f⟩
    · obtain ⟨d, a, g, hg⟩ := (weilFiniteTensorExpansion.{u, u} K L n s).1 p.1 (B p)
      exact ⟨d, a, g, hg, fun h => (hp h).elim⟩
  choose d a g hProd hKeep using exist
  let upd (f : Test[(w p₀).1]) (k : ∀ p : s, Fin (d p)) :=
    Function.update (fun p => g p (k p)) p₀.1 (singletonCompletionTests L n (w p₀) (hw p₀) f)
  let fL (f : Test[(w p₀).1]) (k : ∀ p : s, Fin (d p)) := upperFiniteTestFamily K L n s (upd f k)
  refine ⟨d, fun k => ∏ p, a p (k p), fL, ?_, ?_, ?_, ?_⟩
  · intro f k
    rw [show fL f k q[p₀] = upd f k p₀.1 (w p₀) from upperFiniteTestFamily_apply K L n s _ _ _]
    change upd f k p₀.1 (w p₀) = f
    simp only [upd, Function.update_self, singletonCompletionTests_at]
  · intro f f' k q hq
    let p : s := ⟨q.1.under (𝓞 K), (mem_numberFieldExceptionalPreimage s q.1).mp q.2⟩
    let t : FinitePlacesAbove L p.1 := ⟨q.1, inferInstance⟩
    have he : finitePreimagePlace K L s p t = q := Subtype.ext rfl
    have hp : p ≠ p₀.1 := by
      intro hp
      have hw' : ∀ (p' : s) (t' : FinitePlacesAbove L p'.1), p' = p₀.1 →
          finitePreimagePlace K L s p' t' = q[p₀] := by
        intro p' t' hp'
        subst p'
        rw [hw p₀ t']
      exact hq (he.symm.trans (hw' p t hp))
    rw [← he]
    change upperFiniteTestFamily K L n s (upd f k) _ = upperFiniteTestFamily K L n s (upd f' k) _
    simp only [upperFiniteTestFamily_apply, upd, Function.update_of_ne hp]
  · intro f k p hp
    have hne : p.1 ≠ p₀.1 := fun h => hp (Subtype.ext h)
    change upperFiniteTestFamily K L n s (upd f k) _ = _
    rw [upperFiniteTestFamily_apply]
    change upd f k p.1 (w p) = _
    simpa only [upd, Function.update_of_ne hne] using (hKeep p.1 p.2).2 (k p.1)
  · intro f x
    let g' := Function.update g p₀.1 (fun _ => singletonCompletionTests L n (w p₀) (hw p₀) f)
    have hUpd (k : ∀ p : s, Fin (d p)) : (fun p => g' p (k p)) = upd f k := by
      funext p
      by_cases hp : p = p₀.1
      · subst p
        simp only [g', upd, Function.update_self]
      · simp only [g', upd, Function.update_of_ne hp]
    have expansion := (weilFiniteTensorExpansion.{u, 0} K L n s).2
      (fun p => Fin (d p)) a g' x
    simp only [hUpd] at expansion
    change _ = _
    refine expansion.trans (Finset.prod_congr rfl fun p _ => ?_)
    by_cases hp : p = p₀.1
    · subst p
      simp only [g', Function.update_self, TestFunction.pullback_apply]
      rw [← Finset.sum_mul, (hKeep p₀.1 p₀.2).1, one_mul]
      exact singletonCompletionTests_product L n (w p₀) (hw p₀) f (x p₀.1)
    · simp only [g', Function.update_of_ne hp]
      exact hProd p (x p)

end Langlands.TraceFormula
