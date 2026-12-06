import Langlands.BaseChange.CyclicAlgebraBaseChange
import Langlands.BaseChange.CyclicGlobalizationPlaceComparison
import Langlands.BaseChange.CyclicNormDeterminant
import Langlands.BaseChange.CyclicProductFieldCoordinates
import Langlands.TraceFormula.UnramifiedInfiniteCyclicSplit

/-! # Local algebras for cyclic induction over independent number-field universes -/

noncomputable section

universe uF uE

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

open Langlands.BaseChange Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped TensorProduct NumberField.LiesOver
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

omit [NumberField F] [NumberField E] in
private theorem cyclicShiftSplit_of_degreeOne
    {A B : Type*} [Field A] [Algebra F A] [Field B] [Algebra A B]
    (σ : E ≃ₐ[F] E) (m : ℕ) (τ : B ≃ₐ[A] B) (e : A ≃ₐ[A] B)
    (c : A ⊗[F] E ≃ₐ[A] (Fin (m + 1) → B)) (hτ : τ = 1)
    (hstep : ∀ (x : A ⊗[F] E) (j : Fin m), c (tensorFactorAut A σ x) j.castSucc = c x j.succ)
    (hlast : ∀ x : A ⊗[F] E, c (tensorFactorAut A σ x) (Fin.last m) = τ (c x 0)) :
    IsCyclicShiftSplit F E A σ (m + 1) := by
  refine ⟨c.trans (AlgEquiv.piCongrRight fun _ => e.symm), fun x => funext fun i => ?_⟩
  change e.symm (c (tensorFactorAut A σ x) i) = e.symm (c x (finRotate (m + 1) i))
  apply congrArg e.symm
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [finRotate_last, hlast, hτ, AlgEquiv.one_apply]
  · have hj : finRotate (m + 1) j.castSucc = j.succ :=
      Fin.ext (coe_finRotate_of_ne_last (Fin.castSucc_ne_last j))
    rw [hj, hstep]

omit [NumberField F] [NumberField E] in
private theorem cyclicTensorAlgebra {A : Type*} [Field A] [Algebra F A]
    {σ : E ≃ₐ[F] E} {l : ℕ} (hσ : IsCyclicAlgebra σ l) :
    IsCyclicAlgebra (tensorFactorAut A σ) l := by
  let : Module.Finite F E := hσ.1
  let : IsGalois F E := hσ.isGalois
  let : Algebra.FormallyUnramified F E := Algebra.FormallyUnramified.of_isSeparable F E
  exact hσ.scalarExtension A

set_option maxHeartbeats 3200000 in
/-- At every finite place the completed tensor algebra is cyclically split or has a unique
field factor of full local degree. At an unramified infinite place it is cyclically split. -/
def CyclicInductionLocalAlgebrasStatement : Prop :=
  ∀ (σ : E ≃ₐ[F] E) (l : ℕ), l.Prime → IsCyclicAlgebra σ l →
    (∀ p : FinitePlace F,
      (IsCyclicShiftSplit F E (FiniteCompletion F p) σ l ∧
        ∀ w : FinitePlacesAbove E p, Module.finrank (FiniteCompletion F p) (FiniteCompletion E w.1) = 1) ∨
      ∃ w : FinitePlacesAbove E p, (∀ w', w' = w) ∧
        Module.finrank (FiniteCompletion F p) (FiniteCompletion E w.1) = l) ∧
    ([IsUnramifiedAtInfinitePlaces F E] →
      ∀ a : InfinitePlace F, IsCyclicShiftSplit F E a.Completion σ l)

set_option maxHeartbeats 5500000 in
theorem cyclicInductionLocalAlgebras : CyclicInductionLocalAlgebrasStatement (F := F) (E := E) := by
  intro σ l hl hσ
  constructor
  · intro p
    let A := FiniteCompletion F p
    let c₀ : A ⊗[F] E ≃ₐ[A] ∀ w : FinitePlacesAbove E p, FiniteCompletion E w.1 :=
      AlgEquiv.ofBijective (finiteTensorMap p) (completedTensorComparison F E |>.1 p)
    obtain ⟨w, m, d, τ, c, hlen, hτ, _, hstep, hlast⟩ :=
      exists_cyclicProductFieldCoordinates (cyclicTensorAlgebra (A := A) hσ) c₀
    have hdvd : d ∣ l := ⟨m + 1, hlen.trans (Nat.mul_comm _ _)⟩
    rcases hl.eq_one_or_self_of_dvd d hdvd with hd | hd
    · have hfin : Module.finrank A (FiniteCompletion E w.1) = 1 := hτ.2.1.trans hd
      have hτ₁ : τ = 1 := orderOf_eq_one_iff.mp (hτ.2.2.2.1.trans hd)
      rw [hd, mul_one] at hlen
      subst l
      have hsplit := cyclicShiftSplit_of_degreeOne σ m τ (degreeOneCompletionEquiv p w hfin) c hτ₁ hstep hlast
      exact Or.inl ⟨hsplit, fun z => Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
        (completionMap_bijective_of_cyclicShiftSplit p σ (m + 1) hsplit z)⟩
    · rw [hd] at hlen
      have hm : m + 1 = 1 := Nat.eq_of_mul_eq_mul_right hl.pos (hlen.symm.trans (one_mul l).symm)
      have hm₀ : m = 0 := by omega
      subst m
      let e := c.toRingEquiv.trans (RingEquiv.piUnique (fun _ : Fin 1 => FiniteCompletion E w.1))
      let : Subsingleton (FinitePlacesAbove E p) := subsingleton_finitePlacesAbove_of_tensorField p e
      exact Or.inr ⟨w, fun z => Subsingleton.elim z w, hτ.2.1.trans hd⟩
  · intro _ a
    let A := a.Completion
    obtain ⟨w, m, d, τ, c, hlen, hτ, _, hstep, hlast⟩ :=
      exists_cyclicProductFieldCoordinates (cyclicTensorAlgebra (A := A) hσ) (infiniteTensorEquiv (L := E) a)
    have hw : w.1.IsUnramified F := NumberField.InfinitePlace.isUnramified F w.1
    have hd : d = 1 := hτ.2.1.symm.trans (hw.finrank_eq_one a)
    have hτ₁ : τ = 1 := orderOf_eq_one_iff.mp (hτ.2.2.2.1.trans hd)
    rw [hd, mul_one] at hlen
    subst l
    exact cyclicShiftSplit_of_degreeOne σ m τ (infiniteUnramifiedCompletionEquiv a w.1 hw) c hτ₁ hstep hlast

end Langlands.TraceFormula
