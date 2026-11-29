import Langlands.TraceFormula.GeneralLinearBaseChangeLocal
import Langlands.TraceFormula.CyclicFieldGlobalizationStatement
import Langlands.BaseChange.CyclicProductFieldCoordinates
import Langlands.Global.AdelicFunctoriality.Norm

/-! # Cyclic shift coordinates at unramified infinite places -/

noncomputable section

universe u v

open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.BaseChange
open scoped TensorProduct NumberField.LiesOver

namespace Langlands.TraceFormula

/-- An infinite completion above an unramified infinite place is canonically the
base completion as an algebra over that base completion. -/
def infiniteUnramifiedCompletionEquiv
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (a : NumberField.InfinitePlace K) (b : NumberField.InfinitePlace L) [b.LiesOver a]
    (hb : b.IsUnramified K) : a.Completion ≃ₐ[a.Completion] b.Completion :=
  AlgEquiv.ofBijective (Algebra.ofId a.Completion b.Completion)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp (hb.finrank_eq_one a))

/-- If a cyclic extension is unramified at infinity, its completed tensor algebra
at each infinite base place has the cyclic coordinates used for split matching. -/
def UnramifiedInfiniteCyclicSplitStatement : Prop :=
  ∀ (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsUnramifiedAtInfinitePlaces K L]
    (σ : L ≃ₐ[K] L) (l : ℕ), IsCyclicAlgebra σ l →
      ∀ a : NumberField.InfinitePlace K, IsCyclicShiftSplit K L a.Completion σ l

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
theorem unramifiedInfiniteCyclicSplit : UnramifiedInfiniteCyclicSplitStatement.{u} := by
  intro K L _ _ _ _ _ _ _ σ l hσ a
  let B := a.Completion ⊗[K] L
  let θ := Algebra.TensorProduct.congr (AlgEquiv.refl : a.Completion ≃ₐ[a.Completion] a.Completion) σ
  have hθ : IsCyclicAlgebra θ l := isCyclicAlgebra_localGalois K L σ l (.inl a) hσ
  obtain ⟨b, m, d, τ, c, hlen, hτ, _, hstep, hlast⟩ :=
    exists_cyclicProductFieldCoordinates hθ (infiniteTensorEquiv (L := L) a)
  have hb : b.1.IsUnramified K := NumberField.InfinitePlace.isUnramified K b.1
  let e := infiniteUnramifiedCompletionEquiv a b.1 hb
  have hd : d = 1 := hτ.2.1.symm.trans (hb.finrank_eq_one a)
  have hτ₁ : τ = 1 := orderOf_eq_one_iff.mp (hτ.2.2.2.1.trans hd)
  rw [hd, mul_one] at hlen
  subst l
  let s : B ≃ₐ[a.Completion] (Fin (m + 1) → a.Completion) :=
    c.trans (AlgEquiv.piCongrRight fun _ => e.symm)
  refine ⟨s, fun x => funext fun i => ?_⟩
  change e.symm (c (θ x) i) = e.symm (c x (finRotate (m + 1) i))
  apply congrArg e.symm
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [finRotate_last, hlast, hτ₁, AlgEquiv.one_apply]
  · have hj : finRotate (m + 1) j.castSucc = j.succ :=
      Fin.ext (coe_finRotate_of_ne_last (Fin.castSucc_ne_last j))
    rw [hj, hstep]

end Langlands.TraceFormula
