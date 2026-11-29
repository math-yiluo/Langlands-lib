import Langlands.TraceFormula.RestrictedTensor.ProductIntegration
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.GroupTheory.NoncommPiCoprod

/-! # Integration over a finite product of local groups -/

noncomputable section

open MeasureTheory

set_option backward.isDefEq.respectTransparency false

namespace Langlands.TraceFormula.RestrictedTensor

universe uI uL uE

private def finProductSplit {n : ℕ} (L : Fin (n + 1) → Type uL)
    [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)] :
    L 0 × (∀ i : Fin n, L i.succ) ≃ₜ* (∀ i, L i) where
  toFun p := Fin.cons p.1 p.2
  invFun z := (z 0, Fin.tail z)
  left_inv p := by simp
  right_inv z := Fin.cons_self_tail z
  map_mul' p q := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Pi.mul_apply, Fin.cons_zero]
      rfl
    · simp only [Pi.mul_apply, Fin.cons_succ]
      rfl
  continuous_toFun := continuous_pi fun i =>
    Fin.cases (by simpa using continuous_fst) (fun j => by
      simp only [Fin.cons_succ]
      exact (continuous_apply j).comp continuous_snd) i
  continuous_invFun := (continuous_apply 0).prodMk
    (continuous_pi fun i => continuous_apply i.succ)

private theorem finProductSplit_map {n : ℕ} (L : Fin (n + 1) → Type uL)
    [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)] [∀ i, MeasurableSpace (L i)]
    (μ : ∀ i, Measure (L i)) [∀ i, SigmaFinite (μ i)] :
    Measure.map (finProductSplit L) ((μ 0).prod (Measure.pi fun i : Fin n => μ i.succ)) =
      Measure.pi μ := by
  have he : (⇑(finProductSplit L).symm) =
      (⇑(MeasurableEquiv.piFinSuccAbove L 0)) := by
    funext z
    refine Prod.ext rfl ?_
    funext i
    change Fin.tail z i = z ((0 : Fin (n + 1)).succAbove i)
    simp only [Fin.succAbove_zero]
    rfl
  let e := MeasurableEquiv.piFinSuccAbove L 0
  have he' : (⇑(finProductSplit L)) = ⇑e.symm := by
    funext p
    apply e.injective
    change (MeasurableEquiv.piFinSuccAbove L 0) (finProductSplit L p) = e (e.symm p)
    rw [← congrFun he, ContinuousMulEquiv.symm_apply_apply, e.apply_symm_apply]
  have hs := (measurePreserving_piFinSuccAbove μ 0).symm e
  rw [he']
  exact hs.map_eq

section Fin

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- For σ-finite measures on second countable groups `L i`, `i < n`, and a norm-preserving
action of their product with continuous orbit maps, the operator of a product weight for the
product measure is the product, in increasing order of `i`, of the operators of the weights
`f i` for the actions of the inserted coordinates. -/
theorem integrate_finProduct (n : ℕ) :
    ∀ (L : Fin n → Type uL) [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)]
      [∀ i, SecondCountableTopology (L i)] [∀ i, MeasurableSpace (L i)] [∀ i, BorelSpace (L i)]
      (μ : ∀ i, Measure (L i)) [∀ i, SigmaFinite (μ i)]
      (π : (∀ i, L i) →* (E →L[ℂ] E)) (hn : ∀ g x, ‖π g x‖ = ‖x‖)
      (hc : ∀ x, Continuous (fun g => π g x)) (f : ∀ i, L i → ℂ),
      integrate (Measure.pi μ) π hn (fun x => (hc x).aestronglyMeasurable)
        (fun z => ∏ i, f i (z i)) =
      ((List.finRange n).map fun i => integrate (μ i) (π.comp (MonoidHom.mulSingle L i))
        (fun g => hn (Pi.mulSingle i g))
        (fun x => ((hc x).comp (continuous_mulSingle i)).aestronglyMeasurable) (f i)).prod := by
  induction n with
  | zero =>
    intro L _ _ _ _ _ μ _ π hn hc f
    have h : Measure.pi μ = Measure.dirac (1 : ∀ i, L i) := Measure.pi_of_empty μ 1
    have hf : Integrable (fun z : (∀ i, L i) => ∏ i, f i (z i)) (Measure.pi μ) := by
      simp [h]
    rw [integrate_eq _ _ _ _ _ hf]
    ext1 x
    simp [Analysis.integratedIsometricAction_apply, h, map_one]
  | succ n ih =>
    intro L _ _ _ _ _ μ _ π hn hc f
    let D := finProductSplit L
    let ν := Measure.pi fun i : Fin n => μ i.succ
    let πD := π.comp D.toMonoidHom
    have hD := finProductSplit_map L μ
    have hchg := integrate_equiv D ((μ 0).prod ν) (Measure.pi μ) hD π hn hc
      (fun z => ∏ i, f i (z i))
    have hf : (fun z : (∀ i, L i) => ∏ i, f i (z i)) ∘ D =
        fun p : L 0 × (∀ i : Fin n, L i.succ) => f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) := by
      funext p
      change (∏ i, f i (Fin.cons p.1 p.2 i)) = _
      simp [Fin.prod_univ_succ]
    rw [hf] at hchg
    have hprod := integrate_prod (μ 0) ν πD (fun p => hn (D p))
      (fun x => (hc x).comp D.continuous) (f 0) (fun z => ∏ i : Fin n, f i.succ (z i))
    let ι₁ := (D.toMonoidHom.comp (MonoidHom.inl (L 0) (∀ i : Fin n, L i.succ)))
    let ι₂ := (D.toMonoidHom.comp (MonoidHom.inr (L 0) (∀ i : Fin n, L i.succ)))
    have he₁ (g : L 0) : ι₁ g = Pi.mulSingle 0 g := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · change Fin.cons g 1 0 = Pi.mulSingle 0 g 0
        simp
      · change Fin.cons g 1 j.succ = Pi.mulSingle 0 g j.succ
        simp
    have he₂ (i : Fin n) (g : L i.succ) : ι₂ (Pi.mulSingle i g) = Pi.mulSingle i.succ g := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j
      · change Fin.cons 1 (Pi.mulSingle i g) 0 = Pi.mulSingle i.succ g 0
        simp
      · change Fin.cons 1 (Pi.mulSingle i g) k.succ = Pi.mulSingle i.succ g k.succ
        by_cases h : k = i
        · subst k; simp
        · simp [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne (fun he => h (Fin.succ_injective _ he))]
    have ha : πD.comp (MonoidHom.inl (L 0) (∀ i : Fin n, L i.succ)) =
        π.comp (MonoidHom.mulSingle L 0) := MonoidHom.ext fun g => congrArg π (he₁ g)
    have htail := ih (fun i => L i.succ) (fun i => μ i.succ) (π.comp ι₂)
      (fun p => hn (ι₂ p)) (fun x => (hc x).comp
        (D.continuous.comp (continuous_const.prodMk continuous_id))) (fun i => f i.succ)
    have htc : ∀ (i : Fin n), (π.comp ι₂).comp (MonoidHom.mulSingle (fun i => L i.succ) i) =
        π.comp (MonoidHom.mulSingle L i.succ) := fun i =>
      MonoidHom.ext fun g => congrArg π (he₂ i g)
    -- All the norm and measurability arguments are proofs, so equality of actions suffices.
    have hhead : integrate (μ 0) (πD.comp (MonoidHom.inl (L 0) (∀ i : Fin n, L i.succ)))
        (fun g => hn (D (g, 1)))
        (fun x => ((hc x).comp (D.continuous.comp
          (continuous_id.prodMk continuous_const))).aestronglyMeasurable) (f 0) = integrate (μ 0) (π.comp (MonoidHom.mulSingle L 0))
          (fun g => hn (Pi.mulSingle 0 g))
          (fun x => ((hc x).comp (continuous_mulSingle 0)).aestronglyMeasurable) (f 0) := by
      exact integrate_congr_action _ _ _ _ _ ha _ _ _
    have ht : integrate ν (πD.comp (MonoidHom.inr (L 0) (∀ i : Fin n, L i.succ)))
        (fun z => hn (D (1, z)))
        (fun x => ((hc x).comp (D.continuous.comp
          (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
        (fun z => ∏ i : Fin n, f i.succ (z i)) =
        ((List.finRange n).map fun i => integrate (μ i.succ)
          (π.comp (MonoidHom.mulSingle L i.succ)) (fun g => hn (Pi.mulSingle i.succ g))
          (fun x => ((hc x).comp (continuous_mulSingle i.succ)).aestronglyMeasurable) (f i.succ)).prod := by
      refine htail.trans (congrArg List.prod (List.map_congr_left fun i _ => ?_))
      exact integrate_congr_action _ _ _ _ _ (htc i) _ _ _
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    exact hchg.trans (hprod.trans (congrArg₂ (· * ·) hhead ht))

end Fin

end Langlands.TraceFormula.RestrictedTensor
