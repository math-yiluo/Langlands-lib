import Langlands.TraceFormula.GeometricKernel.PolynomialStatement
import Langlands.Global.AdelicTestFunctionCompactAverage

/-! # Evaluation of the ordinary and twisted geometric polynomials -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  TwistedParabolic GeometricKernel

/-- The two-sided adelic test space in left coordinates. -/
def GeometricKernel.tests (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] :
    Submodule ℂ (AdelicGroupPoints F G → ℂ) where
  carrier := {f | IsAdelicTestFunction F G f}
  zero_mem' := isAdelicTestFunction_zero
  add_mem' := fun hf hg => isAdelicTestFunction_add hf hg
  smul_mem' := by
    intro a f hf
    change IsAdelicTestFunction F G f at hf
    obtain ⟨L, hL, hright⟩ := hf.1.2.2
    obtain ⟨U, hU, hleft⟩ := hf.2.2
    exact ⟨⟨hf.1.1.const_smul a, fun x => Submodule.smul_mem _ a (hf.1.2.1 x),
      L, hL, fun l hl x => congrArg (a • ·) (hright l hl x)⟩, hf.2.1.smul_left,
      U, hU, fun l hl x => congrArg (a • ·) (hleft l hl x)⟩

namespace Ordinary.Truncation.Data

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G)

attribute [local instance] Data.mono

variable {θ : G ≅ G} (b : BasedAction D.i D.ν θ) (ω : AdelicGroupPoints F G →* Circle) (d : ℕ)

/-- Polynomial continuation of the integrated diagonal of an ambient test. -/
def continued (s : Set (AdelicGroupPoints F G)) (f : AdelicGroupPoints F G → ℂ) : V D.torus → ℂ :=
  D.chamber.polynomial d (D.integrated b ω s f)

variable {D b ω d} {s : Set (AdelicGroupPoints F G)} {f g : AdelicGroupPoints F G → ℂ}

namespace HasExpansion

variable (h : D.HasExpansion b ω d)
  (hs : s = Set.univ ∨ ∃ o : Classes θ, s = o.val)

include h hs in
theorem continues (hf : IsAdelicTestFunction F G f) :
    D.chamber.Continues d (D.integrated b ω s f) (D.continued b ω d s f) := by
  obtain ⟨c, _, hΩ⟩ := h (tsupport f) hf.2.1
  obtain ⟨P, hp, _, ht⟩ := (hΩ f hf (subset_tsupport _)).1 s hs
  have hP : D.chamber.Continues d (D.integrated b ω s f) P :=
    ⟨hp, c, fun t htc => (ht t htc).2.2.1⟩
  unfold continued
  rw [hP.polynomial_eq]
  exact hP

include h hs in
theorem translate (hf : IsAdelicTestFunction F G f) (z : V D.torus)
    (hz : ∀ a, D.chamber.root a z = 0) (t : V D.torus) :
    D.continued b ω d s f (t + z) = D.continued b ω d s f t := by
  obtain ⟨c, _, hΩ⟩ := h (tsupport f) hf.2.1
  obtain ⟨P, hp, htrans, ht⟩ := (hΩ f hf (subset_tsupport _)).1 s hs
  have hP : D.chamber.Continues d (D.integrated b ω s f) P :=
    ⟨hp, c, fun t htc => (ht t htc).2.2.1⟩
  unfold continued
  rw [hP.polynomial_eq]
  exact htrans z hz t

include h hs in
theorem smul_add (hf : IsAdelicTestFunction F G f) (hg : IsAdelicTestFunction F G g) (a : ℂ) :
    D.continued b ω d s (a • f + g) =
      a • D.continued b ω d s f + D.continued b ω d s g := by
  obtain ⟨c, _, hΩ⟩ := h (tsupport f ∪ tsupport g)
    ((show IsCompact (tsupport f) from hf.2.1).union hg.2.1)
  obtain ⟨_, _, _, ht⟩ := (hΩ f hf ((subset_tsupport _).trans Set.subset_union_left)).1 s hs
  have hp := ((h.continues hs hf).smul a).add (h.continues hs hg)
  apply TraceFormula.Truncation.Chamber.Continues.polynomial_eq
  exact hp.congr ⟨c, fun t htc =>
    ((ht t htc).2.2.2 g hg ((subset_tsupport _).trans Set.subset_union_right) a).symm⟩

include h hs in
theorem zero : D.continued b ω d s 0 = 0 := by
  have h0 : IsAdelicTestFunction F G 0 := isAdelicTestFunction_zero
  have e := h.smul_add hs h0 h0 1
  rw [one_smul, zero_add, one_smul] at e
  exact (add_left_cancel ((add_zero _).trans e)).symm

/-- The geometric functional of a class or the total kernel, at any parameter. -/
def evaluation (t : V D.torus) : tests F G →ₗ[ℂ] ℂ where
  toFun f := D.continued b ω d s f.val t
  map_add' f g := by
    have e := h.smul_add hs (f := f.val) (g := g.val) f.property g.property 1
    rw [one_smul, one_smul] at e
    exact congrFun e t
  map_smul' a f := by
    have e := h.smul_add hs (f := f.val) (g := 0) f.property isAdelicTestFunction_zero a
    rw [add_zero, h.zero hs, add_zero] at e
    exact congrFun e t

include h in
theorem class_sum (Ω : Set (AdelicGroupPoints F G)) (hΩ : IsCompact Ω) :
    ∃ S : Finset (Classes θ), ∀ f : AdelicGroupPoints F G → ℂ,
      IsAdelicTestFunction F G f → Function.support f ⊆ Ω →
      (∀ o : Classes θ, o ∉ S → D.continued b ω d o.val f = 0) ∧
      (∑ o ∈ S, D.continued b ω d o.val f) = D.continued b ω d Set.univ f := by
  obtain ⟨c, S, hS⟩ := h Ω hΩ
  refine ⟨S, fun f hf hsub => ?_⟩
  have ht := (hS f hf hsub).2
  constructor
  · intro o ho
    have hz : D.chamber.Continues d (D.integrated b ω o.val f) 0 :=
      ⟨Submodule.zero_mem _, c, fun t htc => (ht t htc).1 o ho⟩
    exact hz.polynomial_eq
  · symm
    have hsum := TraceFormula.Truncation.Chamber.Continues.sum S
      (J := fun o => D.integrated b ω o.val f) (p := fun o => D.continued b ω d o.val f)
      (fun o _ => h.continues (.inr ⟨o, rfl⟩) hf)
    apply TraceFormula.Truncation.Chamber.Continues.polynomial_eq
    apply hsum.congr
    refine ⟨c, fun t htc => ?_⟩
    rw [Finset.sum_apply]
    exact (ht t htc).2

theorem evaluation_apply (t : V D.torus) (f : tests F G) :
    h.evaluation hs t f = D.continued b ω d s f.val t := rfl

theorem evaluation_congr (t : V D.torus) {f g : tests F G}
    (he : Adelic.average D.reductive f.val = Adelic.average D.reductive g.val) :
    h.evaluation hs t f = h.evaluation hs t g := by
  rw [evaluation_apply, evaluation_apply, continued, continued,
    D.integrated_congr b ω s he]

/-- The coarse decomposition holds at every parameter, in particular at the Weyl origin. -/
theorem evaluation_hasSum (t : V D.torus) (f : tests F G) :
    HasSum (fun o : Classes θ => h.evaluation (.inr ⟨o, rfl⟩) t f)
      (h.evaluation (s := Set.univ) (.inl rfl) t f) := by
  have hf : IsAdelicTestFunction F G f.val := f.property
  obtain ⟨S, hS⟩ := h.class_sum (tsupport f.val) hf.2.1
  obtain ⟨hz, he⟩ := hS f.val hf (subset_tsupport _)
  have e := congrFun he t
  rw [Finset.sum_apply] at e
  rw [evaluation_apply, ← e]
  exact hasSum_sum_of_ne_finset_zero (s := S) (fun o ho => congrFun (hz o ho) t)

end HasExpansion
end Ordinary.Truncation.Data
end Langlands.TraceFormula
