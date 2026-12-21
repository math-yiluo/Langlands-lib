import Langlands.TraceFormula.GeometricKernel.SmoothLift
import Langlands.TraceFormula.GeometricKernel.Evaluation

/-! # The ordinary geometric functional on norm-one restrictions -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary.Truncation

open GroupScheme Global AdelicGroupPoints GeometricKernel GeometricKernel.Adelic
  RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left]

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G

/-- Restriction of ambient adelic tests to the norm-one subgroup. -/
def restrictTest (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] :
    tests F G →ₗ[ℂ] (normOneSubgroup F G → ℂ) where
  toFun f x := f.val x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Actual functions on the norm-one subgroup obtained by restriction. -/
abbrev restrictions (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] :=
  LinearMap.range (restrictTest F G)

variable [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)

/-- Extend a restriction by a normalized smooth weight along the positive centre. -/
def liftTest : restrictions F G →ₗ[ℂ] tests F G where
  toFun f := ⟨fun x => smoothWeight hG (centreCoordinates hG x).1 *
    f.val (canonicalNormOneProjection hG x), by
      obtain ⟨f, g, rfl⟩ := f
      exact fibreLift_isTest hG (f := g.val) g.property⟩
  map_add' f g := Subtype.ext (funext fun x => mul_add _ _ _)
  map_smul' a f := Subtype.ext (funext fun x => mul_left_comm _ a _)

theorem liftTest_apply (f : tests F G) :
    (liftTest hG ((restrictTest F G).rangeRestrict f)).val =
      fibreLift hG (smoothWeight hG) f.val := rfl

variable [IsAffineHom G.X.hom]

theorem average_liftTest (f : restrictions F G) (x : H) :
    average hG (liftTest hG f).val x.val = f.val x := by
  obtain ⟨f, g, rfl⟩ := f
  change average hG (fibreLift hG (smoothWeight hG) g.val) x.val = g.val x.val
  rw [average_fibreLift hG (integral_smoothWeight hG), normOnePullback_apply]

namespace Data

variable (D : Data F G)

attribute [local instance] Data.mono

/-- The ordinary polynomial computed from any representative via the smooth lift. -/
theorem polynomial_eq_continued (s : Set A) (f : A → ℂ) :
    D.polynomial s f = D.continued D.identityAction 1 D.degree s
      (fibreLift D.reductive (smoothWeight D.reductive) f) := by
  unfold polynomial continued
  rw [D.truncated_eq_fibreLift s f (integral_smoothWeight D.reductive)]

variable {D} (h : D.HasExpansion D.identityAction 1 D.degree)
  {s : Set (AdelicGroupPoints F G)} (hs : s = Set.univ ∨ ∃ o : Classes (Iso.refl G), s = o.val)

include h hs in
theorem polynomial_continues {f : A → ℂ} (hf : IsAdelicTestFunction F G f) :
    D.chamber.Continues D.degree (D.truncated s f) (D.polynomial s f) := by
  rw [polynomial_eq_continued, D.truncated_eq_fibreLift s f (integral_smoothWeight D.reductive)]
  exact h.continues hs (fibreLift_isTest D.reductive hf)

/-- Evaluation at the Weyl origin of the ordinary geometric polynomial. -/
def normOneEvaluation : restrictions F G →ₗ[ℂ] ℂ :=
  (h.evaluation hs D.origin).comp (liftTest D.reductive)

theorem normOneEvaluation_apply (f : tests F G) :
    normOneEvaluation h hs ((restrictTest F G).rangeRestrict f) = D.valueOn s f.val := by
  rw [valueOn, polynomial_eq_continued]
  rfl

theorem normOneEvaluation_total (f : tests F G) :
    normOneEvaluation h (s := Set.univ) (.inl rfl) ((restrictTest F G).rangeRestrict f) =
      D.value f.val := normOneEvaluation_apply h _ f

theorem normOneEvaluation_hasSum (f : restrictions F G) :
    HasSum (fun o : Classes (Iso.refl G) => normOneEvaluation h (.inr ⟨o, rfl⟩) f)
      (normOneEvaluation h (s := Set.univ) (.inl rfl) f) :=
  h.evaluation_hasSum D.origin (liftTest D.reductive f)

include h in
theorem polynomial_class_sum (Ω : Set H) (hΩ : IsCompact Ω) :
    ∃ S : Finset (Classes (Iso.refl G)), ∀ f : A → ℂ, IsAdelicTestFunction F G f →
      Function.support (fun x : H => f x.val) ⊆ Ω →
      (∀ o : Classes (Iso.refl G), o ∉ S → D.polynomial o.val f = 0) ∧
      (∑ o ∈ S, D.polynomial o.val f) = D.polynomial Set.univ f := by
  obtain ⟨C, hc, hC⟩ := exists_support_fibreLift D.reductive Ω hΩ
  obtain ⟨S, hS⟩ := h.class_sum C hc
  refine ⟨S, fun f hf hsub => ?_⟩
  simp only [polynomial_eq_continued]
  exact hS _ (fibreLift_isTest D.reductive hf) (hC f hsub)

include h in
theorem value_class_sum (Ω : Set H) (hΩ : IsCompact Ω) :
    ∃ S : Finset (Classes (Iso.refl G)), ∀ f : A → ℂ, IsAdelicTestFunction F G f →
      Function.support (fun x : H => f x.val) ⊆ Ω →
      (∀ o : Classes (Iso.refl G), o ∉ S → D.valueOn o.val f = 0) ∧
      (∑ o ∈ S, D.valueOn o.val f) = D.value f := by
  obtain ⟨S, hS⟩ := polynomial_class_sum h Ω hΩ
  refine ⟨S, fun f hf hsub => ?_⟩
  obtain ⟨hz, he⟩ := hS f hf hsub
  have e := congrFun he D.origin
  rw [Finset.sum_apply] at e
  exact ⟨fun o ho => congrFun (hz o ho) D.origin, e⟩

end Data
end Langlands.TraceFormula.Ordinary.Truncation
