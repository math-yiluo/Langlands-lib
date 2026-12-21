import Langlands.TraceFormula.Ordinary.GLTwo

/-! # The single proper compression and its transfer in ordinary GL₂ -/

noncomputable section

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals
  Langlands.Endoscopy.RationalPullback Langlands.Global
  Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary.GLTwo

universe u v w

variable (F : Type u) [Field F] [NumberField F]

local notation "H" => AdelicGroupPoints F (ambient F)
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F (ambient F)

/-- The singleton family for the diagonal Levi with the upper Borel. -/
abbrev family (_ : Unit) : LeviDatum H Γ (MulEquiv.refl _) := levi F

abbrev Index := Σ l, RegularClass (family F l)

/-- The exchange in the proper summation. -/
def index : Index F := ⟨(), regular F⟩

theorem index_eq (i : Index F) : i = index F := by
  obtain ⟨⟨⟩, q⟩ := i
  rw [regular_eq F q]
  rfl

theorem sum_index (J : Index F → ℂ) :
    ∑ i : Index F, ((family F i.1).coefficient i.2.val : ℂ) * J i = 1 / 4 * J (index F) := by
  let _ : Subsingleton (Index F) := ⟨fun a b => (index_eq F a).trans (index_eq F b).symm⟩
  rw [Fintype.sum_subsingleton _ (index F), coefficient]
  norm_num

/-- The chosen representative differs from the exchange by a rational diagonal on the left. -/
theorem rep_mul_inv_mem (q : RegularClass (levi F)) :
    q.rep * (exchange F)⁻¹ ∈ (levi F).MF := by
  rw [regular_eq F q]
  exact Quotient.exact (Quotient.out_eq (exchangeClass F)).symm

/-- The actual value on forms is independent of the quotient representative. -/
theorem transfer_value (q : RegularClass (levi F))
    (h : ∀ x ∈ (levi F).MF ⊔ (levi F).UP, (1 : H →* Circle) x = 1)
    (φ : Functions ((levi F).MF ⊔ (levi F).UP)) (g : H) :
    (transfer (MulEquiv.refl _) 1 _ h q.rep 1 φ).val g = φ.val ((exchange F)⁻¹ * g) := by
  have hm : q.rep * (exchange F)⁻¹ ∈ ((levi F).MF ⊔ (levi F).UP).map
      (adjoint (MulEquiv.refl _) (exchange F)).toMonoidHom := by
    have hle := Subgroup.map_mono (f := (adjoint (MulEquiv.refl _) (exchange F)).toMonoidHom)
      (show (levi F).MF ≤ (levi F).MF ⊔ (levi F).UP from le_sup_left)
    rw [(exchange_mem F).2] at hle
    exact hle (rep_mul_inv_mem F q)
  have he := transfer_mul_left (MulEquiv.refl _) 1 _ h (exchange F) 1 _ hm φ g
  rw [inv_mul_cancel_right] at he
  rw [he, transfer_apply]
  simp [point]

section Terms

variable [MeasurableSpace (AdelicGroupPoints F (ambient F))]
  {ν : Measure (AdelicGroupPoints F (ambient F))}
  {HP : Unit → Type v} [∀ l, NormedAddCommGroup (HP l)] [∀ l, InnerProductSpace ℂ (HP l)]
  [∀ l, CompleteSpace (HP l)]
  {HQ : Index F → Type v} [∀ i, NormedAddCommGroup (HQ i)] [∀ i, InnerProductSpace ℂ (HQ i)]
  [∀ i, CompleteSpace (HQ i)]
  (P : ProperTerms ν (MulEquiv.refl _) 1 1
    (AdelicGroupPoints.rationalSubgroup F (ambient F)) (family F) HP HQ)

theorem transfer_on_forms :
    ∃ hT : ∀ x ∈ (P.RP ()).forms, P.transferOp (index F) x ∈ (P.RQ (index F)).forms,
      ∀ (x : (P.RP ()).forms) (g : H),
        ((P.RQ (index F)).eval ⟨P.transferOp (index F) x, hT x x.2⟩).val g =
          ((P.RP ()).eval x).val ((exchange F)⁻¹ * g) := by
  obtain ⟨hT, he⟩ := P.realizes (index F)
  refine ⟨hT, fun x g => ?_⟩
  rw [he x]
  exact transfer_value F (regular F) (P.trivial_ω ()) _ _

variable {X : Type w} (test : X → AdelicGroupPoints F (ambient F) → ℂ)
  (htest : ∀ f, Integrable (test f) ν)

/-- Test operator after the standard-direction intertwiner and exchange transfer,
compressed to the selected span. -/
def exchangeCompression (f : X) :
    selectedSpan (P.selected ()) →L[ℂ] selectedSpan (P.selected ()) :=
  summandCompression (selectedSpan (P.selected ()))
    (P.testOp test htest () f ∘L ((P.transferOp (index F)).trans
      (P.intertwiningOp (index F))).toContinuousLinearEquiv.toContinuousLinearMap)

theorem traceClassInput_iff : P.TraceClassInput test htest ↔
    ∀ f, IsTraceClass (exchangeCompression F P test htest f) := by
  constructor
  · exact fun h f => h (index F) f
  · intro h i f
    rw [index_eq F i]
    exact h f

theorem remainder_eq (f : X) :
    P.remainder test htest f = 1 / 4 * operatorTrace (exchangeCompression F P test htest f) :=
  sum_index F (fun i => operatorTrace (P.compression test htest i f))

end Terms

end Langlands.TraceFormula.Ordinary.GLTwo
