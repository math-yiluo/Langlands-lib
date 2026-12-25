import Langlands.Stabilization.Spectral.SpectralTriplets

/-! # Summing the parameter expansions in triplet descent -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Stabilization.Spectral

open Descent Coefficient

universe u v w

variable {F : Type} [Field F] [NumberField F] {W : Type} [Group W] [TopologicalSpace W]

/-- Commute the finite sum over fixed lifts with one convergent series. -/
theorem hasSum_centralSum {s : LeviSeries F W} (hs : Finite s.Fixed)
    {X : Type*} {f : s.Parameter → ℂ} {g : s.Parameter → X → ℂ}
    (h : ∀ y, HasSum (g y) (f y)) :
    HasSum (fun x => centralSum s (fun y => g y x)) (centralSum s f) := by
  let _ := Fintype.ofFinite s.Fixed
  let b (x : s.Fixed) : ℂ := iLevi (s.D (s.project x)) s.E
  simp only [centralSum, finsum_eq_sum_of_fintype]
  exact hasSum_sum (s := Finset.univ) (f := fun x z => b x * g (s.project x) z)
    (a := fun x => b x * f (s.project x)) fun x _ => (h (s.project x)).mul_left (b x)

theorem ExpandsAtLabels.hasSum {s : LeviSeries F W} {f : s.Parameter → ℂ}
    {L : Type v} {P : Type w} {g : s.Parameter → L → P → ℂ} (h : ExpandsAtLabels s f g)
    (hs : Finite s.Fixed) :
    HasSum (fun l => ∑' p, centralSum s (fun y => g y l p)) (centralSum s f) := by
  refine (hasSum_centralSum hs (g := fun y l => ∑' p, g y l p) fun y => (h y).2).congr_fun ?_
  intro l
  exact (hasSum_centralSum hs (g := fun y => g y l) fun y => ((h y).1 l).hasSum).tsum_eq

namespace SpectralTriplets

variable {J : Type u} {M : Type} {U : M → Type u} {T : SpectralTriplets F W J M U}
  {z : J → ℂ} {n : M → ℕ} {b : ∀ m, U m → ℂ} {f : T.O → ℂ}

private theorem Nonrelevant.zero {X : T.R → Type w}
    {g : ∀ r, (T.s (.inr r)).Parameter → X r → ℂ} (h : T.Nonrelevant f X g)
    (hs : ∀ k, Finite (T.s k).Fixed) (r : T.R) :
    (T.s (.inr r)).unprimed (T.atClass f (.inr r)) = 0 := by
  have he := (hasSum_centralSum (hs (.inr r)) (h r).1).tsum_eq
  change ((T.s (.inr r)).weight : ℂ) * centralSum _ _ = 0
  rw [← he]
  simp only [(h r).2, tsum_zero, mul_zero]

private theorem Weights.first [Fintype J] (h : T.Weights z n b) (f : T.O → ℂ)
    (hH : ∀ j, Finite (T.H j)) :
    ∑ j, z j * T.proper f j =
      ∑ᶠ i, ((T.d (T.p i)).firstWeight : ℂ) * f (T.p i) := by
  let _ : ∀ j, Fintype (T.H j) := fun j => Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  refine Fintype.sum_congr _ _ fun j => ?_
  rw [proper, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun a => ?_
  rw [TripletBlock.firstWeight, Rat.cast_div, Rat.cast_natCast, h.ambient,
    div_eq_mul_inv, mul_assoc]

private theorem Weights.third [Fintype M] [∀ m, Fintype (U m)]
    (h : T.Weights z n b) (f : T.O → ℂ)
    (hz : ∀ r, (T.s (.inr r)).unprimed (T.atClass f (.inr r)) = 0) :
    ∑ᶠ k, (T.s k).unprimed (T.atClass f k) =
      ∑ m, (n m : ℂ)⁻¹ * ∑ a, b m a * centralSum (T.series m a) (T.atClass f (.inl ⟨m, a⟩)) := by
  let _ := Fintype.ofFinite T.R
  rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [hz, Finset.sum_const_zero, add_zero]
  refine Fintype.sum_congr _ _ fun m => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun a => ?_
  change ((T.series m a).weight : ℂ) * centralSum _ _ = _
  have hw := h.weyl m a
  rw [LeviSeries.weight, Rat.cast_div, Rat.cast_natCast, h.levi, hw,
    div_eq_mul_inv, mul_assoc, mul_left_comm (b m a)]

end SpectralTriplets

private theorem finite_fibres {A : Type*} {B : A → Type*} (h : Finite (Σ a, B a))
    (a : A) : Finite (B a) := by
  exact Finite.of_injective (Sigma.mk a : B a → Sigma B) fun _ _ he =>
    eq_of_heq (Sigma.mk.inj he).2

/-- Apply VI.6.5 and then expand the third presentation over the labels. -/
theorem spectralTripletDescent : SpectralTripletDescentStatement.{u,v,w} := by
  intro hd F _ _ W _ _ J M U _ _ _ T z n b h f L P g he X t ht
  obtain ⟨hi, _, hk, hsum⟩ := hd T.d T.s T.p T.q T.forget T.presents T.transport
  have hH := finite_fibres hi
  have hs := finite_fibres hk
  have ha (m : M) : HasSum (T.atLabel b g m)
      (∑ a, b m a * centralSum (T.series m a) (T.atClass f (.inl ⟨m, a⟩))) := by
    exact hasSum_sum (s := Finset.univ)
      (f := fun a l => b m a * ∑' p, centralSum (T.series m a) (fun y => g m a y l p))
      (a := fun a => b m a * centralSum (T.series m a) (T.atClass f (.inl ⟨m, a⟩)))
      fun a _ => ((he m a).hasSum (hs (.inl ⟨m, a⟩))).mul_left (b m a)
  refine ⟨hH, hs, ha, ?_⟩
  obtain ⟨h₁, h₂⟩ := hsum f
  refine (h.first f hH).trans (h₁.trans (h₂.trans ((h.third f (ht.zero hs)).trans ?_)))
  exact Fintype.sum_congr _ _ fun m => congrArg ((n m : ℂ)⁻¹ * ·) (ha m).tsum_eq.symm

end Langlands.Stabilization.Spectral
