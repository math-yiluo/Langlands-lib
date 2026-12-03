import Langlands.TraceFormula.RestrictedTensor.Archimedean

/-! # Coefficients of an adelic representation compressed by finite-place operators -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.HarmonicAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.TraceFormula.RestrictedTensor

universe u uE uV

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [∀ p : Langlands.Global.FinitePlace F, MeasurableSpace (PlaceGroupPoints F G (.inr p))]
  [∀ p : Langlands.Global.FinitePlace F, BorelSpace (PlaceGroupPoints F G (.inr p))]
  (U : ∀ p : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
  (μp : ∀ p : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr p)))
  [∀ p, (μp p).IsHaarMeasure]
  {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : AdelicGroupPoints F G →* (E →L[ℂ] E))
  (hπn : ∀ a x, ‖π a x‖ = ‖x‖) (hπc : ∀ x, Continuous fun a => π a x)
  {V : Langlands.Global.FinitePlace F → Type uV} [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]
  {ρ : ∀ p, Representation ℂ (PlaceGroupPoints F G (.inr p)) (V p)}
  (hρ : ∀ p, IsAdmissible (ρ p)) (S : Finset (Langlands.Global.FinitePlace F))
  (ψ : ∀ p, Module.Dual ℂ (V p)) (w : ∀ p, V p)

local notation "Q" => unitProjection U μp π hπn hπc hρ S ψ w
local notation "ιp" => fun p : Langlands.Global.FinitePlace F => ofPlace F G (Sum.inr p)

/-- The coefficient of `x` and `Q† y`, for `Q x = x`, factors through the product of the
rank-one local coefficients at the places of `S` and the coefficient on their complement. -/
def UnitSpaceCoefficientProductIdentity : Prop :=
  ∀ (z : ∀ p : Langlands.Global.FinitePlace F, PlaceGroupPoints F G (.inr p)) (k : AdelicGroupPoints F G),
    (∀ p ∈ S, atPlace F G (.inr p) k = 1) →
    ∀ x ∈ unitSpace U μp π hπn hπc hρ S ψ w, ∀ y : E,
      inner ℂ (ContinuousLinearMap.adjoint Q y) (π ((S.toList.map fun p => ιp p (z p)).prod * k) x) =
        (∏ p ∈ S, ψ p (ρ p (z p) (w p))) * inner ℂ (ContinuousLinearMap.adjoint Q y) (π k x)

/-- The finite operator product commutes with the complementary adelic component. Its
rank-one compression supplies the local scalar product, and the adjoint supplies the
corresponding Hilbert coefficient. -/
theorem unitSpace_coefficient_product (hirr : ∀ p, (ρ p).IsIrreducible)
    (hsep : ∀ p, OccurrencesSeparate π (ιp p) (ρ p)) (hψw : ∀ p, ψ p (w p) = 1)
    (he : ∀ p, IsSmoothFiniteRank (ρ p) ((ψ p).smulRight (w p))) :
    UnitSpaceCoefficientProductIdentity U μp π hπn hπc hρ S ψ w := by
  intro z k hk x hx y
  set L := localProd μp π ιp hπn (continuous_ofPlace_orbit hπc) (fun p => (hρ p).1) S.toList
    (fun p => (ψ p).smulRight (w p)) with hL
  set P := tailProjection U π S with hP
  let B := (S.toList.map fun p => π (ιp p (z p))).prod
  let a := (S.toList.map fun p => ιp p (z p)).prod * k
  let c := ∏ p ∈ S, ψ p (ρ p (z p) (w p))
  have hπa : π a = B * π k := by
    simp only [a, B, map_mul, map_list_prod, List.map_map, Function.comp_def]
  have hHecke := isHecke_rankOne μp hρ ψ w hirr he
  have hPL : Commute P L := localProd_comm_tailProjection U μp π hπn hπc hρ ψ w hirr hsep he S
  have hPB : Commute P B := by
    refine Commute.list_prod_right _ _ fun X hX => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hX
    exact (tailProjection_ofPlace U hπn (Finset.mem_toList.mp hp) _).symm
  have hkL : Commute (π k) L :=
    localProd_commute_of_commute μp π ιp hπn (continuous_ofPlace_orbit hπc) (fun p => (hρ p).1)
      hsep (fun p _ => hHecke p) _ fun p hp g => by
        have hc := IsotypicTrace.ofPlace_mul_comm F G p g (hk p (Finset.mem_toList.mp hp))
        rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, ← map_mul, ← map_mul,
          hc]
  have hsand := localProd_sandwich μp π ιp hπn (continuous_ofPlace_orbit hπc)
    (fun p => (hρ p).1) hsep ofPlace_act_comm (Finset.nodup_toList S) (fun p _ => hHecke p)
  have hLL : L * L = L := by
    simpa only [← hL, map_one, Module.End.one_apply, hψw, List.map_const', List.prod_replicate,
      one_pow, one_mul, one_smul] using hsand (fun _ => 1)
  have hLBL : L * (B * L) = c • L := by
    simpa only [← hL, B, c, Finset.prod_map_toList] using hsand z
  have hQk : Q * (π k * Q) = L * (P * (π k * P)) := by
    change L * P * (π k * (L * P)) = _
    calc
      _ = (L * L) * (P * (π k * P)) := by
        simp only [mul_assoc]
        rw [hkL.left_comm, hPL.left_comm]
      _ = _ := by rw [hLL]
  have hQa : Q * (π a * Q) = c • (Q * (π k * Q)) := by
    rw [hπa, hQk]
    change L * P * ((B * π k) * (L * P)) = _
    calc
      _ = (L * (B * L)) * (P * (π k * P)) := by
        simp only [mul_assoc]
        rw [hPB.left_comm, hkL.left_comm, hPL.left_comm]
      _ = _ := by rw [hLBL, smul_mul_assoc]
  have hxQ := unitProjection_apply_of_mem U μp π hπn hπc hρ S ψ w hx
  have hvalue := congrArg (fun A : E →L[ℂ] E => A x) hQa
  simp only [mul_apply_eq_comp, smul_apply, hxQ] at hvalue
  change inner ℂ (ContinuousLinearMap.adjoint Q y) (π a x) =
    c * inner ℂ (ContinuousLinearMap.adjoint Q y) (π k x)
  simp only [ContinuousLinearMap.adjoint_inner_left, hvalue, inner_smul_right]

end Langlands.TraceFormula.RestrictedTensor
