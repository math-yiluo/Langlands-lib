import Langlands.Stabilization.StandardModel.ExceptionalFamilies

/-! # Separation and the rank-one exceptional comparison -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data

namespace Langlands.Stabilization.StandardModel

open Global Endoscopy.Generic Endoscopy.Tempered Coefficient FibreComparison TwistedBalance
open CriticalBalance MokComponents ExceptionalFamilies

universe u i w r k

private theorem separate (hb : PositiveCharacters.BlockVanishing.{k,i})
    {C : ComponentTerms.{0,0}} (S : SpectralSide.{0,0,i,i} C)
    {I : Type k} (χ : I → S.Fam → ℂ) (c : I → ℝ) (part : I → S.J)
    (hn : ∀ l, 0 ≤ c l)
    (hp : ∀ j Y, S.piece j Y = ∑' l, if part l = j then (c l : ℂ) * χ l Y else 0)
    (hf : ∀ Y, (Function.support fun l => (c l : ℂ) * χ l Y).Finite)
    {V : Type} (hi : ∀ l, ∃ R : PositiveCharacters.OrbitBlock V χ c, l ∈ R.indices)
    (hz : ∀ Y, S.lhs Y = 0) : (∀ l, c l = 0) ∧ ∀ j Y, S.piece j Y = 0 := by
  have hsum (Y : S.Fam) : ∑' l, (c l : ℂ) * χ l Y = 0 := by
    let U := (hf Y).toFinset
    have ho (l : I) (hl : l ∉ U) : (c l : ℂ) * χ l Y = 0 := by
      exact not_ne_iff.mp fun hn => hl ((hf Y).mem_toFinset.mpr hn)
    have hj (j : S.J) : S.piece j Y = ∑ l ∈ U, if part l = j then (c l : ℂ) * χ l Y else 0 := by
      rw [hp]
      exact tsum_eq_sum (fun l hl => by simp [ho l hl])
    rw [tsum_eq_sum ho, ← hz Y, SpectralSide.lhs]
    simp only [hj]
    rw [Finset.sum_comm]
    simp
  have hc (l : I) : c l = 0 := by
    obtain ⟨R, hl⟩ := hi l
    exact hb χ c hn hf hsum R l hl
  exact ⟨hc, fun j Y => by simp [hp, hc]⟩

private theorem augmented {C : ComponentTerms.{0,0}} (Q : MokSummed.GlobalFamilies.{0,0,i,i} C)
    (c : ℚ) (h : ∀ Y, Q.spectral.lhs Y = ((-c : ℚ) : ℂ) * C.signedSum Finset.univ (Q.member Y))
    (Y : Q.Fam) : (Q.spectralWith (correction Q c)).lhs Y = 0 := by
  have he : (Q.spectralWith (correction Q c)).lhs Y = Q.spectral.lhs Y + correction Q c Y :=
    (Fintype.sum_option (fun j : Option Q.Gs =>
      (Q.spectralWith (correction Q c)).piece j Y)).trans (add_comm _ _)
  rw [he]
  erw [h Y, correction, Rat.cast_neg, neg_mul, neg_add_cancel]

private theorem construct (C : ComponentTerms.{0,0}) (T : Distributions C.H) (b : ℚ)
    (hb : 0 < b) (hz : ∀ f, T.zeroR f = 0) (hs : ∀ f, C.signedSum Finset.univ f = 0)
    (hd : ∀ f, T.zeroS f - T.zeroR f = ((b : ℝ) : ℂ) * ∑ x,
      ((-1 / 4 : ℝ) : ℂ) * ((C.sign x : ℤ) : ℂ) * (C.op x f - C.endo (C.sPsi * x) f)) :
    (∀ f, T.zeroR f = 0 ∧ T.zeroS f = 0) ∧ Arthur C T b ∧
    (b = (Nat.card C.S : ℚ)⁻¹ → C.Generic →
      ∀ {I : Type} [Fintype I] (odd : I → Bool) (loc : Components odd ≃* C.S), Mok C T odd loc) := by
  have hS (f : C.H) : T.zeroS f = 0 := by
    have h : ∑ x, ((-1 / 4 : ℝ) : ℂ) * ((C.sign x : ℤ) : ℂ) *
        (C.op x f - C.endo (C.sPsi * x) f) = -((-1 / 4 : ℝ) : ℂ) * C.signedSum Finset.univ f := by
      rw [ComponentTerms.signedSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_assoc, neg_mul, ← mul_neg, ← mul_neg, neg_sub]
    simpa only [hz, sub_zero, h, hs, mul_zero] using hd f
  refine ⟨fun f => ⟨hz f, hS f⟩, ?_, ?_⟩
  · exact ⟨{ C := C, trR := T.zeroR, zeroS := T.zeroS, Cpsi := b, Cpsi_pos := by exact_mod_cast hb,
             iPsi := -1 / 4, iPsi_ne_zero := by norm_num, zeroS_sub_trR := hd,
             trR_eq_zero := hz, zeroS_eq_zero := hS }, rfl, HEq.rfl, HEq.rfl, rfl, rfl⟩
  · intro he hg I _ odd loc
    refine ⟨{ C := C, generic := hg, loc := loc, zeroS := T.zeroS, trR := T.zeroR,
              iPsi := fun _ => -1 / 4, iPsi_eq := fun _ => rfl, expansion := ?_,
              trR_eq_zero := hz, zeroS_eq_zero := hS }, rfl, HEq.rfl, HEq.rfl⟩
    intro f
    rw [hd, he, Nat.card_eq_fintype_card]
    push_cast
    rw [one_div]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [mul_comm (-1 / 4 : ℂ)]

set_option maxHeartbeats 1000000 in
theorem exceptionalFamilies : ExceptionalFamiliesStatement.{u,i,w,r,k} := by
  intro hr hb F _ _ K _ _ _ A N Z E W _ _ L a B P C' J φ M hs ha h g D R _ ψ p X hc block
    U he hg hid ha' Q b c T S H _ hp hf hi
  have hiota : B.iota g.val ≠ 0 := by
    rw [J.coefficient]
    exact_mod_cast (J.positive g).ne'
  have hD : arthurCoefficient D ≠ 0 := by
    intro hz
    exact hiota (by rw [hc.coefficient, hz, Rat.cast_zero])
  have : Finite (J.datum g.val).Out := by
    rcases finite_or_infinite (J.datum g.val).Out with hfin | hinf
    · exact hfin
    · exact (hD (by simp [arthurCoefficient, Nat.card_eq_zero_of_infinite])).elim
  have : Finite ψ.Components := X.components.finite
  have hbpos : 0 < b := by
    unfold b classicalConstant
    rw [Subgroup.index_eq_card]
    exact mul_pos (by exact_mod_cast Nat.card_pos) (inv_pos.mpr (by exact_mod_cast Nat.card_pos))
  have hcn : (c : ℂ) ≠ 0 := by
    unfold c
    exact_mod_cast div_ne_zero (mul_ne_zero hD hbpos.ne') (by norm_num : (4 : ℚ) ≠ 0)
  have hrank := hr.2 h ψ X.barred block
  have hx (x : ψ.Components) : X.barred.iPsi h.1 (ψ.barredEquiv X.barred x) = -1 / 4 :=
    (hrank.2 _).1
  have hell : (X.terms hs ha).ell = Finset.univ := by
    ext x
    refine (hc.terms.2.1 x).trans ?_
    exact iff_of_true (hrank.1.symm ▸ Set.mem_univ _) (Finset.mem_univ _)
  have hw : Weighted J φ M hs ha h g X (X.terms hs ha).ell (-c) := by
    refine ⟨arthurCoefficient D, b, hc.coefficient, hc.compared, ?_⟩
    intro x
    rw [hell, ite_eq_left (Finset.mem_univ _)]
    refine (congrArg (fun q : ℚ => arthurCoefficient D * b * q) (hx x)).trans ?_
    unfold c
    ring
  have htotal : ∀ Y, S.lhs Y = 0 := by
    apply augmented Q c
    intro Y
    exact (hid.ordinary _ hw ha' Y).trans (by rw [hell])
  obtain ⟨hcz, hpiece⟩ := separate hb S H.character H.c H.part H.nonneg hp hf hi htotal
  refine ⟨htotal, hcz, ?_⟩
  have hz (f : (X.terms hs ha).H) : T.zeroR f = 0 := by
    obtain ⟨Y, rfl⟩ := he f
    have hzero : B.iota g.val * T.zeroR (J.system.member g.val Y) = 0 :=
      hpiece (some ⟨g,hg⟩) Y
    exact (mul_eq_zero.mp hzero).resolve_left hiota
  have hsum (f : (X.terms hs ha).H) : (X.terms hs ha).signedSum Finset.univ f = 0 := by
    obtain ⟨Y, rfl⟩ := he f
    exact (mul_eq_zero.mp (show (c : ℂ) * (X.terms hs ha).signedSum Finset.univ
      (J.system.member g.val Y) = 0 from hpiece none Y)).resolve_left hcn
  have hpair := construct (X.terms hs ha) T b hbpos hz hsum (by
    intro f
    refine (hc.compared.difference f).trans ?_
    refine congrArg (fun z : ℂ => ((b : ℝ) : ℂ) * z) (Finset.sum_congr rfl fun x _ => ?_)
    have heq : FibreComparison.i X h x = -1 / 4 := by
      refine (congrArg (fun q : ℚ => (q : ℝ)) (hx x)).trans ?_
      norm_num
    exact congrArg (fun v : ℝ => (v : ℂ) * (((X.terms hs ha).sign x : ℤ) : ℂ) *
      ((X.terms hs ha).op x f - (X.terms hs ha).endo ((X.terms hs ha).sPsi * x) f)) heq)
  refine ⟨hpair.1, hpair.2.1, fun hout => hpair.2.2 ?_⟩
  have htop : outerStabilizer (J.datum g.val) ψ = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    rw [hout.elim x 1]
    exact Subgroup.one_mem _
  unfold b classicalConstant
  rw [Subgroup.index_eq_one.mpr htop, Nat.cast_one, one_mul]
  rfl

end Langlands.Stabilization.StandardModel
