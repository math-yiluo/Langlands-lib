import Langlands.Stabilization.StandardModel.CriticalBalance

/-! # Proof of the critical trace identities -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data

namespace Langlands.Stabilization.StandardModel

open Global Endoscopy.Generic Endoscopy.Tempered Coefficient FibreComparison TwistedBalance
open CriticalBalance

universe u i w v r

/-- Distribute a rational trace weight `b` and a rational normalization `k` over a
component sum in the order operator minus endoscopic: when `b * k * a x` is `c` on `S`
and `0` off `S`, the result is `c` times the signed sum over `S`. -/
private theorem collect_weights (C : ComponentTerms.{0,0}) (S : Finset C.S)
    (b k c : ℚ) (a : C.S → ℚ) (hw : ∀ x, b * k * a x = if x ∈ S then c else 0)
    (f : C.H) :
    (b : ℂ) * -(((k : ℝ) : ℂ) *
      ∑ x, ((a x : ℝ) : ℂ) * ((C.sign x : ℤ) : ℂ) * (C.op x f - C.endo (C.sPsi * x) f)) =
      (c : ℂ) * C.signedSum S f := by
  simp only [Complex.ofReal_ratCast, mul_neg, ← mul_assoc, Finset.mul_sum,
    ← Finset.sum_neg_distrib, ComponentTerms.signedSum]
  have hc (x : C.S) : (b : ℂ) * (k : ℂ) * (a x : ℂ) = if x ∈ S then (c : ℂ) else 0 := by
    simpa only [Rat.cast_mul, apply_ite Rat.cast, Rat.cast_zero] using
      congrArg (fun z : ℚ => (z : ℂ)) (hw x)
  refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm.trans ?_
  · intro x _ hx
    rw [hc x, ite_eq_right hx, zero_mul, zero_mul, neg_zero]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [hc x, ite_eq_left hx, ← mul_neg, neg_sub]

section

variable {F : Type} [Field F] [NumberField F]
    {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
    {W : Type w} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {B : HeckeSystem Z E} {P : HeckeParameter Z K A N} {C' : ℝ → B.Classes}
    (J : B.SimpleFamily P C' L a) (φ : LinearParameters A N)
    (M : ∀ e : J.simple, J.system.Test e.val →ₗ[ℂ] ℂ)
variable (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{v,r,0})
    (h : SigmaStatement) {V : Type v} [Group V] {D : MatrixLGroup V} {R : Type r} [Group R]
    {ψ : ParameterImage D R} {p : FinitePlace F}
    (g : J.simple) (X : ComponentForms ψ (B.Y g.val).D (J.σ g.val) p)

/-- The weighted difference at a simple datum carrying `Weighted` data is `c` times
the signed sum over `S` at the member of the family. -/
private theorem at_datum (hb : Balanced J φ M) (S : Finset (X.terms hs ha).S) (c : ℚ)
    (hw : Weighted J φ M hs ha h g X S c) (Y : J.system.Fam) :
    difference J φ M g.val Y = (c : ℂ) * (X.terms hs ha).signedSum S (J.system.member g.val Y) := by
  obtain ⟨b, k, hi, hc, hprod⟩ := hw
  rw [hb.simple, hi, ← neg_sub]
  refine (congrArg (fun z : ℂ => (b : ℂ) * -z) (hc.difference (J.system.member g.val Y))).trans ?_
  exact collect_weights (X.terms hs ha) S b k c
    (fun x => X.barred.iPsi h.1 (ψ.barredEquiv X.barred x)) hprod (J.system.member g.val Y)

/-- Under `Away` for a finite set `S` of data, the full trace sum is the finite sum of
the weighted differences over `S`. -/
private theorem reduce_sum (hb : Balanced J φ M) {S : Finset E} (hoff : Away J φ M S)
    (Y : J.system.Fam) :
    ∑' e, J.traced (P.t φ) (P.c φ) e Y = ∑ e ∈ S, difference J φ M e Y := by
  refine (hb.total Y S ?_).tsum_eq
  intro e he
  by_cases hem : e ∈ J.simple
  · have h := hb.simple ⟨e, hem⟩ Y
    rw [hoff ⟨e, hem⟩ he, sub_self, mul_zero] at h
    exact h
  · exact hb.other e hem Y

end

/-- The spectral side with one extra piece is the ordinary spectral side plus that piece. -/
private theorem add_piece {C : ComponentTerms.{0,0}} (Q : MokSummed.GlobalFamilies.{0,0,i,i} C)
    (extra : Q.Fam → ℂ) (Y : Q.Fam) :
    (Q.spectralWith extra).lhs Y = Q.spectral.lhs Y + extra Y :=
  (Fintype.sum_option (fun j : Option Q.Gs => (Q.spectralWith extra).piece j Y)).trans (add_comm _ _)

/-- For generic component terms with a trivial component group, the signed sum over the
whole group with weight `-1/8` is the negative of the companion piece built from a form
that agrees with the endoscopic side at `1`. -/
private theorem companion_value {C : ComponentTerms.{0,0}} (hg : C.Generic)
    (hsub : Subsingleton C.S) (levi : C.H → ℂ) (hl : ∀ f, C.endo 1 f = levi f) (f : C.H) :
    ((-1 / 8 : ℚ) : ℂ) * C.signedSum Finset.univ f = -(1 / 8 * (levi f - C.op 1 f)) := by
  have hu : (Finset.univ : Finset C.S) = {1} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact hsub.elim _ _
  rw [ComponentTerms.signedSum_of_generic hg, hu, Finset.sum_singleton, hl]
  push_cast
  rw [neg_div, neg_mul]

set_option maxHeartbeats 500000 in
/-- The critical trace identities: the weighted difference at one datum, the ordinary
identity when only the main datum survives, and the doubled identity in which the
companion piece cancels the difference at the second datum. -/
theorem criticalBalance : CriticalBalanceStatement.{u,i,w,v,r} := by
  intro F _ _ K _ _ _ A N Z E W _ _ L a B P C' J φ M hs ha h V _ D R _ ψ p g X U he Q hb hQ
  have hg := at_datum J φ M hs ha h g X hb
  refine ⟨hg, ?_, ?_⟩
  · intro c hw hoff C Q' Y
    exact (hQ Y).trans ((reduce_sum J φ M hb hoff Y).trans
      ((Finset.sum_singleton _ _).trans (hg _ c hw Y)))
  · intro V' _ D' R' _ ψ' p' d X' levi hne hw hw' hoff hgen hsub hl C Q' extra Y
    have hd := at_datum J φ M hs ha h d X' hb _ _ hw' Y
    have hc := companion_value (C := X'.terms hs ha) hgen hsub levi hl (J.system.member d.val Y)
    have hd' : difference J φ M d.val Y = -extra Y := hd.trans hc
    have hm := hg _ _ hw Y
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hm
    refine (add_piece Q extra Y).trans ?_
    have ht := (hQ Y).trans (reduce_sum J φ M hb hoff Y)
    have hn : g.val ∉ ({d.val} : Finset E) := by simpa using hne
    rw [Finset.sum_insert hn, Finset.sum_singleton, hd'] at ht
    refine (congrArg (· + extra Y) ht).trans ?_
    rw [add_assoc, neg_add_cancel, add_zero]
    exact hm

end Langlands.Stabilization.StandardModel
