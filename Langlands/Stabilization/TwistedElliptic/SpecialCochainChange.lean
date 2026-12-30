import Langlands.Stabilization.TwistedElliptic.SpecialInnerComparison
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormReduction
import Langlands.Stabilization.TwistedElliptic.SpecialCentreProof
import Langlands.Stabilization.TwistedElliptic.SpecialFactorization
import Langlands.Stabilization.TwistedElliptic.RationalGeometricFactors
import Langlands.Stabilization.TwistedElliptic.CriterionCentral

/-! # The geometric difference of central descent cochains -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 Adelic Centralizer

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {D : TwistedInnerForm θ L} {q r y : Geom L.group}
  {b b' : Gal F → Geom L.group}

/-- A central cochain giving the descent of a special point agrees with
its special pair cochain modulo the stable group. -/
theorem LPair.Special.ratio_of_descent {A : LPair D} (ha : A.Special) (hA : A.point = q)
    (hb : D.Descent q b) (hz : ∀ σ, b σ ∈ L.centerJ q) (σ : Gal F) :
    A.a σ * (b σ)⁻¹ ∈ L.I q := by
  subst q
  obtain ⟨c, hc, d, hd, he⟩ := LPair.special_decomposition specialCentre A ha σ
  have h := (specialCentre L A.point A.quasiSemisimple)
  let C := geomChart L.twist
  have hh : C.conj d A.point = C.conj (b σ) A.point := by
    have hconj : C.conj (A.a σ) A.point = C.conj (b σ) A.point :=
      mul_left_cancel ((A.descent σ).symm.trans (hb σ))
    rwa [he, C.conj_mul, h.2.1 c hc] at hconj
  rw [he, mul_assoc]
  refine mul_mem hc (h.2.2.2 _ (mul_mem hd (inv_mem (hz σ))) ?_)
  change C.conj (d * (b σ)⁻¹) A.point = A.point
  rw [C.conj_mul, hh, ← C.conj_mul, mul_inv_cancel]
  exact (C.centralizer A.point).one_mem

namespace TwistedInnerForm.Identifies

private theorem central_change (h : D.Identifies q r y)
    (hb : D.Descent q b) (hz : ∀ σ, b σ ∈ L.centerJ q)
    (hb' : D.Descent r b') (hz' : ∀ σ, b' σ ∈ L.centerJ r) (σ : Gal F) :
    y⁻¹ * b σ * (σ • y⁻¹)⁻¹ * (b' σ)⁻¹ ∈ L.I r := by
  obtain ⟨B, A, hB, hA, hBs, hAs, he⟩ := h.symm.2
  have ha := h.conj_mem (inv_mem (hAs.ratio_of_descent hA hb hz σ))
  have hd := hBs.ratio_of_descent hB hb' hz' σ
  have hc := mul_mem (mul_mem ha (he σ)) hd
  convert hc using 1
  group

/-- The discrepancy of the adjusted conjugator with respect to the two
central cochains lies in the target stable group. -/
theorem adjusted_change (h : D.Identifies q r y) (M : StableModel L r) (k : Geom M.I)
    (hb : D.Descent q b) (hz : ∀ σ, b σ ∈ L.centerJ q)
    (hb' : D.Descent r b') (hz' : ∀ σ, b' σ ∈ L.centerJ r) (σ : Gal F) :
    let f := onPoints M.i k * y⁻¹
    (b' σ)⁻¹ * (f * b σ * (σ • f)⁻¹) ∈ L.I r := by
  have hk : onPoints M.i k ∈ L.I r := by rw [← M.range_onPoints]; exact ⟨k, rfl⟩
  have ha := h.central_change hb hz hb' hz' σ
  have ht : (onPoints M.i k * y⁻¹) * b σ * (σ • (onPoints M.i k * y⁻¹))⁻¹ *
      (b' σ)⁻¹ ∈ L.I r := by
    have hc := QuasiSplitChart.commute_I_of_centerJ (hz' σ) (M.smul_mem σ hk)
    rw [smul_mul', mul_inv_rev, mul_assoc, mul_assoc, mul_assoc, mul_assoc, ← hc.inv_inv.eq]
    convert mul_mem (mul_mem hk ha) (inv_mem (M.smul_mem σ hk)) using 1
    group
  have hc := QuasiSplitChart.commute_I_of_centerJ (hz' σ) ht
  have e := hc.inv_left.eq
  rw [← mul_assoc] at e
  dsimp only
  rw [mul_right_cancel e]
  exact ht

/-- Factor the discrepancy of the adjusted conjugator through the stable
cover and the enlarged stable torus. Both factors are geometric. -/
theorem adjusted_factors (h : D.Identifies q r y) {M : StableModel L r}
    {R : TorusResolution M.i} (P : Enlargement M R) (l : Geom M.I)
    (hc : IsLocallyConstant b) (hb : D.Descent q b) (hz : ∀ σ, b σ ∈ L.centerJ q)
    (hc' : IsLocallyConstant b') (hb' : D.Descent r b') (hz' : ∀ σ, b' σ ∈ L.centerJ r) :
    let f := onPoints M.i l * y⁻¹
    ∃ (k : Gal F → WidePoints R.CI) (s : Gal F → WidePoints P.S.toGrp),
      IsLocallyConstant k ∧ IsLocallyConstant s ∧
      (∀ σ, k σ ∈ (diagonal R.CI).range) ∧ (∀ σ, s σ ∈ (diagonal P.S.toGrp).range) ∧
      ∀ σ, P.constantPoint (f * b σ * (σ • f)⁻¹) =
        P.constantPoint (b' σ) * wideMap P.stableCover (k σ) * wideMap P.stableTorus (s σ) := by
  classical
  let f := onPoints M.i l * y⁻¹
  let d := fun σ => (b' σ)⁻¹ * (f * b σ * (σ • f)⁻¹)
  have hd : IsLocallyConstant d :=
    hc'.inv.mul (((IsLocallyConstant.const f).mul hc).mul (L.lc_conjugator f).inv)
  have key (g : Geom L.group) : ∃ (k : Geom R.CI) (s : Geom P.S.toGrp), g ∈ L.I r →
      P.constantPoint g = wideMap P.stableCover (diagonal R.CI k) *
        wideMap P.stableTorus (diagonal P.S.toGrp s) := by
    by_cases hg : g ∈ L.I r
    · obtain ⟨k, s, he⟩ := RationalGeometric.stable_factor P hg
      exact ⟨k, s, fun _ => he⟩
    · exact ⟨1, 1, fun h => (hg h).elim⟩
  choose k s hks using key
  refine ⟨fun σ => diagonal R.CI (k (d σ)), fun σ => diagonal P.S.toGrp (s (d σ)),
    hd.comp (fun g => diagonal R.CI (k g)), hd.comp (fun g => diagonal P.S.toGrp (s g)),
    fun σ => ⟨_, rfl⟩, fun σ => ⟨_, rfl⟩, fun σ => ?_⟩
  rw [mul_assoc (P.constantPoint (b' σ)), ← hks (d σ) (h.adjusted_change M l hb hz hb' hz' σ), ← map_mul]
  dsimp only [d, f]
  rw [mul_inv_cancel_left]

end TwistedInnerForm.Identifies

end Langlands.Stabilization.TwistedElliptic
