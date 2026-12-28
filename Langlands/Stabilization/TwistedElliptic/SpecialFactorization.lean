import Langlands.Stabilization.TwistedElliptic.SpecialInfiniteEndpoint
import Langlands.Stabilization.TwistedElliptic.EnlargementAdelicFactors
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormSteps

/-! # Choosing common cochains for two special transporters -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L}
  {x y : WidePoints P.H} {δ ε : AdelicGroupPoints F G}

namespace Enlargement

/-- Central cochains giving the same descent differ in the stable group. -/
theorem descent_ratio_mem (hc : SpecialCentreStatement.{u}) (hq : D.IsSpecialPoint q)
    {b b' : Gal F → Geom L.group} (hb : D.Descent q b) (hb' : D.Descent q b')
    (hz : ∀ σ, b σ ∈ L.centerJ q) (hz' : ∀ σ, b' σ ∈ L.centerJ q) (σ : Gal F) :
    (b σ)⁻¹ * b' σ ∈ L.I q := by
  have hp : Nonempty (L.PreservedPair q) := by
    obtain ⟨A, ha, _⟩ := hq
    rw [← ha]
    exact A.quasiSemisimple
  let C := geomChart L.twist
  have e : C.conj (b' σ) q = C.conj (b σ) q :=
    mul_left_cancel ((hb' σ).symm.trans (hb σ))
  apply (hc L q hp).2.2.2 _ ((L.centerJ q).mul_mem ((L.centerJ q).inv_mem (hz σ)) (hz' σ))
  change C.conj ((b σ)⁻¹ * b' σ) q = q
  have hcomm : Commute (b' σ) (b σ) := (hz σ).2 _ (hz' σ).1
  rw [← hcomm.inv_right.eq, C.conj_mul, e, ← C.conj_mul, mul_inv_cancel]
  exact (C.centralizer q).one_mem

/-- Regard a prescribed central descent cochain as the central part of the
transporter discrepancy. -/
theorem discrepancy_mem_of_descent (hc : SpecialCentreStatement.{u}) (hq : D.IsSpecialPoint q)
    (hy : P.Admissible D y) {b : Gal F → Geom L.group} (hb : D.Descent q b)
    (hz : ∀ σ, b σ ∈ L.centerJ q) (σ : Gal F) :
    (P.constantPoint (b σ))⁻¹ * P.discrepancy D y σ ∈ (wideMap P.i).range := by
  obtain ⟨b', _, hb', hz', h⟩ := hy
  have hm : P.constantPoint ((b σ)⁻¹ * b' σ) ∈ (wideMap P.i).range :=
    P.exists_widePoint_of_mem_I (descent_ratio_mem hc hq hb hb' hz hz' σ)
  have ht := (wideMap P.i).range.mul_mem hm (h σ)
  rwa [map_mul, map_inv, mul_assoc, mul_inv_cancel_left] at ht

theorem discrepancy_locallyConstant (hx : P.IsTransporter D δ x) :
    IsLocallyConstant (P.discrepancy D x) := by
  obtain ⟨_, b, c, hb, hc, _, h⟩ := hx
  rw [funext h]
  exact (hb.comp P.constantPoint).mul (hc.comp (wideMap P.i))

/-- Prescribe the lift of the twist from one factorization and the central
part of the discrepancy from a common cochain. -/
theorem exists_factorization_with (A : P.Factorization D x) (hy : P.IsTransporter D ε y)
    {b : Gal F → Geom L.group} (hb : IsLocallyConstant b) (hz : ∀ σ, b σ ∈ L.centerJ q)
    (hr : ∀ σ, (P.constantPoint (b σ))⁻¹ * P.discrepancy D y σ ∈ (wideMap P.i).range) :
    ∃ B : P.Factorization D y, B.U = A.U ∧ B.z = A.z ∧ B.b = b := by
  classical
  let r := fun σ => (P.constantPoint (b σ))⁻¹ * P.discrepancy D y σ
  have hl : IsLocallyConstant r :=
    (hb.comp P.constantPoint).inv.mul (discrepancy_locallyConstant hy)
  obtain ⟨hH, hI⟩ := enlargementAdelicFactorization P
  obtain ⟨X, t, hXt⟩ := hH y
  have decomp : ∀ v : WidePoints P.H, ∃ (k : WidePoints R.CI) (s : WidePoints P.S.toGrp),
      v ∈ (wideMap P.i).range → v = wideMap P.stableCover k * wideMap P.stableTorus s := by
    intro v
    by_cases hv : v ∈ (wideMap P.i).range
    · obtain ⟨c, rfl⟩ := hv
      obtain ⟨k, s, h⟩ := hI c
      exact ⟨k, s, fun _ => h⟩
    · exact ⟨1, 1, fun h => (hv h).elim⟩
  choose k s hks using decomp
  refine ⟨{
    U := A.U
    z := A.z
    U_cont := A.U_cont
    z_cont := A.z_cont
    central := A.central
    twist_eq := A.twist_eq
    X := X
    t := t
    point_eq := hXt
    b := b
    k := k ∘ r
    s := s ∘ r
    b_cont := hb
    k_cont := hl.comp k
    s_cont := hl.comp s
    centerJ := hz
    discrepancy_eq := ?_ }, rfl, rfl, rfl⟩
  intro σ
  rw [Function.comp_apply, Function.comp_apply, mul_assoc, ← hks _ (hr σ)]
  exact (mul_inv_cancel_left _ _).symm

/-- Align all three geometric cochains. The two transporters can have
unrelated endpoints. -/
theorem exists_aligned_factorizations (hc : SpecialCentreStatement.{u})
    (hq : D.IsSpecialPoint q) (hd : P.Descent D) (ht : TransporterClassStatement.{u})
    (hx : P.IsTransporter D δ x) (hy : P.IsTransporter D ε y) :
    ∃ (A : P.Factorization D x) (B : P.Factorization D y),
      A.U = B.U ∧ A.z = B.z ∧ A.b = B.b := by
  obtain ⟨A₀⟩ := (ht D P δ x hq hx).1
  obtain ⟨b, hb, hbq, hz, hr⟩ := hd.2.1 δ x hx
  obtain ⟨A, _, _, ha⟩ := exists_factorization_with A₀ hx hb hz hr
  obtain ⟨B, hU, hZ, hB⟩ := exists_factorization_with A hy hb hz
    (discrepancy_mem_of_descent hc hq (hd.2.1 ε y hy) hbq hz)
  exact ⟨A, B, hU.symm, hZ.symm, ha.trans hB.symm⟩

end Enlargement
end Langlands.Stabilization.TwistedElliptic
