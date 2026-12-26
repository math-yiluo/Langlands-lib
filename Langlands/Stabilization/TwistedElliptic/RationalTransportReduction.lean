import Langlands.Stabilization.TwistedElliptic.RationalTransportSteps

/-! # Assembling the canonical comparison for a rational prenorm -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer GaloisH1

universe u

namespace ThreeTori

variable {F : Type u} [Field F] [NumberField F] {X Y : ThreeTori F}

/-- A bijective, continuous and open homomorphism of degree-zero class groups
as a topological isomorphism. -/
def classEquiv (f : X.classes.H0 →* Y.classes.H0) (hb : Function.Bijective f)
    (hc : Continuous f) (ho : IsOpenMap f) : X.classes.H0 ≃ₜ* Y.classes.H0 :=
  ⟨MulEquiv.ofBijective f hb, hc,
    (Equiv.toHomeomorphOfContinuousOpen (Equiv.ofBijective f hb) hc ho).continuous_symm⟩

theorem classEquiv_apply (f : X.classes.H0 →* Y.classes.H0) (hb : Function.Bijective f)
    (hc : Continuous f) (ho : IsOpenMap f) (z : X.classes.H0) :
    classEquiv f hb hc ho z = f z :=
  rfl

end ThreeTori

set_option maxHeartbeats 1000000 in
/-- III.4.9 and the steps of `RationalTransportSteps` give IV.2.1. -/
theorem rationalTransportReduction : RationalTransportReductionStatement.{u} := by
  intro hSP hQSS hEll hAl hCor hInd hHom hBij hCont hAmb hCls F _ _ G hG θ L D q M p w htr hA
  obtain ⟨A, hAq, hAs, hAc⟩ := hA
  have htr' : D.translate w (geometricPoint p) = A.point := htr.trans hAq.symm
  have hq : IsQuasiSemisimple θ p := hQSS D p w A htr'
  have hid : D.IdentifiesInner hG p q w := by
    have h := (((hSP hG θ L D).2 p hq).1.2 A hAs ⟨w, htr', hAc⟩).2 w htr' hAc
    rwa [hAq] at h
  have hd : RationalPrenormData hG D q p w := ⟨htr, ⟨A, hAq, hAs, hAc⟩, hq, hid⟩
  refine ⟨hq, hEll hG D M p w hd, fun T R => ?_⟩
  obtain ⟨A₀⟩ := hAl hG D M p w hd T R
  obtain ⟨B₀⟩ := hCor hG D M p w hd T R A₀
  obtain ⟨φ₀, hφ₀⟩ := hInd T R _ A₀ B₀
  have hb := hBij T R _ A₀ B₀ φ₀ hφ₀
  have hc := hCont hG D M p w hd T R A₀ B₀ φ₀ hφ₀
  let C : T.ClassH0 ≃ₜ* R.ClassH0 := ThreeTori.classEquiv φ₀.onH0 hb hc.1 hc.2
  have hC : ∀ z, C z = φ₀.onH0 z := fun z => ThreeTori.classEquiv_apply φ₀.onH0 hb hc.1 hc.2 z
  refine ⟨C, ⟨⟨A₀⟩, fun A' => ⟨hCor hG D M p w hd T R A', fun B' =>
    ⟨hInd T R _ A' B', fun φ hφ z => ?_⟩⟩⟩, fun P => ⟨?_, ?_⟩⟩
  · obtain ⟨h⟩ := hHom hG D M p w hd T R A₀ A' B₀ B' φ₀ φ hφ₀ hφ
    rw [hC, h.onH0_eq]
  · intro g z z' h₁ h₂
    rw [hC]
    exact hAmb hG D M p w hd T R A₀ B₀ φ₀ hφ₀ g z z' h₁ h₂
  · intro c a z h₁ h₂
    rw [hC]
    exact hCls hG D M p w hd T R A₀ B₀ φ₀ hφ₀ P c a z h₁ h₂

end Langlands.Stabilization.TwistedElliptic
