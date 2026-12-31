import Langlands.Stabilization.TwistedElliptic.AdelicToralNeutralization
import Langlands.Stabilization.TwistedElliptic.FiniteTransporterAlgebra
import Langlands.Stabilization.TwistedElliptic.FiniteTransporterTorus

/-! # Changing the stable cochain of a transporter -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic TransporterConcrete

universe u

namespace Enlargement.Factorization

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L} {x : WidePoints P.H}
  (hin : Inputs P) (hS : L.SemiSpecial q) (A : P.Factorization D x)
  {d : Gal F × Gal F → WidePoints R.Ssc.toGrp} {c : R.tori.adelic.cycles}
  {r : Gal F → WidePoints P.S.toGrp} {a : WidePoints P.T.toGrp}

/-- The degree-two entry in geometric adelic coordinates. -/
abbrev cycleTwo (c : R.tori.adelic.cycles) : Gal F × Gal F → WidePoints R.Ssc.toGrp :=
  c.val.1

/-- The degree-one entry in geometric adelic coordinates. -/
abbrev cycleOne (c : R.tori.adelic.cycles) : Gal F → WidePoints R.Tsc.toGrp :=
  c.val.2.1

include hin in
/-- The old stable cochain already solves the new equation at infinity. -/
theorem stable_atInfinity (hd : A.StableEquation d) (hc : R.TrivialAtInfinity c)
    (hr : ∀ σ v, atInfinity P.S.toGrp v (r σ) = 1) (σ τ : Gal F) :
    ∃ y, LiftedConjugation P.stableCover (SubgroupFunctor.range P.i).centralizer
      (wideMap P.stableTorus ((A.s * r) σ)) (action R.CI σ (A.k τ)) y ∧
      ∀ v, atInfinity R.CI v (A.k σ * y * wideMap R.s ((d * cycleTwo c) (σ, τ))) =
        atInfinity R.CI v (A.k (σ * τ)) := by
  obtain ⟨y, hy, hey⟩ := hd σ τ
  obtain ⟨y', hy'⟩ := hin.stable_exists ((A.s * r) σ) (action R.CI σ (A.k τ))
  rw [← stableTorus_eq] at hy'
  refine ⟨y', hy', fun v => ?_⟩
  have es : atInfinity P.H v (wideMap P.stableTorus ((A.s * r) σ)) =
      atInfinity P.H v (wideMap P.stableTorus (A.s σ)) := by
    rw [atInfinity_wideMap, atInfinity_wideMap, Pi.mul_apply, map_mul, hr, mul_one]
  have ey := lifted_atInfinity hin.stable_kernel hy' hy v es rfl
  rw [← hey, map_mul, map_mul, map_mul (atInfinity R.CI v),
    map_mul (atInfinity R.CI v), ey, atInfinity_wideMap, atInfinity_wideMap,
    Pi.mul_apply, map_mul, show atInfinity R.Ssc.toGrp v (cycleTwo c (σ, τ)) = 1 from (hc v).1 _, mul_one]

include hin hS in
set_option maxHeartbeats 1000000 in
/-- Change the degree-two defect and the stable torus together, keeping the
stable cochain on the simply connected cover fixed at every infinite place. -/
theorem change_stable (neutralize : AdelicToralNeutralizationStatement.{u})
    (hd : A.StableEquation d) (hc : R.TrivialAtInfinity c) (hl : IsLocallyConstant r)
    (hr : ∀ σ v, atInfinity P.S.toGrp v (r σ) = 1)
    (he : ∀ σ, wideMap P.s (r σ) =
      wideMap (R.r ≫ P.incl) (c.val.2.1 σ) * a * (action P.T.toGrp σ a)⁻¹) :
    ∃ k : Gal F → WidePoints R.CI, IsLocallyConstant k ∧
      (∀ σ v, atInfinity R.CI v (k σ) = atInfinity R.CI v (A.k σ)) ∧
      ∀ σ τ, ∃ y, LiftedConjugation P.stableCover (SubgroupFunctor.range P.i).centralizer
        (wideMap P.t (wideMap P.s ((A.s * r) σ))) (action R.CI σ (k τ)) y ∧
        k σ * y * wideMap R.s ((d * cycleTwo c) (σ, τ)) = k (σ * τ) := by
  let X := toFact hin hS A
  have hD := (stable_iff hin hS A d).mpr hd
  simp only [← stableTorus_eq]
  refine neutralize R.coverI.isSimplyConnectedCover.isSimplyConnected P.reductive
    R.maxSsc P.stableCover (SubgroupFunctor.range P.i) (fun _ => stableCover_mem P)
    hin.stable_kernel (fun σ => wideMap P.stableTorus ((A.s * r) σ)) (d * cycleTwo c)
    ((A.s_cont.mul hl).comp _) ((X.stable_lc hD).mul c.property.1)
    (fun _ => stableTorus_mem P _) (fun _ => hin.stable_toral _) ?_ ?_
    A.k A.k_cont (stable_atInfinity hin A hd hc hr)
  · intro σ τ υ
    have h₁ : action R.Ssc.toGrp σ (d (τ, υ)) * d (σ, τ * υ) = d (σ * τ, υ) * d (σ, τ) :=
      X.stable_cocycle hD σ τ υ
    let e := cycleTwo c
    have h₂ : action R.Ssc.toGrp σ (e (τ, υ)) * e (σ, τ * υ) =
        e (σ * τ, υ) * e (σ, τ) := c.property.2.2.1 σ τ υ
    simp only [Pi.mul_apply, map_mul]
    rw [mul_mul_mul_comm, h₁, h₂, mul_mul_mul_comm]
  · intro σ τ
    simp only [stableTorus_eq]
    exact X.stable_compatibility (u := c.val.2.1) (e := c.val.1) (a := a) (r := r)
      hD c.property.2.2.2.1 he σ τ

end Enlargement.Factorization

end Langlands.Stabilization.TwistedElliptic
