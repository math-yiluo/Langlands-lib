import Langlands.Stabilization.TwistedElliptic.FiniteTransporterStable

/-! # Solving the changed ambient equation -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic TransporterConcrete TransporterAlgebra.Frame

universe u

namespace Enlargement.Factorization

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L} {x : WidePoints P.H}
  (hin : Inputs P) (hS : L.SemiSpecial q) (A : P.Factorization D x)
  {d : Gal F × Gal F → WidePoints R.Ssc.toGrp} {c : R.tori.adelic.cycles}
  {w : Gal F → WidePoints R.Tsc.toGrp} {k : Gal F → WidePoints R.CI}
  {r : Gal F → WidePoints P.S.toGrp} {a : WidePoints P.T.toGrp}

/-- The ambient cochain retains its components at the infinite places. -/
theorem ambientCochain_atInfinity (hc : R.TrivialAtInfinity c)
    (ha : ∀ v, atInfinity P.T.toGrp v a = 1)
    (hk : ∀ σ v, atInfinity R.CI v (k σ) = atInfinity R.CI v (A.k σ))
    (w : Gal F → WidePoints R.Tsc.toGrp) (v : NumberField.InfinitePlace F) (σ : Gal F) :
    atInfinity R.CG v ((frame hin hS D).ambientCochain (A.t * a) k (w * cycleOne c) σ) =
      atInfinity R.CG v ((frame hin hS D).ambientCochain A.t A.k w σ) := by
  let Φ := frame hin hS D
  have ht : atInfinity P.H v (wideMap P.t (A.t * a)⁻¹) =
      atInfinity P.H v (wideMap P.t A.t⁻¹) := by
    rw [atInfinity_wideMap, atInfinity_wideMap, map_inv, map_inv, map_mul, ha, mul_one]
  have hl : atInfinity R.CG v (wideMap R.lift (k σ)) =
      atInfinity R.CG v (wideMap R.lift (A.k σ)) := by
    rw [atInfinity_wideMap, atInfinity_wideMap, hk]
  have hu : atInfinity R.CG v (wideMap R.tsc ((w * cycleOne c) σ)) =
      atInfinity R.CG v (wideMap R.tsc (w σ)) := by
    rw [atInfinity_wideMap, atInfinity_wideMap, Pi.mul_apply, map_mul,
      show atInfinity R.Tsc.toGrp v (cycleOne c σ) = 1 from (hc v).2.1 σ, mul_one]
  have hAd := lifted_atInfinity hin.ambient_kernel
    (Ad_spec (Φ := Φ) (A.t * a)⁻¹ (wideMap R.lift (k σ)))
    (Ad_spec (Φ := Φ) A.t⁻¹ (wideMap R.lift (A.k σ))) v ht hl
  exact (map_mul (atInfinity R.CG v) (Φ.Ad (A.t * a)⁻¹ (wideMap R.lift (k σ)))
    (wideMap R.tsc ((w * cycleOne c) σ))).trans ((congrArg₂ (· * ·) hAd hu).trans
    (map_mul (atInfinity R.CG v) (Φ.Ad A.t⁻¹ (wideMap R.lift (A.k σ)))
      (wideMap R.tsc (w σ))).symm)

/-- The finite-place form of twisted first cohomology needed for this chart. -/
def HasFiniteCoboundaries : Prop :=
  ∀ m : Gal F → WidePoints R.CG, IsLocallyConstant m →
    (∀ σ τ, m (σ * τ) = m σ * (diagonal R.CG (A.U σ) * action R.CG σ (m τ) *
      (diagonal R.CG (A.U σ))⁻¹)) → (∀ v σ, atInfinity R.CG v (m σ) = 1) →
    ∃ V : WidePoints R.CG, (∀ v, atInfinity R.CG v V = 1) ∧
      ∀ σ, m σ = V * (diagonal R.CG (A.U σ) * action R.CG σ V * (diagonal R.CG (A.U σ))⁻¹)⁻¹

set_option maxHeartbeats 1200000 in
/-- The right defects agree for the old and new ambient cochains, so their
translated difference is a cocycle for the inner form. -/
theorem change_ambient (h₁ : A.HasFiniteCoboundaries) (hd : A.StableEquation d)
    (hw : A.AmbientEquation w) (hc : R.TrivialAtInfinity c)
    (ha : ∀ v, atInfinity P.T.toGrp v a = 1)
    (h : (toFact hin hS A).Compatible (A.t * a) (A.s * r) (w * cycleOne c))
    (hl : IsLocallyConstant k) (hk : ∀ σ v, atInfinity R.CI v (k σ) = atInfinity R.CI v (A.k σ))
    (he : ∀ σ τ, ∃ y, LiftedConjugation P.stableCover (SubgroupFunctor.range P.i).centralizer
        (wideMap P.t (wideMap P.s ((A.s * r) σ))) (action R.CI σ (k τ)) y ∧
        k σ * y * wideMap R.s ((d * cycleTwo c) (σ, τ)) = k (σ * τ)) :
    ∃ E : WidePoints R.CG,
      (∀ v, atInfinity R.CG v E = atInfinity R.CG v ((frame hin hS D).Ad A.t⁻¹ A.X)) ∧
      ∀ σ, E * diagonal R.CG (A.U σ) =
        (show WidePoints R.CG from
          (frame hin hS D).ambientCochain (A.t * a) k (w * cycleOne c) σ) * action R.CG σ E := by
  let Φ := frame hin hS D
  let X := toFact hin hS A
  have hD := (stable_iff hin hS A d).mpr hd
  have hW := (ambient_iff hin hS A w).mpr hw
  let E₀ : WidePoints R.CG := Φ.Ad A.t⁻¹ A.X
  let n : Gal F → WidePoints R.CG := Φ.ambientCochain A.t A.k w
  let m : Gal F → WidePoints R.CG := Φ.ambientCochain (A.t * a) k (w * cycleOne c)
  have hn : IsLocallyConstant n := ambientCochain_lc (Φ := Φ) A.t A.k_cont (X.ambient_lc hW)
  have hm : IsLocallyConstant m := ambientCochain_lc (Φ := Φ) (A.t * a) hl
    ((X.ambient_lc hW).mul c.property.2.1)
  have hU : ∀ σ, E₀ * diagonal R.CG (A.U σ) = n σ * action R.CG σ E₀ := X.ambientCochain_old hW
  have hdef := X.ambientCochain_change (k := k) (u := c.val.2.1) (e := c.val.1)
    (t := A.t * a) (s := A.s * r) hD hW c.property.2.2.2.1 h he
  have hinf (v : NumberField.InfinitePlace F) (σ : Gal F) :
      atInfinity R.CG v (twistedDifference (Φ := Φ) E₀ m n σ) = 1 := by
    have e : atInfinity R.CG v (m σ) = atInfinity R.CG v (n σ) :=
      ambientCochain_atInfinity hin hS A hc ha hk w v σ
    change atInfinity R.CG v (E₀⁻¹ * m σ * (n σ)⁻¹ * E₀) = 1
    simp only [map_mul, map_inv, e]
    group
  obtain ⟨V, hV, hsol⟩ := h₁ (twistedDifference (Φ := Φ) E₀ m n)
    (hm.comp₂ hn fun b b' => E₀⁻¹ * b * b'⁻¹ * E₀)
    (twistedDifference_mul (Φ := Φ) (m := m) hU hdef) hinf
  refine ⟨E₀ * V, ?_, ambient_of_twistedDifference (Φ := Φ) (V := V) (m := m) hU hsol⟩
  intro v
  rw [map_mul, hV, mul_one]

end Enlargement.Factorization

end Langlands.Stabilization.TwistedElliptic
