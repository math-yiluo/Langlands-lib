import Langlands.Stabilization.TwistedElliptic.AlignedFactorization

/-! # Transfer of defects from the geometry of an aligned factorization -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic Global TorusResolution

universe u

namespace Enlargement.Factorization

variable {F : Type u} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}
    {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i} {P : Enlargement M R}
    {y : WidePoints P.H} (C : P.Factorization D y)

theorem stableEquation_of_twist {d : Gal F × Gal F → WidePoints R.Ssc.toGrp}
    (h : ∀ σ τ, C.k σ * C.stableTwist σ (C.k τ) * wideMap R.s (d (σ, τ)) =
      C.k (σ * τ)) : C.StableEquation d := by
  intro σ τ
  exact ⟨_, (P.toAdelicPair.stable_action liftedConjugation).spec _
    (P.toAdelicPair.torus_mem (C.s σ)) (action R.CI σ (C.k τ)), h σ τ⟩

theorem ambientEquation_of_twist {b : Gal F → WidePoints R.Tsc.toGrp}
    (h : ∀ σ, wideMap R.lift (C.k σ) * C.ambientTwist σ C.X * wideMap R.tsc (b σ) =
      C.X * C.toralTwist σ) : C.AmbientEquation b := by
  intro σ
  let a := P.toAdelicPair.ambient_action liftedConjugation
  exact ⟨_, _, a.spec (wideMap P.t C.t) (Subgroup.mem_top _) (diagonal R.CG (C.U σ)),
    a.spec (C.residual σ) (Subgroup.mem_top _) (action R.CG σ C.X), (h σ).symm⟩

end Enlargement.Factorization

set_option maxHeartbeats 1200000 in
theorem rationalFactorReduction : RationalFactorReductionStatement.{u} := by
  intro hg F _ _ G hG θ L D q M p w hw T R A B φ hφ P c Q x hx C d b hd _
  obtain ⟨E, O, ho, ⟨K, hi, ha⟩, h⟩ := hg hG D M p w hw T R A B φ hφ P Q
  obtain ⟨y, hy, C', hp⟩ := h c x hx C
  choose mI hmI pmI using hi
  choose mG hmG pmG using ha
  choose nI hnI using ho.stable
  choose nG hnG using ho.ambient
  let d' : Gal F × Gal F → WidePoints R.Ssc.toGrp := fun z =>
    atWide A.a.hom (d z) * mI z.1 (C.s z.2) * diagonal R.Ssc.toGrp (nI z.1 z.2)
  let b' : Gal F → WidePoints R.Tsc.toGrp := fun σ =>
    atWide A.b.hom (b σ) * mG σ C.t * diagonal R.Tsc.toGrp (nG σ)
  refine ⟨y, hy, C', d', b', C'.stableEquation_of_twist ?_,
    C'.ambientEquation_of_twist ?_, AdelicPair.Factors.Transfers.of_defects hd K ?_ ?_ hp.quotient⟩
  · intro σ τ
    rw [hp.stable, hp.discrepancy, hp.discrepancy, hp.discrepancy]
    exact E.stable_change hd σ τ _ _ _ _ _ _ (ho.stable_gal σ) (hmI σ (C.s τ)) (hnI σ τ)
  · intro σ
    rw [hp.ambient, hp.point, hp.discrepancy, hp.toral, mul_assoc (E.ambient C.X), ← map_mul]
    exact E.ambient_change hd σ _ _ _ _ _ _ (ho.ambient_gal σ) (hmG σ C.t) (hnG σ)
  · intro σ τ
    dsimp only [d']
    rw [Adelic.proj_mul_diagonal, map_mul, pmI, hφ.1]
    rfl
  · intro σ
    dsimp only [b']
    rw [Adelic.proj_mul_diagonal, map_mul, pmG, hφ.2.1]
    exact (mul_assoc _ _ _).symm

end Langlands.Stabilization.TwistedElliptic
