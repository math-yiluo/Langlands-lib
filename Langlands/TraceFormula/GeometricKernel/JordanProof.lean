import Langlands.TraceFormula.GeometricKernel.SemisimplePart
import Langlands.TraceFormula.GeometricKernel.BorelPairImage
import Langlands.TraceFormula.GeometricKernel.TorusSemisimple
import Langlands.TraceFormula.GeometricKernel.JordanReduction

/-! # The rational twisted Jordan decomposition -/

noncomputable section

universe w

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme GroupScheme.GaloisPointComparison Endoscopy.SimultaneousTransfer

section Rational

variable {F : Type w} [Field F] {G A : GroupScheme (Spec (CommRingCat.of F))}

/-- Twisted conjugation by `p` acts on rational points by `y ↦ p θ(y) p⁻¹`. -/
theorem rationalPoints_map_adjointAt_hom (θ : G ≅ G) (p y : rationalPoints G) :
    rationalPoints.map (adjointAt θ p).hom y = p * rationalPoints.mapEquiv θ y * p⁻¹ := by
  rw [adjointAt, Iso.trans_hom, rationalPoints_map_comp, rationalPoints_map_innerIso_hom,
    rationalPoints.mapEquiv_apply]

/-- If the twisted conjugation by a twisted semisimple point lies over an automorphism `τ` of a
central quotient and `τ ^ m = Int w`, then `w` is geometrically semisimple. -/
theorem isSemisimpleSection_of_twistedSemisimple_comp (hG : IsConnectedReductive G)
    (hA : IsConnectedReductive A) (π : G ⟶ A) [Flat π.hom.hom.left]
    [Surjective π.hom.hom.left] [LocallyOfFinitePresentation π.hom.hom.left]
    (hπ : IsCentral (kernelι π)) (θ : G ≅ G) (s : rationalPoints G) (τ : A ≅ A)
    (hcomm : (adjointAt θ s).hom ≫ π = π ≫ τ.hom) (hs : TwistedSemisimple θ s) (m : ℕ)
    (w : rationalPoints A)
    (hw : (fun e : A ≅ A => e ≪≫ τ)^[m] (Iso.refl _) = A.innerIso w) :
    IsSemisimpleSection (rationalExtend F (AlgebraicClosure F) A w) := by
  let b := toAlgebraicClosure F
  let K := GroupScheme.baseChange b
  have hq : IsCentral (kernelι (K.map π)) := by
    have hc := (hπ.baseChange b).comp (kernelBaseChangeIso b π).inv
    simpa only [kernelBaseChangeIso_inv_ι] using hc
  let : Flat (K.map π).hom.hom.left :=
    MorphismProperty.overPullbackMap (P := @Flat) b π.hom.hom inferInstance
  let : Surjective (K.map π).hom.hom.left :=
    MorphismProperty.overPullbackMap (P := @Surjective) b π.hom.hom inferInstance
  let : LocallyOfFinitePresentation (K.map π).hom.hom.left :=
    MorphismProperty.overPullbackMap (P := @LocallyOfFinitePresentation) b π.hom.hom
      inferInstance
  obtain ⟨B, T, i, j, hij, e, d, he, hd⟩ := hs
  obtain ⟨D, c, hc, t, ht⟩ := exists_maximalTorus_of_iterate_eq_innerIso
    (connectedReductiveFieldExtensionStatement F (AlgebraicClosure F) G hG)
    (connectedReductiveFieldExtensionStatement F (AlgebraicClosure F) A hA) (K.map π) hq
    (K.mapIso (adjointAt θ s)) (K.mapIso τ)
    (by simp only [Functor.mapIso_hom, ← K.map_comp, hcomm]) i j hij e d he hd m
    (rationalExtend F (AlgebraicClosure F) A w) (baseChange_iterate_eq_innerIso τ m w hw)
  rw [ht]
  exact isSemisimpleSection_of_isMaximalTorus hc t

end Rational

/-- **Existence and uniqueness of the rational quasi-semisimple part.** For a connected
reductive group `G` over a field of characteristic zero, an automorphism `θ` and a rational
point `d`, there is exactly one rational point `s` with `θ`-twisted semisimple conjugation and a
unipotent rational point `u` with `d = u s = s θ(u)`. -/
theorem existsUnique_semisimplePart :
  ∀ (F : Type w) [Field F] [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F))),
    IsConnectedReductive G → ∀ (θ : G ≅ G) (d : rationalPoints G),
      ∃! s, IsSemisimplePart θ d s := by
  intro F _ _ G hG θ d
  obtain ⟨A, π, hπ⟩ := adjointQuotientExistence.{w} F G hG
  have hAd : IsAdjoint A := hπ.isAdjoint
  have hA : IsConnectedReductive A := hAd.isSemisimple.isConnectedReductive
  have : Flat π.hom.hom.left := hπ.flat
  have : Surjective π.hom.hom.left := hπ.surjective
  have : LocallyOfFinitePresentation π.hom.hom.left := hπ.locallyOfFinitePresentation
  have hq : IsCentral (kernelι π) :=
    (isCentral_iff_range_le_center _).mpr hπ.kernel_range_eq_center.le
  set σA := hπ.mapIso hπ (adjointAt θ d) with hσA
  have hσ : (adjointAt θ d).hom ≫ π = π ≫ σA.hom :=
    (hπ.comp_mapIso_hom hπ (adjointAt θ d)).symm
  -- A unipotent point of `G` is fixed by the twisted conjugation by `d` when its image is
  -- fixed by `σA`; this is how both halves use the uniqueness of unipotent lifts.
  have hfix : ∀ y : rationalPoints G,
      rationalPoints.map σA.hom (rationalPoints.map π y) = rationalPoints.map π y →
        rationalPoints.map π (rationalPoints.map (adjointAt θ d).hom y) =
          rationalPoints.map π y := by
    intro y hy
    rw [← rationalPoints_map_comp, hσ, rationalPoints_map_comp, hy]
  obtain ⟨m, x, v, hm, hx, hv, hαv, hvx, hss, hvuniq⟩ := exists_adjoint_unipotent hA hAd σA
  have hαx := map_eq_self_of_iterate_eq_innerIso hAd σA m x hx
  obtain ⟨u, ⟨hu, hπu⟩, huuniq⟩ := existsUnique_unipotent_lift hG hA π hq hv
  have hσu : rationalPoints.map (adjointAt θ d).hom u = u :=
    huuniq _ ⟨hu.map_of_hom _, by rw [hfix u (by rw [hπu, hαv]), hπu]⟩
  have hdθ : d * rationalPoints.mapEquiv θ u = u * d := by
    rw [rationalPoints_map_adjointAt_hom] at hσu
    exact mul_inv_eq_iff_eq_mul.mp hσu
  refine ⟨u⁻¹ * d, ⟨?_, u, hu, by rw [mul_inv_cancel_left], ?_⟩, ?_⟩
  · refine twistedSemisimple_of_comp_eq hG hA π hq θ (u⁻¹ * d)
      (σA ≪≫ A.innerIso (rationalPoints.map π u)⁻¹) (adjointAt_inv_mul_comp hπ θ d u) ?_
    rw [hπu]
    exact exists_stableBorelPair_adjoint hA σA m hm x v hx hαv hαx hvx hss
  · rw [mul_assoc, hdθ, ← mul_assoc, inv_mul_cancel, one_mul]
  · rintro s' ⟨hs', u', hu', hd1, hd2⟩
    have hdθ' : d * rationalPoints.mapEquiv θ u' = u' * d := by
      calc d * rationalPoints.mapEquiv θ u' = u' * s' * rationalPoints.mapEquiv θ u' := by
            rw [← hd1]
        _ = u' * (s' * rationalPoints.mapEquiv θ u') := mul_assoc _ _ _
        _ = u' * d := by rw [← hd2]
    have hσu' : rationalPoints.map (adjointAt θ d).hom u' = u' := by
      rw [rationalPoints_map_adjointAt_hom, hdθ', mul_inv_cancel_right]
    have hs'eq : s' = u'⁻¹ * d := by rw [hd1, inv_mul_cancel_left]
    have hαv' : rationalPoints.map σA.hom (rationalPoints.map π u') =
        rationalPoints.map π u' := by
      rw [← rationalPoints_map_comp, ← hσ, rationalPoints_map_comp, hσu']
    have hv'x : rationalPoints.map π u' * x = x * rationalPoints.map π u' := by
      have h := map_iterate_eq_self σA hαv' m
      rw [hx, rationalPoints_map_innerIso_hom] at h
      exact (mul_inv_eq_iff_eq_mul.mp h).symm
    have hss' := isSemisimpleSection_of_twistedSemisimple_comp hG hA π hq θ s'
      (σA ≪≫ A.innerIso (rationalPoints.map π u')⁻¹)
      (by rw [hs'eq]; exact adjointAt_inv_mul_comp hπ θ d u') hs' m _
      (iterate_trans_innerIso_inv σA m x _ hx hαv')
    have hvv := hvuniq _ (hu'.map_of_hom π) hv'x hss'
    have huu : u' = u := huuniq u' ⟨hu', hvv⟩
    rw [hs'eq, huu]

/-- The specialization to fields in the first universe. -/
theorem semisimplePart : SemisimplePartStatement := existsUnique_semisimplePart

/-- **The rational twisted Jordan decomposition and the principal adelic classes.** -/
theorem jordan : JordanStatement :=
  jordanStatement_of_semisimplePart semisimplePart

end Langlands.TraceFormula.GeometricKernel
