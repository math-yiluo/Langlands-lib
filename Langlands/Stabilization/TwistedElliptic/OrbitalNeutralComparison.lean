import Langlands.Stabilization.TwistedElliptic.OrbitalNeutralComparisonStatement
import Langlands.Stabilization.TwistedElliptic.NeutralReductiveStatement
import Langlands.Stabilization.TwistedElliptic.AdelicCosetEndpointProof
import Langlands.GroupScheme.QuasiSemisimpleFixedStatement
import Langlands.GroupScheme.FiniteOrderFixedReductiveProof
import Langlands.GroupScheme.IdentityComponent.Transport
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance
import Langlands.Endoscopy.SimultaneousTransfer.TransitionClass

/-! # Transport of the neutral twisted centralizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer GaloisPointComparison Endoscopy.SimultaneousTransfer

universe u

namespace OrbitalSign

section Field

variable {k : Type u} [Field k] {H : GroupScheme (Spec (CommRingCat.of k))}
  (hH : IsConnectedReductive H) (a : H ≅ H) (y : rationalPoints H)

/-- Over any extension the original fixed subgroup still represents the fixed points
of the extended automorphism. -/
theorem full_represents_baseChange (K : Type u) [Field K] [Algebra k K] :
    (endomorphismFixedSubgroup ((GroupScheme.baseChange (baseMap k K)).map (adjointAt a y).hom)).IsRepresentedBy
      ((GroupScheme.baseChange (baseMap k K)).map (full hH a y).hom) := by
  rw [FiniteOrderFixed.endomorphismFixedSubgroup_baseChange]
  exact (full hH a y).represents.baseChange _

variable [CharZero k]

set_option maxHeartbeats 800000 in
/-- Taking the neutral twisted centralizer commutes with extension of the ground field. -/
theorem neutral_baseChange (K : Type u) [Field K] [Algebra k K] [CharZero K] :
    Nonempty (baseChangeField (neutral a y hH) K ≅
      neutral ((GroupScheme.baseChange (baseMap k K)).mapIso a) (rationalExtend k K H y)
        (hH.baseChange_fieldPoint (baseMap k K))) := by
  have hr := full_represents_baseChange hH a y K
  have he : (GroupScheme.baseChange (baseMap k K)).map (adjointAt a y).hom =
      (adjointAt ((GroupScheme.baseChange (baseMap k K)).mapIso a)
        (rationalExtend k K H y)).hom := by
    rw [adjointAt, Iso.trans_hom, Functor.map_comp, baseChange_innerIso_hom,
      rationalExtend_eq_baseChangeBasePoint]
    rfl
  rw [he] at hr
  let e := hr.isoOfIsRepresentedBy (full (hH.baseChange_fieldPoint (baseMap k K))
    ((GroupScheme.baseChange (baseMap k K)).mapIso a) (rationalExtend k K H y)).represents
  exact ⟨IdentityComponent.baseChangeIso (full hH a y).group (algebraMap k K) ≪≫
    IdentityComponent.mapIso e⟩

set_option maxHeartbeats 800000 in
/-- Rational twisted conjugation preserves the neutral centralizer up to isomorphism. -/
theorem neutral_conj (x : rationalPoints H) :
    Nonempty (neutral a y hH ≅ neutral a ((rationalTwist a).conj x y) hH) := by
  have hr := (full hH a y).represents.comp_iso (H.innerIso x).symm
  rw [fixed_comap_inv (H.innerIso x).symm (adjointAt a y).hom
    (adjointAt a ((rationalTwist a).conj x y)).hom (adjointAt_conj a x y).symm] at hr
  let e := hr.isoOfIsRepresentedBy (full hH a ((rationalTwist a).conj x y)).represents
  exact ⟨IdentityComponent.mapIso e⟩

end Field

section Adeles

variable {F : Type u} [Field F] [NumberField F]
  {G I : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
  {K : Type u} [Field K] [Algebra F K]

/-- Projection of a diagonal adelic point is the rational point extended to the
coefficient field. -/
theorem projected_adelicPoint (p : rationalPoints G) (φ : 𝔸[F] →ₐ[F] K) :
    (baseChangeCoeffEquiv F K G).symm (Lie.affineMap G φ (adelicPoint p)) =
      rationalExtend F K G p := by
  apply (baseChangeCoeffEquiv F K G).injective
  rw [MulEquiv.apply_symm_apply, baseChangeCoeffEquiv_rationalExtend, adelicPoint,
    ← Lie.affineMap_comp]
  have he : φ.comp (Algebra.ofId F 𝔸[F]) = Algebra.ofId F K := by
    ext
  rw [he]
  rfl

/-- Right translation conjugates the endpoint over the adeles. -/
theorem endpoint_translate {a : G ≅ G} {p : rationalPoints G}
    {c c' : AdelicCoset i} {δ δ' g : AdelicGroupPoints F G}
    (hδ : c.HasEndpoint a p δ) (hg : c.IsTranslate g c') (hδ' : c'.HasEndpoint a p δ') :
    δ' = g⁻¹ * δ * (g ≫ a.hom.hom.hom) := by
  obtain ⟨U, u, hfl, hsu, hlfp, x, hx⟩ := c.localSection
  apply AdelicCoset.cancel_left_epi u
  rw [hδ' U u _ ((hg U u x).mp hx), MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv,
    hδ U u x hx, MonObj.mul_comp, Category.assoc]
  group

/-- Projection along an adelic coefficient map respects twisted conjugation. -/
theorem projected_conjugate (a : G ≅ G) (δ g : AdelicGroupPoints F G) (φ : 𝔸[F] →ₐ[F] K) :
    (baseChangeCoeffEquiv F K G).symm (Lie.affineMap G φ (g⁻¹ * δ * (g ≫ a.hom.hom.hom))) =
      (rationalTwist ((GroupScheme.baseChange (baseMap F K)).mapIso a)).conj
        ((baseChangeCoeffEquiv F K G).symm (Lie.affineMap G φ g))
        ((baseChangeCoeffEquiv F K G).symm (Lie.affineMap G φ δ)) := by
  let e := baseChangeCoeffEquiv F K G
  apply e.injective
  change e (e.symm _) = e ((e.symm (Lie.affineMap G φ g))⁻¹ * e.symm (Lie.affineMap G φ δ) *
    rationalPoints.map ((GroupScheme.baseChange (baseMap F K)).map a.hom)
      (e.symm (Lie.affineMap G φ g)))
  simp only [e, MulEquiv.apply_symm_apply, map_mul, map_inv, baseChangeCoeffEquiv_map]
  simp only [Lie.affineMap_apply, affinePointsTarget_apply, Category.assoc]

/-- The diagonal comparison for a field receiving the adelic coefficients. -/
theorem neutral_projected_adelicPoint [CharZero K] (hG : IsConnectedReductive G)
    (a : G ≅ G) (p : rationalPoints G) (φ : 𝔸[F] →ₐ[F] K) :
    Nonempty (baseChangeField (neutral a p hG) K ≅
      neutral ((GroupScheme.baseChange (baseMap F K)).mapIso a)
        ((baseChangeCoeffEquiv F K G).symm (Lie.affineMap G φ (adelicPoint p)))
        (hG.baseChange_fieldPoint (baseMap F K))) := by
  rw [projected_adelicPoint]
  exact neutral_baseChange hG a p K

/-- The translation comparison for a field receiving the adelic coefficients. -/
theorem neutral_projected_translate [CharZero K] (hG : IsConnectedReductive G)
    (a : G ≅ G) {p : rationalPoints G} {c c' : AdelicCoset i}
    {δ δ' g : AdelicGroupPoints F G} (hδ : c.HasEndpoint a p δ)
    (hg : c.IsTranslate g c') (hδ' : c'.HasEndpoint a p δ') (φ : 𝔸[F] →ₐ[F] K) :
    Nonempty (neutral ((GroupScheme.baseChange (baseMap F K)).mapIso a)
        ((baseChangeCoeffEquiv F K G).symm (Lie.affineMap G φ δ))
        (hG.baseChange_fieldPoint (baseMap F K)) ≅
      neutral ((GroupScheme.baseChange (baseMap F K)).mapIso a)
        ((baseChangeCoeffEquiv F K G).symm (Lie.affineMap G φ δ'))
        (hG.baseChange_fieldPoint (baseMap F K))) := by
  rw [endpoint_translate hδ hg hδ', projected_conjugate]
  exact neutral_conj _ _ _ _

end Adeles

end OrbitalSign

open OrbitalSign

/-- Descend connected reductivity from the geometric fixed subgroup theorem. -/
theorem neutralReductive_of_quasiSemisimpleFixed (h : QuasiSemisimpleFixedStatement.{u}) :
    NeutralReductiveStatement.{u} := by
  intro k _ _ H hH a y hy
  obtain ⟨B, T, b, t, hBT, hb, ht⟩ := hy
  let f := toAlgebraicClosure k
  let bc := GroupScheme.baseChange f
  let C := full hH a y
  obtain ⟨_, hfix⟩ := h (AlgebraicClosure k) (bc.obj H) (hH.baseChange_fieldPoint f)
    (bc.mapIso (adjointAt a y)) B T b t hBT hb ht (bc.obj C.group) (bc.map C.hom)
    (full_represents_baseChange hH a y (AlgebraicClosure k)) (C.closed.baseChange f)
  apply IsConnectedReductive.of_fieldExtension (K := AlgebraicClosure k)
  exact IsConnectedReductive.of_iso (IdentityComponent.baseChangeIso C.group
    (algebraMap k (AlgebraicClosure k))) hfix.1

set_option maxHeartbeats 1200000 in
/-- Diagonal and translation comparisons at every finite and real place. -/
theorem orbitalNeutralComparison : OrbitalNeutralComparisonStatement.{u} := by
  intro F _ _ G hG θ p
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro v
    let : CharZero (FiniteCompletion F v) :=
      charZero_of_injective_algebraMap (algebraMap F (FiniteCompletion F v)).injective
    exact neutral_projected_adelicPoint (K := FiniteCompletion F v) hG θ p
      (adeleProjection F (.inr v))
  · intro w
    let : CharZero w.val.Completion :=
      charZero_of_injective_algebraMap (algebraMap F w.val.Completion).injective
    exact neutral_projected_adelicPoint (K := w.val.Completion) hG θ p
      (adeleProjection F (.inl w.val))
  · intro I i c δ hδ g c' δ' hg hδ'
    constructor
    · intro v
      let : CharZero (FiniteCompletion F v) :=
        charZero_of_injective_algebraMap (algebraMap F (FiniteCompletion F v)).injective
      exact neutral_projected_translate (K := FiniteCompletion F v) hG θ hδ hg hδ'
        (adeleProjection F (.inr v))
    · intro w
      let : CharZero w.val.Completion :=
        charZero_of_injective_algebraMap (algebraMap F w.val.Completion).injective
      exact neutral_projected_translate (K := w.val.Completion) hG θ hδ hg hδ'
        (adeleProjection F (.inl w.val))

end Langlands.Stabilization.TwistedElliptic
