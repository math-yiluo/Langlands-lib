import Langlands.Stabilization.TwistedElliptic.AdelicComparisonReductionProof
import Langlands.Global.GeometricAdeleLifting
import Langlands.GroupScheme.GeometricConnectedness
import Langlands.GroupScheme.QuotientCell

/-! # Galois-fixed geometric adelic cosets by lifting adelic quotient points -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

universe u

namespace AdelicPair

variable {F : Type u} [Field F] [NumberField F] {I G : GroupScheme (Spec (CommRingCat.of F))}
  {i : I ⟶ G} {Q : Over (Spec (CommRingCat.of F))}
variable [Smooth I.X.hom] [IsAffineHom I.X.hom] {R : TorusResolution i}
  {P : AdelicPair R} {q : P.H.X ⟶ Q}

/-- For comparison it suffices to lift scalar extensions of adelic points of the quotient. -/
private theorem comparison_of_lifts (hq : Presentation P.a q)
    (hl : ∀ d : adelicSpec F ⟶ Q, ∃ x : WidePoints P.H, x ≫ q = scalarExtension F ≫ d) :
    P.Comparison := by
  classical
  have hr := P.restrict_presentation hq
  choose d hd using hr.exists_value
  choose x hx using fun c : AdelicCoset i => hl (d c)
  let f : AdelicCoset i → P.Fixed := fun c =>
    ⟨Quotient.mk _ (x c), fixed_of_value hq _ _ (hx c).symm⟩
  have he (c : AdelicCoset i) (y : WidePoints P.H) :
      (f c).val = Quotient.mk _ y ↔ scalarExtension F ≫ d c = y ≫ q := by
    change Quotient.mk _ (x c) = Quotient.mk _ y ↔ _
    rw [mk_eq_iff hq, hx]
  have hi : Function.Injective f := by
    intro c c' e
    have ec := (he c (x c')).mp (by rw [e])
    have : EffectiveEpi (scalarExtension F).left := scalarExtension_effectiveEpi F
    have hdd := AdelicCoset.cancel_left_epi (scalarExtension F) (ec.trans (hx c'))
    exact (hd c).coset_eq (hdd.symm ▸ hd c')
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨y, hy⟩ := Quotient.exists_rep z.val
    obtain ⟨d', hd'⟩ := exists_adelicPoint_of_fixed (y ≫ q)
      ((invariant_iff_fixed hq y).mp (z.property y hy))
    obtain ⟨c, hc⟩ := hr.exists_coset d'
    refine ⟨c, Subtype.ext (Eq.trans ?_ hy)⟩
    exact (he c y).mpr (by rw [(hd c).unique hc, hd'])
  refine ⟨Equiv.ofBijective f ⟨hi, hs⟩, fun c y => ?_⟩
  exact (he c y).trans (P.presents_iff_value hq (hd c) y).symm

end AdelicPair

open AdelicPair

/-- The connected stabilizer gives geometrically connected quotient fibers, so every
adelic quotient point acquires a representative over the geometric adeles. -/
theorem adelicComparison : AdelicComparisonStatement.{u} := by
  intro F _ _ I G _ _ i R P
  have := P.reductive.smooth
  have := P.reductive.isAffineHom
  have := P.connected.smooth
  have := P.connected.isAffineHom
  have := P.connected.connectedSpace
  have : GeometricallyConnected P.A.X.hom := P.A.geometricallyConnected_of_connected
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  obtain ⟨Y, p, hsep, hft, hqc, hsm, hs, _, hp⟩ :=
    smoothSubgroupQuotientExistence F P.H P.A P.a P.closedA P.connected.smooth
  have hconn : GeometricallyConnected p.left := by
    have : Mono P.a.hom.hom := P.closedA.mono_overHom
    have hpb := (QuotientCell.multiplication_isPullback P.a (𝟙 P.H.X) p hp).map
      (Over.forget (Spec (CommRingCat.of F)))
    change IsPullback (QuotientCell.multiplication P.a (𝟙 P.H.X)).left
      (fst P.H.X P.A.X).left p.left ((𝟙 _) ≫ p).left at hpb
    simp only [Category.id_comp] at hpb
    have hfst : GeometricallyConnected (fst P.H.X P.A.X).left := by
      change GeometricallyConnected (pullback.fst P.H.X.hom P.A.X.hom)
      infer_instance
    have : MorphismProperty.DescendsAlong
        (@GeometricallyConnected : MorphismProperty Scheme.{u}) @Surjective :=
      GeometricallyConnected.descendsAlong_surjective
    exact MorphismProperty.of_isPullback_of_descendsAlong
      (P := @GeometricallyConnected) (Q := @Surjective) hpb.flip hs hfst
  refine comparison_of_lifts (P := P) (q := (𝟙 P.H.X)⁻¹ ≫ p) ⟨?_, ?_⟩ ?_
  · intro U x y
    rw [← Category.assoc, ← Category.assoc y, GrpObj.comp_inv, GrpObj.comp_inv,
      Category.comp_id, Category.comp_id, hp, inv_inv]
  · intro U d
    obtain ⟨V, a, x, hf, hs', hl, e⟩ := pull_cover d p inferInstance hs inferInstance
    refine ⟨V, a, x⁻¹, hf, hs', hl, ?_⟩
    rw [← Category.assoc, GrpObj.comp_inv, Category.comp_id, inv_inv, e]
  · intro d
    obtain ⟨x, hx⟩ := Global.GeometricLocalTensor.lift_adelic p 1 d
    let y : WidePoints P.H := x
    refine ⟨y⁻¹, ?_⟩
    rw [← Category.assoc, GrpObj.comp_inv, Category.comp_id, inv_inv]
    exact hx

end Langlands.Stabilization.TwistedElliptic
