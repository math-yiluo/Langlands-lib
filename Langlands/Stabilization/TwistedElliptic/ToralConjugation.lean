import Langlands.Stabilization.TwistedElliptic.LiftedConjugationProof
import Langlands.Stabilization.TwistedElliptic.InnerAction
import Langlands.Stabilization.TwistedElliptic.CriterionHasseChart
import Langlands.GroupScheme.CentralIsogeny.Uniqueness

/-! # Lifted conjugation in a family -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.LiftedConjugation

open GroupScheme Adelic

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {F : Type u} [Field F] {G D C : GroupScheme (Spec (CommRingCat.of F))}
  {d : D ⟶ G} {π : C ⟶ D} {U V : Over (Spec (CommRingCat.of F))}

theorem coverDescent (hc : IsSimplyConnectedDerivedCover d π) :
    Descent (π ≫ d) (center G) := by
  refine ⟨hc.isSimplyConnectedCover.isSimplyConnected.isSemisimple, ?_, ?_⟩
  · intro U x hx
    apply hc.isSimplyConnectedCover.isCentralIsogeny.mem_center_of_comp_eq_one
    have : Mono d.hom.hom := hc.isDerivedSubgroup.isRepresentedBy.1
    rw [← cancel_mono d.hom.hom, MonObj.one_comp, Category.assoc, ← Grp.comp_hom_hom]
    exact hx
  · intro U w hw x
    exact commute_of_mem_center hw _

private theorem central_conj {M : Type*} [Group M] (z k a : M) (hz : ∀ b, Commute z b) :
    k * a * k⁻¹ = z * k * a * (z * k)⁻¹ := by
  calc k * a * k⁻¹ = (k * a * k⁻¹) * z * z⁻¹ := by group
    _ = z * (k * a * k⁻¹) * z⁻¹ := by rw [(hz _).eq]
    _ = _ := by group

/-- Conjugation by `a` on the cover is defined on an arbitrary test scheme.
After any base change admitting a lift `k` modulo the centre it is conjugation by `k`. -/
theorem exists_family (hc : IsSimplyConnectedDerivedCover d π) (a : U ⟶ G.X) (x : U ⟶ C.X) :
    ∃ y : U ⟶ C.X, y ≫ (π ≫ d).hom.hom = a * (x ≫ (π ≫ d).hom.hom) * a⁻¹ ∧
      ∀ {V : Over (Spec (CommRingCat.of F))} (b : V ⟶ U) (l : V ⟶ C.X),
        (b ≫ a) * (l ≫ (π ≫ d).hom.hom)⁻¹ ∈ (center G).carrier V →
          b ≫ y = l * (b ≫ x) * l⁻¹ := by
  obtain ⟨W, p, hf, hs, hl, z, k, hz, he⟩ := connectedLift hc a
  rw [← Grp.comp_hom_hom] at he
  have pull {V : Over (Spec (CommRingCat.of F))} (q : V ⟶ W) :
      (q ≫ p ≫ a) * ((q ≫ k) ≫ (π ≫ d).hom.hom)⁻¹ ∈ (center G).carrier V := by
    rw [he, MonObj.comp_mul, Category.assoc, mul_inv_cancel_right]
    exact (center G).comp_mem q hz
  obtain ⟨y, hy⟩ := CocycleTorsor.exists_desc p (k * (p ≫ x) * k⁻¹) (by
    intro T b c hbc
    have hb := pull b
    rw [← Category.assoc b p, hbc, Category.assoc] at hb
    simp only [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, hbc]
    exact (coverDescent hc).independent hb (pull c) _)
  refine ⟨y, ?_, ?_⟩
  · have : Epi p := Over.epi_of_epi_left _
    apply (cancel_epi p).mp
    rw [← Category.assoc, hy, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp,
      Category.assoc, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, he]
    exact central_conj _ _ _ (commute_of_mem_center hz)
  · intro V b l hb
    obtain ⟨T, u, v, hf', hs', hl', huv⟩ := pullCover p b hf hs hl
    have : Epi u := Over.epi_of_epi_left _
    apply (cancel_epi u).mp
    have hv := pull v
    rw [← Category.assoc v p, ← huv, Category.assoc] at hv
    rw [← Category.assoc u b, huv, Category.assoc, hy, MonObj.comp_mul, MonObj.comp_mul,
      GrpObj.comp_inv, ← Category.assoc v p, ← huv, Category.assoc, MonObj.comp_mul,
      MonObj.comp_mul, GrpObj.comp_inv]
    apply (coverDescent hc).independent hv
    simpa only [MonObj.comp_mul, GrpObj.comp_inv, Category.assoc] using (center G).comp_mem u hb

section Rigidity

variable {K : Type u} [Field K] [IsAlgClosed K]
  {T : GroupScheme (Spec (CommRingCat.of K))}

open private Langlands.Stabilization.TwistedElliptic.HasseChart.finite_cancel from
  Langlands.Stabilization.TwistedElliptic.CriterionHasseChart

theorem family_ext (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of F))
    (hT : IsConnectedReductive T) (hc : IsSimplyConnectedDerivedCover d π)
    {f g : (Over.map b).obj T.X ⟶ C.X}
    (h : f ≫ (π ≫ d).hom.hom = g ≫ (π ≫ d).hom.hom)
    (h1 : (Over.map b).map η[T.X] ≫ f = (Over.map b).map η[T.X] ≫ g) : f = g := by
  have : Mono d.hom.hom := hc.isDerivedSubgroup.isRepresentedBy.1
  have := hc.isSimplyConnectedCover.isCentralIsogeny.isFinite
  have : IsFinite ((GroupScheme.baseChange b).map π).hom.hom.left :=
    MorphismProperty.overPullbackMap (P := @IsFinite) b π.hom.hom inferInstance
  obtain ⟨f, rfl⟩ := (baseChangePointsEquiv b C T.X).surjective f
  obtain ⟨g, rfl⟩ := (baseChangePointsEquiv b C T.X).surjective g
  apply congrArg (baseChangePointsEquiv b C T.X)
  apply Langlands.Stabilization.TwistedElliptic.HasseChart.finite_cancel hT ((GroupScheme.baseChange b).map π)
  · apply (baseChangePointsEquiv b D T.X).injective
    rw [baseChangePointsEquiv_comp, baseChangePointsEquiv_comp]
    apply (cancel_mono d.hom.hom).mp
    simpa only [Grp.comp_hom_hom, Category.assoc] using h
  · apply (baseChangePointsEquiv b C _).injective
    rw [baseChangePointsEquiv_naturality, baseChangePointsEquiv_naturality]
    exact h1

end Rigidity

end Langlands.Stabilization.TwistedElliptic.LiftedConjugation
