import Langlands.Stabilization.TwistedElliptic.GeomAdelicTorsor
import Langlands.Stabilization.TwistedElliptic.WideCoverTorus
import Langlands.GroupScheme.SimplyConnected.DerivedCoverTorusProductSmoothProof
import Langlands.GroupScheme.SubgroupIntersectionKernelComparison
import Langlands.GroupScheme.SubgroupFunctor.FppfProductLaws
import Langlands.GroupScheme.Torus.ConnectedReductive

/-! # The coset of factorizations of a geometric adelic point -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

variable {F : Type u} [Field F] [NumberField F] {H D C : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}

/-- For `ρ = π ≫ d`, the points `k` of the cover with `ρ(k) x` in the maximal torus
form a left coset under its inverse image. -/
def coverTorusCoset (d : D ⟶ H) (π : C ⟶ D) (t : T.toGrp ⟶ H)
    (hc : IsSimplyConnectedDerivedCover d π) (ht : IsMaximalTorus t) (x : WidePoints H) :
    GeomAdelicCoset (subgroupIntersectionFst (π ≫ d) t) where
  sections U p := {k | (k ≫ (π ≫ d).hom.hom) * (p ≫ x) ∈ (SubgroupFunctor.range t).carrier U}
  localSection := by
    let q := subgroupProductMap (π ≫ d) t
    have : Smooth q.left := derivedCoverTorusProductSmooth F H D C T d π t hc ht
    have : Surjective q.left := surjective_subgroupProductMap_of_surjective_first π d t
      hc.isSimplyConnectedCover.isCentralIsogeny.surjective
      (derivedMaximalTorusProductSurjectivity F H D T d t hc.isConnectedReductive
        hc.isDerivedSubgroup ht)
    let U := geomAdelicSpec F
    let V := Over.mk (pullback.fst x.left q.left ≫ U.hom)
    let p : V ⟶ U := Over.homMk (pullback.fst x.left q.left) rfl
    let r : V ⟶ C.X ⊗ T.toGrp.X := Over.homMk (pullback.snd x.left q.left) (by
      rw [← Over.w q, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w x]
      rfl)
    have e : p ≫ x = r ≫ q := Over.OverMorphism.ext pullback.condition
    refine ⟨V, p, ?_, ?_, ?_, (r ≫ fst C.X T.toGrp.X)⁻¹, r ≫ snd C.X T.toGrp.X, ?_⟩
    · change Flat (pullback.fst x.left q.left)
      infer_instance
    · change Surjective (pullback.fst x.left q.left)
      infer_instance
    · change LocallyOfFinitePresentation (pullback.fst x.left q.left)
      infer_instance
    · rw [e]
      simp only [q, subgroupProductMap, MonObj.comp_mul, GrpObj.inv_comp, Category.assoc,
        inv_mul_cancel_left]
      rfl
  pull := by
    intro U V p b k hk
    simpa only [Set.mem_ofPred_eq, MonObj.comp_mul, Category.assoc] using
      (SubgroupFunctor.range t).comp_mem b hk
  descend := by
    intro U V p b k hf hs hl hk
    have : IsClosedImmersion t.hom.hom.left := ht.2.1
    have : Mono t.hom.hom := Over.mono_of_mono_left _
    apply SubgroupFunctor.isFppfLocal_range t U V b hf hs hl
    simpa only [Set.mem_ofPred_eq, MonObj.comp_mul, Category.assoc] using hk
  coset := by
    intro U p k l hk
    rw [range_subgroupIntersectionFst_eq_comap]
    let A := (SubgroupFunctor.range t).carrier U
    let ρ := (π ≫ d).hom.hom
    change (k ≫ ρ) * (p ≫ x) ∈ A at hk
    change (l ≫ ρ) * (p ≫ x) ∈ A ↔ (l * k⁻¹) ≫ ρ ∈ A
    rw [MonObj.mul_comp, GrpObj.inv_comp]
    constructor
    · intro hl
      simpa only [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right] using A.mul_mem hl (A.inv_mem hk)
    · intro hl
      simpa only [← mul_assoc, inv_mul_cancel_right] using A.mul_mem hl hk

/-- Triviality of geometric adelic torsors gives factorizations by the simply connected
derived cover and a maximal torus. -/
theorem wideCoverTorus_of_geomAdelicTorsor (ht : GeomAdelicTorsorStatement.{u}) :
    WideCoverTorusStatement.{u} := by
  intro F _ _ H D C T d π t hc hT x
  have hA := derivedCoverMaximalTorusPreimage F H D C T d π t hc hT
  obtain ⟨k, s, e⟩ := ht hA.isConnectedReductive_of_fieldSplitting
    (isClosedSubgroup_subgroupIntersectionFst (π ≫ d) hT.2.1) (coverTorusCoset d π t hc hT x)
  change s ≫ t.hom.hom = (k ≫ (π ≫ d).hom.hom) * (𝟙 _ ≫ x) at e
  refine ⟨k⁻¹, s, ?_⟩
  change x = (k⁻¹ ≫ (π ≫ d).hom.hom) * (s ≫ t.hom.hom)
  rw [e, Category.id_comp, GrpObj.inv_comp, inv_mul_cancel_left]

end Langlands.Stabilization.TwistedElliptic
