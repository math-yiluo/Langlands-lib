import Langlands.Stabilization.TwistedElliptic.FactorsCycle
import Langlands.GroupScheme.SL2CentralExtension.Uniqueness
import Langlands.GroupScheme.Reductive.SplitIsogenyRigidityReduction
import Langlands.GroupScheme.Reductive.FiniteCenterBaseChange
import Langlands.GroupScheme.SubgroupFunctor.FppfProductSolvable

/-! # Compatibility of lifted conjugations along the map of covers -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic

universe u

variable {F : Type u} [Field F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {R : TorusResolution i}

namespace TorusResolution

variable (R) {U : Over (Spec (CommRingCat.of F))}

/-- The map of simply connected covers on test points followed by conjugation
by an ambient cover point. -/
def conjugatedLift (a : U ⟶ R.CG.X) : (U ⟶ R.CI.X) →* (U ⟶ R.CG.X) :=
  (MulAut.conj a).toMonoidHom.comp ((yonedaGrp.map R.lift).app (Opposite.op U)).hom

theorem conjugatedLift_apply (a : U ⟶ R.CG.X) (x : U ⟶ R.CI.X) :
    R.conjugatedLift a x = a * (x ≫ R.lift.hom.hom) * a⁻¹ := rfl

theorem stable_locallyCommutator (x : U ⟶ R.CI.X) : RelativeDerived.LocallyCommutator x := by
  have h := R.coverI.isSimplyConnectedCover.isSimplyConnected.isSemisimple
  refine relativeSemisimpleFppfPerfect _ _ h.isConnectedReductive.isReductive ?_ U x
  intro s
  exact ⟨h.isConnectedReductive.baseChange_fieldPoint (GroupScheme.geometricPoint _ s),
    h.hasFiniteCenter.baseChange (GroupScheme.geometricPoint _ s)⟩

end TorusResolution

namespace AdelicPair

variable (P : AdelicPair R) {U : Over (Spec (CommRingCat.of F))}

theorem ambientCover_mem_center {x : U ⟶ R.CG.X} (hx : x ≫ P.ambientCover.hom.hom = 1) :
    x ∈ (center R.CG).carrier U := by
  apply R.coverG.isSimplyConnectedCover.isCentralIsogeny.mem_center_of_comp_eq_one
  let d := R.dG ≫ P.j
  have : Mono d.hom.hom := (R.coverG.isDerivedSubgroup.1.comp P.closedJ).mono_overHom
  rw [← cancel_mono d.hom.hom, MonObj.one_comp, Category.assoc]
  exact hx

/-- Equality of the projected conjugations on every refinement determines
the conjugated map of covers on the original test scheme. -/
theorem conjugatedLift_eq (a b : U ⟶ R.CG.X)
    (h : ∀ (V : Over (Spec (CommRingCat.of F))) (p : V ⟶ U) (x : V ⟶ R.CI.X),
      R.conjugatedLift (p ≫ a) x ≫ P.ambientCover.hom.hom =
        R.conjugatedLift (p ≫ b) x ≫ P.ambientCover.hom.hom)
    (x : U ⟶ R.CI.X) : R.conjugatedLift a x = R.conjugatedLift b x := by
  obtain ⟨𝒰, h𝒰⟩ := R.stable_locallyCommutator x
  apply RelativeDerived.fppfCover_hom_ext 𝒰
  intro j
  let V : Over (Spec (CommRingCat.of F)) := Over.mk (𝒰.f j ≫ U.hom)
  let p : V ⟶ U := Over.homMk (𝒰.f j) rfl
  have hc (y : V ⟶ R.CI.X) :
      R.conjugatedLift (p ≫ a) y * (R.conjugatedLift (p ≫ b) y)⁻¹ ∈ Subgroup.center (V ⟶ R.CG.X) := by
    have hz := P.ambientCover_mem_center
      (x := R.conjugatedLift (p ≫ a) y * (R.conjugatedLift (p ≫ b) y)⁻¹)
      (by rw [MonObj.mul_comp, GrpObj.inv_comp, h V p y, mul_inv_cancel])
    exact Subgroup.mem_center_iff.mpr (fun z => (commute_of_mem_center hz z).eq.symm)
  have he := SL2CentralExtension.eq_on_commutator_of_centralDifference _ _ hc (p ≫ x) (h𝒰 j)
  change p ≫ R.conjugatedLift a x = p ≫ R.conjugatedLift b x
  simpa only [TorusResolution.conjugatedLift_apply, MonObj.comp_mul, GrpObj.comp_inv,
    Category.assoc] using he

private theorem conjugate_eq {M : Type*} [Group M] {a b x : M}
    (hc : Commute (b * a⁻¹) (a * x * a⁻¹)) :
    a * x * a⁻¹ = b * x * b⁻¹ := by
  calc
    _ = (b * a⁻¹) * (a * x * a⁻¹) * (b * a⁻¹)⁻¹ := by rw [hc.eq, mul_inv_cancel_right]
    _ = _ := by group

theorem conjugatedLift_compare {k : U ⟶ R.CI.X} {l : U ⟶ R.CG.X} {b : U ⟶ P.H.X}
    (hk : b * (k ≫ P.stableCover.hom.hom)⁻¹ ∈ (SubgroupFunctor.range P.a).centralizer.carrier U)
    (hl : b * (l ≫ P.ambientCover.hom.hom)⁻¹ ∈ (center P.H).carrier U)
    (x : U ⟶ R.CI.X) :
    R.conjugatedLift (k ≫ R.lift.hom.hom) x = R.conjugatedLift l x := by
  apply P.conjugatedLift_eq
  intro V p y
  have h₁ : Commute ((p ≫ b) * ((p ≫ k) ≫ P.stableCover.hom.hom)⁻¹)
      (((p ≫ k) ≫ P.stableCover.hom.hom) * (y ≫ P.stableCover.hom.hom) *
        ((p ≫ k) ≫ P.stableCover.hom.hom)⁻¹) := by
    simpa only [MonObj.mul_comp, MonObj.comp_mul, GrpObj.inv_comp, GrpObj.comp_inv,
      Category.assoc] using hk V p _ (P.stableCover_mem ((p ≫ k) * y * (p ≫ k)⁻¹))
  have h₂ : Commute ((p ≫ b) * ((p ≫ l) ≫ P.ambientCover.hom.hom)⁻¹)
      (((p ≫ l) ≫ P.ambientCover.hom.hom) * (y ≫ P.stableCover.hom.hom) *
        ((p ≫ l) ≫ P.ambientCover.hom.hom)⁻¹) := by
    rw [Category.assoc p l, ← GrpObj.comp_inv, ← MonObj.comp_mul]
    exact hl V p _
  simpa only [TorusResolution.conjugatedLift_apply, MonObj.mul_comp, GrpObj.inv_comp,
    stableCover, Grp.comp_hom_hom, Category.assoc] using
    (conjugate_eq h₁).trans (conjugate_eq h₂).symm

variable [NumberField F]

/-- Lifted conjugation in the stabilizer transports to the ambient action
under the map of simply connected covers. -/
theorem liftedConjugation_map (ha : LiftedConjugationStatement.{u})
    (b : WidePoints P.H) (_ : b ∈ (wideMap P.a).range) (X Y : WidePoints R.CI)
    (h : LiftedConjugation P.stableCover (SubgroupFunctor.range P.a).centralizer b X Y) :
    LiftedConjugation P.ambientCover (center P.H) b (wideMap R.lift X) (wideMap R.lift Y) := by
  obtain ⟨U, p, k, hf, hs, hl, hk, hY⟩ := h
  obtain ⟨_, V, q, l, hf', hs', hl', hm, _⟩ :=
    ((P.ambient_action ha).1 b (Subgroup.mem_top _) (wideMap R.lift X)).exists
  obtain ⟨W, r, s, he, h₁, h₂, h₃⟩ :=
    SubgroupFunctor.exists_fppf_refinement p q hf hs hl hf' hs' hl'
  have hk' : ((r ≫ p) ≫ b) * ((r ≫ k) ≫ P.stableCover.hom.hom)⁻¹ ∈
      (SubgroupFunctor.range P.a).centralizer.carrier W := by
    simpa only [MonObj.comp_mul, GrpObj.comp_inv, Category.assoc] using
      (SubgroupFunctor.range P.a).centralizer.comp_mem r hk
  have hm' : ((r ≫ p) ≫ b) * ((s ≫ l) ≫ P.ambientCover.hom.hom)⁻¹ ∈ (center P.H).carrier W := by
    rw [he]
    simpa only [MonObj.comp_mul, GrpObj.comp_inv, Category.assoc] using (center P.H).comp_mem s hm
  refine ⟨W, r ≫ p, s ≫ l, h₁, h₂, h₃, hm', ?_⟩
  have hc := P.conjugatedLift_compare hk' hm' ((r ≫ p) ≫ X)
  rw [wideMap_apply, wideMap_apply, ← Category.assoc, Category.assoc r p Y, hY]
  simpa only [TorusResolution.conjugatedLift_apply, MonObj.comp_mul, MonObj.mul_comp,
    GrpObj.comp_inv, GrpObj.inv_comp, Category.assoc] using hc

end AdelicPair
end Langlands.Stabilization.TwistedElliptic
