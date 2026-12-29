import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardReduction
import Langlands.GroupScheme.Torus.MaximalSelfCentralizing
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion
import Langlands.GroupScheme.AlgebraicFundamentalGroupMapProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupComparisonProof

/-! # Complementary endomorphisms on the fundamental group -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme AlgebraicFundamentalGroup

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

/-- Two endomorphisms whose values multiply to the original point on every test. -/
def Complementary {S : Scheme} {P : GroupScheme S} (f g : P ⟶ P) : Prop :=
  ∀ (U : Over S) (x : U ⟶ P.X), (x ≫ f.hom.hom) * (x ≫ g.hom.hom) = x

namespace Complementary

variable {S S' : Scheme} {P : GroupScheme S} {f g : P ⟶ P} (h : Complementary f g)

include h

theorem baseChange (b : S' ⟶ S) :
    Complementary ((GroupScheme.baseChange b).map f) ((GroupScheme.baseChange b).map g) := by
  intro U x
  apply (baseChangePointsEquiv b P U).injective
  rw [map_mul, baseChangePointsEquiv_comp, baseChangePointsEquiv_comp]
  exact h _ _

theorem commute {U : Over S} (x y : U ⟶ P.X) :
    Commute (x ≫ f.hom.hom) (y ≫ g.hom.hom) := by
  have e := h U (y * x)
  rw [MonObj.mul_comp, MonObj.mul_comp] at e
  apply mul_left_cancel (a := y ≫ f.hom.hom)
  apply mul_right_cancel (b := x ≫ g.hom.hom)
  calc
    _ = (y ≫ f.hom.hom) * (x ≫ f.hom.hom) * ((y ≫ g.hom.hom) * (x ≫ g.hom.hom)) := by
      simp only [mul_assoc]
    _ = y * x := e
    _ = _ := by
      simpa only [mul_assoc] using congrArg₂ (· * ·) (h U y).symm (h U x).symm

theorem symm : Complementary g f := fun U x => (h.commute x x).eq.symm.trans (h U x)

theorem commute_of_commute {U : Over S} {x y : U ⟶ P.X} (hc : Commute x y) :
    Commute (x ≫ f.hom.hom) y := by
  have hff : Commute (x ≫ f.hom.hom) (y ≫ f.hom.hom) := by
    change _ * _ = _ * _
    rw [← MonObj.mul_comp, ← MonObj.mul_comp, hc.eq]
  exact (h U y) ▸ hff.mul_right (h.commute x y)

variable {T : CommGroupScheme S} {i : T.toGrp ⟶ P}

theorem preserves (hs : torusCentralizer i = SubgroupFunctor.range i) :
    SubgroupFunctor.range (i ≫ f) ≤ SubgroupFunctor.range i := by
  rw [← hs]
  intro U x hx
  obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  apply (mem_torusCentralizer i).mpr
  intro V a t
  change Commute (a ≫ z ≫ i.hom.hom ≫ f.hom.hom) (t ≫ i.hom.hom)
  rw [← Category.assoc, ← Category.assoc]
  apply h.commute_of_commute
  change _ * _ = _ * _
  rw [← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm]

theorem restrict (hi : IsClosedSubgroup i) (hs : torusCentralizer i = SubgroupFunctor.range i) :
    ∃ a b : T ⟶ T, i ≫ f = CommGroupScheme.groupHom a ≫ i ∧
      i ≫ g = CommGroupScheme.groupHom b ≫ i ∧ a + b = 𝟙 T := by
  have : Mono i.hom.hom.left := hi.mono
  have hm : Mono i.hom.hom := Over.mono_of_mono_left _
  have hr : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨hm, rfl⟩
  let a : T ⟶ T := Additive.ofMul (hr.liftOfLE _ (h.preserves hs))
  let b : T ⟶ T := Additive.ofMul (hr.liftOfLE _ (h.symm.preserves hs))
  have ha : CommGroupScheme.groupHom a ≫ i = i ≫ f := hr.liftOfLE_comp _ (h.preserves hs)
  have hb : CommGroupScheme.groupHom b ≫ i = i ≫ g := hr.liftOfLE_comp _ (h.symm.preserves hs)
  refine ⟨a, b, ha.symm, hb.symm, ?_⟩
  apply CommGroupScheme.hom_ext_points
  intro U x
  apply (cancel_mono i.hom.hom).mp
  rw [comp_groupHom_add, MonObj.mul_comp, Category.assoc, Category.assoc]
  have ea := congrArg (fun k => k.hom.hom) ha
  have eb := congrArg (fun k => k.hom.hom) hb
  change (CommGroupScheme.groupHom a).hom.hom ≫ i.hom.hom = i.hom.hom ≫ f.hom.hom at ea
  change (CommGroupScheme.groupHom b).hom.hom ≫ i.hom.hom = i.hom.hom ≫ g.hom.hom at eb
  rw [ea, eb, ← Category.assoc, ← Category.assoc, h]
  change _ = (x ≫ 𝟙 T.X) ≫ i.hom.hom
  rw [Category.comp_id]

end Complementary

variable {F K : Type} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {P : GroupScheme (Spec (CommRingCat.of F))} {f g : P ⟶ P}

theorem Complementary.fundamental_add (h : Complementary f g) (hP : IsConnectedReductive P) :
    fundamentalGroupMap F K P P hP hP f + fundamentalGroupMap F K P P hP hP g =
      LinearMap.id := by
  let a := chosenChoice F P hP
  let q := algebraBaseMap F K
  let i := (GroupScheme.baseChange q).map a.inclusion
  have hs : torusCentralizer (T := (CommGroupScheme.baseChange q).obj a.torus) i =
      SubgroupFunctor.range i := by
    unfold i
    rw [torusCentralizer_baseChange, maximalTorusCentralizer F P hP _ _ a.isMaximal]
    exact (SubgroupFunctor.range_baseChangeHom _ a.inclusion).symm
  obtain ⟨u, v, hu, hv, huv⟩ := (h.baseChange q).restrict (a.isMaximal.2.1.baseChange q) hs
  apply LinearMap.ext
  intro x
  obtain ⟨ν, rfl⟩ := (a.corootImage K).mkQ_surjective x
  have hf := (algebraicFundamentalGroupMap F K P P hP hP a a f).2.1.2 a u hu ν
  have hg := (algebraicFundamentalGroupMap F K P P hP hP a a g).2.1.2 a v hv ν
  change a.mapTo K a f (a.projection K ν) + a.mapTo K a g (a.projection K ν) =
    a.projection K ν
  rw [hf, hg, (algebraicFundamentalGroupComparison F K P hP).2.1 a, LinearMap.id_apply,
    LinearMap.id_apply, ← map_add, ← Preadditive.comp_add, huv, Category.comp_id]

end Langlands.Stabilization.TwistedElliptic
