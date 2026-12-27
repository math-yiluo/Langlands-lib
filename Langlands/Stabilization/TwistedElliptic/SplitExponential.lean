import Langlands.Stabilization.TwistedElliptic.PeriodLog
import Langlands.Stabilization.TwistedElliptic.RationalPairing
import Langlands.Stabilization.Coefficient.FixedCoordinatesProof

/-! # Exponential coordinates on the neutral fixed centre -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic.SplitExponential

open Coefficient Endoscopy.Data Endoscopy.Parameter Endoscopy.Generic
open Endoscopy.LocalDuality Multiplicative Representation PeriodSpace

universe u

set_option autoImplicit false
set_option maxHeartbeats 500000

variable {W : Type u} [Group W] [TopologicalSpace W] {F : Type} [Field F] [NumberField F]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
  (A : GlobalData F D)

theorem free : Module.Free ℤ A.G.splitLattice := by
  let : Module.Finite ℤ (Coinvariants A.G.ρ) := Coinvariants.instFinite A.G.ρ
  unfold CentreModel.splitLattice
  infer_instance

theorem finite : Module.Finite ℤ A.G.splitLattice := by
  let : Module.Finite ℤ (Coinvariants A.G.ρ) := Coinvariants.instFinite A.G.ρ
  unfold CentreModel.splitLattice
  infer_instance

attribute [local instance] free finite

/-- A point in the dual of the torsion-free coinvariants, viewed in the centre. -/
def point : Points A.G.splitLattice →+ Additive (center L.toMatrixLGroup) where
  toFun z := Additive.ofMul (A.G.eval.symm
    (z.comp A.G.splitMap).toAddMonoidHom.toMultiplicativeLeft)
  map_zero' := by
    apply Additive.toMul.injective
    apply A.G.eval.injective
    rw [toMul_ofMul, MulEquiv.apply_symm_apply, toMul_zero, map_one]
    exact MonoidHom.ext fun _ => rfl
  map_add' z w := by
    apply Additive.toMul.injective
    apply A.G.eval.injective
    simp only [toMul_add, toMul_ofMul, map_mul, MulEquiv.apply_symm_apply]
    exact MonoidHom.ext fun _ => rfl

theorem point_eval (z : Points A.G.splitLattice) (m : A.G.M) :
    A.G.eval (point A z).toMul (ofAdd m) = (z (A.G.splitMap m)).toMul := by
  rw [point, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul, MulEquiv.apply_symm_apply]
  rfl

theorem point_injective : Function.Injective (point A) := by
  intro z w h
  apply LinearMap.ext
  intro x
  obtain ⟨m,rfl⟩ := RationalPairing.split_surjective A x
  apply Additive.toMul.injective
  rw [← point_eval, h, point_eval]

/-- Exponentiate the split logarithm in the ambient centre. -/
def atLog : Coords A.G.splitLattice →+ Additive (center L.toMatrixLGroup) :=
  (point A).comp ((exponential A.G.splitLattice).toAddMonoidHom.comp
    (linear A.G.splitLattice).toAddEquiv.toAddMonoidHom)

theorem eval_atLog (v : Coords A.G.splitLattice) (m : A.G.M) :
    A.G.eval (atLog A v).toMul (ofAdd m) =
      (expUnit (linear A.G.splitLattice v (A.G.splitMap m))).toMul :=
  point_eval A _ m

theorem continuous_atLog : Continuous fun v => (atLog A v).toMul := by
  apply A.G.inducing.continuous_iff.mpr
  refine continuous_pi fun m => ?_
  change Continuous fun v => A.G.eval (atLog A v).toMul (ofAdd m)
  simp only [eval_atLog]
  exact continuous_exponential A.G.splitLattice (A.G.splitMap m)

theorem atLog_eq_zero (v : Coords A.G.splitLattice) :
    atLog A v = 0 ↔ v ∈ (periods A.G.splitLattice).range := by
  rw [atLog, AddMonoidHom.comp_apply, map_eq_zero_iff _ (point_injective A)]
  change exponential _ (linear _ v) = 0 ↔ _
  rw [exponential_eq_zero]
  exact exists_congr fun χ => by
    rw [← linear_periods, (linear A.G.splitLattice).injective.eq_iff]

private theorem mem_fixed (v : Coords A.G.splitLattice) :
    (atLog A v).toMul.val ∈ fixedG L := by
  obtain ⟨e,he⟩ := (fixedCoordinates A).1
  have hκ : A.G.eval (atLog A v).toMul ∈ fixedDual A.G.ρ := by
    intro σ m
    rw [eval_atLog, eval_atLog]
    have hm : A.G.splitMap (A.G.ρ σ m) = A.G.splitMap m :=
      congrArg (Submodule.torsion ℤ (Coinvariants A.G.ρ)).mkQ
        (Coinvariants.mk_self_apply A.G.ρ σ m)
    rw [hm]
  let κ : fixedDual A.G.ρ := ⟨_, hκ⟩
  have hz := he (e.symm κ)
  rw [e.apply_symm_apply] at hz
  change (A.G.eval.symm (A.G.eval (atLog A v).toMul)).val = _ at hz
  rw [MulEquiv.symm_apply_apply] at hz
  exact hz.symm ▸ (e.symm κ).property

theorem mem_neutral (v : Coords A.G.splitLattice) :
    (atLog A v).toMul.val ∈ neutral (fixedG L) := by
  let f : Coords A.G.splitLattice → fixedG L := fun w => ⟨_, mem_fixed A w⟩
  have hc : Continuous f := (continuous_subtype_val.comp (continuous_atLog A)).subtype_mk _
  have h := hc.mapsTo_connectedComponent 0
  have hf : f 0 = 1 := by
    apply Subtype.ext
    change (atLog A 0).toMul.val = _
    rw [map_zero]
    rfl
  rw [hf] at h
  exact ⟨f v, h (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial), rfl⟩

/-- The split exponential covers precisely the neutral fixed centre. -/
theorem neutral_iff (t : ComplexGL L.n) :
    t ∈ neutral (fixedG L) ↔ ∃ v, (atLog A v).toMul.val = t := by
  refine ⟨?_, by rintro ⟨v, rfl⟩; exact mem_neutral A v⟩
  rintro ⟨z,hz,rfl⟩
  obtain ⟨e, he⟩ := (fixedCoordinates A).1
  have h := (show Continuous e from e.continuous).mapsTo_connectedComponent 1
  rw [map_one] at h
  have hm : e z ∈ Subgroup.connectedComponentOfOne (fixedDual A.G.ρ) := h hz
  obtain ⟨_, _, d, hd⟩ := componentDuality A.G.ρ
  have ht : torsionRestriction A.G.ρ (e z) = 1 := by
    rw [← hd, ← map_one d, d.injective.eq_iff]
    exact (QuotientGroup.eq_one_iff _).mpr hm
  let T := Submodule.torsion ℤ (Coinvariants A.G.ρ)
  let g := (onCoinvariants A.G.ρ (e z)).toAdditiveRight.toIntLinearMap
  have hg : T ≤ LinearMap.ker g := by
    intro x hx
    exact congrArg Additive.ofMul (DFunLike.congr_fun ht (ofAdd ⟨x, hx⟩))
  obtain ⟨l, hl⟩ := exponential_surjective A.G.splitLattice (T.liftQ g hg)
  refine ⟨(linear _).symm l, Eq.trans ?_ (he z)⟩
  apply congrArg Subtype.val
  apply A.G.eval.injective
  rw [MulEquiv.apply_symm_apply]
  refine MonoidHom.ext fun m => ?_
  change A.G.eval _ (ofAdd m.toAdd) = _
  rw [eval_atLog, LinearEquiv.apply_symm_apply, ← exponential_apply, hl]
  rfl

/-- The exponential with codomain restricted to its image. -/
def toNeutral : Multiplicative (Coords A.G.splitLattice) →* neutral (fixedG L) where
  toFun v := ⟨_, mem_neutral A v.toAdd⟩
  map_one' := by
    apply Subtype.ext
    change (atLog A 0).toMul.val = _
    rw [map_zero]
    rfl
  map_mul' v w := by
    apply Subtype.ext
    change (atLog A (v.toAdd + w.toAdd)).toMul.val = _
    rw [map_add]
    rfl

theorem open_toNeutral : IsOpenMap (toNeutral A) := by
  let b := Module.Free.chooseBasis ℤ A.G.splitLattice
  choose m hm using fun i => RationalPairing.split_surjective A (b i)
  have hZ (t : neutral (fixedG L)) : t.val ∈ center L.toMatrixLGroup := by
    obtain ⟨v,hv⟩ := (neutral_iff A t.val).mp t.property
    exact hv ▸ (atLog A v).toMul.property
  let j : neutral (fixedG L) → center L.toMatrixLGroup := fun t => ⟨t.val, hZ t⟩
  let c := fun (t : neutral (fixedG L)) i => A.G.eval (j t) (ofAdd (m i))
  have he (v : Coords A.G.splitLattice) (i) :
      c (toNeutral A (ofAdd v)) i = (expUnit (v i)).toMul := by
    change A.G.eval (atLog A v).toMul (ofAdd (m i)) = _
    rw [eval_atLog, hm, linear_basis]
  refine open_of_coordinates (toNeutral A) c ?_ ?_ he
  · intro t u h
    obtain ⟨v,hv⟩ := (neutral_iff A t.val).mp t.property
    obtain ⟨w,hw⟩ := (neutral_iff A u.val).mp u.property
    have ht : toNeutral A (ofAdd v) = t := Subtype.ext hv
    have hu : toNeutral A (ofAdd w) = u := Subtype.ext hw
    rw [← ht, ← hu] at h
    have hz : exponential _ (linear _ v) = exponential _ (linear _ w) := by
      apply b.ext
      intro i
      apply Additive.toMul.injective
      rw [exponential_apply, exponential_apply, linear_basis, linear_basis, ← he, ← he, h]
    apply Subtype.ext
    rw [← hv, ← hw]
    exact congrArg (fun z => (point A z).toMul.val) hz
  · intro i
    have hj : Continuous j := continuous_subtype_val.subtype_mk _
    exact (continuous_apply (m i)).comp (A.G.inducing.continuous.comp hj)

end Langlands.Stabilization.TwistedElliptic.SplitExponential
