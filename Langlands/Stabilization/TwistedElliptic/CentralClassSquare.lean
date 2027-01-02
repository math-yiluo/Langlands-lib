import Langlands.Stabilization.TwistedElliptic.CentralPairProjection
import Langlands.Stabilization.TwistedElliptic.TorusClassOrder
import Langlands.Stabilization.TwistedElliptic.EndoscopicRestriction

/-! # Two presentations of the class complex from a torus with two quotients -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic.CentralClassSquare

open GroupScheme Adelic CoeffComplex TorusClassOrder

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {F : Type u} [Field F] [NumberField F]
    {K S V W Q : CommGroupScheme (Spec (CommRingCat.of F))}
    (j : K.toGrp ⟶ V.toGrp) (s : S.toGrp ⟶ V.toGrp)

private abbrev common : CoeffComplex (Gal F) where
  A := Classes K × Classes S
  B := Classes V
  C := PUnit
  α := {
    toFun := fun σ => (classAction K σ).prodMap (classAction S σ)
    map_one' := by ext x <;> simp <;> rfl
    map_mul' := by intros; ext x <;> simp <;> rfl }
  β := classAction V
  «γ» := 1
  f := (classMap j).comp (MonoidHom.fst _ _) * (classMap s).comp (MonoidHom.snd _ _)
  g := 1
  naturalF σ x := by
    change classMap j (classAction K σ x.1) * classMap s (classAction S σ x.2) =
      classAction V σ (classMap j x.1 * classMap s x.2)
    rw [map_mul, classMap_action, classMap_action]
  naturalG _ _ := rfl
  complex _ := rfl

/-- Compare `[S → W]` with `[K → Q]` via `[K × S → V]` on adelic classes. -/
theorem card (p : V.toGrp ⟶ W.toGrp) (q : V.toGrp ⟶ Q.toGrp)
    (hK : IsTorus K.toGrp) (hS : IsTorus S.toGrp) (hV : IsTorus V.toGrp)
    (hW : IsTorus W.toGrp) (hQ : IsTorus Q.toGrp)
    (hj : IsClosedSubgroup j) (hp : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range j) p)
    (hs : IsClosedSubgroup s) (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range s) q) :
    Nat.card (pair (s ≫ p)).H0 = Nat.card (pair (j ≫ q)).H0 := by
  obtain ⟨hji, hpe, hps⟩ := TorusResolution.TorusQuotient.classes_exact hK hV hW hj hp
  obtain ⟨hsi, hqe, hqs⟩ := TorusResolution.TorusQuotient.classes_exact hS hV hQ hs hq
  have hd : (common j s).DiscreteAction := by
    refine ⟨fun x => ?_, AdelicCoefficient.isLocallyConstant_classes V hV,
      fun x => IsLocallyConstant.const x⟩
    exact (AdelicCoefficient.isLocallyConstant_classes K hK x.1).prodMk
      (AdelicCoefficient.isLocallyConstant_classes S hS x.2)
  let π : (common j s).Map (pair (s ≫ p)) := {
    a := MonoidHom.snd _ _, b := classMap p, c := 1
    actA := fun _ _ => rfl
    actB := classMap_action p
    actC := fun _ _ => rfl
    squareF := by
      intro x
      change classMap p (classMap j x.1 * classMap s x.2) = classMap (s ≫ p) x.2
      rw [map_mul, (hpe _).mpr ⟨x.1, rfl⟩, one_mul, classMap_comp]
    squareG := fun _ => rfl }
  let ρ : (common j s).Map (pair (j ≫ q)) := {
    a := MonoidHom.fst _ _, b := classMap q, c := 1
    actA := fun _ _ => rfl
    actB := classMap_action q
    actC := fun _ _ => rfl
    squareF := by
      intro x
      change classMap q (classMap j x.1 * classMap s x.2) = classMap (j ≫ q) x.1
      rw [map_mul, (hqe _).mpr ⟨x.2, rfl⟩, mul_one, classMap_comp]
    squareG := fun _ => rfl }
  have hπ : π.CartesianPair := by
    constructor
    · intro x y he hf
      change x.2 = y.2 at he
      change classMap j x.1 * classMap s x.2 = classMap j y.1 * classMap s y.2 at hf
      rw [he] at hf
      exact Prod.ext (hji (mul_right_cancel hf)) he
    · intro x y he
      change classMap (s ≫ p) x = classMap p y at he
      obtain ⟨z, hz⟩ := (hpe (y / classMap s x)).mp (by rw [map_div, classMap_comp, he, div_self'])
      exact ⟨(z,x), rfl, (div_eq_iff_eq_mul.mp hz.symm |>.symm)⟩
  have hρ : ρ.CartesianPair := by
    constructor
    · intro x y he hf
      change x.1 = y.1 at he
      change classMap j x.1 * classMap s x.2 = classMap j y.1 * classMap s y.2 at hf
      rw [he] at hf
      exact Prod.ext he (hsi (mul_left_cancel hf))
    · intro x y he
      change classMap (j ≫ q) x = classMap q y at he
      obtain ⟨z, hz⟩ := (hqe (y / classMap j x)).mp (by rw [map_div, classMap_comp, he, div_self'])
      exact ⟨(x,z), rfl, (mul_comm _ _).trans (div_eq_iff_eq_mul.mp hz.symm |>.symm)⟩
  exact (Nat.card_congr (Equiv.ofBijective π.onH0
    (π.bijective_of_cartesianPair hπ hd hps))).symm.trans
    (Nat.card_congr (Equiv.ofBijective ρ.onH0 (ρ.bijective_of_cartesianPair hρ hd hqs)))

end Langlands.Stabilization.TwistedElliptic.CentralClassSquare
