import Langlands.Stabilization.TwistedElliptic.WeilCycles

/-! # The two bar relations in the kernel of transfer -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Multiplicative
open scoped CategoryTheory.MonObj MonoidalCategory TensorProduct

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Elliptic Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization
open Endoscopy Endoscopy.LocalDuality ClassFieldTheory.Global TorusDual WeilChain

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

variable {F : Type} [Field F] {W : Type*} [Group W]
  {S T : CommGroupScheme (Spec (CommRingCat.of F))}

namespace TorusDual

variable (p : W →* Gal F) (f : S.toGrp ⟶ T.toGrp)

theorem rightAction_mul (w v : W) (x : Lattice T) :
    rightAction p T (w*v) x = rightAction p T v (rightAction p T w x) := by
  apply toAdd.injective
  change Adelic.latticeAction T (p (w*v))⁻¹ x.toAdd =
    Adelic.latticeAction T (p v)⁻¹ (Adelic.latticeAction T (p w)⁻¹ x.toAdd)
  rw [map_mul, mul_inv_rev, map_mul, Module.End.mul_apply]

theorem rightAction_push (w : W) (y : Lattice S) :
    rightAction p T w (push f y) = push f (rightAction p S w y) :=
  congrArg ofAdd (EndoscopicTorus.latticeAction_comp f (p w)⁻¹ y.toAdd)

/-- Boundary of a bar of length two with coefficient in the target lattice. -/
def productRelation (w v : W) (x : Lattice T) : ChainCycles p f :=
  ⟨bar (w*v) x / (bar w x * bar v (rightAction p T w x)), by
    change differential₁ p f _ = 1
    rw [map_div, map_mul, differential₁_bar, differential₁_bar, differential₁_bar,
      rightAction_mul, mul_assoc, mul_inv_cancel_left, div_eq_one]⟩

/-- Boundary from a bar of length one with coefficient in the source lattice. -/
def pushRelation (w : W) (y : Lattice S) : ChainCycles p f :=
  ⟨bar w (push f y) * vertex (y / rightAction p S w y), by
    change differential₁ p f _ = 1
    rw [map_mul, differential₁_bar, differential₁_vertex, rightAction_push, map_div,
      div_eq_mul_inv, mul_comm (push f y), ← mul_assoc, mul_assoc _ (push f _),
      mul_inv_cancel, mul_one, inv_mul_cancel]⟩

end TorusDual

namespace TorusClass.AtLevel

attribute [local instance] level_numberField levelFintype relativeIdeleClassAction

variable [NumberField F] (f : S.toGrp ⟶ T.toGrp) (E : Level F)
  (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj S).toGrp)
  (ht : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
  (c : RelativeIdeleCocycle F E) (p : W →* Gal F)
  (q : W →* c.Extension) (hq : ∀ w, (q w).right = resE F E (p w))

theorem barValue_map (w : c.Extension) (x : latRep F S E) :
    coeffMap f (barValue E hs c w (ofAdd x)) = barValue E ht c w (ofAdd (post f E x)) := by
  let a : S ⟶ T := Additive.ofMul f
  let u := Additive.ofMul w.left
  have he : (𝟙 (classRep F E) ⊗ₘ TorusShaLattice.latticeMap S a E).hom
      (barTensor (classRep F E) (latRep F S E) c.toCocycle₂ u w.right x) =
      barTensor (classRep F E) (latRep F T E) c.toCocycle₂ u w.right (post f E x) := by
    change (𝟙 (classRep F E) ⊗ₘ TorusShaLattice.latticeMap S a E).hom
      (∑ t, ((classRep F E).ρ t u + c.toCocycle₂ (t,w.right)) ⊗ₜ
      (latRep F S E).ρ t x) = ∑ t, ((classRep F E).ρ t u + c.toCocycle₂ (t,w.right)) ⊗ₜ
        (latRep F T E).ρ t (post f E x)
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    refine congrArg (fun z : latRep F T E =>
        ((classRep F E).ρ t u + c.toCocycle₂ (t,w.right)) ⊗ₜ z)
      (cocharacterLattice.galoisRepresentation_postcompose F E a t x).symm
  change _ = (evalTensor F T E ht
    (barTensor (classRep F E) (latRep F T E) c.toCocycle₂ u w.right (post f E x))).toMul
  rw [← he, TorusShaGaloisNatural.evalTensor_natural a E hs ht]
  rfl

theorem barAt_push (w : W) (y : Lattice S) :
    barAt E ht c q w (push f y) = coeffMap f (barAt E hs c q w y) := by
  change barValue E ht c (q w) (ofAdd (finiteLattice E ht (push f y)).toAdd) = _
  rw [finite_push f E hs ht, ← barValue_map]
  rfl

include hq in
theorem barAt_mul (w v : W) (x : Lattice T) :
    barAt E ht c q (w*v) x = barAt E ht c q w x * barAt E ht c q v (rightAction p T w x) := by
  have h := barValue_mul E ht c (q w) (q v) (finiteLattice E ht x).toAdd
  rw [hq, ← finite_action, ← map_mul] at h
  exact h

variable {L : QuasiSplitChart F} (T₀ : EndoscopicTorus L) (h : T₀.Elliptic)
  (hr : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T₀.R.Tsc).toGrp)
  (hv : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T₀.R.V).toGrp)

local notation "f₀" => T₀.R.r ≫ T₀.R.v

theorem transfer_productRelation (w v : W) (x : Lattice T₀.R.V) :
    transfer E c p q hq T₀ h hr hv (productRelation p f₀ w v x) = 1 := by
  let z := productRelation p f₀ w v x
  change T₀.R.tori.classes.classOf (transferCycle E c p q hq T₀ h hr hv z) = 1
  refine Eq.trans (congrArg T₀.R.tori.classes.classOf ?_) (map_one _)
  refine Subtype.ext (Prod.ext rfl (Prod.ext (funext fun σ => ?_) ?_))
  · change tateAt E hr c σ (1 / (1 * 1)) = 1
    rw [one_mul, div_one, map_one]
  · change evaluate (barAt E hv c q) 1
      (bar (w*v) x / (bar w x * bar v (rightAction p T₀.R.V w x))) = 1
    rw [map_div, map_mul, evaluate_bar, evaluate_bar, evaluate_bar,
      barAt_mul E hv c p q hq, div_eq_one]

theorem transfer_pushRelation (w : W) (y : Lattice T₀.R.Tsc) :
    transfer E c p q hq T₀ h hr hv (pushRelation p f₀ w y) = 1 := by
  let z := pushRelation p f₀ w y
  let b : T₀.R.tori.classes.B := barAt E hr c q w y
  apply (QuotientGroup.eq_one_iff (N := T₀.R.tori.classes.boundaries)
    (transferCycle E c p q hq T₀ h hr hv z)).mpr
  change ∃ a, T₀.R.tori.classes.boundary a = (transferCycle E c p q hq T₀ h hr hv z).val
  refine ⟨(1,b),Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · funext r
    change T₀.R.tori.classes.α r.1 1 * 1 / 1 = 1
    simp
  · funext σ
    change T₀.R.tori.classes.f 1 * T₀.R.tori.classes.β σ b / b = _
    rw [map_one, one_mul]
    change (σ • barAt E hr c q w y) / barAt E hr c q w y =
      tateAt E hr c σ (1 * (y / rightAction p T₀.R.Tsc w y))
    rw [one_mul, map_div, div_eq_div_iff_mul_eq_mul, mul_comm _ (barAt E hr c q w y)]
    have he := barValue_action E hr c (q w) (finiteLattice E hr y).toAdd σ
    rw [hq, ← finite_action] at he
    exact he
  · change coeffMap f₀ b = evaluate (barAt E hv c q) 1
      (bar w (push f₀ y) * vertex (y / rightAction p T₀.R.Tsc w y))
    rw [map_mul, evaluate_bar, evaluate_vertex, MonoidHom.one_apply, mul_one,
      barAt_push f₀ E hr hv]

end TorusClass.AtLevel
end Langlands.Stabilization.TwistedElliptic
