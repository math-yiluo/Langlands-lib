import Langlands.Stabilization.TwistedElliptic.WeilVertex
import Langlands.Stabilization.TwistedElliptic.WeilAugmentation

/-! # Surjectivity of Weil transfer on the elliptic torus resolution -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Multiplicative groupCohomology
open scoped CategoryTheory.MonObj MonoidalCategory TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.TorusClass.AtLevel

open GroupScheme Elliptic Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization
open Endoscopy Endoscopy.LocalDuality ClassFieldTheory.Global TorusDual WeilChain

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

attribute [local instance] level_numberField levelFintype relativeIdeleClassAction

variable {F : Type} [Field F] [NumberField F]
  {S T : CommGroupScheme (Spec (CommRingCat.of F))} (f : S.toGrp ⟶ T.toGrp)
  (E : Level F)
  (ht : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
  (c : RelativeIdeleCocycle F E) (hc : c.cohomologyClass = arithmeticClasses F E)
  {W : Type*} [Group W] (p : W →* Gal F)
  (q : W →* c.Extension) (hq : ∀ w, (q w).right = resE F E (p w))
  (hsur : Function.Surjective q)

/-- Transfer of cycles with trivial vertex. -/
def barImage : Subgroup (TorusAdeleQuotient F T) :=
  (ChainCycles p f ⊓ (MonoidHom.snd _ _).ker).map (evaluate (barAt E ht c q) 1)

include hq in
private theorem bar_differential (w : W) (x : latRep F T E) :
    (finiteLattice E ht (differential₁ p f (bar w ((finiteLattice E ht).symm (ofAdd x))))).toAdd =
      (latRep F T E).ρ (q w).right⁻¹ x - x := by
  rw [differential₁_bar, map_mul, toAdd_mul, map_inv, toAdd_inv,
    finite_action, hq, MulEquiv.apply_symm_apply, toAdd_ofAdd, sub_eq_add_neg, add_comm]

private theorem bar_evaluation (w : W) (x : latRep F T E) :
    barAt E ht c q w ((finiteLattice E ht).symm (ofAdd x)) =
      (evalTensor F T E ht (barTensor (classRep F E) (latRep F T E) c.toCocycle₂
        (Additive.ofMul (q w).left) (q w).right x)).toMul := by
  change barValue E ht c (q w) (finiteLattice E ht _) = _
  rw [MulEquiv.apply_symm_apply]
  rfl

include hq hsur in
theorem norm_mem_barImage (v : tensorRep F T E) :
    (evalTensor F T E ht (∑ g : Gal(E/F), (tensorRep F T E).ρ g v)).toMul ∈
      barImage f E ht c p q := by
  induction v using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, Finset.sum_add_distrib, toMul_add]
    exact Subgroup.mul_mem _ hx hy
  | tmul u x =>
    obtain ⟨w,hw⟩ := hsur (c.inclusion u.toMul)
    have hw1 : (q w).right = 1 := by rw [hw]; rfl
    refine ⟨bar w ((finiteLattice E ht).symm (ofAdd x)), ⟨?_, rfl⟩, ?_⟩
    · apply (finiteLattice E ht).injective
      apply toAdd.injective
      rw [bar_differential f E ht c p q hq, hw1, inv_one, map_one, map_one, toAdd_one]
      exact sub_self _
    · rw [evaluate_bar, bar_evaluation, hw]
      refine congrArg Additive.toMul (congrArg (evalTensor F T E ht) ?_)
      change (∑ g : Gal(E/F), ((classRep F E).ρ g u + c.toCocycle₂ (g,1)) ⊗ₜ
        (latRep F T E).ρ g x) = _
      refine Finset.sum_congr rfl fun g _ => ?_
      have h0 : c.toCocycle₂ (g,1) = 0 := congrArg Additive.ofMul (c.one_right g)
      rw [h0, add_zero]
      rfl

include hq hsur in
theorem sum_mem_barImage (y : Gal(E/F) → latRep F T E)
    (hy : (∑ g : Gal(E/F), ((latRep F T E).ρ g⁻¹ (y g) - y g)) = 0) :
    (evalTensor F T E ht
      (∑ g, barTensor (classRep F E) (latRep F T E) c.toCocycle₂ 0 g (y g))).toMul ∈
      barImage f E ht c p q := by
  choose w hw using fun g => hsur (c.sectionMap g)
  let z (g : Gal(E/F)) : Chains W (Adelic.X T) (Adelic.X S) :=
    bar (w g) ((finiteLattice E ht).symm (ofAdd (y g)))
  refine ⟨∏ g, z g, ⟨?_, ?_⟩, ?_⟩
  · change differential₁ p f _ = 1
    apply (finiteLattice E ht).injective
    apply toAdd.injective
    rw [map_prod, map_prod, toAdd_prod, map_one, toAdd_one]
    refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) hy
    unfold z
    rw [bar_differential f E ht c p q hq, hw]
    rfl
  · change MonoidHom.snd _ _ (∏ g, z g) = 1
    rw [map_prod]
    exact Finset.prod_eq_one fun _ _ => rfl
  · rw [map_prod, map_sum, toMul_sum]
    refine Finset.prod_congr rfl fun g _ => ?_
    unfold z
    rw [evaluate_bar, bar_evaluation, hw]
    rfl

include hq hsur hc in
theorem fixed_mem_barImage (hT : IsTorus T.toGrp) (m : TorusAdeleQuotient F T)
    (hm : ∀ σ : Gal F, σ • m = m) : m ∈ barImage f E ht c p q := by
  obtain ⟨x,hx⟩ := exists_evalTensor_eq F T E ht hT m (fun σ _ => hm σ)
  have hi : ∀ g, (tensorRep F T E).ρ g x = x := by
    have : IsAffine T.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hT
    intro g
    obtain ⟨σ,rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F) g
    apply evalTensor_injective F T E ht
    rw [evalTensor_equivariant, hx, toMul_ofMul, hm]
  have : Module.Free Tate.IntegralScalar.{0} (latRep F T E) :=
    TorusPointsTensorGalois.latticeRepresentation_free F E T ht
  have : Module.Finite Tate.IntegralScalar.{0} (latRep F T E) :=
    NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite F E T ht
  have ha : Tate.IsTateClass (classRep F E) (H2π _ c.toCocycle₂) := by
    change Tate.IsTateClass (classRep F E) c.cohomologyClass
    rw [hc]
    exact arithmetic_isTateClass F E
  obtain ⟨v,y,hy,he⟩ := Augmentation.invariant_transfer (N := latRep F T E) c.toCocycle₂ ha x hi
  have he' : m = (evalTensor F T E ht x).toMul := congrArg Additive.toMul hx.symm
  rw [he', he, map_sub, toMul_sub]
  exact Subgroup.div_mem _ (norm_mem_barImage f E ht c p q hq hsur v)
    (sum_mem_barImage f E ht c p q hq hsur y hy)

variable {L : QuasiSplitChart F} (T₀ : EndoscopicTorus L) (h : T₀.Elliptic)
  (hr : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T₀.R.Tsc).toGrp)
  (hv : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T₀.R.V).toGrp)

include hsur hc in
/-- Every class on the elliptic resolution is the transfer of a total cycle,
provided the Weil group maps onto the arithmetic extension at the splitting level. -/
theorem transfer_surjective : Function.Surjective (transfer E c p q hq T₀ h hr hv) := by
  have hp : Function.Surjective ((resE F E).comp p) := by
    intro g
    obtain ⟨w,hw⟩ := hsur (c.sectionMap g)
    refine ⟨w, (hq w).symm.trans ?_⟩
    rw [hw]
    rfl
  apply (transfer_surjective_iff E c hc p hp T₀ h hr hv q hq).mpr
  intro t
  obtain ⟨z,⟨hz,hy⟩,he⟩ := fixed_mem_barImage (T₀.R.r ≫ T₀.R.v) E hv c hc p q hq hsur
    T₀.R.torusV t.val (fun σ => t.property σ)
  change z.2 = 1 at hy
  refine ⟨⟨z,hz⟩,?_⟩
  let u : T₀.R.tori.classes.cycles :=
    ⟨(1,1,t.val), IsLocallyConstant.one,IsLocallyConstant.one,by simp,by simp,
      fun σ => by simp only [Pi.one_apply,map_one,one_mul]; exact t.property σ⟩
  change T₀.R.tori.classes.classOf (transferCycle E c p q hq T₀ h hr hv ⟨z,hz⟩) =
    T₀.R.tori.classes.classOf u
  apply congrArg T₀.R.tori.classes.classOf
  refine Subtype.ext (Prod.ext rfl (Prod.ext (funext fun σ => ?_) he))
  change tateAt E hr c σ z.2 = 1
  rw [hy, map_one]

end Langlands.Stabilization.TwistedElliptic.TorusClass.AtLevel
