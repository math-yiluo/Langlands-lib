import Langlands.Stabilization.TwistedElliptic.KernelCharacter

/-! # Idèle norms in transfer and the local continuity test -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Multiplicative Topology Filter
open scoped CategoryTheory.MonObj TensorProduct NumberField

namespace Langlands.Stabilization.TwistedElliptic.TorusClass.AtLevel

open GroupScheme Elliptic Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization
open ClassFieldTheory.Global TorusDual WeilChain WeilTower
open _root_.Langlands.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

attribute [local instance] relativeIdeleClassAction FiniteGaloisLayer.galoisTopology levelFintype

variable {F : Type} [Field F] [NumberField F] (E : Level F)
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (ht : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
  (c : RelativeIdeleCocycle F E)

/-- Evaluation of the norm of an idèle class tensored with a cocharacter. -/
def normValue (x : Lattice T) : IdeleClasses E →* TorusAdeleQuotient F T :=
  MonoidHom.mk' (fun a => barValue E ht c (c.inclusion a) (finiteLattice E ht x)) (by
    intro a b
    have h := barValue_mul E ht c (c.inclusion a) (c.inclusion b) (finiteLattice E ht x).toAdd
    have e : (c.inclusion a).right = 1 := rfl
    rw [e,inv_one,map_one] at h
    rw [map_mul]
    exact h)

theorem normValue_formula (x : Lattice T) (a : IdeleClasses E) :
    normValue E ht c x a = (evalTensor F T E ht (∑ g : Gal(E/F),
      (tensorRep F T E).ρ g ((Additive.ofMul a : classRep F E) ⊗ₜ
        (finiteLattice E ht x).toAdd))).toMul := by
  refine congrArg Additive.toMul (congrArg (evalTensor F T E ht) ?_)
  change (∑ g : Gal(E/F), ((classRep F E).ρ g (Additive.ofMul a) + c.toCocycle₂ (g,1)) ⊗ₜ
    (latRep F T E).ρ g (finiteLattice E ht x).toAdd) = _
  refine Finset.sum_congr rfl fun g _ => ?_
  have h0 : c.toCocycle₂ (g,1) = 0 := congrArg Additive.ofMul (c.one_right g)
  rw [h0,add_zero]
  rfl

theorem normValue_fixed (x : Lattice T) (a : IdeleClasses E) (σ : Gal F) :
    σ • normValue E ht c x a = normValue E ht c x a := by
  have h := barValue_action E ht c (c.inclusion a) (finiteLattice E ht x).toAdd σ
  have e : (c.inclusion a).right = 1 := rfl
  rw [e,inv_one,map_one] at h
  exact mul_right_cancel h

theorem normValue_mk (x : Lattice T) (a : Ideles E)
    (s : Gal(E/F) → Gal F) (hs : Function.RightInverse s (resE F E)) :
    normValue E ht c x (QuotientGroup.mk a) =
      ∏ g, s g • adelicEvaluation F T E (finiteLattice E ht x).toAdd a := by
  rw [normValue_formula,map_sum,toMul_sum]
  refine Finset.prod_congr rfl fun g _ => ?_
  let d : classRep F E := Additive.ofMul (QuotientGroup.mk a)
  have he := evalTensor_equivariant F T E ht (s g) (d ⊗ₜ (finiteLattice E ht x).toAdd)
  rw [hs g,evalTensor_tmul_mk F T E ht d _ a rfl, toMul_ofMul] at he
  exact congrArg Additive.toMul he

variable {c₀ : FundamentalClass.ClassFamily.{0}} {hc₀ : FundamentalClass.Restriction c₀}
  (S : WeilMapSystem c₀ F (AlgebraicClosure F) hc₀)
  {L : QuasiSplitChart F} (T₀ : EndoscopicTorus L) (h : T₀.Elliptic)
  (hr : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T₀.R.Tsc).toGrp)
  (hv : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T₀.R.V).toGrp)

local notation "f₀" => T₀.R.r ≫ T₀.R.v
local notation "p" => S.toGalois.toMonoidHom
local notation "cE" => ClassExtension.representative (c₀ F E)
local notation "q" => ContinuousMonoidHom.toMonoidHom (S.toLevel E)

def normEdge (x : Lattice T₀.R.V) : IdeleClasses E →* T₀.R.ClassH0 :=
  T₀.R.tori.classes.edge (normValue E hv c x) (fun σ a => normValue_fixed E hv c x a σ)

theorem level_compatible (w : S.WeilGroup) : (q w).right = resE F E (p w) :=
  (S.restrictNormalHom_toGalois E w).symm

local notation "tr₀" => transfer E cE p q (level_compatible E S) T₀ h hr hv

theorem transfer_fieldBar (w : S.fieldSubgroup E.1) (x : Lattice T₀.R.V) :
    tr₀ (fieldBar S E hv f₀ x w) = normEdge E cE T₀ hv x (fieldClass S E w) := by
  let a := fieldClass S E w
  let v := normValue E hv cE x a
  let t : T₀.R.tori.classes.cycles := ⟨(1,1,v),IsLocallyConstant.one,IsLocallyConstant.one,
    by simp,by simp,fun σ => by
      simp only [Pi.one_apply,map_one,one_mul]
      exact normValue_fixed E hv cE x a σ⟩
  change T₀.R.tori.classes.classOf (transferCycle E cE p q (level_compatible E S) T₀ h hr hv
    (fieldBar S E hv f₀ x w)) = T₀.R.tori.classes.classOf t
  apply congrArg T₀.R.tori.classes.classOf
  refine Subtype.ext (Prod.ext rfl (Prod.ext (funext fun σ => ?_) ?_))
  · exact map_one (tateAt E hr cE σ)
  · change WeilChain.evaluate (barAt E hv cE q) 1 (bar w.val x) = v
    rw [evaluate_bar]
    change barValue E hv cE (S.toLevel E w.val) (finiteLattice E hv x) = v
    rw [← inclusion_fieldClass S E w]
    rfl

theorem ideleCharacter_eq_norm (u : H1 p f₀) (χ : T₀.R.ClassH0 →* ℂˣ)
    (he : pairing p f₀ u = χ.comp tr₀) (x : Lattice T₀.R.V) (a : IdeleClasses E) :
    ideleCharacter S E hv f₀ u x a = χ (normEdge E cE T₀ hv x a) := by
  apply (ideleCharacter_ext S E hv f₀ u x (fun z => χ (normEdge E cE T₀ hv x z))).mpr _ a
  intro w
  rw [he,MonoidHom.comp_apply,transfer_fieldBar]

/-- Near the identity the only topological condition is continuity on idèle norms. -/
theorem regularBars_iff_norm (χ : T₀.R.ClassH0 →* ℂˣ) :
    RegularBars p f₀ (χ.comp tr₀) ↔
      ∀ x, Continuous (fun a => χ (normEdge E cE T₀ hv x a)) := by
  constructor
  · intro hχ x
    obtain ⟨u,he,_⟩ := existsUnique_dualClass E cE p q (level_compatible E S) T₀ h hr hv χ hχ
    rw [← funext (ideleCharacter_eq_norm E S T₀ h hr hv u χ he x)]
    exact (ideleCharacter S E hv f₀ u x).continuous
  · intro hχ x
    have hl : Continuous (fun w : S.WeilGroup => (S.toLevel E w).left) :=
      (NormalizedTwoCocycle.Extension.continuous_left cE).comp (S.toLevel E).continuous
    refine ⟨fun w => χ (normEdge E cE T₀ hv x (S.toLevel E w).left),
      ((hχ x).comp hl).continuousAt,?_⟩
    filter_upwards [(S.isOpen_fieldSubgroup E.1).mem_nhds (S.fieldSubgroup E.1).one_mem] with w hw
    let t : S.fieldSubgroup E.1 := ⟨w,hw⟩
    refine ⟨rightAction_kernel E hv p w (fixes_layer S E t) x,?_⟩
    exact congrArg χ (transfer_fieldBar E S T₀ h hr hv t x)

end Langlands.Stabilization.TwistedElliptic.TorusClass.AtLevel
