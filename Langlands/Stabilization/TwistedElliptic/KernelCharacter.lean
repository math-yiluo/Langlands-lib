import Langlands.Stabilization.TwistedElliptic.AbsoluteTopology

/-! # The idèle-class character obtained from a kernel bar -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Topology
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Elliptic Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization
open ClassFieldTheory.Global TorusDual WeilChain
open _root_.Langlands.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

attribute [local instance] relativeIdeleClassAction FiniteGaloisLayer.galoisTopology

namespace WeilTower

universe u

variable {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
  {c : FundamentalClass.ClassFamily.{u}} {h : FundamentalClass.Restriction c}
  (S : WeilMapSystem c F Ω h) (K : FiniteGaloisIntermediateField F Ω)

private theorem fieldClass_ker (χ : S.fieldSubgroup K.1 →ₜ* ℂˣ) :
    (fieldClass S K).toMonoidHom.ker ≤ χ.toMonoidHom.ker := by
  let H := S.fieldSubgroup K.1
  let Z : Set S.WeilGroup := Subtype.val '' (χ.toMonoidHom.ker : Set H)
  have hz : IsClosed Z := (S.isClosed_fieldSubgroup K.1).isClosedEmbedding_subtypeVal.isClosedMap
    _ (isClosed_eq χ.continuous continuous_const)
  have hsub : (↑⁅H,H⁆ : Set S.WeilGroup) ⊆ Z := by
    rw [← H.map_subtype_commutator]
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y, Abelianization.commutator_subset_ker χ.toMonoidHom hy,rfl⟩
  intro w hw
  have hm : w.val ∈ (S.toLevel K).toMonoidHom.ker := by
    change S.toLevel K w.val = 1
    change fieldClass S K w = 1 at hw
    rw [← inclusion_fieldClass S K w,hw,map_one]
  rw [level_kernel] at hm
  obtain ⟨v,hv,he⟩ := closure_minimal hsub hz hm
  exact (Subtype.ext he : v = w) ▸ hv

/-- Descent of a continuous complex character of the subgroup fixing a finite layer. -/
def descend (χ : S.fieldSubgroup K.1 →ₜ* ℂˣ) : IdeleClasses K →ₜ* ℂˣ := by
  let r := fieldClass S K
  let φ := r.toMonoidHom.liftOfSurjective (fieldClass_surjective S K)
    ⟨χ.toMonoidHom,fieldClass_ker S K χ⟩
  have he : (φ : IdeleClasses K → ℂˣ) ∘ r = χ :=
    funext fun w => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ w
  refine ⟨φ,?_⟩
  have hq := (fieldClass_open S K).isQuotientMap r.continuous (fieldClass_surjective S K)
  exact hq.continuous_iff.mpr (he.symm ▸ χ.continuous)

theorem descend_apply (χ : S.fieldSubgroup K.1 →ₜ* ℂˣ) (w : S.fieldSubgroup K.1) :
    descend S K χ (fieldClass S K w) = χ w :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ w

theorem descend_unique (χ : S.fieldSubgroup K.1 →ₜ* ℂˣ) (φ : IdeleClasses K →ₜ* ℂˣ)
    (he : ∀ w, φ (fieldClass S K w) = χ w) : φ = descend S K χ := by
  refine DFunLike.ext _ _ fun a => ?_
  obtain ⟨w,rfl⟩ := fieldClass_surjective S K a
  exact (he w).trans (descend_apply S K χ w).symm

end WeilTower

namespace TorusDual

open WeilTower TorusClass.AtLevel

variable {F : Type} [Field F] [NumberField F]
  {c : FundamentalClass.ClassFamily.{0}} {h : FundamentalClass.Restriction c}
  (S : WeilMapSystem c F (AlgebraicClosure F) h)
  (E : Level F)
  {R T : CommGroupScheme (Spec (CommRingCat.of F))}
  (ht : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
  (f : R.toGrp ⟶ T.toGrp)

local notation "p" => S.toGalois.toMonoidHom

theorem fixes_layer (w : S.fieldSubgroup E.1) : resE F E (p w.val) = 1 :=
  (S.restrictNormalHom_toGalois E w.val).trans ((S.mem_fieldSubgroup_layer_iff E _).mp w.property)

def fieldBar (x : Lattice T) (w : S.fieldSubgroup E.1) : ChainCycles p f :=
  ⟨bar w.val x, bar_cycle p f w.val (rightAction_kernel E ht p w.val (fixes_layer S E w) x)⟩

theorem pairing_fieldBar (z : cycles p f) (x : Lattice T) (w : S.fieldSubgroup E.1) :
    pairing p f (classOf p f z) (fieldBar S E ht f x w) = z.val.1 w.val x :=
  pairing_bar p f z _ (rightAction_kernel E ht p w.val (fixes_layer S E w) x)

/-- Evaluation of a dual class on bars labeled by the field subgroup. -/
def fieldCharacter (u : H1 p f) (x : Lattice T) : S.fieldSubgroup E.1 →ₜ* ℂˣ := by
  let g (w : S.fieldSubgroup E.1) := pairing p f u (fieldBar S E ht f x w)
  refine ⟨MonoidHom.mk' g ?_,show Continuous g from ?_⟩
  · obtain ⟨z,rfl⟩ := QuotientGroup.mk_surjective u
    intro w v
    have he (t : S.fieldSubgroup E.1) : g t = z.val.1 t.val x := pairing_fieldBar S E ht f z x t
    rw [he,he,he,Subgroup.coe_mul]
    have hz : (weilComplex p f).IsCycle z.val := z.property
    have hm : z.val.1 (w.val * v.val) x =
        z.val.1 w.val x * z.val.1 v.val (rightAction p T w.val x) :=
      DFunLike.congr_fun (hz.2.1 w.val v.val) x
    rwa [rightAction_kernel E ht p w.val (fixes_layer S E w)] at hm
  · obtain ⟨z,rfl⟩ := QuotientGroup.mk_surjective u
    have hz : (weilComplex p f).IsCycle z.val := z.property
    have he : g = fun w : S.fieldSubgroup E.1 => z.val.1 w.val x :=
      funext (pairing_fieldBar S E ht f z x)
    rw [he]
    exact (hz.1 x).comp continuous_subtype_val

/-- The resulting idèle-class character, intrinsically attached to the dual class. -/
def ideleCharacter (u : H1 p f) (x : Lattice T) : IdeleClasses E →ₜ* ℂˣ :=
  descend S E (fieldCharacter S E ht f u x)

theorem ideleCharacter_apply (z : cycles p f) (x : Lattice T) (w : S.fieldSubgroup E.1) :
    ideleCharacter S E ht f (classOf p f z) x (fieldClass S E w) = z.val.1 w.val x :=
  (descend_apply S E (fieldCharacter S E ht f (classOf p f z) x) w).trans
    (pairing_fieldBar S E ht f z x w)

theorem ideleCharacter_ext (u : H1 p f) (x : Lattice T) (φ : IdeleClasses E → ℂˣ) :
    (∀ a, ideleCharacter S E ht f u x a = φ a) ↔
      ∀ w : S.fieldSubgroup E.1, pairing p f u (fieldBar S E ht f x w) = φ (fieldClass S E w) := by
  have he (w : S.fieldSubgroup E.1) :
      ideleCharacter S E ht f u x (fieldClass S E w) = pairing p f u (fieldBar S E ht f x w) :=
    descend_apply S E (fieldCharacter S E ht f u x) w
  refine ⟨fun H w => (he w).symm.trans (H _),fun H a => ?_⟩
  obtain ⟨w,rfl⟩ := fieldClass_surjective S E a
  exact (he w).trans (H w)

end TorusDual
end Langlands.Stabilization.TwistedElliptic
