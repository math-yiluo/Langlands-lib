import Langlands.Stabilization.TwistedElliptic.BarLift
import Langlands.Stabilization.TwistedElliptic.TensorExtension
import Langlands.Stabilization.TwistedElliptic.SplitClassQuotient

/-! # Extension of the fixed edge character and lifting the Weil coordinate -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Multiplicative
open scoped CategoryTheory.MonObj MonoidalCategory TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.TorusClass.AtLevel

open GroupScheme Elliptic Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization
open Endoscopy Endoscopy.LocalDuality ClassFieldTheory.Global TorusDual WeilChain WeilTower
open _root_.Langlands.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

attribute [local instance] level_numberField levelFintype relativeIdeleClassAction
  FiniteGaloisLayer.galoisTopology

variable {F : Type} [Field F] [NumberField F] (E : Level F)

local notation "cE" => ClassExtension.representative (arithmeticClasses F E)
local notation "R" => TensorExtension.Scalar
local notation "M" => classRep F E
local notation "B" => CommGroupScheme.baseChange (algebraBaseMap F E)

namespace BarCharacter

section Torus

variable {U : CommGroupScheme (Spec (CommRingCat.of F))}
  (hu : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U).toGrp)

/-- Evaluate a multiplicatively written idèle-class tensor in geometric adelic classes. -/
def evaluation : Multiplicative (tensorRep F U E) →* TorusAdeleQuotient F U :=
  (evalTensor F U E hu).toMultiplicativeLeft

theorem eval_norm (x : Lattice U) (a : IdeleClasses E) :
    evaluation E hu (TensorExtension.normMap E (latRep F U E)
      (ofAdd ((Additive.ofMul a : M) ⊗ₜ[R] (finiteLattice E hu x).toAdd))) =
      normValue E hu cE x a := by
  rw [normValue_formula]
  change (evalTensor F U E hu ((tensorRep F U E).ρ.norm
    ((Additive.ofMul a : M) ⊗ₜ[R] (finiteLattice E hu x).toAdd))).toMul = _
  rw [Representation.norm, LinearMap.sum_apply]

theorem fixed_preimage (hU : IsTorus U.toGrp) (m : TorusAdeleQuotient F U)
    (hm : ∀ σ : Gal F, σ • m = m) :
    ∃ y : Multiplicative (tensorRep F U E), evaluation E hu y = m ∧
      ∀ g, (tensorRep F U E).ρ g y.toAdd = y.toAdd := by
  have : IsAffine U.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hU
  obtain ⟨x,hx⟩ := exists_evalTensor_eq F U E hu hU m (fun σ _ => hm σ)
  refine ⟨ofAdd x,congrArg Additive.toMul hx,fun g => ?_⟩
  obtain ⟨σ,rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F) g
  apply evalTensor_injective F U E hu
  rw [toAdd_ofAdd, evalTensor_equivariant, hx, toMul_ofMul, hm]

end Torus

variable {L : QuasiSplitChart F} (T : EndoscopicTorus L) (χ : T.R.K)
  (ht : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T.R.T).toGrp)
  (hv : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T.R.V).toGrp)

local notation "V₀" => latRep F T.R.V E
local notation "T₀" => latRep F T.R.T E

private theorem extend_fixed :
    ∃ ψ : Multiplicative (tensorRep F T.R.V E) →* ℂˣ, TensorExtension.Regular E V₀ ψ ∧
      ∀ (m : T.R.tori.classes.fixedLast) (y : Multiplicative (tensorRep F T.R.V E)),
        evaluation E hv y = m.val → (∀ g, (tensorRep F T.R.V E).ρ g y.toAdd = y.toAdd) →
          ψ y = Circle.toUnits (χ (T.R.tori.classes.fixedEdge m)) := by
  have : Module.Free R (V₀) := TorusPointsTensorGalois.latticeRepresentation_free F E T.R.V hv
  have : Module.Finite R (V₀) :=
    NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite F E T.R.V hv
  let ξ := Circle.toUnits.comp χ.toMonoidHom
  obtain ⟨η₀,hη₀⟩ := Langlands.Topology.exists_complex_character_extension
    T.R.tori.classes.fixedLast.subtype Subtype.val_injective (ξ.comp T.R.tori.classes.fixedEdge)
  let f := η₀.comp (evaluation E hv)
  have hc : TensorExtension.Regular E V₀ (f.comp (TensorExtension.normMap E V₀)) := by
    intro x
    obtain ⟨t,ht'⟩ := (finiteLattice E hv).surjective (ofAdd x)
    have he : Continuous Circle.toUnits := Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val
    apply ((he.comp χ.continuous).comp (continuous_normEdge E cE T hv t)).congr
    intro a
    change ξ (normEdge E cE T hv t a) = η₀ (evaluation E hv (TensorExtension.normMap E V₀
      (ofAdd ((Additive.ofMul a : M) ⊗ₜ[R] x))))
    have he' := eval_norm E hv t a
    rw [ht', toAdd_ofAdd] at he'
    rw [he']
    exact (DFunLike.congr_fun hη₀ ⟨normValue E hv cE t a,normValue_fixed E hv cE t a⟩).symm
  obtain ⟨ψ,hψ,hfix⟩ := TensorExtension.extend E V₀ f hc
  refine ⟨ψ,hψ,fun m y hy hi => ?_⟩
  exact (hfix y hi).trans ((congrArg η₀ hy).trans (DFunLike.congr_fun hη₀ m))

omit [NumberField F] in
include ht hv in
private theorem retract_lattice :
    ∃ r : T₀ →ₗ[R] V₀, ∀ x, r (post T.image E x) = x := by
  obtain ⟨r,hr⟩ := TorusResolution.TorusQuotient.retraction hv ht
    (T.closedImage.baseChange (algebraBaseMap F E))
  let p : (CommGroupScheme.baseChange (algebraBaseMap F E)).obj T.R.T ⟶ (CommGroupScheme.baseChange (algebraBaseMap F E)).obj T.R.V := Additive.ofMul r
  have hp : (B).map (Additive.ofMul T.image : T.R.V ⟶ T.R.T) ≫ p = 𝟙 _ :=
    congrArg Additive.ofMul hr
  let t : (T₀) →+ (V₀) := AddMonoidHom.mk' (fun ν => ν ≫ p)
    (fun _ _ => Preadditive.add_comp _ _ _ _ _ _)
  refine ⟨t.toIntLinearMap.restrictScalars R,fun x => ?_⟩
  change (x ≫ (B).map (Additive.ofMul T.image : T.R.V ⟶ T.R.T)) ≫ p = x
  rw [Category.assoc, hp, Category.comp_id]

private theorem section_tensor (r : T₀ →ₗ[R] V₀) (hr : ∀ x, r (post T.image E x) = x)
    (y : tensorRep F T.R.V E) :
    TensorProduct.map (LinearMap.id : (M) →ₗ[R] (M)) r
      ((𝟙 (M) ⊗ₘ TorusShaLattice.latticeMap T.R.V (Additive.ofMul T.image) E).hom y) = y := by
  induction y using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul a b =>
    change TensorProduct.map (LinearMap.id : (M) →ₗ[R] (M)) r (a ⊗ₜ[R] post T.image E b) = _
    rw [TensorProduct.map_tmul,hr,LinearMap.id_apply]

private theorem regular_norm (ψ : Multiplicative (tensorRep F T.R.T E) →* ℂˣ)
    (hψ : TensorExtension.Regular E T₀ ψ) (x : Lattice T.R.T) :
    Continuous fun a : IdeleClasses E => ψ (TensorExtension.normMap E T₀ (ofAdd
      ((Additive.ofMul a : M) ⊗ₜ[R] (finiteLattice E ht x).toAdd))) := by
  let b := (finiteLattice E ht x).toAdd
  have he (a : IdeleClasses E) : TensorExtension.normMap E T₀
      (ofAdd ((Additive.ofMul a : M) ⊗ₜ[R] b)) = ∏ s : Gal(E/F),
      ofAdd (((M).ρ s (Additive.ofMul a)) ⊗ₜ[R] ((T₀).ρ s b)) := by
    change ofAdd ((tensorRep F T.R.T E).ρ.norm ((Additive.ofMul a : M) ⊗ₜ[R] b)) = _
    rw [Representation.norm, LinearMap.sum_apply, ofAdd_sum]
    rfl
  refine Continuous.congr (f := fun a : IdeleClasses E => ∏ s : Gal(E/F), ψ (ofAdd
    (((M).ρ s (Additive.ofMul a)) ⊗ₜ[R] ((T₀).ρ s b)))) ?_ ?_
  · exact continuous_finsetProd _ fun s _ =>
      (hψ ((T₀).ρ s b)).comp (continuous_relativeIdeleClassAut F E s)
  · intro a
    exact ((congrArg ψ (he a)).trans (map_prod _ _ _)).symm

include hv in
/-- Extend the fixed edge character to the full torus. Continuity is imposed
on norms at the given splitting level. -/
theorem nonempty : Nonempty (BarCharacter E T χ ht) := by
  have : IsAffine T.R.T.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ T.R.maxT.1
  obtain ⟨ψ,hψ,hfix⟩ := extend_fixed E T χ hv
  obtain ⟨r,hr⟩ := retract_lattice E T ht hv
  let d : Multiplicative (tensorRep F T.R.T E) →* Multiplicative (tensorRep F T.R.V E) :=
    (TensorProduct.map (LinearMap.id : (M) →ₗ[R] (M)) r).toAddMonoidHom.toMultiplicative
  have hi : Function.Injective (evaluation E ht) := by
    intro a b h
    exact toAdd.injective (evalTensor_injective F T.R.T E ht (congrArg Additive.ofMul h))
  obtain ⟨φ,hφ⟩ := Langlands.Topology.exists_complex_character_extension
    (evaluation E ht) hi (ψ.comp d)
  refine ⟨φ,fun m => ?_,fun x => ?_⟩
  · obtain ⟨y,hy,hiy⟩ := fixed_preimage E hv T.R.torusV m.val m.property
    let j := (𝟙 (M) ⊗ₘ TorusShaLattice.latticeMap T.R.V (Additive.ofMul T.image) E).hom
    have he : evaluation E ht (ofAdd (j y.toAdd)) = coeffMap T.image m.val := by
      rw [← hy]
      exact congrArg Additive.toMul (TorusShaGaloisNatural.evalTensor_natural
        (Additive.ofMul T.image) E hv ht y.toAdd)
    rw [← he]
    refine (DFunLike.congr_fun hφ (ofAdd (j y.toAdd))).trans ?_
    exact (congrArg ψ (congrArg ofAdd (section_tensor E T r hr y.toAdd))).trans (hfix m y hy hiy)
  · have hd : TensorExtension.Regular E T₀ (ψ.comp d) := by
      intro b
      exact (hψ (r b)).congr (fun a => congrArg ψ (congrArg ofAdd
        (TensorProduct.map_tmul (LinearMap.id : (M) →ₗ[R] (M)) r (Additive.ofMul a) b).symm))
    refine (regular_norm E T ht (ψ.comp d) hd x).congr fun a => ?_
    rw [← eval_norm]
    exact (DFunLike.congr_fun hφ _).symm

end BarCharacter

variable {L : QuasiSplitChart F} {h₀ : FundamentalClass.Restriction arithmeticClasses}
  (S : WeilMapSystem arithmeticClasses F (AlgebraicClosure F) h₀)

/-- Lift the Weil coordinate of any representative of a transferred endoscopic
character at a common splitting level. -/
theorem weilLift_characterClass (p : S.WeilGroup →* Gal F) (hp : p = S.toGalois.toMonoidHom)
    (T : EndoscopicTorus L) (h : T.Elliptic)
    (ht : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T.R.T).toGrp)
    (hr : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T.R.Tsc).toGrp)
    (hv : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T.R.V).toGrp)
    (χ : T.R.K) (z : cycles p (T.R.r ≫ T.R.v))
    (hz : classOf p (T.R.r ≫ T.R.v) z = characterClass S E p hp T h hr hv χ) :
    Nonempty (WeilLift p T z) := by
  obtain ⟨D⟩ := BarCharacter.nonempty E T χ ht hv
  exact D.lift S p hp h hr hv z hz

end Langlands.Stabilization.TwistedElliptic.TorusClass.AtLevel
