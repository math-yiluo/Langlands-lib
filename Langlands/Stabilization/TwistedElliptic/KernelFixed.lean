import Langlands.Stabilization.TwistedElliptic.KernelLevel
import Langlands.Stabilization.Elliptic.GlobalTateNakayamaFixed

/-! # The contribution of fixed classes in the last torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped TensorProduct MonoidalCategory NumberField.AdeleRing CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.KernelLevel

open GroupScheme Global ClassFieldTheory.Global Adelic GroupScheme.TorusPointsTensorGalois
open GroupScheme.GaloisPoint

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {F : Type u} [Field F] [NumberField F]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (E : IntermediateField F (AlgebraicClosure F)) [NumberField E] [IsGalois F E] (hs : Split T E)

/-- Classes in the last torus which form cycles on their own. -/
def fixedClasses : Subgroup (Classes T) where
  carrier := {x | ∀ σ, classAction T σ x = x}
  one_mem' _ := map_one _
  mul_mem' hx hy σ := by rw [map_mul, hx σ, hy σ]
  inv_mem' hx σ := by rw [map_inv, hx σ]

omit [NumberField E] [IsGalois F E] in
open TensorGaloisPoint in
private theorem fixed_tensor (x : GeomAdeles F)
    (h : ∀ σ : Gal(AlgebraicClosure F/E), coefficientConjugate F (AlgebraicClosure F)
      (Adeles F) (σ.restrictScalars F) x = x) : x ∈ (Elliptic.levelMap E).range := by
  classical
  have : IsGalois E (AlgebraicClosure F) := IsGalois.tower_top_of_isGalois F E _
  let b := Module.Free.chooseBasis F (Adeles F)
  let c := (b.baseChange (AlgebraicClosure F)).repr x
  have hc (i) : c i ∈ Set.range (algebraMap E (AlgebraicClosure F)) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    change (σ.restrictScalars F) ((b.baseChange (AlgebraicClosure F)).repr x i) = _
    rw [← repr_coefficientConjugate, h]
  choose y hy using hc
  refine ⟨∑ i ∈ c.support, y i ⊗ₜ[F] b i, ?_⟩
  change Elliptic.levelMap E _ = x
  calc
    _ = ∑ i ∈ c.support, c i • (b.baseChange (AlgebraicClosure F)) i := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← hy i, Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rfl
    _ = x := by
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
        (b.baseChange (AlgebraicClosure F)).linearCombination_repr x

omit [NumberField E] in
include hT hs in
/-- Hilbert 90 on the splitting subgroup descends every invariant class to that level. -/
theorem fixed_level (m : fixedClasses T) : ∃ p, levelClass T E p = m.val := by
  classical
  have : IsAffine T.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hT
  have : LocallyOfFiniteType T.toGrp.X.hom := locallyOfFiniteType_of_isTorus hT
  have : IsGalois E (AlgebraicClosure F) := IsGalois.tower_top_of_isGalois F E _
  obtain ⟨P,hP⟩ : ∃ P, proj T P = m.val := QuotientGroup.mk'_surjective _ _
  let g := Function.invFun (diagonal T.toGrp)
  let c : Gal F → Geom T.toGrp := fun σ => g (P⁻¹ * action T.toGrp σ P)
  have hlc : IsLocallyConstant (fun σ => action T.toGrp σ P) :=
    TensorGaloisPoint.conjugate_isLocallyConstant F (AlgebraicClosure F) (Adeles F) T.toGrp P
  have hclc : IsLocallyConstant c := hlc.comp fun Q => g (P⁻¹ * Q)
  have hc (σ : Gal F) : diagonal T.toGrp (c σ) = P⁻¹ * action T.toGrp σ P := by
    apply Function.invFun_eq
    change P⁻¹ * action T.toGrp σ P ∈ (diagonal T.toGrp).range
    apply QuotientGroup.eq.mp
    change proj T P = classAction T σ (proj T P)
    rw [hP, m.property σ]
  have hdiag : Function.Injective (diagonal T.toGrp) :=
    CocharacterDatum.affineMap_injective _
      (Algebra.TensorProduct.includeLeft_injective (AdeleRing.algebraMap_injective (𝓞 F) F))
  have hcoc (σ τ : Gal F) : c (σ * τ) = c σ * Lie.affineMap T.toGrp σ.toAlgHom (c τ) := by
    apply hdiag
    rw [map_mul (Adelic.diagonal T.toGrp), hc, hc, ← action_diagonal, hc, map_mul (action T.toGrp σ),
      map_inv, map_mul (action T.toGrp)]
    change _ * action T.toGrp σ (action T.toGrp τ P) = _
    group
  obtain ⟨b,hb⟩ := Elliptic.GlobalTateNakayama.kernel_coboundary F E (AlgebraicClosure F)
    T.toGrp hs c hclc (fun σ τ _ _ => hcoc σ τ)
  let y := P * (diagonal T.toGrp b)⁻¹
  have hfix (σ : Gal(AlgebraicClosure F/E)) : action T.toGrp (σ.restrictScalars F) y = y := by
    have hσ : (σ.restrictScalars F).restrictNormal E = 1 :=
      ((ClassFieldTheory.Local.towerRestrictionKernelEquiv F E (AlgebraicClosure F)).symm σ).2
    have he := hc (σ.restrictScalars F)
    rw [hb _ hσ, map_mul, map_inv, show (σ.restrictScalars F) • b =
      Lie.affineMap T.toGrp (σ.restrictScalars F).toAlgHom b from rfl, ← action_diagonal] at he
    unfold y
    rw [map_mul, map_inv, ← mul_eq_of_eq_inv_mul he]
    group
  obtain ⟨p, hp⟩ := Elliptic.exists_levelMap_eq_of_coord_mem T.toGrp E y (fun r => by
    apply fixed_tensor E
    intro σ
    have he := congrArg (fun z => (CocharacterDatum.coord z).hom r) (hfix σ)
    change (CocharacterDatum.coord (Lie.affineMap T.toGrp (sigma (σ.restrictScalars F)) y)).hom r = _ at he
    rw [CocharacterDatum.coord_affineMap] at he
    exact he)
  refine ⟨p, ?_⟩
  rw [levelClass_apply, hp, show y = P * (diagonal T.toGrp b)⁻¹ from rfl, map_mul, map_inv, hP,
    show proj T (diagonal T.toGrp b) = 1 from (QuotientGroup.eq_one_iff _).mpr ⟨b,rfl⟩,
    inv_one,mul_one]

include hT in
theorem fixed_tensor_value (m : fixedClasses T) :
    ∃ t : (tensor T E).ρ.invariants, value E hs t.val = m.val := by
  obtain ⟨p,hp⟩ := fixed_level T hT E hs m
  obtain ⟨t,ht⟩ := levelClass_mem_range_tensorValue T E hs p
  have he : value E hs t = m.val := (congrArg Additive.toMul ht).trans hp
  refine ⟨⟨t,fun g => ?_⟩,he⟩
  obtain ⟨σ,rfl⟩ := res_surj E g
  apply value_inj E hs hT
  rw [value_act, he, m.property σ]

/-- Every norm in the tensor representation has a fixed adelic lift. -/
theorem value_norm [FiniteDimensional F E] (x : tensor T E) :
    ∃ p : Points T (GeomAdeles F), (∀ σ, action T.toGrp σ p = p) ∧
      proj T p = value E hs ((tensor T E).ρ.norm x) := by
  obtain ⟨w,rfl⟩ := LinearMap.rTensor_surjective _ (classProj_surjective E) x
  let p := (idelePoints T E hs w).toMul
  let q := TensorGaloisPoint.conjugateProduct F E (Adeles F) T p
  refine ⟨Lie.affineMap T.toGrp (Elliptic.levelMap E) q, fun σ => ?_, ?_⟩
  · have hq : TensorGaloisPoint.conjugate F E (Adeles F) T.toGrp (σ.restrictNormal E) q = q :=
      TensorGaloisPoint.conjugateProduct_fixed F E (Adeles F) T p (σ.restrictNormal E)
    change TensorGaloisPoint.conjugate F (AlgebraicClosure F) (Adeles F) T.toGrp σ
      (Lie.affineMap T.toGrp (Elliptic.levelMap E) q) = _
    rw [← Elliptic.affineMap_levelMap_conjugate, hq]
  · change levelClass T E (∏ g : Gal(E/F), TensorGaloisPoint.conjugate F E (Adeles F) T.toGrp g p) = _
    rw [map_prod]
    simp only [Representation.norm, LinearMap.sum_apply, value, map_sum, toMul_sum]
    apply Finset.prod_congr rfl
    intro g _
    obtain ⟨σ,rfl⟩ := res_surj E g
    refine (classAction_levelClass T E σ p).symm.trans ?_
    refine Eq.trans ?_ (value_act E hs σ _).symm
    unfold value
    rw [tensorValue_rTensor]
    rfl

include hT in
/-- Images of the fixed classes are finite whenever fixed adelic points map to one. -/
theorem finite_fixed_image {H : Type*} [CommGroup H] (φ : fixedClasses T →* H)
    (hφ : ∀ (x : fixedClasses T) (p : Points T (GeomAdeles F)),
      (∀ σ, action T.toGrp σ p = p) → proj T p = x.val → φ x = 1) : Finite φ.range := by
  classical
  obtain ⟨L,hL⟩ := exists_finiteGalois_isSplitTorus T hT
  have : NumberField L := NumberField.of_module_finite F L
  have h := hL L le_rfl
  have := latticeRepresentation_free F L T h
  have := NumberFieldTorusCyclotomicSplittingReduction.latticeRepresentation_finite F L T h
  have : Finite (tateCohomology (tensor T L) 0) := KernelTensor.finite_zero
    (relativeIdeleClassRepresentation F L) (latticeRepresentation F L T) _ (fundamentalTate F L)
  choose x hx using fun y : φ.range => y.property
  choose t ht using fun y => fixed_tensor_value T hT L.toIntermediateField h (x y)
  refine Finite.of_injective (fun y => Tate.zeroClass (tensor T L) (t y)) ?_
  intro y z he
  dsimp only at he
  obtain ⟨w,hw⟩ := (Tate.zeroClass_eq_zero_iff (A := tensor T L) (t y - t z)).mp
    (by rw [map_sub, he, sub_self])
  obtain ⟨p,hp,hp'⟩ := value_norm T L.toIntermediateField h w
  have hv : (tensor T L).ρ.norm w = (t y).val - (t z).val := congrArg Subtype.val hw
  rw [hv, value_sub, ht, ht] at hp'
  have he' := hφ (x y / x z) p hp hp'
  rw [map_div, hx, hx, div_eq_one] at he'
  exact Subtype.ext he'

end Langlands.Stabilization.TwistedElliptic.KernelLevel
