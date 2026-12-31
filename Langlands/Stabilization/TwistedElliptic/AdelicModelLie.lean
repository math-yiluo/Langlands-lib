import Langlands.Stabilization.TwistedElliptic.AdelicStabilizerModel
import Langlands.GroupScheme.Lie.BaseChangeIsoDifferential
import Langlands.GroupScheme.Lie.Functoriality
import Langlands.GroupScheme.ClosedSubgroupMonomorphism

/-! # Tangents to descended stabilizer models -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.AdelicPair

open GroupScheme GroupScheme.Lie

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

section Range

variable {F R : Type u} [Field F] [CommRing R] [Algebra F R]
  {A H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] [IsAffineHom A.X.hom]
  {a : A ⟶ H}

theorem mem_targetMapLinear_iff (ha : IsClosedSubgroup a) (y : Additive (lieKernel H R)) :
    y ∈ LinearMap.range (targetMapLinear a R) ↔
      y.toMul.val ∈ (A.affinePointsTarget a (CommAlgCat.of F (DualNumber R))).range := by
  have := ha.mono_overHom
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.toMul.val,rfl⟩
  rintro ⟨x,hx⟩
  change x ≫ a.hom.hom = y.toMul.val at hx
  have hm := mem_lieKernel_of_comp a x (by rw [hx]; exact y.toMul.property)
  exact ⟨Additive.ofMul ⟨x,hm⟩, Additive.toMul.injective (Subtype.ext hx)⟩

end Range

variable {F K E : Type u} [Field F] [Field K] [Algebra F K]
  [CommRing E] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
  {A H : GroupScheme (Spec (CommRingCat.of F))} {a : A ⟶ H}
  {J : GroupScheme (Spec (CommRingCat.of K))}

local notation "b" => algebraBaseMap F K
local notation "c" => algebraBaseMap K E
local notation "HK" => CategoryTheory.Functor.obj (GroupScheme.baseChange b) H
local notation "AK" => CategoryTheory.Functor.obj (GroupScheme.baseChange b) A
local notation "aK" => CategoryTheory.Functor.map (GroupScheme.baseChange b) a

local instance affinePull {k L : Type u} [CommRing k] [CommRing L] [Algebra k L]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k L)).obj G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (algebraBaseMap k L))
  infer_instance

variable [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]

/-- The model's differential with values in the original ambient Lie algebra. -/
def modelLie (j : J ⟶ HK) (R : Type u) [CommRing R] [Algebra F R] [Algebra K R]
    [IsScalarTower F K R] : Additive (lieKernel J R) →ₗ[R] Additive (lieKernel H R) :=
  (kernelBaseChangeLinearEquiv F K H R).toLinearMap.comp (targetMapLinear j R)

variable {j : J ⟶ (GroupScheme.baseChange (algebraBaseMap F K)).obj H}

theorem modelLie_injective (hj : IsClosedSubgroup j) :
    Function.Injective (modelLie (F := F) (K := K) (H := H) j E) := by
  have := hj.mono_overHom
  exact (kernelBaseChangeLinearEquiv F K H E).injective.comp (targetMapLinear_injective j E)

/-- For a closed immersion, membership in the image of the model differential
can be tested after an injective extension of coefficients. -/
theorem mem_modelLie_iff [Nontrivial E] (hj : IsClosedSubgroup j)
    (y : Additive (lieKernel H K)) :
    y ∈ LinearMap.range (modelLie (F := F) (K := K) (H := H) j K) ↔
      lieKernelMapLinear H ((Algebra.ofId K E).restrictScalars F) y ∈
        LinearMap.range (modelLie (F := F) (K := K) (H := H) j E) := by
  have : IsAffine J.X.left := isAffine_of_isAffineHom J.X.hom
  have : IsAffine (HK).X.left := isAffine_of_isAffineHom (HK).X.hom
  let f := Algebra.ofId K E
  let g := GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of K) f
  have hg : Function.Injective g := by
    intro x y hxy
    apply TrivSqZeroExt.ext
    · exact f.injective (congrArg TrivSqZeroExt.fst hxy)
    · exact f.injective (congrArg TrivSqZeroExt.snd hxy)
  obtain ⟨x,rfl⟩ := (kernelBaseChangeLinearEquiv F K H K).surjective y
  rw [← kernelBaseChangeLinearEquiv_naturality]
  simp only [modelLie, LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe,
    EmbeddingLike.apply_eq_iff_eq]
  change x ∈ LinearMap.range (targetMapLinear j K) ↔
    lieKernelMapLinear (HK) f x ∈ LinearMap.range (targetMapLinear j E)
  rw [mem_targetMapLinear_iff hj, mem_targetMapLinear_iff hj]
  exact (mem_after_map hj g hg x.toMul.val).symm

variable [IsAffineHom A.X.hom]

/-- The identification with the original subgroup after undoing the twist. -/
def modelUntwist (e : (GroupScheme.baseChange c).obj J ≅ (GroupScheme.baseChange c).obj AK) :
    Additive (lieKernel J E) ≃ₗ[E] Additive (lieKernel A E) :=
  (baseChangeIsoDifferential K E e).trans (kernelBaseChangeLinearEquiv F K A E)

omit [IsAffineHom H.X.hom] in
private theorem conjugator_constant (t : Lie.AffinePoints H E) :
    let G := (GroupScheme.baseChange c).obj (HK)
    affineBaseChangeEquiv F K H (DualNumber E)
      (affineBaseChangeEquiv K E (HK) (DualNumber E)
        (G.constantPoint (conjugator K t) ((algSpec (CommRingCat.of E)).obj
          (Opposite.op (CommAlgCat.of E (DualNumber E)))))) = (Lie.constant H t)⁻¹ := by
  let g := conjugator K t
  have hg : baseChangeBasePointsEquiv c (HK) g = (affineBaseChangeEquiv F K H E).symm t⁻¹ :=
    MulEquiv.apply_symm_apply _ _
  let G := (GroupScheme.baseChange c).obj (HK)
  have he : affineBaseChangeEquiv K E (HK) (DualNumber E)
      (G.constantPoint g ((algSpec (CommRingCat.of E)).obj
        (Opposite.op (CommAlgCat.of E (DualNumber E))))) =
      Lie.constant (HK) (baseChangeBasePointsEquiv c (HK) g) := by
    apply Over.OverMorphism.ext
    simp only [affineBaseChangeEquiv_left, Lie.constant, affineMap_apply,
      baseChangeBasePointsEquiv_left, constantPoint, Over.comp_left, Category.assoc]
    rfl
  rw [hg] at he
  exact (congrArg (affineBaseChangeEquiv F K H (DualNumber E)) he).trans (by
    rw [Lie.affineBaseChangeEquiv_constant F K H, MulEquiv.apply_symm_apply, map_inv])

/-- The ambient adjoint action carries the model differential to that of the
original subgroup through the linear identification given by the untwisting. -/
theorem modelLie_untwist (t : Lie.AffinePoints H E)
    (e : (GroupScheme.baseChange c).obj J ≅ (GroupScheme.baseChange c).obj AK)
    (he : (GroupScheme.baseChange c).map j = e.hom ≫
      SubgroupFunctor.conjugatePullback c aK (conjugator K t))
    (x : Additive (lieKernel J E)) :
    adjoint H E t (modelLie j E x) = targetMapLinear a E (modelUntwist e x) := by
  obtain ⟨x,rfl⟩ := (kernelBaseChangeLinearEquiv K E J E).surjective x
  simp only [modelUntwist, LinearEquiv.trans_apply, baseChangeIsoDifferential_apply,
    LinearEquiv.symm_apply_apply]
  apply Additive.toMul.injective
  apply Subtype.ext
  let W := (affineBaseChangeEquiv K E (HK) (DualNumber E)).trans
    (affineBaseChangeEquiv F K H (DualNumber E))
  let G := (GroupScheme.baseChange c).obj HK
  change Lie.constant H t * affineBaseChangeEquiv F K H (DualNumber E)
    (affineBaseChangeEquiv K E J (DualNumber E) x.toMul.val ≫ j.hom.hom) *
    (Lie.constant H t)⁻¹ = affineBaseChangeEquiv F K A (DualNumber E)
    (affineBaseChangeEquiv K E (AK) (DualNumber E) (x.toMul.val ≫ e.hom.hom.hom)) ≫ a.hom.hom
  rw [← affineBaseChangeEquiv_target K E j, he]
  change Lie.constant H t * W (x.toMul.val ≫ (e.hom ≫ (GroupScheme.baseChange c).map aK ≫
    (G.innerIso (conjugator K t)).hom).hom.hom) * (Lie.constant H t)⁻¹ = _
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc,
    comp_innerIso_hom, map_mul, map_mul, map_inv]
  simp only [W, MulEquiv.trans_apply, conjugator_constant (K := K) t,
    affineBaseChangeEquiv_target K E aK, affineBaseChangeEquiv_target F K a]
  group

theorem modelLie_map (x : Additive (lieKernel J K)) :
    modelLie j E (lieKernelMapLinear J (Algebra.ofId K E) x) =
      lieKernelMapLinear H ((Algebra.ofId K E).restrictScalars F) (modelLie j K x) := by
  simp only [modelLie, LinearMap.comp_apply, LinearEquiv.coe_coe, lieKernelHomLinear_map,
    kernelBaseChangeLinearEquiv_naturality]

/-- Test membership in the descended Lie algebra on the original subgroup
by conjugating the extended infinitesimal point. -/
theorem mem_modelLie_untwist [Nontrivial E] (hj : IsClosedSubgroup j) (ha : IsClosedSubgroup a)
    (t : Lie.AffinePoints H E)
    (e : (GroupScheme.baseChange c).obj J ≅ (GroupScheme.baseChange c).obj AK)
    (he : (GroupScheme.baseChange c).map j = e.hom ≫
      SubgroupFunctor.conjugatePullback c aK (conjugator K t))
    (y : Additive (lieKernel H K)) :
    y ∈ LinearMap.range (modelLie j K) ↔
      (adjoint H E t (lieKernelMapLinear H ((Algebra.ofId K E).restrictScalars F) y)).toMul.val ∈
        (SubgroupFunctor.range a).carrier _ := by
  rw [mem_modelLie_iff (E := E) hj]
  let z := lieKernelMapLinear H ((Algebra.ofId K E).restrictScalars F) y
  change z ∈ LinearMap.range (modelLie j E) ↔ (adjoint H E t z).toMul.val ∈
    (A.affinePointsTarget a (CommAlgCat.of F (DualNumber E))).range
  rw [← mem_targetMapLinear_iff ha]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨modelUntwist e x, (modelLie_untwist t e he x).symm.trans (congrArg _ hx)⟩
  rintro ⟨x,hx⟩
  obtain ⟨w,rfl⟩ := (modelUntwist e).surjective x
  refine ⟨w,?_⟩
  rw [← modelLie_untwist t e he] at hx
  have h := congrArg (adjoint H E t⁻¹) hx
  simpa only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
    Module.End.one_apply] using h

end Langlands.Stabilization.TwistedElliptic.AdelicPair
