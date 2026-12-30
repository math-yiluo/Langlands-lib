import Langlands.Stabilization.TwistedElliptic.ComponentCompactProof
import Langlands.Stabilization.TwistedElliptic.DiscrepancyLevel
import Langlands.AlgebraicGeometry.PointTopology.AffineSchemeTopologyComparisons
import Langlands.Algebra.BrauerCorestriction.GaloisDescent
import Langlands.GroupScheme.TensorGaloisPoint
import Langlands.GroupScheme.Reductive.Basic
import Langlands.GroupScheme.Torus.ConnectedQuotientCommutative
import Langlands.Global.AdelesSecondCountable
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Langlands.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_GeometricallyConnected_descendsAlong_surjective

/-! # Countability of cochain classes by descent of intertwiners -/

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj TensorProduct
namespace Langlands.Stabilization.TwistedElliptic.DiscrepancyCount
open GroupScheme CocharacterDatum TensorGaloisPoint Global GaloisDescent
open Langlands.AlgebraicGeometry.PointTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {F K R C : Type u} [Field F] [Field K] [Algebra F K]
  [CommRing R] [Algebra F R] [CommRing C] [Algebra F C]

section Geometry

variable {D : Type u} [CommRing D] [Algebra F D]

/-- The descended map is a form of a projection. -/
theorem form_square (j : R →ₐ[F] D)
    (e : K ⊗[F] D ≃ₐ[K] (K ⊗[F] R) ⊗[F] C)
    (he : ∀ r, e (1 ⊗ₜ[F] j r) = (1 ⊗ₜ[F] r) ⊗ₜ[F] (1 : C)) :
    IsPullback (Spec.algebraMap (K ⊗[F] R) ((K ⊗[F] R) ⊗[F] C))
      (Spec.map (CommRingCat.ofHom (e.toRingHom.comp
        (Algebra.TensorProduct.includeRight : D →ₐ[F] K ⊗[F] D).toRingHom)))
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : R →ₐ[F] K ⊗[F] R).toRingHom))
      (Spec.map (CommRingCat.ofHom j.toRingHom)) := by
  have hp := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct F K R)
  refine IsPullback.of_right ?_ ?_ hp
  · have hD := isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_tensorProduct F K D)
    let E := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
    have hE : IsPullback E.hom (Spec.algebraMap K ((K ⊗[F] R) ⊗[F] C))
        (Spec.algebraMap K (K ⊗[F] D)) (𝟙 _) := by
      refine IsPullback.of_horiz_isIso ⟨?_⟩
      rw [Category.comp_id]
      change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      congr 1
      ext k
      exact e.commutes k
    have ht := (hE.paste_horiz hD.flip).flip
    rw [Category.id_comp] at ht
    have hR : Spec.algebraMap (K ⊗[F] R) ((K ⊗[F] R) ⊗[F] C) ≫
        Spec.algebraMap K (K ⊗[F] R) = Spec.algebraMap K ((K ⊗[F] R) ⊗[F] C) := by
      rw [← Spec.map_comp]
      congr 1

    have hj : Spec.map (CommRingCat.ofHom j.toRingHom) ≫ Spec.algebraMap F R =
        Spec.algebraMap F D := by
      rw [← Spec.map_comp]
      congr 1
      ext a
      exact j.commutes a
    change IsPullback (_ ≫ Spec.algebraMap K (K ⊗[F] R)) _ _ (_ ≫ Spec.algebraMap F R)
    rw [hR, hj]
    have hcomp : Spec.map (CommRingCat.ofHom (e.toRingHom.comp
        (Algebra.TensorProduct.includeRight : D →ₐ[F] K ⊗[F] D).toRingHom)) =
        E.hom ≫ Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight : D →ₐ[F] K ⊗[F] D).toRingHom) := by
      exact Spec.map_comp (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : D →ₐ[F] K ⊗[F] D).toRingHom)
        (CommRingCat.ofHom e.toRingHom)
    rw [hcomp]
    exact ht
  · rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext r
    exact (he r).symm

/-- After finite field extension the fibres are all copies of one smooth
geometrically connected affine scheme. Thus the image on adèles is open. -/
theorem form_open [NumberField F] [Algebra.FiniteType F R]
    [Smooth (Spec.algebraMap F C)] [GeometricallyConnected (Spec.algebraMap F C)]
    (j : R →ₐ[F] D) (e : K ⊗[F] D ≃ₐ[K] (K ⊗[F] R) ⊗[F] C)
    (he : ∀ r, e (1 ⊗ₜ[F] j r) = (1 ⊗ₜ[F] r) ⊗ₜ[F] (1 : C)) :
    IsOpen (Set.range (AlgPoint.precomp (S := Adeles F) j)) := by
  have hK : Flat (Spec.algebraMap F K) ∧ Surjective (Spec.algebraMap F K) := by
    apply (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap F K))).2
    change (algebraMap F K).FaithfullyFlat
    rw [RingHom.faithfullyFlat_algebraMap_iff]
    infer_instance
  have hcov := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct F K R)
  have hpr := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct F (K ⊗[F] R) C)
  have hs := form_square j e he
  have hsur := MorphismProperty.of_isPullback (P := @Surjective) hcov hK.2
  have hfl := MorphismProperty.of_isPullback (P := @Flat) hcov hK.1
  have hfpqc : ((@Surjective ⊓ @Flat ⊓ @QuasiCompact) : MorphismProperty Scheme.{u})
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : R →ₐ[F] K ⊗[F] R).toRingHom)) :=
    ⟨⟨hsur, hfl⟩, inferInstance⟩
  let p := ringTestMap F j
  have : Smooth p.left := MorphismProperty.of_isPullback_of_descendsAlong
    (P := @Smooth) hs hfpqc (MorphismProperty.of_isPullback hpr.flip inferInstance)
  have : MorphismProperty.DescendsAlong
      (@GeometricallyConnected : MorphismProperty Scheme.{u}) @Surjective :=
    GeometricallyConnected.descendsAlong_surjective
  have : GeometricallyConnected p.left := MorphismProperty.of_isPullback_of_descendsAlong
    (P := @GeometricallyConnected) (Q := @Surjective) hs hsur
    (MorphismProperty.of_isPullback hpr.flip inferInstance)
  have : LocallyOfFiniteType (ringTest F R).hom := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap F R)))
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : LocallyOfFiniteType (ringTest F D).hom := by
    rw [← Over.w p]
    infer_instance
  have : IsAffine (ringTest F R).left := isAffine_Spec (CommRingCat.of R)
  have : IsAffine (ringTest F D).left := isAffine_Spec (CommRingCat.of D)
  have ho := (spectrumAlgebraPointHomeomorph F (Adeles F) R).isOpenMap.comp
    ((ComponentCompactProof.adelic_open p).comp
      (spectrumAlgebraPointHomeomorph F (Adeles F) D).symm.isOpenMap)
  have hfun : AlgPoint.precomp (S := Adeles F) j =
      (spectrumAlgebraPointHomeomorph F (Adeles F) R) ∘
        (fun x : RingPoint F (ringTest F D) (Adeles F) => x ≫ p) ∘
        (spectrumAlgebraPointHomeomorph F (Adeles F) D).symm := by
    funext q
    change AlgPoint.precomp j q = spectrumAlgebraPointEquiv F (Adeles F) R
      ((spectrumAlgebraPointEquiv F (Adeles F) D).symm q ≫ ringTestMap F j)
    rw [spectrumAlgebraPointEquiv_natural, Equiv.apply_symm_apply]
  rw [hfun]
  exact ho.isOpen_range

end Geometry

section Descent

variable {B A : Type u} [CommRing B] [Algebra F B] [Algebra K B] [IsScalarTower F K B]
    [CommRing A] [Algebra F A] [FiniteDimensional F K] [IsGalois F K]

/-- A homomorphism from the fixed ring gives an equivariant specialization. -/
theorem extend_fixed (ρ : SemilinearAlgAction F K B) (p : ρ.fixedSubalgebra →ₐ[F] A) :
    ∃ q : B →ₐ[F] K ⊗[F] A,
      (∀ σ b, q (ρ.act σ b) = coefficientConjugate F K A σ (q b)) ∧
      ∀ k (a : ρ.fixedSubalgebra), q (k • (a : B)) = k ⊗ₜ[F] p a := by
  let q := (tensorMap F K p).comp (ρ.descentAlgEquiv.symm.toAlgHom.restrictScalars F)
  have hq (k : K) (a : ρ.fixedSubalgebra) : q (k • (a : B)) = k ⊗ₜ[F] p a := by
    change tensorMap F K p (ρ.descentAlgEquiv.symm (k • (a : B))) = _
    rw [← ρ.descentAlgEquiv_tmul, AlgEquiv.symm_apply_apply]
    rfl
  refine ⟨q, ?_, hq⟩
  intro σ b
  obtain ⟨t, rfl⟩ := ρ.descentAlgEquiv.surjective b
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul k a =>
    rw [ρ.descentAlgEquiv_tmul, ρ.act_smul, (ρ.mem_fixedSubalgebra.mp a.2) σ, hq, hq]
    rfl

/-- Conversely an equivariant specialization takes invariants to the ground ring. -/
theorem restrict_fixed (ρ : SemilinearAlgAction F K B) (q : B →ₐ[F] K ⊗[F] A)
    (hq : ∀ σ b, q (ρ.act σ b) = coefficientConjugate F K A σ (q b)) :
    ∃ p : ρ.fixedSubalgebra →ₐ[F] A, ∀ a : ρ.fixedSubalgebra, 1 ⊗ₜ[F] p a = q a := by
  let i : A →ₐ[F] K ⊗[F] A := Algebra.TensorProduct.includeRight
  have hi : Function.Injective i :=
    Algebra.TensorProduct.includeRight_injective (algebraMap F K).injective
  have hr (a : ρ.fixedSubalgebra) : q a ∈ i.range := by
    apply (mem_range_includeRight_iff F K A _).mpr
    intro σ
    rw [← hq, ρ.mem_fixedSubalgebra.mp a.2 σ]
  let e := AlgEquiv.ofInjective i hi
  let r := (q.comp ρ.fixedSubalgebra.val).codRestrict i.range hr
  refine ⟨e.symm.toAlgHom.comp r, fun a => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (r a))

end Descent

section Universal

variable (I : GroupScheme (Spec (CommRingCat.of F))) [IsAffine I.X.left]
  {A B : Type u} [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]

/-- Point with prescribed coordinates. -/
def point (f : coordAlgebra I →ₐ[F] A) : Lie.AffinePoints I A :=
  (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom f).op ≫ (coordIso I).hom

@[simp] theorem point_coord (f : coordAlgebra I →ₐ[F] A) :
    coord (point I f) = CommAlgCat.ofHom f := by
  apply Quiver.Hom.op_inj
  apply algSpec.fullyFaithful.map_injective
  rw [← cancel_mono (coordIso I).hom, map_coord]
  rfl

abbrev baseIn (A : Type u) [CommRing A] [Algebra F A] : A →ₐ[F] A ⊗[F] coordAlgebra I :=
  Algebra.TensorProduct.includeLeft

def generic (A : Type u) [CommRing A] [Algebra F A] :
    Lie.AffinePoints I (A ⊗[F] coordAlgebra I) :=
  point I Algebra.TensorProduct.includeRight

/-- Joint evaluation on scalars and on the group. -/
def evaluate (s : A →ₐ[F] B) (z : Lie.AffinePoints I B) : A ⊗[F] coordAlgebra I →ₐ[F] B :=
  Algebra.TensorProduct.lift s (coord z).hom (fun _ _ => Commute.all _ _)

@[simp] theorem evaluate_base (s : A →ₐ[F] B) (z : Lie.AffinePoints I B) :
    (evaluate I s z).comp (baseIn I A) = s := by
  apply AlgHom.ext
  intro a
  simp [baseIn, evaluate]

@[simp] theorem evaluate_generic (s : A →ₐ[F] B) (z : Lie.AffinePoints I B) :
    Lie.affineMap I (evaluate I s z) (generic I A) = z := by
  apply coord_injective
  rw [coord_affineMap, generic, point_coord]
  ext c
  change evaluate I s z (1 ⊗ₜ[F] c) = (coord z).hom c
  simp [evaluate]

theorem evaluate_ext {f g : A ⊗[F] coordAlgebra I →ₐ[F] B}
    (hs : f.comp (baseIn I A) = g.comp (baseIn I A))
    (hz : Lie.affineMap I f (generic I A) = Lie.affineMap I g (generic I A)) : f = g := by
  refine Algebra.TensorProduct.ext hs ?_
  have h := congrArg coord hz
  rw [coord_affineMap, coord_affineMap, generic, point_coord] at h
  exact AlgHom.ext (fun c => congrArg (fun φ => φ.hom c) h)

end Universal

section Action

variable (I : GroupScheme (Spec (CommRingCat.of F)))

abbrev Chain (K R : Type u) [Field K] [Algebra F K] [CommRing R] [Algebra F R] :=
  (K ≃ₐ[F] K) → Lie.AffinePoints I (K ⊗[F] R)

def delta (x : Chain I K R) (σ τ : K ≃ₐ[F] K) :=
  x σ * conjugate F K R I σ (x τ) * (x (σ * τ))⁻¹

variable [IsAffine I.X.left] (c d : Chain I K R)

abbrev Total (K R : Type u) [Field K] [Algebra F K] [CommRing R] [Algebra F R] :=
  (K ⊗[F] R) ⊗[F] coordAlgebra I

abbrev up (x : Lie.AffinePoints I (K ⊗[F] R)) := Lie.affineMap I (baseIn I (K ⊗[F] R)) x

/-- The two defects agree after transport by the universal group element. -/
def Compatible : Prop :=
  ∀ σ τ, up I (delta I d σ τ) * generic I (K ⊗[F] R) =
    generic I (K ⊗[F] R) * up I (delta I c σ τ)

/-- On the universal element the action sends `z` to `d σ` inverse times `z` times `c σ`. -/
def twist (σ : K ≃ₐ[F] K) : Total I K R →ₐ[F] Total I K R :=
  evaluate I ((baseIn I (K ⊗[F] R)).comp (coefficientConjugate F K R σ))
    ((up I (d σ))⁻¹ * generic I (K ⊗[F] R) * up I (c σ))

theorem twist_base (σ : K ≃ₐ[F] K) :
    (twist I c d σ).comp (baseIn I (K ⊗[F] R)) =
      (baseIn I (K ⊗[F] R)).comp (coefficientConjugate F K R σ) :=
  evaluate_base _ _ _

theorem twist_up (σ : K ≃ₐ[F] K) (x : Lie.AffinePoints I (K ⊗[F] R)) :
    Lie.affineMap I (twist I c d σ) (up I x) = up I (conjugate F K R I σ x) := by
  unfold up conjugate
  rw [← Lie.affineMap_comp, twist_base, Lie.affineMap_comp]

theorem twist_generic (σ : K ≃ₐ[F] K) :
    Lie.affineMap I (twist I c d σ) (generic I (K ⊗[F] R)) =
      (up I (d σ))⁻¹ * generic I (K ⊗[F] R) * up I (c σ) :=
  evaluate_generic _ _ _

private theorem mul_calc {G : Type*} [Group G] {a b x y c' d' z : G}
    (h : a * b * d'⁻¹ * z = z * (x * y * c'⁻¹)) :
    d'⁻¹ * z * c' = b⁻¹ * (a⁻¹ * z * x) * y := by
  calc
    _ = b⁻¹ * a⁻¹ * (a * b * d'⁻¹ * z) * c' := by group
    _ = _ := by rw [h]; group

theorem twist_mul (h : Compatible I c d) (σ τ : K ≃ₐ[F] K) :
    twist I c d (σ * τ) = (twist I c d σ).comp (twist I c d τ) := by
  apply evaluate_ext I
  · rw [twist_base, AlgHom.comp_assoc, twist_base, ← AlgHom.comp_assoc, twist_base,
      coefficientConjugate_mul, AlgHom.comp_assoc]
  · rw [Lie.affineMap_comp, twist_generic, twist_generic, map_mul, map_mul, map_inv,
        twist_up, twist_generic, twist_up]
    apply mul_calc
    simpa only [up, delta, map_mul, map_inv] using h σ τ

theorem twist_one (h : Compatible I c d) : twist I c d 1 = AlgHom.id F (Total I K R) := by
  apply evaluate_ext I
  · rw [twist_base, coefficientConjugate_one, AlgHom.comp_id, AlgHom.id_comp]
  · have h1 : up I (d 1) * generic I (K ⊗[F] R) = generic I (K ⊗[F] R) * up I (c 1) := by
      simpa [delta] using h 1 1
    rw [twist_generic, Lie.affineMap_id, mul_assoc, ← h1, inv_mul_cancel_left]

def twistAction (h : Compatible I c d) : SemilinearAlgAction F K (Total I K R) where
  act σ := (twist I c d σ).toRingHom.toAddMonoidHom
  one_act v := DFunLike.congr_fun (twist_one I c d h) v
  mul_act σ τ v := DFunLike.congr_fun (twist_mul I c d h σ τ) v
  act_smul σ k v := by
    change twist I c d σ (k • v) = σ k • twist I c d σ v
    have hk : twist I c d σ (algebraMap K (Total I K R) k) =
        algebraMap K (Total I K R) (σ k) :=
      DFunLike.congr_fun (twist_base I c d σ) (k ⊗ₜ[F] (1 : R))
    exact (congrArg (twist I c d σ) (Algebra.smul_def k v)).trans
      ((map_mul (twist I c d σ) _ _).trans ((congrArg (· * twist I c d σ v) hk).trans
        (Algebra.smul_def (σ k) (twist I c d σ v)).symm))
  act_one σ := map_one (twist I c d σ)
  act_mul σ := map_mul (twist I c d σ)

/-- The parameter algebra is fixed by the twisting action. -/
def param (h : Compatible I c d) : R →ₐ[F] (twistAction I c d h).fixedSubalgebra := by
  refine ((baseIn I (K ⊗[F] R)).comp Algebra.TensorProduct.includeRight).codRestrict _ ?_
  intro r σ
  change twist I c d σ (baseIn I (K ⊗[F] R) (1 ⊗ₜ[F] r)) = baseIn I (K ⊗[F] R) (1 ⊗ₜ[F] r)
  have hb := DFunLike.congr_fun (twist_base I c d σ) (1 ⊗ₜ[F] r)
  simpa only [AlgHom.comp_apply, coefficientConjugate_tmul, map_one] using hb

end Action

section Image

variable (I : GroupScheme (Spec (CommRingCat.of F))) [IsAffine I.X.left]
    (c d : Chain I K R) (h : Compatible I c d)
    [FiniteDimensional F K] [IsGalois F K]
    {A : Type u} [CommRing A] [Algebra F A]

def imageSet (A : Type u) [CommRing A] [Algebra F A] : Set (AlgPoint F R A) :=
  Set.range (AlgPoint.precomp (S := A) (B := (twistAction I c d h).fixedSubalgebra)
    (param I c d h))

/-- The diagonal admits the identity intertwiner. -/
theorem diagonal (p : R →ₐ[F] A)
    (hp : ∀ σ, Lie.affineMap I (tensorMap F K p) (c σ) =
      Lie.affineMap I (tensorMap F K p) (d σ)) :
    AlgPoint.ofAlgHom p ∈ imageSet I c d h A := by
  let q := evaluate I (tensorMap F K p) 1
  have hb : q.comp (baseIn I (K ⊗[F] R)) = tensorMap F K p := evaluate_base _ _ _
  have hz : Lie.affineMap I q (generic I (K ⊗[F] R)) = 1 := evaluate_generic _ _ _
  have hq (σ : K ≃ₐ[F] K) :
      q.comp (twist I c d σ) = (coefficientConjugate F K A σ).comp q := by
    apply evaluate_ext I
    · rw [AlgHom.comp_assoc, twist_base, ← AlgHom.comp_assoc, hb, AlgHom.comp_assoc, hb,
        tensorMap_coefficientConjugate]
    · rw [Lie.affineMap_comp, Lie.affineMap_comp, twist_generic, map_mul, map_mul, map_inv,
        hz, map_one]
      unfold up
      rw [← Lie.affineMap_comp, hb, ← Lie.affineMap_comp, hb, hp, mul_one, inv_mul_cancel]
  obtain ⟨a, ha⟩ := restrict_fixed (twistAction I c d h) q
    (fun σ b => DFunLike.congr_fun (hq σ) b)
  refine ⟨AlgPoint.ofAlgHom a, AlgPoint.ext fun r => ?_⟩
  apply Algebra.TensorProduct.includeRight_injective (B := A) (algebraMap F K).injective
  exact (ha (param I c d h r)).trans (DFunLike.congr_fun hb (1 ⊗ₜ[F] r))

private theorem solve_calc {G : Type*} [Group G] {c' d' z t : G}
    (h' : d'⁻¹ * z * c' = t) : d' = z * c' * t⁻¹ := by rw [← h']; group

/-- The image of the universal element gives a single intertwiner for all indices. -/
theorem image_intertwines (p : R →ₐ[F] A) (hp : AlgPoint.ofAlgHom p ∈ imageSet I c d h A) :
    ∃ z : Lie.AffinePoints I (K ⊗[F] A), ∀ σ,
      Lie.affineMap I (tensorMap F K p) (d σ) = z *
        Lie.affineMap I (tensorMap F K p) (c σ) * (conjugate F K A I σ z)⁻¹ := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨q, hq, hqa⟩ := extend_fixed (twistAction I c d h) a.toAlgHom
  have hb : q.comp (baseIn I (K ⊗[F] R)) = tensorMap F K p := by
    apply Algebra.TensorProduct.ext'
    intro k r
    have hr : a.toAlgHom (param I c d h r) = p r := congrArg (fun f => f r) ha
    have H := hqa k (param I c d h r)
    rw [hr] at H
    have ht : k • ((param I c d h r : (twistAction I c d h).fixedSubalgebra) : Total I K R) =
        baseIn I (K ⊗[F] R) (k ⊗ₜ[F] r) := by
      change k • (((1 : K) ⊗ₜ[F] r) ⊗ₜ[F] (1 : coordAlgebra I)) =
        (k ⊗ₜ[F] r) ⊗ₜ[F] (1 : coordAlgebra I)
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [ht] at H
    exact H
  refine ⟨Lie.affineMap I q (generic I (K ⊗[F] R)), fun σ => solve_calc ?_⟩
  have eq : q.comp (twist I c d σ) = (coefficientConjugate F K A σ).comp q :=
    AlgHom.ext (hq σ)
  have H := congrArg (fun f => Lie.affineMap I f (generic I (K ⊗[F] R))) eq
  change Lie.affineMap I (q.comp (twist I c d σ)) (generic I (K ⊗[F] R)) =
    Lie.affineMap I ((coefficientConjugate F K A σ).comp q) (generic I (K ⊗[F] R)) at H
  rw [Lie.affineMap_comp, Lie.affineMap_comp, twist_generic, map_mul, map_mul, map_inv] at H
  unfold up at H
  rw [← Lie.affineMap_comp, hb, ← Lie.affineMap_comp, hb] at H
  exact H

set_option maxHeartbeats 1800000 in
theorem image_open [NumberField F] [Algebra.FiniteType F R]
    [Smooth I.X.hom] [GeometricallyConnected I.X.hom] :
    IsOpen (imageSet I c d h (Adeles F)) := by
  have : Smooth (Spec.algebraMap F (coordAlgebra I)) := by
    change Smooth ((algSpec (CommRingCat.of F)).obj (Opposite.op (coordAlgebra I))).hom
    rw [← Over.w (coordIso I).hom]
    infer_instance
  have : GeometricallyConnected (Spec.algebraMap F (coordAlgebra I)) := by
    change GeometricallyConnected
      ((algSpec (CommRingCat.of F)).obj (Opposite.op (coordAlgebra I))).hom
    rw [← Over.w (coordIso I).hom]
    exact (MorphismProperty.cancel_left_of_respectsIso
      (@GeometricallyConnected : MorphismProperty Scheme.{u}) _ _).mpr inferInstance
  let ρ := twistAction I c d h
  refine form_open (F := F) (K := K) (R := R) (D := ρ.fixedSubalgebra)
    (C := coordAlgebra I) (param I c d h) ρ.descentAlgEquiv ?_
  intro r
  exact (ρ.descentAlgEquiv_tmul 1 (param I c d h r)).trans
    (one_smul K ((param I c d h r : ρ.fixedSubalgebra) : Total I K R))

end Image

section Families

variable {Idx : Type u} {A : Type u} [CommRing A] [Algebra F A]

/-- A family of algebra maps detecting equality. -/
def Joint (p : Idx → R →ₐ[F] A) : Prop := ∀ ⦃x y : R⦄, (∀ i, p i x = p i y) → x = y

theorem Joint.points {p : Idx → R →ₐ[F] A} (hp : Joint p)
    {I : GroupScheme (Spec (CommRingCat.of F))} [IsAffine I.X.left]
    {x y : Lie.AffinePoints I R} (h : ∀ i, Lie.affineMap I (p i) x = Lie.affineMap I (p i) y) :
    x = y := by
  apply coord_injective
  ext c
  apply hp
  intro i
  have H := congrArg coord (h i)
  rw [coord_affineMap, coord_affineMap] at H
  exact congrArg (fun φ => φ.hom c) H

/-- Tensoring over the field with an arbitrary algebra preserves joint injectivity,
as can be checked one basis coordinate at a time. -/
theorem Joint.tensor (C : Type u) [CommRing C] [Algebra F C]
    {p : Idx → R →ₐ[F] A} (hp : Joint p) :
    Joint (fun i => Algebra.TensorProduct.map (p i) (AlgHom.id F C)) := by
  let b := Module.Free.chooseBasis F C
  have hn (i : Idx) (x : R ⊗[F] C) (t : Module.Free.ChooseBasisIndex F C) :
      p i ((b.baseChange R).repr x t) =
        (b.baseChange A).repr (Algebra.TensorProduct.map (p i) (AlgHom.id F C) x) t := by
    induction x using TensorProduct.inductionOn with
    | tmul r c => simp [Algebra.smul_def]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  intro x y h
  apply (b.baseChange R).repr.injective
  ext t
  apply hp
  intro i
  rw [hn, hn, h i]

theorem Joint.extendScalars (K : Type u) [Field K] [Algebra F K]
    {p : Idx → R →ₐ[F] A} (hp : Joint p) : Joint (fun i => tensorMap F K (p i)) := by
  have hn (i : Idx) (x : K ⊗[F] R) :
      Algebra.TensorProduct.map (p i) (AlgHom.id F K) (Algebra.TensorProduct.comm F K R x) =
      Algebra.TensorProduct.comm F K A (tensorMap F K (p i) x) := by
    induction x using TensorProduct.inductionOn with
    | tmul k r => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  intro x y h
  apply (Algebra.TensorProduct.comm F K R).injective
  apply hp.tensor K
  intro i
  rw [hn, hn, h i]

variable (I : GroupScheme (Spec (CommRingCat.of F))) [IsAffine I.X.left]

def specialize (p : R →ₐ[F] A) (x : Chain I K R) : Chain I K A :=
  fun σ => Lie.affineMap I (tensorMap F K p) (x σ)

omit [IsAffine I.X.left] in
theorem specialize_delta (p : R →ₐ[F] A) (x : Chain I K R) (σ τ : K ≃ₐ[F] K) :
    Lie.affineMap I (tensorMap F K p) (delta I x σ τ) = delta I (specialize I p x) σ τ := by
  simp only [delta, specialize, map_mul, map_inv, conjugate_naturality]

/-- Check compatibility by specialization, keeping the group element universal. -/
theorem family_compatible (p : Idx → R →ₐ[F] A) (hp : Joint p) (c d : Chain I K R)
    (hd : ∀ i σ τ {S : Type u} [CommRing S] [Algebra F S]
      (s : K ⊗[F] A →ₐ[F] S) (z : Lie.AffinePoints I S),
      Lie.affineMap I s (delta I (specialize I (p i) d) σ τ) * z =
      z * Lie.affineMap I s (delta I (specialize I (p i) c) σ τ)) : Compatible I c d := by
  intro σ τ
  apply ((hp.extendScalars K).tensor (coordAlgebra I)).points
  intro i
  let q := Algebra.TensorProduct.map (tensorMap F K (p i)) (AlgHom.id F (coordAlgebra I))
  have hq : q.comp (baseIn I (K ⊗[F] R)) =
      (baseIn I (K ⊗[F] A)).comp (tensorMap F K (p i)) := by
    apply AlgHom.ext
    intro r
    simp [q, baseIn]
  have h (x : Chain I K R) : Lie.affineMap I q (up I (delta I x σ τ)) =
      up I (delta I (specialize I (p i) x) σ τ) := by
    unfold up
    rw [← Lie.affineMap_comp, hq, Lie.affineMap_comp, specialize_delta]
  rw [map_mul, map_mul, h, h]
  exact hd i σ τ (baseIn I (K ⊗[F] A)) _

/-- Coordinates of a tensor in a finite basis of its field factor. -/
def coeff {J : Type v} (b : Module.Basis J F K) (x : K ⊗[F] A) (t : J) : A :=
  (b.baseChange A).repr (Algebra.TensorProduct.comm F K A x) t

theorem sum_coeff {J : Type v} [Fintype J] (b : Module.Basis J F K) (x : K ⊗[F] A) :
    ∑ t, b t ⊗ₜ[F] coeff b x t = x := by
  apply (Algebra.TensorProduct.comm F K A).injective
  rw [map_sum]
  simpa only [Algebra.TensorProduct.comm_tmul, coeff, Module.Basis.baseChange_apply,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
    (b.baseChange A).sum_repr (Algebra.TensorProduct.comm F K A x)

/-- Evaluate a function algebra at an index. -/
def sample (R : Subalgebra F (Idx → A)) (i : Idx) : R →ₐ[F] A :=
  (Pi.evalAlgHom F (fun _ : Idx => A) i).comp R.val

theorem sample_joint (R : Subalgebra F (Idx → A)) : Joint (sample R) :=
  fun _ _ h => Subtype.ext (funext h)

/-- Lift a family of points from the coefficients of finitely many coordinates. -/
theorem lift_points {J : Type v} [Fintype J] (b : Module.Basis J F K)
    (s : Finset (coordAlgebra I)) (hs : Algebra.adjoin F (s : Set (coordAlgebra I)) = ⊤)
    (R : Subalgebra F (Idx → A)) (x : Idx → Lie.AffinePoints I (K ⊗[F] A))
    (hx : ∀ a ∈ s, ∀ t, (fun i => coeff b ((coord (x i)).hom a) t) ∈ R) :
    ∃ y : Lie.AffinePoints I (K ⊗[F] R), ∀ i,
      Lie.affineMap I (tensorMap F K (sample R i)) y = x i := by
  let g : K ⊗[F] R →ₐ[F] (Idx → K ⊗[F] A) := AlgHom.pi fun i => tensorMap F K (sample R i)
  have hg : Function.Injective g := by
    intro z z' h
    exact (sample_joint R).extendScalars K (fun i => congrFun h i)
  let f : coordAlgebra I →ₐ[F] (Idx → K ⊗[F] A) := AlgHom.pi fun i => (coord (x i)).hom
  have hf : ∀ a, f a ∈ g.range := by
    have h : Algebra.adjoin F (s : Set (coordAlgebra I)) ≤ g.range.comap f := by
      apply Algebra.adjoin_le
      intro a ha
      let v (t : J) : R := ⟨fun i => coeff b ((coord (x i)).hom a) t, hx a ha t⟩
      change f a ∈ g.range
      refine ⟨∑ t, b t ⊗ₜ[F] v t, ?_⟩
      funext i
      change tensorMap F K (sample R i) (∑ t, b t ⊗ₜ[F] v t) = (coord (x i)).hom a
      rw [map_sum]
      exact sum_coeff b _
    rw [hs] at h
    exact fun a => h (show a ∈ (⊤ : Subalgebra F (coordAlgebra I)) from trivial)
  obtain ⟨y, hy⟩ := exists_affineMap_eq g hg (point I f) (by rw [point_coord]; exact hf)
  refine ⟨y, fun i => ?_⟩
  apply coord_injective
  have hc := congrArg coord hy
  rw [coord_affineMap, point_coord] at hc
  rw [coord_affineMap]
  ext a
  exact congrFun (congrArg (fun φ => φ.hom a) hc) i

end Families

section Count

open TopologicalSpace

variable {Idx T : Type u} {A : Type u} [CommRing A] [Algebra F A]

/-- Functions on pairs generated by the scalar coordinates of each member. -/
def pairs (F : Type u) [Field F] [Algebra F A] (w : Idx → T → A) : Subalgebra F (Idx × Idx → A) :=
  Algebra.adjoin F (Set.range fun t : Bool × T => fun i : Idx × Idx =>
    w (if t.1 then i.1 else i.2) t.2)

theorem sample_continuous [TopologicalSpace A] [IsTopologicalRing A] [TopologicalSpace Idx]
    (w : Idx → T → A) (hw : Continuous w) (i : Idx) :
    Continuous fun j => AlgPoint.ofAlgHom (sample (pairs F w) (i, j)) := by
  apply (AlgPoint.continuous_iff _).mpr
  rintro ⟨a, ha⟩
  change Continuous fun j => a (i, j)
  unfold pairs at ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨⟨b, t⟩, rfl⟩ := ha
    cases b
    · exact (continuous_apply t).comp hw
    · exact (continuous_const : Continuous fun _ : Idx => w i t)
  | algebraMap r => exact (continuous_const : Continuous fun _ : Idx => algebraMap F A r)
  | add _ _ _ _ hx hy => exact hx.add hy
  | mul _ _ _ _ hx hy => exact hx.mul hy

variable [NumberField F] [FiniteDimensional F K] [IsGalois F K]
    (I : GroupScheme (Spec (CommRingCat.of F)))

/-- Given two universal cochains on pairs, each fibre of the class map contains
an open neighbourhood of each member. -/
theorem count_specializations [IsAffine I.X.left] [Smooth I.X.hom]
    [GeometricallyConnected I.X.hom] [Algebra.FiniteType F R] [TopologicalSpace Idx]
    [SecondCountableTopology Idx] {β : Type v} (f : Idx → β)
    (p : Idx × Idx → R →ₐ[F] Adeles F) (hp : Joint p)
    (hcont : ∀ i, Continuous fun j => AlgPoint.ofAlgHom (p (i, j)))
    (c d : Chain I K R) (x : Idx → Chain I K (Adeles F))
    (hc : ∀ ij, specialize I (p ij) c = x ij.1)
    (hd : ∀ ij, specialize I (p ij) d = x ij.2)
    (hδ : ∀ i j σ τ {S : Type u} [CommRing S] [Algebra F S]
      (s : K ⊗[F] Adeles F →ₐ[F] S) (z : Lie.AffinePoints I S),
      Lie.affineMap I s (delta I (x j) σ τ) * z = z * Lie.affineMap I s (delta I (x i) σ τ))
    (hf : ∀ i j, (∃ z : Lie.AffinePoints I (K ⊗[F] Adeles F),
      ∀ σ, x j σ = z * x i σ * (conjugate F K (Adeles F) I σ z)⁻¹) → f i = f j) :
    (Set.range f).Countable := by
  have h : Compatible I c d := by
    apply family_compatible I p hp
    intro ij σ τ S _ _ s z
    rw [hc, hd]
    exact hδ ij.1 ij.2 σ τ s z
  obtain ⟨s, hs, hds⟩ := exists_countable_dense Idx
  refine (hs.image f).mono ?_
  rintro _ ⟨i, rfl⟩
  have ho := (image_open I c d h).preimage (hcont i)
  have hi : AlgPoint.ofAlgHom (p (i, i)) ∈ imageSet I c d h (Adeles F) := by
    apply diagonal
    intro σ
    exact congrFun ((hc (i, i)).trans (hd (i, i)).symm) σ
  obtain ⟨j, hj, hjs⟩ := hds.inter_open_nonempty _ ho ⟨i, hi⟩
  refine ⟨j, hjs, (hf i j ?_).symm⟩
  obtain ⟨z, hz⟩ := image_intertwines I c d h (p (i, j)) hj
  refine ⟨z, fun σ => ?_⟩
  change x (i, j).2 σ = z * x (i, j).1 σ * _
  rw [← hc (i, j), ← hd (i, j)]
  exact hz σ

/-- Countability of classes for cochains at a fixed finite Galois level. The
hypothesis on the defects includes their equality on arbitrary test algebras. -/
theorem finiteCount (hI : IsConnectedReductive I) {β : Type v}
    (x : Idx → Chain I K (Adeles F)) (f : Idx → β)
    (hd : ∀ i j σ τ {S : Type u} [CommRing S] [Algebra F S]
      (p : K ⊗[F] Adeles F →ₐ[F] S) (z : Lie.AffinePoints I S),
      Lie.affineMap I p (delta I (x j) σ τ) * z = z * Lie.affineMap I p (delta I (x i) σ τ))
    (hf : ∀ i j, (∃ z : Lie.AffinePoints I (K ⊗[F] Adeles F),
      ∀ σ, x j σ = z * x i σ * (conjugate F K (Adeles F) I σ z)⁻¹) → f i = f j) :
    (Set.range f).Countable := by
  classical
  have := hI.smooth
  have := hI.isAffineHom
  have := hI.connectedSpace
  have : IsAffine I.X.left := isAffine_of_isAffineHom I.X.hom
  have : GeometricallyConnected I.X.hom := geometricallyConnected_of_connectedSpace F I
  have : Algebra.FiniteType F (coordAlgebra I) := by
    have ht : LocallyOfFiniteType (Spec.algebraMap F (coordAlgebra I)) := by
      change LocallyOfFiniteType ((algSpec (CommRingCat.of F)).obj (Opposite.op (coordAlgebra I))).hom
      rw [← Over.w (coordIso I).hom]
      infer_instance
    exact RingHom.finiteType_algebraMap.mp
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ht)
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := F) (A := coordAlgebra I)
  let b := Module.finBasis F K
  let T := (K ≃ₐ[F] K) × ↥s × Fin (Module.finrank F K)
  let w : Idx → T → Adeles F := fun i t => coeff b ((coord (x i t.1)).hom t.2.1.val) t.2.2
  let R := pairs F w
  have : Finite T := by unfold T; infer_instance
  have : Algebra.FiniteType F R := Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  let : TopologicalSpace Idx := TopologicalSpace.induced w inferInstance
  have : SecondCountableTopology (Adeles F) := adeles_secondCountableTopology F
  have : SecondCountableTopology Idx := secondCountableTopology_induced _ _ w
  have hlift (e : Bool) (σ : K ≃ₐ[F] K) :
      ∃ y : Lie.AffinePoints I (K ⊗[F] R), ∀ ij : Idx × Idx,
        Lie.affineMap I (tensorMap F K (sample R ij)) y = x (if e then ij.1 else ij.2) σ := by
    apply lift_points I b s hs R (fun ij => x (if e then ij.1 else ij.2) σ)
    intro a ha t
    exact Algebra.subset_adjoin ⟨(e, σ, ⟨a, ha⟩, t), rfl⟩
  choose c hc using hlift true
  choose d hd' using hlift false
  exact count_specializations I f (sample R) (sample_joint R)
    (sample_continuous w continuous_induced_dom) c d x
    (fun ij => funext fun σ => hc σ ij) (fun ij => funext fun σ => hd' σ ij) hd hf

end Count

end Langlands.Stabilization.TwistedElliptic.DiscrepancyCount

namespace Langlands.Stabilization.TwistedElliptic

/-- Countability for the full set of geometric adelic cochains with prescribed
defect and central cosets. -/
theorem specialDiscrepancyCount : SpecialDiscrepancyCountStatement.{u} := by
  apply DiscrepancyCount.of_finiteCount
  intro F K _ _ _ _ _ _ I hI Idx β x f hd hf
  exact DiscrepancyCount.finiteCount I hI x f hd hf

end Langlands.Stabilization.TwistedElliptic
