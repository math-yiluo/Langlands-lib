import Langlands.Stabilization.TwistedElliptic.CriterionAdelicLifting

/-! # Partial sections of smooth affine schemes over the adeles -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped TensorProduct

universe u

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open Langlands.Global

set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F]
  {R B W : Type u} [CommRing R] [CommRing B] [Algebra R B] [CommRing W]

/-- The second factor supplies a point at the exceptional places. The
idempotent for this factor vanishes at almost all finite places. -/
theorem partial_family [Algebra R (Adeles F)]
    (hg : ∀ᶠ v : FinitePlace F in cofinite, ∃ q : B →+* FiniteCompletion F v,
      q.comp (algebraMap R B) = (finiteProjection F v).comp (algebraMap R (Adeles F)) ∧
      ∀ b, q b ∈ v.adicCompletionIntegers F) :
    ∃ q : B × R →ₐ[R] Adeles F,
      ∀ᶠ v : FinitePlace F in cofinite, finiteProjection F v (q (0, 1)) = 0 := by
  classical
  obtain ⟨s, hs, hgood⟩ := eventually_iff_exists_mem.mp hg
  have hl (v : FinitePlace F) : ∃ q : B × R →+* FiniteCompletion F v,
      q.comp (algebraMap R (B × R)) = (finiteProjection F v).comp (algebraMap R (Adeles F)) ∧
      (v ∈ s → q (0, 1) = 0 ∧ ∀ b, q b ∈ v.adicCompletionIntegers F) := by
    by_cases h : v ∈ s
    · obtain ⟨q, hq, hi⟩ := hgood v h
      exact ⟨q.comp (RingHom.fst B R), hq, fun _ => ⟨map_zero q, fun b => hi b.1⟩⟩
    · exact ⟨((finiteProjection F v).comp (algebraMap R (Adeles F))).comp (RingHom.snd B R),
        rfl, fun h' => (h h').elim⟩
  choose g hgf hge using hl
  let f := fun v => ((infiniteProjection F v).comp (algebraMap R (Adeles F))).comp (RingHom.snd B R)
  have ht := eventually_mem_set.mpr hs
  have hu : ∀ᶠ v in cofinite, ∀ b, g v b ∈ v.adicCompletionIntegers F :=
    ht.mono fun v hv => (hge v hv).2
  refine ⟨{ of_integral_family f g hu with commutes' := fun r => ?_ },
    ht.mono fun v hv => (hge v hv).1⟩
  exact Prod.ext rfl (IsDedekindDomain.FiniteAdeleRing.ext F fun v => DFunLike.congr_fun (hgf v) r)

section Patch

variable [Algebra R W]

/-- Use a point over the auxiliary algebra on the second summand. -/
def patchPoint (q : B × R →ₐ[R] W) (x : B →ₐ[R] W) : B →ₐ[R] W where
  toFun b := q (b, 0) + q (0, 1) * x b
  map_zero' := by simp [show ((0, 0) : B × R) = 0 from rfl]
  map_one' := by
    rw [map_one, mul_one, ← map_add, show ((1, 0) : B × R) + (0, 1) = 1 by ext <;> simp, map_one]
  map_add' b c := by
    rw [show ((b + c, 0) : B × R) = (b, 0) + (c, 0) by ext <;> simp, map_add, map_add]
    ring
  map_mul' b c := by
    have h (t : B) : q (t, 0) * q (0, 1) = 0 := by
      rw [← map_mul, show ((t, 0) : B × R) * (0, 1) = 0 by ext <;> simp, map_zero]
    have he : q (0, 1) * q (0, 1) = q (0, 1) := by
      rw [← map_mul, show ((0, 1) : B × R) * (0, 1) = (0, 1) by ext <;> simp]
    rw [show ((b * c, 0) : B × R) = (b, 0) * (c, 0) by ext <;> simp, map_mul, map_mul]
    rw [add_mul, mul_add, mul_add, ← mul_assoc (q (b, 0)) _ (x c), h, zero_mul, add_zero,
      mul_comm (q (0, 1) * x b) (q (c, 0)), ← mul_assoc _ _ (x b), h, zero_mul, zero_add,
      mul_mul_mul_comm (q (0, 1)) (x b), he]
  commutes' r := by
    rw [x.commutes, ← q.commutes, ← map_mul, ← map_add,
      show ((algebraMap R B r, 0) : B × R) + (0, 1) * algebraMap R (B × R) r =
        algebraMap R (B × R) r by ext <;> simp]

end Patch

/-- Given a point over an auxiliary algebra, there is one whose two pullbacks
along any pair of maps over the same completion agree at almost every finite
place, uniformly in both the test ring and the maps. -/
theorem exists_partial_retraction (D : Type u) [CommRing D] [Algebra (Adeles F) D]
    [Algebra.Smooth (Adeles F) D] [GeometricallyConnected (Spec.algebraMap (Adeles F) D)]
    [Algebra (Adeles F) W] (x : D →ₐ[Adeles F] W) :
    ∃ y : D →ₐ[Adeles F] W, ∀ᶠ v : FinitePlace F in cofinite,
      ∀ (L : Type u) [CommRing L] (k : FiniteCompletion F v →+* L) (a b : W →+* L),
      a.comp (algebraMap (Adeles F) W) = k.comp (finiteProjection F v) →
      b.comp (algebraMap (Adeles F) W) = k.comp (finiteProjection F v) →
      a.comp y.toRingHom = b.comp y.toRingHom := by
  obtain ⟨R, T, B, _, _, hT, ⟨e⟩, C, hC⟩ := exists_smooth_model (Adeles F) D
  have hg := eventually_lift (algebraMap T (Adeles F)) C hC
  obtain ⟨q, hq⟩ := partial_family (R := R) (B := B) hg
  let : Algebra R W := Algebra.compHom W (algebraMap R (Adeles F))
  have : IsScalarTower R (Adeles F) W := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let i := IsScalarTower.toAlgHom R (Adeles F) W
  let t : B →ₐ[R] W := ((x.comp e.symm.toAlgHom).restrictScalars R).comp
    Algebra.TensorProduct.includeRight
  let p := patchPoint (i.comp q) t
  let y := Algebra.TensorProduct.lift (Algebra.ofId (Adeles F) W) p (fun _ _ => Commute.all _ _)
  refine ⟨y.comp e.toAlgHom, ?_⟩
  filter_upwards [hq] with v hv
  intro L _ k a b ha hb
  have eq (r : Adeles F) : a (algebraMap (Adeles F) W r) = b (algebraMap (Adeles F) W r) :=
    DFunLike.congr_fun (ha.trans hb.symm) r
  have h0 : a (i (q (0, 1))) = 0 := (DFunLike.congr_fun ha (q (0, 1))).trans (by
    rw [RingHom.comp_apply, hv, map_zero])
  have hp (z : B) : a (p z) = b (p z) := by
    change a (i (q (z, 0)) + i (q (0, 1)) * t z) = b (i (q (z, 0)) + i (q (0, 1)) * t z)
    have eq' (r : Adeles F) : a (i r) = b (i r) := eq r
    rw [map_add, map_add, map_mul, map_mul, ← eq', ← eq', h0, zero_mul, zero_mul]
  ext d
  change a (y (e d)) = b (y (e d))
  generalize e d = r
  induction r using TensorProduct.inductionOn with
  | add _ _ ha' hb' => rw [map_add, map_add, map_add, ha', hb']
  | tmul r z =>
    rw [Algebra.TensorProduct.lift_tmul, map_mul, map_mul, hp]
    exact congrArg (· * b (p z)) (eq r)

section Affine

variable {A D : Type u} [CommRing A] [CommRing D] [Algebra A D] [Algebra A W]
  {X U : Over (Spec (CommRingCat.of A))}

private theorem pull_eq (e : X.left ≅ Spec (CommRingCat.of D))
    (he : Spec.algebraMap A D = e.inv ≫ X.hom)
    (u : U.left ≅ Spec (CommRingCat.of W))
    (hu : Spec.algebraMap A W = u.inv ≫ U.hom) (x : U ⟶ X) :
    (Spec.preimage (u.inv ≫ x.left ≫ e.hom)).hom.comp (algebraMap A D) = algebraMap A W := by
  have h : CommRingCat.ofHom (algebraMap A D) ≫ Spec.preimage (u.inv ≫ x.left ≫ e.hom) =
      CommRingCat.ofHom (algebraMap A W) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage]
    change (u.inv ≫ x.left ≫ e.hom) ≫ Spec.algebraMap A D = Spec.algebraMap A W
    rw [he, hu, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, Over.w]
  exact congrArg CommRingCat.Hom.hom h

private theorem push_eq (e : X.left ≅ Spec (CommRingCat.of D))
    (he : Spec.algebraMap A D = e.inv ≫ X.hom)
    (u : U.left ≅ Spec (CommRingCat.of W))
    (hu : Spec.algebraMap A W = u.inv ≫ U.hom) (y : D →ₐ[A] W) :
    (u.hom ≫ Spec.map (CommRingCat.ofHom y.toRingHom) ≫ e.inv) ≫ X.hom = U.hom := by
  have h : CommRingCat.ofHom (algebraMap A D) ≫ CommRingCat.ofHom y.toRingHom =
      CommRingCat.ofHom (algebraMap A W) := by ext r; exact y.commutes r
  rw [Category.assoc, Category.assoc, ← he]
  unfold Spec.algebraMap
  rw [← Spec.map_comp, h]
  change u.hom ≫ Spec.algebraMap A W = _
  rw [hu, Iso.hom_inv_id_assoc]

end Affine

/-- A point on an affine cover can be chosen to agree on overlaps after
restriction to almost every finite completion. -/
theorem exists_partial_section {X U : Over (Spec (CommRingCat.of (Adeles F)))}
    [IsAffine X.left] [IsAffine U.left] [Smooth X.hom] [GeometricallyConnected X.hom]
    (x : U ⟶ X) :
    ∃ y : U ⟶ X, ∀ᶠ v : FinitePlace F in cofinite,
      ∀ (Z : Over (Spec (CommRingCat.of (Adeles F)))) [IsAffine Z.left]
      (p : Z.left ⟶ Spec (CommRingCat.of (FiniteCompletion F v))),
      Z.hom = p ≫ Spec.map (CommRingCat.ofHom (finiteProjection F v)) →
      ∀ a b : Z ⟶ U, a ≫ y = b ≫ y := by
  let D := Γ(X.left, ⊤)
  let W := Γ(U.left, ⊤)
  let e : X.left ≅ Spec D := X.left.isoSpec
  let u : U.left ≅ Spec W := U.left.isoSpec
  let : Algebra (Adeles F) D := (Spec.preimage (e.inv ≫ X.hom)).hom.toAlgebra
  let : Algebra (Adeles F) W := (Spec.preimage (u.inv ≫ U.hom)).hom.toAlgebra
  have he : Spec.algebraMap (Adeles F) D = e.inv ≫ X.hom := Spec.map_preimage _
  have hu : Spec.algebraMap (Adeles F) W = u.inv ≫ U.hom := Spec.map_preimage _
  have hs : Smooth (Spec.algebraMap (Adeles F) D) := by rw [he]; infer_instance
  have : Algebra.Smooth (Adeles F) D := RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hs)
  have : GeometricallyConnected (Spec.algebraMap (Adeles F) D) := by
    rw [he]
    let := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @GeometricallyConnected.{u})
    exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyConnected _ _).mpr inferInstance
  let r : D →ₐ[Adeles F] W := { (Spec.preimage (u.inv ≫ x.left ≫ e.hom)).hom with
    commutes' := fun d => DFunLike.congr_fun (pull_eq e he u hu x) d }
  obtain ⟨y, hy⟩ := exists_partial_retraction D r
  refine ⟨Over.homMk _ (push_eq e he u hu y), ?_⟩
  filter_upwards [hy] with v hv
  intro Z _ p hp a b
  let z := Z.left.isoSpec
  let k := Spec.preimage (z.inv ≫ p)
  let f (t : Z ⟶ U) := Spec.preimage (z.inv ≫ t.left ≫ u.hom)
  have hf (t : Z ⟶ U) :
      (f t).hom.comp (algebraMap (Adeles F) W) = k.hom.comp (finiteProjection F v) := by
    have h : CommRingCat.ofHom (algebraMap (Adeles F) W) ≫ f t =
        CommRingCat.ofHom (finiteProjection F v) ≫ k := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
      change (z.inv ≫ t.left ≫ u.hom) ≫ Spec.algebraMap (Adeles F) W = _
      rw [hu, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, Over.w, hp, Category.assoc]
    exact congrArg CommRingCat.Hom.hom h
  have h : CommRingCat.ofHom y.toRingHom ≫ f a = CommRingCat.ofHom y.toRingHom ≫ f b :=
    congrArg CommRingCat.ofHom (hv _ k.hom (f a).hom (f b).hom (hf a) (hf b))
  have h' := congrArg Spec.map h
  rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage] at h'
  apply Over.OverMorphism.ext
  apply (cancel_epi z.inv).mp
  simpa only [Over.comp_left, Over.homMk_left, Category.assoc] using
    congrArg (fun t => t ≫ e.inv) h'

end Langlands.Stabilization.TwistedElliptic.Adelic
