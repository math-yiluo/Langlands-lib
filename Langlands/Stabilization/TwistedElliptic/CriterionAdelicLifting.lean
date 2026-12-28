import Langlands.Stabilization.TwistedElliptic.CriterionSmoothModel
import Langlands.Global.CompletionIntegersSmoothPointLifting
import Langlands.Global.CompletionResidueBounds

/-! # Local solubility for smooth affine schemes over the adeles -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped TensorProduct

universe u

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open Langlands.Global

set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F]

/-- The coefficients of a finite type ring of adeles are simultaneously integral
at almost every finite place. -/
theorem eventually_integral {T : Type u} [CommRing T] [Algebra.FiniteType ℤ T]
    (i : T →+* Adeles F) :
    ∀ᶠ v : FinitePlace F in cofinite, ∀ t, finiteProjection F v (i t) ∈ v.adicCompletionIntegers F := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℤ) (A := T)
  have h : ∀ᶠ v : FinitePlace F in cofinite, ∀ t ∈ s,
      finiteProjection F v (i t) ∈ v.adicCompletionIntegers F := by
    exact (eventually_all_finite s.finite_toSet).mpr fun t _ => (i t).2.2
  filter_upwards [h] with v hv
  intro t
  have ht : t ∈ Algebra.adjoin ℤ (s : Set T) := by rw [hs]; exact Algebra.mem_top
  induction ht using Algebra.adjoin_induction with
  | mem x hx => exact hv x hx
  | algebraMap z => simp
  | add x y _ _ hx hy => rw [map_add, map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul, map_mul]; exact mul_mem hx hy

variable {R T B : Type u} [CommRing R] [CommRing T] [CommRing B] [Algebra R B] [Algebra R T]

/-- Apply uniform lifting over the integer rings away from the finitely many bad
places and places of small residue cardinality. -/
theorem eventually_lift [Algebra.FiniteType ℤ T] (i : T →+* Adeles F) (C : ℝ)
    (hC : ∀ (V : Type u) [CommRing V] [HenselianLocalRing V]
        (K : Type u) [Field K] [Finite K] [Algebra V K],
        Function.Surjective (algebraMap V K) → C ^ 2 < (Nat.card K : ℝ) →
        ∀ p : T →+* V, ∃ q : B →+* V, q.comp (algebraMap R B) = p.comp (algebraMap R T)) :
    ∀ᶠ v : FinitePlace F in cofinite, ∃ q : B →+* FiniteCompletion F v,
      q.comp (algebraMap R B) = ((finiteProjection F v).comp i).comp (algebraMap R T) ∧
      ∀ b, q b ∈ v.adicCompletionIntegers F := by
  have h : ∀ᶠ v : FinitePlace F in cofinite,
      C ^ 2 < (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers F)) : ℝ) := by
    apply eventually_cofinite.mpr
    exact (finitePlaceCompletion_finite_small_residue F (C ^ 2)).subset fun _ hv => le_of_not_gt hv
  filter_upwards [eventually_integral i, h] with v hv hc
  let V := v.adicCompletionIntegers F
  let : HenselianLocalRing V := adicCompletionIntegers_henselian (NumberField.RingOfIntegers F) F v
  let : Finite (IsLocalRing.ResidueField V) := CompletionResidue.finite_adicResidueField F v
  let p := ((finiteProjection F v).comp i).codRestrict V hv
  obtain ⟨q, hq⟩ := hC V (IsLocalRing.ResidueField V) IsLocalRing.residue_surjective hc p
  refine ⟨V.subtype.comp q, ?_, fun b => (q b).2⟩
  rw [RingHom.comp_assoc, hq]
  rfl

/-- A ring map from the model with integral values almost everywhere. -/
def of_integral_family (f : ∀ v, B →+* InfiniteCompletion F v)
    (g : ∀ v, B →+* FiniteCompletion F v)
    (h : ∀ᶠ v in cofinite, ∀ b, g v b ∈ v.adicCompletionIntegers F) : B →+* Adeles F where
  toFun b := ⟨fun v => f v b, ⟨fun v => g v b, h.mono fun _ hv => hv b⟩⟩
  map_one' := Prod.ext (funext fun v => map_one (f v))
    (IsDedekindDomain.FiniteAdeleRing.ext F fun v => map_one (g v))
  map_mul' x y := Prod.ext (funext fun v => map_mul (f v) x y)
    (IsDedekindDomain.FiniteAdeleRing.ext F fun v => map_mul (g v) x y)
  map_zero' := Prod.ext (funext fun v => map_zero (f v))
    (IsDedekindDomain.FiniteAdeleRing.ext F fun v => map_zero (g v))
  map_add' x y := Prod.ext (funext fun v => map_add (f v) x y)
    (IsDedekindDomain.FiniteAdeleRing.ext F fun v => map_add (g v) x y)

/-- Choose integral maps wherever possible, filling in the remaining places with
arbitrary local solutions. -/
theorem assemble [Algebra R (Adeles F)]
    (hi : ∀ v, ∃ q : B →+* InfiniteCompletion F v,
      q.comp (algebraMap R B) = (infiniteProjection F v).comp (algebraMap R (Adeles F)))
    (hf : ∀ v, ∃ q : B →+* FiniteCompletion F v,
      q.comp (algebraMap R B) = (finiteProjection F v).comp (algebraMap R (Adeles F)))
    (hg : ∀ᶠ v in cofinite, ∃ q : B →+* FiniteCompletion F v,
      q.comp (algebraMap R B) = (finiteProjection F v).comp (algebraMap R (Adeles F)) ∧
      ∀ b, q b ∈ v.adicCompletionIntegers F) : Nonempty (B →ₐ[R] Adeles F) := by
  choose f hfi using hi
  obtain ⟨s, hs, hgood⟩ := eventually_iff_exists_mem.mp hg
  have hl (v : FinitePlace F) : ∃ q : B →+* FiniteCompletion F v,
      q.comp (algebraMap R B) = (finiteProjection F v).comp (algebraMap R (Adeles F)) ∧
      (v ∈ s → ∀ b, q b ∈ v.adicCompletionIntegers F) := by
    by_cases h : v ∈ s
    · obtain ⟨q, hq, he⟩ := hgood v h
      exact ⟨q, hq, fun _ => he⟩
    · obtain ⟨q, hq⟩ := hf v
      exact ⟨q, hq, fun h' => (h h').elim⟩
  choose g hgf hge using hl
  have hu : ∀ᶠ v in cofinite, ∀ b, g v b ∈ v.adicCompletionIntegers F :=
    (eventually_mem_set.mpr hs).mono hge
  refine ⟨{ of_integral_family f g hu with commutes' := fun r => ?_ }⟩
  exact Prod.ext (funext fun v => DFunLike.congr_fun (hfi v) r)
    (IsDedekindDomain.FiniteAdeleRing.ext F fun v => DFunLike.congr_fun (hgf v) r)

/-- A local point restricts to the coordinate ring of the model. -/
theorem restrict_local {A D L : Type u} [CommRing A] [CommRing D] [CommRing L]
    [Algebra R A] [Algebra A D] (e : D ≃ₐ[A] A ⊗[R] B) (p : A →+* L)
    (h : ∃ q : D →+* L, q.comp (algebraMap A D) = p) :
    ∃ q : B →+* L, q.comp (algebraMap R B) = p.comp (algebraMap R A) := by
  obtain ⟨q, rfl⟩ := h
  let g : B →ₐ[R] A ⊗[R] B := Algebra.TensorProduct.includeRight
  refine ⟨(q.comp e.symm.toAlgHom.toRingHom).comp g.toRingHom, ?_⟩
  ext r
  change q (e.symm (g (algebraMap R B r))) = q (algebraMap A D (algebraMap R A r))
  rw [g.commutes, IsScalarTower.algebraMap_apply R A (A ⊗[R] B), e.symm.commutes]

/-- Local solubility of a smooth affine family over the adeles with geometrically
connected fibres gives an adelic section on coordinate rings. -/
theorem exists_retraction (D : Type u) [CommRing D] [Algebra (Adeles F) D]
    [Algebra.Smooth (Adeles F) D] [GeometricallyConnected (Spec.algebraMap (Adeles F) D)]
    (hi : ∀ v, ∃ q : D →+* InfiniteCompletion F v,
      q.comp (algebraMap (Adeles F) D) = infiniteProjection F v)
    (hf : ∀ v, ∃ q : D →+* FiniteCompletion F v,
      q.comp (algebraMap (Adeles F) D) = finiteProjection F v) :
    Nonempty (D →ₐ[Adeles F] Adeles F) := by
  obtain ⟨R, T, B, _, _, hT, ⟨e⟩, C, hC⟩ := exists_smooth_model (Adeles F) D
  have hg := eventually_lift (algebraMap T (Adeles F)) C hC
  obtain ⟨q⟩ := assemble (fun v => restrict_local e _ (hi v)) (fun v => restrict_local e _ (hf v)) hg
  exact ⟨(Algebra.TensorProduct.lift (AlgHom.id (Adeles F) (Adeles F)) q
    (fun _ _ => Commute.all _ _)).comp e.toAlgHom⟩

/-- Solubility over all completions, using the actual projections of the adeles. -/
def LocallySoluble {F : Type u} [Field F] [NumberField F] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (Adeles F))) : Prop :=
  (∀ v, ∃ q : Spec (CommRingCat.of (InfiniteCompletion F v)) ⟶ X,
    q ≫ f = Spec.map (CommRingCat.ofHom (infiniteProjection F v))) ∧
  (∀ v, ∃ q : Spec (CommRingCat.of (FiniteCompletion F v)) ⟶ X,
    q ≫ f = Spec.map (CommRingCat.ofHom (finiteProjection F v)))

private theorem point_restrict {A D L : Type u} [CommRing A] [CommRing D] [CommRing L]
    [Algebra A D] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))
    (e : X ≅ Spec (CommRingCat.of D)) (he : Spec.algebraMap A D = e.inv ≫ f)
    (p : A →+* L) (h : ∃ q : Spec (CommRingCat.of L) ⟶ X, q ≫ f = Spec.map (CommRingCat.ofHom p)) :
    ∃ q : D →+* L, q.comp (algebraMap A D) = p := by
  obtain ⟨q, hq⟩ := h
  have hh : CommRingCat.ofHom (algebraMap A D) ≫ Spec.preimage (q ≫ e.hom) =
      CommRingCat.ofHom p := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage]
    change (q ≫ e.hom) ≫ Spec.algebraMap A D = _
    rw [he, Category.assoc, Iso.hom_inv_id_assoc, hq]
  exact ⟨_, congrArg CommRingCat.Hom.hom hh⟩

/-- A smooth affine scheme over the adeles with geometrically connected fibres
has a section if it is soluble over each completion. -/
theorem LocallySoluble.exists_section {X : Scheme.{u}} [IsAffine X]
    {f : X ⟶ Spec (CommRingCat.of (Adeles F))} [Smooth f] [GeometricallyConnected f]
    (h : LocallySoluble f) : ∃ s, s ≫ f = 𝟙 _ := by
  let D := Γ(X, ⊤)
  let e : X ≅ Spec D := X.isoSpec
  let : Algebra (Adeles F) D := (Spec.preimage (e.inv ≫ f)).hom.toAlgebra
  have he : Spec.algebraMap (Adeles F) D = e.inv ≫ f := Spec.map_preimage _
  have hs : Smooth (Spec.algebraMap (Adeles F) D) := by rw [he]; infer_instance
  have : Algebra.Smooth (Adeles F) D := RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hs)
  have : GeometricallyConnected (Spec.algebraMap (Adeles F) D) := by
    rw [he]
    let := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @GeometricallyConnected.{u})
    exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyConnected _ _).mpr inferInstance
  obtain ⟨q⟩ := exists_retraction D (fun v => point_restrict f e he _ (h.1 v))
    (fun v => point_restrict f e he _ (h.2 v))
  refine ⟨Spec.map (CommRingCat.ofHom q.toRingHom) ≫ e.inv, ?_⟩
  have hq : CommRingCat.ofHom (algebraMap (Adeles F) D) ≫ CommRingCat.ofHom q.toRingHom =
      𝟙 (CommRingCat.of (Adeles F)) := by
    ext x
    exact q.commutes x
  rw [Category.assoc, ← he]
  unfold Spec.algebraMap
  rw [← Spec.map_comp, hq, Spec.map_id]

end Langlands.Stabilization.TwistedElliptic.Adelic
