import Langlands.Stabilization.TwistedElliptic.AdelicCohomology
import Langlands.Global.AdelicIdempotentPatching
import Langlands.Global.NumberFieldAdeleTensorComparison

/-! # The Picard group of the geometric adeles -/

noncomputable section

open scoped TensorProduct NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.GeomAdeles

open Global

universe u

variable {F : Type u} [Field F] [NumberField F]

/-- Simultaneously realize finitely many geometric adeles over a single number field. -/
private theorem finite_stage {I : Type u} [Fintype I] (a : I → GeomAdeles F) :
    ∃ (E : IntermediateField F (AlgebraicClosure F)) (_ : FiniteDimensional F E)
      (b : I → E ⊗[F] 𝔸[F]),
      ∀ i, Algebra.TensorProduct.map E.val (AlgHom.id F 𝔸[F]) (b i) = a i := by
  classical
  choose s hs using fun i => (a i).exists_finset
  let S := Finset.univ.biUnion fun i => (s i).image Prod.fst
  let E := IntermediateField.adjoin F (S : Set (AlgebraicClosure F))
  have h (i : I) (p : ↥(s i)) : p.val.1 ∈ E :=
    IntermediateField.subset_adjoin F _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ p.property⟩)
  refine ⟨E, inferInstance, fun i => ∑ p : ↥(s i), (⟨p.val.1, h i p⟩ : E) ⊗ₜ[F] p.val.2, ?_⟩
  intro i
  rw [map_sum, hs i]
  exact Finset.sum_coe_sort (s i) (fun p => p.1 ⊗ₜ[F] p.2)

/-- Orthogonal idempotents select a unit from a partition of unity. -/
private theorem patch {I : Type u} [Fintype I] (a : I → GeomAdeles F) (ha : ∑ i, a i = 1) :
    ∃ e : I → GeomAdeles F, (∀ i, e i * e i = e i) ∧
      (∀ i j, i ≠ j → e i * e j = 0) ∧ IsUnit (∑ i, e i * a i) := by
  classical
  obtain ⟨E, hE, b, hb⟩ := finite_stage a
  let := NumberField.of_module_finite F E
  let ιE := Algebra.TensorProduct.map E.val (AlgHom.id F 𝔸[F])
  have hinj : Function.Injective ιE :=
    TensorProduct.map_injective_of_flat_flat E.val.toLinearMap (LinearMap.id : 𝔸[F] →ₗ[F] 𝔸[F])
      E.val.injective Function.injective_id
  have hb1 : ∑ i, b i = 1 := by
    apply hinj
    rw [map_sum, map_one]
    exact (Finset.sum_congr rfl fun i _ => hb i).trans ha
  let φ := numberFieldAdeleTensorEquiv F E
  have hspan : Ideal.span (Set.range fun i => φ (b i)) = ⊤ := by
    apply (Ideal.eq_top_iff_one _).mpr
    rw [← map_one φ, ← hb1, map_sum]
    exact Ideal.sum_mem _ fun i _ => Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨e, -, he, ho, hu⟩ := exists_adele_idempotent_patch _ hspan
  let g := ιE.toRingHom.comp φ.symm.toRingHom
  have hg (i : I) : g (φ (b i)) = a i := by
    change ιE (φ.symm (φ (b i))) = _
    rw [φ.symm_apply_apply]
    exact hb i
  refine ⟨fun i => g (e i), fun i => by rw [← map_mul, he],
    fun i j hij => by rw [← map_mul, ho i j hij, map_zero], ?_⟩
  simpa only [map_sum, map_mul, hg] using hu.map g

/-- The idempotent patching argument of `Elliptic.GeometricAdeles.pic`,
with arbitrary universe and the algebraic closure on the left. -/
theorem pic (F : Type u) [Field F] [NumberField F] :
    Subsingleton (CommRing.Pic (GeomAdeles F)) := by
  classical
  apply CommRing.Pic.subsingleton_iff.mpr
  intro M _ _ hM
  obtain ⟨S, hS⟩ := ((Module.Invertible.linearEquiv (GeomAdeles F) M).symm 1).exists_finset
  replace hS : 1 = ∑ i ∈ S, i.1 i.2 := by
    simpa [LinearEquiv.symm_apply_eq, Module.Invertible.linearEquiv] using hS
  let f := fun i : ↥S => i.val.1
  let x := fun i : ↥S => i.val.2
  obtain ⟨e, he, ho, hu⟩ := patch (fun i : ↥S => f i (x i))
    ((Finset.sum_coe_sort S (fun i => i.1 i.2)).trans hS.symm)
  let l := ∑ i, e i • f i
  have hl : l (∑ i, e i • x i) = ∑ i, e i * f i (x i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [l, LinearMap.sum_apply, LinearMap.smul_apply, map_smul, smul_eq_mul,
      Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_eq_single i]
    · rw [he]
    · intro j _ hji
      rw [ho i j hji.symm, zero_mul]
    · simp
  exact Module.Free.of_equiv <| .symm <| .ofBijective l
    (Module.Invertible.bijective_of_surjective <| LinearMap.range_eq_top.mp <|
      Ideal.eq_top_of_isUnit_mem _ ⟨_, hl⟩ hu)

end Langlands.Stabilization.TwistedElliptic.GeomAdeles
