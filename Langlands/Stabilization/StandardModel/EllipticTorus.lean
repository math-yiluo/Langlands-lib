import Langlands.Stabilization.StandardModel.TorsionContainment

/-! Only finitely many elliptic elements occur on a fixed torus. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.EllipticTorus

open Endoscopy.Parameter Coefficient TangentExp LaurentImage SigmaRecursion

variable {n : ℕ} {G T : Subgroup (ComplexGL n)}

theorem weyl : EllipticLift.FullWeyl := fun _ h => MaximalTorus.exists_weyl h

private theorem transfer {I : Type} [Fintype I] (A : I → Mat n) (hA : ∑ i, A i = 1)
    (M N X : Mat n) (a b : I → ℂ)
    (hl : ∀ i, A i * M = a i • A i) (hr : ∀ i, M * A i = a i • A i)
    (hl' : ∀ i, A i * N = b i • A i) (hr' : ∀ i, N * A i = b i • A i)
    (h : ∀ i j, a i = a j → b i = b j) (he : X*M = M*X) : X*N = N*X := by
  have block (i j : I) : A i * (X*N) * A j = A i * (N*X) * A j := by
    have hz : a j • (A i * X * A j) = a i • (A i * X * A j) := by
      calc
        _ = A i * (X*M) * A j := by
          simp only [mul_assoc,hr,mul_smul_comm]
        _ = A i * (M*X) * A j := by rw [he]
        _ = _ := by rw [← mul_assoc,hl,smul_mul_assoc,smul_mul_assoc]
    have hv : b j • (A i * X * A j) = b i • (A i * X * A j) := by
      rcases smul_eq_zero.mp ((sub_smul _ _ _).trans (sub_eq_zero.mpr hz)) with e | e
      · rw [h j i (sub_eq_zero.mp e)]
      · rw [e,smul_zero,smul_zero]
    calc
      _ = b j • (A i * X * A j) := by
        simp only [mul_assoc,hr',mul_smul_comm]
      _ = b i • (A i * X * A j) := hv
      _ = _ := by rw [← mul_assoc,hl',smul_mul_assoc,smul_mul_assoc]
  calc
    _ = (∑ i, A i) * (X*N) * (∑ i, A i) := by rw [hA,one_mul,mul_one]
    _ = (∑ i, A i) * (N*X) * (∑ i, A i) := by
      simp only [Finset.sum_mul,Finset.mul_sum,block]
    _ = _ := by rw [hA,one_mul,mul_one]

theorem patterns (c : TorusChart T) :
    ∃ (I : Type) (_ : Finite I) (key : Points c.rank → I),
      ∀ z w, key z = key w →
      Subgroup.centralizer {(c.coord z).val} ≤ Subgroup.centralizer {(c.coord w).val} := by
  obtain ⟨s,B,he,hl,ho⟩ := ProjectionDeterminants.projections c
  let A (i : s) := B i.val
  let χ (z : Points c.rank) (i : s) := torusCharacter i.val z
  have ha : ∑ i, A i = 1 := by simpa [A,torusCharacter] using (he 1).symm
  have hr (z) (i : s) : (c.coord z).val.val * A i = χ z i • A i := by
    rw [he,Finset.sum_mul,Finset.sum_eq_single i]
    · simp [A,χ,ho]
    · intro j _ hj
      simp [A,ho,Ne.symm hj]
    · simp
  let key (z) : s → s → Prop := fun i j => χ z i = χ z j
  refine ⟨_,inferInstance,key,fun z w hk x hx => ?_⟩
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  apply Units.ext
  refine transfer A ha _ _ _ (χ z) (χ w) (hl z) (hr z) (hl w) (hr w) ?_
    (congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.mp hx))
  intro i j hij
  exact (congrFun (congrFun hk i) j).mp hij

theorem finite (ha : Algebraic G) (hc : neutral G = G) (P : BasedTorus G) :
    {t | t ∈ P.T ∧ Elliptic G t}.Finite := by
  let c := P.chart
  obtain ⟨I,hI,key,hkey⟩ := patterns c
  let f (z) := (c.coord z).val
  have hi : Function.Injective f := fun _ _ h => c.coord.injective (Subtype.ext h)
  let E := {z | Elliptic G (f z)}
  have hf : E.Finite := by
    apply Set.Finite.of_finite_fibers key (Set.toFinite _)
    rintro _ ⟨z,hz,rfl⟩
    let C := cent G (f z)
    let Z := EllipticLift.Z C
    have : Finite (Subgroup.center (neutral C)) := hz.2
    have : Finite Z := EllipticLift.finite_Z weyl (EllipticLift.algebraic_cent ha hc (f z))
    refine ((Set.toFinite (Z : Set _)).preimage hi.injOn).subset ?_
    rintro w ⟨_,hw⟩
    have he : key w = key z := hw
    have hw' := (c.coord w).property
    have hwc : f w ∈ C := ⟨P.le hw', Subgroup.mem_centralizer_singleton_iff.mpr
      (WeylCoordinates.commutes c hw' (c.coord z).property)⟩
    refine ⟨hwc,Subgroup.mem_centralizer_iff.mpr ?_⟩
    intro x hx
    exact Subgroup.mem_centralizer_singleton_iff.mp (hkey z w he.symm hx.2)
  refine (hf.image f).subset ?_
  rintro t ⟨ht,he⟩
  obtain ⟨z,hz⟩ := c.coord.surjective ⟨t,ht⟩
  have e : f z = t := congrArg Subtype.val hz
  exact ⟨z,show Elliptic G (f z) by rwa [e],e⟩

end Langlands.Stabilization.StandardModel.EllipticTorus
