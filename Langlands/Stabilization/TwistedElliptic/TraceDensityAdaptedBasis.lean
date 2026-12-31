import Langlands.Stabilization.TwistedElliptic.TraceDensityKernelBlock
import Langlands.Stabilization.TwistedElliptic.ProjectionChartSlice

/-! # Adapted tangent bases for a subspace and its full preimage -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

section Splitting

variable {K U V W B H : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup B] [Module K B] [AddCommGroup H] [Module K H]

open LinearMap

/-- Put a fixed basis of the kernel first, then lift the given quotient parameters. -/
theorem exists_adaptedParameters (p : B →ₗ[K] H) (w : W →ₗ[K] B)
    (u : U →ₗ[K] B) (v : V →ₗ[K] H) (hp : Function.Surjective p)
    (hw : Function.Injective w) (hu : Function.Injective u) (hv : Function.Injective v)
    (hex : ker p = range w) (hpre : range u = (range v).comap p) :
    ∃ L : (W × V) ≃ₗ[K] U, (∀ a, u (L (a,0)) = w a) ∧ (∀ b, p (u (L (0,b))) = v b) := by
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective (range_eq_top.mpr hp)
  have hs' (z : H) : p (s z) = z := DFunLike.congr_fun hs z
  have hw' (z : W) : p (w z) = 0 := mem_ker.mp (hex.symm ▸ mem_range_self w z)
  let f := w.coprod (s.comp v)
  have hf (x : W × V) : p (f x) = v x.2 := by simp [f, hw', hs']
  have hm (x : W × V) : f x ∈ range u := by
    rw [hpre, Submodule.mem_comap, hf]
    exact mem_range_self v _
  let g := f.codRestrict (range u) hm
  have hg : Function.Bijective g := by
    constructor
    · intro x y h
      have hxy : f x = f y := congrArg Subtype.val h
      have e := congrArg p hxy
      rw [hf, hf] at e
      have he := hv e
      refine Prod.ext (hw ?_) he
      simpa only [f, coprod_apply, comp_apply, he, add_left_inj] using hxy
    · rintro ⟨b,hb⟩
      rw [hpre, Submodule.mem_comap] at hb
      obtain ⟨a,ha⟩ := hb
      have hba : b - s (v a) ∈ range w := by
        rw [← hex, mem_ker, map_sub, hs', ha, sub_self]
      obtain ⟨z,hz⟩ := hba
      exact ⟨(z,a), Subtype.ext (eq_sub_iff_add_eq.mp hz)⟩
  let e := LinearEquiv.ofInjective u hu
  let L := (LinearEquiv.ofBijective g hg).trans e.symm
  have he (x : W × V) : u (L x) = f x := congrArg Subtype.val (e.apply_symm_apply (g x))
  refine ⟨L, fun a => ?_, fun b => ?_⟩
  · simp [he, f]
  · rw [he, hf]

end Splitting

section Comparison

variable {R B H : Type*} [CommRing R] [AddCommGroup B] [Module R B]
  [AddCommGroup H] [Module R H] {k d : ℕ}

/-- If two ordered families agree on the kernel and are related by `Q` on the
quotient, their full comparison has an identity block and the same block `Q`. -/
theorem exists_kernelBlock (p : B →ₗ[R] H) (X Y : Fin (k+d) → B)
    (Q : Matrix (Fin d) (Fin d) R)
    (he : ∀ i : Fin k, X (finSumFinEquiv (Sum.inl i)) = Y (finSumFinEquiv (Sum.inl i)))
    (hw : ∀ z, p z = 0 → ∃ a : Fin k → R, ∑ i, a i • Y (finSumFinEquiv (Sum.inl i)) = z)
    (hq : ∀ j : Fin d, p (X (finSumFinEquiv (Sum.inr j))) =
      ∑ l, Q l j • p (Y (finSumFinEquiv (Sum.inr l)))) :
    ∃ A : Matrix (Fin k) (Fin d) R, ∀ i, X i = ∑ l, kernelBlock A Q l i • Y l := by
  have h (j : Fin d) := hw (X (finSumFinEquiv (Sum.inr j)) -
    ∑ l, Q l j • Y (finSumFinEquiv (Sum.inr l))) (by rw [map_sub, hq, map_sum]; simp)
  choose a ha using h
  refine ⟨Matrix.of fun i j => a j i, fun i => ?_⟩
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin k ⊕ Fin d ≃ Fin (k+d)).surjective i
  rw [← Equiv.sum_comp (finSumFinEquiv : Fin k ⊕ Fin d ≃ Fin (k+d)), Fintype.sum_sum_type]
  cases i with
  | inl i =>
    rw [he]
    simp [kernelBlock, Matrix.reindex_apply, Matrix.one_apply]
  | inr i =>
    simp only [kernelBlock, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
    exact (eq_sub_iff_add_eq.mp (ha i)).symm

end Comparison

end Langlands.Stabilization.TwistedElliptic.TraceDensity
