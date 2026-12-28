import Langlands.Stabilization.StandardModel.TorusRange
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Density of nonvanishing on connected matrix subgroups -/

noncomputable section
open scoped Classical Topology
namespace Langlands.Stabilization.StandardModel.PolynomialDensity

open Endoscopy.Parameter Coefficient LaurentImage MvPolynomial Filter

variable {X : Type}

def Separated (f : X → X → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (a b : I → X → ℂ), ∀ x y, f x y = ∑ i, a i x * b i y

theorem Separated.add {f g : X → X → ℂ} (hf : Separated f) (hg : Separated g) :
    Separated (fun x y => f x y + g x y) := by
  obtain ⟨I,hI,a,b,he⟩ := hf
  obtain ⟨J,hJ,c,d,he'⟩ := hg
  refine ⟨I ⊕ J,inferInstance,Sum.elim a c,Sum.elim b d,?_⟩
  intro x y
  simp [Fintype.sum_sum_type,he,he']

theorem Separated.mul {f g : X → X → ℂ} (hf : Separated f) (hg : Separated g) :
    Separated (fun x y => f x y * g x y) := by
  obtain ⟨I,hI,a,b,he⟩ := hf
  obtain ⟨J,hJ,c,d,he'⟩ := hg
  refine ⟨I × J,inferInstance,fun u x => a u.1 x * c u.2 x,fun u y => b u.1 y * d u.2 y,?_⟩
  intro x y
  simp only [he,he',Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem uniform [One X] [TopologicalSpace X] (W : Submodule ℂ (X → ℂ))
    [Module.Finite ℂ W] :
    ∀ᶠ y in 𝓝 (1 : X), ∀ f ∈ W, (∀ᶠ z in 𝓝 (1 : X), f z = 0) → f y = 0 := by
  let K : Submodule ℂ W :=
    { carrier := {f | ∀ᶠ z in 𝓝 (1 : X), f.val z = 0}
      zero_mem' := Eventually.of_forall fun _ => rfl
      add_mem' := by
        intro f g hf hg
        exact (Eventually.and hf hg).mono fun z h => by
          change f.val z + g.val z = 0
          rw [h.1,h.2,add_zero]
      smul_mem' := by
        intro c f hf
        exact Eventually.mono hf fun z h => by
          change c * f.val z = 0
          rw [h,mul_zero] }
  obtain ⟨k,b,hb⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian K)
  have he : ∀ᶠ y in 𝓝 (1 : X), ∀ i, (b i).val y = 0 :=
    eventually_all.mpr fun i => (show b i ∈ K by rw [← hb]; exact Submodule.subset_span ⟨i,rfl⟩)
  filter_upwards [he] with y hy
  let L : W →ₗ[ℂ] ℂ := (LinearMap.proj y).comp W.subtype
  have hL : K ≤ LinearMap.ker L := by
    rw [← hb,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact hy i
  intro f hf h
  exact hL (show (⟨f,hf⟩ : W) ∈ K from h)

theorem dense [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [PreconnectedSpace X]
    (f : X → ℂ) (hf : Separated (fun x y => f (x*y))) (hn : ∃ x, f x ≠ 0) :
    Dense {x | f x ≠ 0} := by
  obtain ⟨I,hI,a,b,h⟩ := hf
  let W := Submodule.span ℂ (Set.range b)
  let _ : Module.Finite ℂ W := Module.Finite.span_of_finite _ (Set.finite_range b)
  have hm (x) : (fun z => f (x*z)) ∈ W := by
    have he : (fun z => f (x*z)) = ∑ i, a i x • b i := by
      funext z
      simpa [Finset.sum_apply] using h x z
    rw [he]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  let U := interior {x | f x = 0}
  have hc : IsClosed U := by
    apply isClosed_of_closure_subset
    intro x hx
    let S := {u | ∀ g ∈ W, (∀ᶠ z in 𝓝 (1 : X), g z = 0) → g u = 0}
    have hu : interior S ∈ 𝓝 (1 : X) := interior_mem_nhds.mpr (uniform W)
    have hv : ∀ᶠ y in 𝓝 x, y⁻¹*x ∈ interior S := by
      have ht : Tendsto (fun y => y⁻¹*x) (𝓝 x) (𝓝 1) := by
        have h : Continuous fun y : X => y⁻¹*x := continuous_inv.mul continuous_const
        simpa using h.tendsto x
      exact ht.eventually hu
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp hx _ hv
    have hy0 : ∀ᶠ z in 𝓝 (1 : X), f (y*z) = 0 := by
      have ht : Tendsto (fun z => y*z) (𝓝 1) (𝓝 y) := by
        have h : Continuous fun z : X => y*z := continuous_const.mul continuous_id
        simpa using h.tendsto 1
      exact ht.eventually (mem_interior_iff_mem_nhds.mp hy')
    have hy1 : ∀ᶠ z in 𝓝 (y⁻¹*x), ∀ g ∈ W, (∀ᶠ t in 𝓝 (1 : X), g t = 0) → g z = 0 :=
      mem_interior_iff_mem_nhds.mp hy
    apply mem_interior_iff_mem_nhds.mpr
    have ht := (continuous_const.mul continuous_id : Continuous fun z : X => y⁻¹*z).tendsto x
    exact (ht.eventually hy1).mono fun z hz => by
      simpa using hz _ (hm y) hy0
  have hempty : U = ∅ := (preconnectedSpace_iff_clopen.mp inferInstance U ⟨hc,isOpen_interior⟩).resolve_right
    (by
      obtain ⟨x,hx⟩ := hn
      intro he
      have h : x ∈ U := by rw [he]; trivial
      exact hx (show x ∈ {z | f z = 0} from interior_subset h))
  rw [dense_iff_inter_open]
  intro V ho hv
  by_contra h'
  have hsub : V ⊆ U := interior_maximal (fun x hx => by
    change f x = 0
    exact Classical.byContradiction fun h => h' ⟨x,hx,h⟩) ho
  exact hv.ne_empty (Set.eq_empty_of_subset_empty (hempty ▸ hsub))

variable {n : ℕ} (G : Subgroup (ComplexGL n))

theorem separated (p : Equations n) :
    Separated (fun x y : G => eval (matrixCoords (x.val * y.val)) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨Unit,inferInstance,fun _ _ => c,fun _ _ => 1,fun _ _ => by simp⟩
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p u hp =>
    simp only [map_mul,eval_X]
    apply hp.mul
    rcases u with ⟨_|_,i,j⟩
    · refine ⟨Fin n,inferInstance,fun k x => x.val⁻¹.val k j,fun k y => y.val⁻¹.val i k,
        fun x y => ?_⟩
      simp [matrixCoords,Matrix.mul_apply,mul_comm]
    · exact ⟨Fin n,inferInstance,fun k x => x.val.val i k,fun k y => y.val.val k j,
        fun x y => by simp [matrixCoords,Matrix.mul_apply]⟩

theorem dense_eval [PreconnectedSpace G] (p : Equations n)
    (hn : ∃ x : G, eval (matrixCoords x.val) p ≠ 0) :
    Dense {x : G | eval (matrixCoords x.val) p ≠ 0} :=
  dense _ (separated G p) hn

end Langlands.Stabilization.StandardModel.PolynomialDensity
