import Langlands.Stabilization.StandardModel.TensorTests
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RingTheory.RootsOfUnity.Basic

/-! # Countably many tests for a torsion-free eigenvalue group -/

noncomputable section
open scoped Classical Matrix Pointwise
namespace Langlands.Stabilization.StandardModel.EigenvalueGroup

open Endoscopy.Parameter MvPolynomial TensorTests MatrixInterpolation

variable {n : ℕ} (x : ComplexGL n)

def eigenvalues : Set ℂˣ := {a | Module.End.HasEigenvalue x.val.toLin' a.val}

def generated := Subgroup.closure (eigenvalues x)

theorem fg : (generated x).FG := by
  apply (Subgroup.fg_iff _).mpr
  refine ⟨eigenvalues x,rfl,?_⟩
  have hs := (Module.End.finite_spectrum (K := ℂ) x.val.toLin').preimage
    (f := fun a : ℂˣ => a.val) Units.val_injective.injOn
  exact hs.subset fun _ ha => Module.End.hasEigenvalue_iff_mem_spectrum.mp ha

private theorem inverse {a : ℂ} (ha : Module.End.HasEigenvalue x.val.toLin' a) :
    a ≠ 0 ∧ Module.End.HasEigenvalue x⁻¹.val.toLin' a⁻¹ := by
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  have he : x.val *ᵥ v = a • v := hv.apply_eq_smul
  have h : v = a • (x⁻¹.val *ᵥ v) := by
    rw [← Matrix.mulVec_smul, ← he, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  have hn : a ≠ 0 := by
    intro e
    exact hv.2 (by simpa [e] using h)
  refine ⟨hn, Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_,hv.2⟩⟩
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  exact (inv_smul_eq_iff₀ hn).mpr h |>.symm

theorem covered : Covered (generated x) x := by
  intro a ha
  let u := Units.mk0 a (inverse x ha).1
  exact ⟨⟨u,Subgroup.subset_closure (show u ∈ eigenvalues x from ha)⟩,rfl⟩

theorem covered_inv : Covered (generated x) x⁻¹ := by
  intro a ha
  have he := (inverse x⁻¹ ha).2
  rw [inv_inv] at he
  obtain ⟨u,hu⟩ := covered x _ he
  exact ⟨u⁻¹,by rw [Subgroup.coe_inv, Units.val_inv_eq_inv_val, hu, inv_inv]⟩

private theorem word {z : ℂˣ} (hz : z ∈ generated x) :
    ∃ r : ℕ, ∃ b : Fin r → Bool, eval (matrixCoords x) (test n b z.val) = 0 := by
  change z ∈ (Subgroup.closure (eigenvalues x)).toSubmonoid at hz
  rw [Subgroup.closure_toSubmonoid] at hz
  obtain ⟨l,hl,he⟩ := Submonoid.exists_list_of_mem_closure hz
  let u (i : Fin l.length) : ℂˣ := l[i.val]
  have hu (i : Fin l.length) :
      ∃ b : Bool, Module.End.HasEigenvalue (if b then x else x⁻¹).val.toLin' (u i).val := by
    rcases hl (u i) (List.getElem_mem _) with h | h
    · exact ⟨true,h⟩
    · change (u i)⁻¹ ∈ eigenvalues x at h
      have e := (inverse x (a := (u i)⁻¹.val) h).2
      rw [Units.val_inv_eq_inv_val, inv_inv] at e
      exact ⟨false,e⟩
  choose b hb using hu
  have hp : z.val = ∏ i, (u i).val := by
    change Units.coeHom ℂ z = ∏ i, Units.coeHom ℂ (u i)
    rw [← map_prod, show (∏ i, u i) = z from (Fin.prod_univ_getElem l).trans he]
  exact ⟨l.length,b,by rw [hp]; exact vanishing x b _ hb⟩

abbrev Tests := Σ r : ℕ, (Fin r → Bool) × (Σ k : ℕ, {z : rootsOfUnity (k+1) ℂ // z.val ≠ 1})

def equation (n : ℕ) (i : Tests) : MvPolynomial (Bool × Fin n × Fin n) ℂ :=
  test n i.2.1 i.2.2.2.val.val.val

theorem nonzero (n : ℕ) (i : Tests) :
    eval (matrixCoords (1 : ComplexGL n)) (equation n i) ≠ 0 :=
  nonvanishing n i.2.1 (fun h => i.2.2.2.property (Units.ext h))

theorem free (h : ∀ i, eval (matrixCoords x) (equation n i) ≠ 0) :
    ∀ z ∈ generated x, IsOfFinOrder z → z = 1 := by
  intro z hz ht
  by_contra hn
  obtain ⟨r,b,hb⟩ := word x hz
  obtain ⟨k,hk,he⟩ := ht.exists_pow_eq_one
  cases k with
  | zero => exact (lt_irrefl _ hk).elim
  | succ k => exact h ⟨r,b,k,⟨z,he⟩,hn⟩ hb

end Langlands.Stabilization.StandardModel.EigenvalueGroup
