module

public import StacksFrontier.Algebra.Module.Projective.Determinant.Basic.Invertible

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Induced maps of determinant lines and the determinant

A linear map between two modules of equal local rank induces a map of determinant lines, an
equivalence when the map is one, and an endomorphism of `M` therefore acts on the determinant
line by a unique scalar: its *determinant*.

## Main definitions

* `ProjectiveDeterminant.map`, `ProjectiveDeterminant.mapEquiv`: the induced map and equivalence
  of determinant lines.
* `ProjectiveDeterminant.det`: the scalar by which an endomorphism acts on the determinant line.

## Main results

* `ProjectiveDeterminant.det_comp`, `ProjectiveDeterminant.det_eq_linearMap_det_of_basis`:
  multiplicativity and agreement with the determinant of a matrix.
-/

namespace ProjectiveDeterminant

section

universe u v w

@[expose] public section

open scoped BigOperators

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

variable {N : Type w} [AddCommGroup N] [Module R N]

/-- An idempotent whose basic open set is the rank `n` locus is the rank `n` idempotent. -/
private theorem rankIdempotent_eq_of_rankLocus_eq [Module.Finite R M] [Module.Projective R M]
    {n : ℕ} {e : R} (he : IsIdempotentElem e)
    (h : rankLocus (R := R) M n = (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum R))) :
    rankIdempotent (R := R) (M := M) n = e :=
  ((Classical.choose_spec
    (PrimeSpectrum.existsUnique_idempotent_basicOpen_eq_of_isClopen
      (rankLocus_isClopen (R := R) (M := M) n))).2 e ⟨he, h⟩).symm

/-- Exterior algebra maps preserve determinant lines when source and target have the same
rank at every prime. -/
public theorem map_mem [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N]
    (h : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = Module.rankAtStalk N p)
    (f : M →ₗ[R] N) (x : module (R := R) (M := M)) :
    ExteriorAlgebra.map f (inclusion x) ∈ submodule (R := R) (M := N) := by
  have hId (n : ℕ) : rankIdempotent (R := R) (M := M) n =
      rankIdempotent (R := R) (M := N) n := by
    have hs : rankLocus (R := R) M n = rankLocus (R := R) N n := by
      ext p
      change Module.rankAtStalk M p = n ↔ Module.rankAtStalk N p = n
      rw [h p]
    exact rankIdempotent_eq_of_rankLocus_eq (rankIdempotent_spec (R := R) (M := N) n).1
      (hs.trans (rankIdempotent_spec (R := R) (M := N) n).2)
  have hp (n : ℕ) : (⋀[R]^n M).map (ExteriorAlgebra.map f).toLinearMap ≤
      ⋀[R]^n N := by
    rw [← ExteriorAlgebra.ιMulti_span_fixedDegree (R := R) (M := M) n,
      ← ExteriorAlgebra.ιMulti_span_fixedDegree (R := R) (M := N) n,
      Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨a, ⟨v, rfl⟩, rfl⟩
    exact ⟨f ∘ v, by simp⟩
  have hcomp (n : ℕ) :
      (component (R := R) (M := M) n).map (ExteriorAlgebra.map f).toLinearMap ≤
        component (R := R) (M := N) n := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hz
    apply Submodule.mem_map.mpr
    refine ⟨ExteriorAlgebra.map f a, hp n (Submodule.mem_map_of_mem ha), ?_⟩
    simp [hId n]
  have hsub : (submodule (R := R) (M := M)).map
      (ExteriorAlgebra.map f).toLinearMap ≤ submodule (R := R) (M := N) := by
    change (⨆ n, component (R := R) (M := M) n).map
      (ExteriorAlgebra.map f).toLinearMap ≤ _
    rw [Submodule.map_iSup]
    exact iSup_le fun n => (hcomp n).trans (component_le_submodule n)
  exact hsub (Submodule.mem_map_of_mem x.2)

/-- The determinant map induced by a linear map between finite projective modules having
equal rank at every prime. -/
public noncomputable def map [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N]
    (h : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = Module.rankAtStalk N p)
    (f : M →ₗ[R] N) : module (R := R) (M := M) →ₗ[R] module (R := R) (M := N) :=
  ((ExteriorAlgebra.map f).toLinearMap.comp (inclusion (R := R) (M := M))).codRestrict
    (submodule (R := R) (M := N)) (map_mem h f)

/-- Linearly equivalent finite projective modules have the same rank at every prime. -/
public theorem rankAtStalk_congr [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] (e : M ≃ₗ[R] N)
    (p : PrimeSpectrum R) : Module.rankAtStalk M p = Module.rankAtStalk N p := by
  exact congrFun (Module.rankAtStalk_eq_of_equiv e) p

/-- The determinant map of a linear equivalence is bijective. -/
public theorem map_bijective [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] (e : M ≃ₗ[R] N) :
    Function.Bijective
      (map (fun p => rankAtStalk_congr e p) e.toLinearMap) := by
  let F := map (fun p => rankAtStalk_congr e p) e.toLinearMap
  let G := map (fun p => (rankAtStalk_congr e p).symm) e.symm.toLinearMap
  have hGF (x : module (R := R) (M := M)) : G (F x) = x := by
    apply Subtype.ext
    change ExteriorAlgebra.map e.symm.toLinearMap
      (ExteriorAlgebra.map e.toLinearMap x.1) = x.1
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    simp
  have hFG (y : module (R := R) (M := N)) : F (G y) = y := by
    apply Subtype.ext
    change ExteriorAlgebra.map e.toLinearMap
      (ExteriorAlgebra.map e.symm.toLinearMap y.1) = y.1
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    simp
  exact ⟨fun x y h => (hGF x).symm.trans ((congrArg G h).trans (hGF y)),
    fun y => ⟨G y, hFG y⟩⟩

/-- The canonical equivalence of determinant lines induced by an equivalence of finite
projective modules. -/
public noncomputable def mapEquiv [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] (e : M ≃ₗ[R] N) :
    module (R := R) (M := M) ≃ₗ[R] module (R := R) (M := N) :=
  LinearEquiv.ofBijective (map (fun p => rankAtStalk_congr e p) e.toLinearMap)
    (map_bijective e)

end

end

end ProjectiveDeterminant
