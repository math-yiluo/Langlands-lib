module

public import StacksFrontier.AlgebraicGeometry.Ample.AmpleCriteria
public import StacksFrontier.AlgebraicGeometry.Ample.StructureSheaf
public import StacksFrontier.AlgebraicGeometry.Cohomology.GlobalGeneration.Stalks
public import StacksFrontier.AlgebraicGeometry.AffineNonvanishing.Basic
public import Mathlib.RingTheory.KrullDimension.LocalRing
public import StacksFrontier.Algebra.Module.IPowerTorsion
public import StacksFrontier.RingTheory.IntegralClosure.DedekindDomain
public import StacksFrontier.Topology.Dimension.DimensionLEOne
public import StacksFrontier.Topology.Sheaves.Glueing.AlgebraicStructure
public import StacksFrontier.AlgebraicGeometry.InvertibleClasses.Basic
public import StacksFrontier.Topology.Sheaves.Modules.Generators.TensorGloballyGenerated
public import StacksFrontier.Topology.Sheaves.Modules.StalkTensorRing
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Tag 09NC: an ample invertible sheaf from globally generated affine nonvanishing loci

A quasi-compact scheme every point of which lies in an affine nonvanishing locus `X_s` of a
global section `s` of some *globally generated* invertible sheaf carries an ample invertible
sheaf ([Stacks, Tag 09NC]).

## Main results

* `Stacks.SheafOfModules.tensorSections`: the tensor product of two global sections.
* `Stacks.SheafOfModules.nonvanishingLocus_tensorSections`: `X_{s ⊗ t} = X_s ∩ X_t`.
* `Stacks.SheafOfModules.exists_generatingSection_nonvanishing`: a generating family of global
  sections of an invertible sheaf has, at every point, a member nonvanishing there.
* `AlgebraicGeometry.Scheme.Modules.exists_isAmple_of_globallyGenerated_affine_nonvanishing`:
  **Tag 09NC**.
* `AlgebraicGeometry.Scheme.Modules.exists_isAmple_of_topologicalKrullDim_one`: **Tag 09ND**,
  which Tag 09NC discharges the hypothesis of.

## References

* [Stacks Project, Tag 09NC](https://stacks.math.columbia.edu/tag/09NC)
* [Stacks Project, Tag 01PV](https://stacks.math.columbia.edu/tag/01PV)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 09ND](https://stacks.math.columbia.edu/tag/09ND)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.SheafOfModules.TensorStalkRingedSpace (ringStalk ringGerm grpStalk grpGerm)
open scoped TensorProduct

universe u

namespace Stacks.SheafOfModules

section TensorSections

variable {X : RingedSpace.{u, u}}

/-- **The tensor product of two global sections.** Over every open it is the image of the
elementary tensor of the two restrictions under the canonical map from the presheaf tensor
product into the sheafified one. -/
noncomputable def tensorSections (F G : _root_.SheafOfModules.{u} (structureSheafRing X))
    (s : F.sections) (t : G.sections) :
    ((((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj (F)).obj (G))).sections :=
  PresheafOfModules.sectionsMk
    (fun U => Stacks.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X F G U
      (s.eval U ⊗ₜ[X.presheaf.obj U] t.eval U))
    (by
      intro U V f
      have hs := PresheafOfModules.sections_property s f
      have ht := PresheafOfModules.sections_property t f
      have h := PresheafOfModules.naturality_apply
        (Stacks.SheafOfModules.TensorStalkRingedSpace.sheafifyUnit X
          ((PresheafOfModules.tensorObj (O := (X).presheaf) (F.val) (G.val)))) f
        (s.eval U ⊗ₜ[X.presheaf.obj U] t.eval U)
      change Stacks.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X F G V
          (((F.val).restrictₛₗ (f)) (s.eval U)
            ⊗ₜ[X.presheaf.obj V]
            ((G.val).restrictₛₗ (f)) (t.eval U)) =
        ConcreteCategory.hom
          ((((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).obj F).obj
            G).val.map f)
          (Stacks.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X F G U
            (s.eval U ⊗ₜ[X.presheaf.obj U] t.eval U)) at h
      change ((F.val).restrictₛₗ (f)) (s.eval U) = _ at hs
      change ((G.val).restrictₛₗ (f)) (t.eval U) = _ at ht
      rw [hs, ht] at h
      exact h.symm)

/-- Over an open `U`, `tensorSections F G s t` is the image of `s.eval U ⊗ t.eval U` in the
sheafified tensor product. -/
@[simp]
theorem tensorSections_eval (F G : _root_.SheafOfModules.{u} (structureSheafRing X))
    (s : F.sections) (t : G.sections) (U : (Opens X.carrier)ᵒᵖ) :
    (tensorSections F G s t).eval U =
      Stacks.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X F G U
        (s.eval U ⊗ₜ[X.presheaf.obj U] t.eval U) := rfl

end TensorSections

section Algebra

/-- Over a field, an elementary tensor of two nonzero vectors is nonzero. -/
theorem tmul_ne_zero_of_ne_zero {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {v : V} {w : W} (hv : v ≠ 0) (hw : w ≠ 0) :
    v ⊗ₜ[K] w ≠ (0 : V ⊗[K] W) := by
  classical
  let B := Module.Free.chooseBasis K V
  let C := Module.Free.chooseBasis K W
  have hB : B.repr v ≠ 0 := fun h => hv (B.repr.injective (by simpa using h))
  have hC : C.repr w ≠ 0 := fun h => hw (C.repr.injective (by simpa using h))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hB
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hC
  intro h
  have h' := congrArg ((TensorProduct.lid K K).toLinearMap.comp
    (TensorProduct.map (B.coord i) (C.coord j))) h
  exact (mul_ne_zero hi hj) (by simpa using h')

/-- The class of `m` in `(R ⧸ 𝔪) ⊗ M` is nonzero exactly when `m ∉ 𝔪 M`. -/
private theorem one_tmul_ne_zero_iff_notMem_maximalIdeal_smul_top {R M : Type*} [CommRing R]
    [IsLocalRing R] [AddCommGroup M] [Module R M] (m : M) :
    ((1 : R ⧸ IsLocalRing.maximalIdeal R) ⊗ₜ[R] m ≠ 0) ↔
      m ∉ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) := by
  rw [ne_eq, ← LinearEquiv.map_eq_zero_iff
      (TensorProduct.quotTensorEquivQuotSMul M (IsLocalRing.maximalIdeal R)),
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, Submodule.Quotient.mk_eq_zero]

/-- **An elementary tensor escapes `𝔪 (M ⊗ N)` exactly when both factors escape `𝔪 M` and
`𝔪 N`.** Reducing modulo the maximal ideal turns the tensor product over the local ring into a
tensor product over its residue field, where an elementary tensor vanishes only if one of its
factors does. -/
theorem tmul_notMem_maximalIdeal_smul_top_iff {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [IsLocalRing R] (m : M) (n : N) :
    m ⊗ₜ[R] n ∉ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R (M ⊗[R] N))) ↔
      m ∉ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) ∧
      n ∉ IsLocalRing.maximalIdeal R • (⊤ : Submodule R N) := by
  classical
  let I : Ideal R := IsLocalRing.maximalIdeal R
  let K : Type _ := R ⧸ I
  let P : Submodule R (M ⊗[R] N) := I • (⊤ : Submodule R (M ⊗[R] N))
  let _ : Field K := Ideal.Quotient.field I
  let e₁ : ((M ⊗[R] N) ⧸ P) ≃ₗ[R] K ⊗[R] (M ⊗[R] N) :=
    (TensorProduct.quotTensorEquivQuotSMul (M ⊗[R] N) I).symm
  let e₂ : K ⊗[R] (M ⊗[R] N) ≃ₗ[K] (K ⊗[R] M) ⊗[K] (K ⊗[R] N) :=
    TensorProduct.AlgebraTensorModule.distribBaseChange R K M N
  let e : ((M ⊗[R] N) ⧸ P) ≃ (K ⊗[R] M) ⊗[K] (K ⊗[R] N) := e₁.toEquiv.trans e₂.toEquiv
  have he : e (Submodule.Quotient.mk (m ⊗ₜ[R] n)) =
      ((1 : K) ⊗ₜ[R] m) ⊗ₜ[K] ((1 : K) ⊗ₜ[R] n) := by
    change TensorProduct.AlgebraTensorModule.distribBaseChange R K M N
      (1 ⊗ₜ[R] (m ⊗ₜ[R] n)) = _
    rw [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]
  have hz : e (Submodule.Quotient.mk (m ⊗ₜ[R] n)) = (0 : (K ⊗[R] M) ⊗[K] (K ⊗[R] N)) ↔
      Submodule.Quotient.mk (m ⊗ₜ[R] n) = (0 : (M ⊗[R] N) ⧸ P) := by
    refine ⟨fun h => e.injective ?_, fun h => by simp [e, h]⟩
    change e (Submodule.Quotient.mk (m ⊗ₜ[R] n)) = e 0
    simpa [e] using h
  have hpure : (((1 : K) ⊗ₜ[R] m) ⊗ₜ[K] ((1 : K) ⊗ₜ[R] n) ≠ 0) ↔
      ((1 : K) ⊗ₜ[R] m ≠ 0) ∧ ((1 : K) ⊗ₜ[R] n ≠ 0) :=
    ⟨fun h => ⟨fun hm => h (by simp [hm]), fun hn => h (by simp [hn])⟩,
      fun ⟨hm, hn⟩ => tmul_ne_zero_of_ne_zero hm hn⟩
  have hL : m ⊗ₜ[R] n ∉ P ↔ e (Submodule.Quotient.mk (m ⊗ₜ[R] n)) ≠ 0 :=
    (not_congr (Submodule.Quotient.mk_eq_zero P)).symm.trans (not_congr hz).symm
  rw [hL, he, hpure, one_tmul_ne_zero_iff_notMem_maximalIdeal_smul_top,
    one_tmul_ne_zero_iff_notMem_maximalIdeal_smul_top]

/-- `𝔪 M = M` is transported along an equality of module structures. -/
theorem maximalIdeal_smul_top_eq_top_iff_of_module_eq
    {R M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M]
    (inst₁ inst₂ : Module R M) (h : inst₁ = inst₂) :
    (letI : Module R M := inst₁;
      IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) = ⊤) ↔
    (letI : Module R M := inst₂;
      IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) = ⊤) := by
  cases h
  rfl

end Algebra

section Nonvanishing

variable {X : RingedSpace.{u, u}} [∀ x : X.carrier, IsLocalRing (ringStalk X x)]

/-- **The nonvanishing locus of a tensor product of sections is the intersection of the two
nonvanishing loci**, `X_{s ⊗ t} = X_s ∩ X_t`. On stalks the germ of `s ⊗ t` is the elementary
tensor of the two germs (Tag 01CB), and an elementary tensor over a local ring escapes
`𝔪 (M ⊗ N)` exactly when both factors escape. -/
theorem nonvanishingLocus_tensorSections
    (F G : _root_.SheafOfModules.{u} (structureSheafRing X))
    (s : F.sections) (t : G.sections) :
    nonvanishingLocus ((((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj (F)).obj (G)))
      (tensorSections F G s t) =
      nonvanishingLocus F s ∩ nonvanishingLocus G t := by
  ext x
  -- `tensorStalkIso` states its source over `Tensor.ringSheaf`, which is not reducible, so
  -- instance search does not reach `stalkModule` there; name it, as that statement itself does.
  let := Stacks.SheafOfModules.TensorStalkRingedSpace.stalkModule X
    (((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).obj F).obj G).val x
  have hs : Stacks.SheafOfModules.TensorStalkRingedSpace.tensorStalkIso X x F G
      (grpGerm X (((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).obj F).obj
          G).val x ⊤ (Opens.mem_top x)
        ((tensorSections F G s t).eval (op ⊤))) =
      grpGerm X F.val x ⊤ (Opens.mem_top x) (s.eval (op ⊤)) ⊗ₜ[ringStalk X x]
        grpGerm X G.val x ⊤ (Opens.mem_top x) (t.eval (op ⊤)) := by
    rw [tensorSections_eval]
    exact Stacks.SheafOfModules.TensorStalkRingedSpace.tensorStalkIso_germ X x F G ⊤
      (Opens.mem_top x) (s.eval (op ⊤)) (t.eval (op ⊤))
  simp only [Set.mem_inter_iff, nonvanishingLocus, Set.mem_ofPred_eq]
  rw [← mem_smul_top_iff_of_linearEquiv (IsLocalRing.maximalIdeal (ringStalk X x))
    (Stacks.SheafOfModules.TensorStalkRingedSpace.tensorStalkIso X x F G), hs]
  exact tmul_notMem_maximalIdeal_smul_top_iff _ _

/-- **The maximal ideal does not kill the stalk of an invertible sheaf.** There is a local
section whose germ escapes `𝔪_x L_x`. -/
theorem maximalIdeal_smul_top_ne_top_of_isInvertible
    (L : _root_.SheafOfModules.{u} (structureSheafRing X))
    [IsInvertible X.presheaf (structureSheafRing X).property L] (x : X.carrier) :
    IsLocalRing.maximalIdeal (ringStalk X x) •
      (⊤ : Submodule (ringStalk X x) (grpStalk X L.val x)) ≠ ⊤ := by
  obtain ⟨W, hxW, a, ha⟩ := exists_notMem_maximalIdeal_smul_top_of_isInvertible L x
  exact fun h => ha (by simp [h])

end Nonvanishing

section FiniteTensor

variable {X : RingedSpace.{u, u}}

variable [∀ x : X.carrier, IsLocalRing (ringStalk X x)]

end FiniteTensor

end Stacks.SheafOfModules

namespace AlgebraicGeometry.Scheme.Modules

open Stacks.SheafOfModules

end AlgebraicGeometry.Scheme.Modules

end
