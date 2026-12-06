module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.RingTheory.LocalProperties.FinitePresentation
public import Mathlib.RingTheory.Norm.Defs
public import StacksFrontier.Algebra.Module.Projective.Determinant.Basic.Localization
public import StacksFrontier.RingTheory.Module.LocallyFree.SheafBridge
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The norm of a finite projective algebra

Let `R` be a commutative ring and `A` a commutative `R`-algebra which is finite and projective
as an `R`-module. Multiplication by `a : A` is an `R`-linear endomorphism of `A`, and the
scalar determinant `ProjectiveDeterminant.det` of that endomorphism is the *norm* of `a`.

When `A` is finite free over `R` this is `Algebra.norm`.

## Main definitions

* `Algebra.projectiveNorm`: the norm `A →* R` of a finite projective `R`-algebra.

## Main results

* `Algebra.projectiveNorm_eq_norm_of_free`: it agrees with `Algebra.norm` on a finite free
  algebra.
* `Algebra.projectiveNorm_baseChange` and `Algebra.projectiveNorm_pushout`: compatibility with
  base change, in the tensor-product form and in the form of an arbitrary pushout square of
  commutative rings.
* `Algebra.projectiveNorm_algebraMap_of_rankAtStalk`: the norm of a scalar is its `d`-th power,
  when `A` has constant rank `d`.
* `Algebra.projectiveNorm_eq_zero_of_field_hom`: the norm of an element vanishing at a point of
  `Spec A` vanishes at its image in `Spec R`.
* `ProjectiveDeterminant.det_baseChange`, `ProjectiveDeterminant.det_conj`,
  `ProjectiveDeterminant.det_smul_id_of_rankAtStalk`: the scalar determinant commutes with base
  change, is invariant under conjugation, and is `r ^ d` on `r • id` in constant rank `d`.
* `Module.rankAtStalk_eq_of_isFiniteLocallyFreeOfRank` and
  `Module.finite_and_projective_of_isFiniteLocallyFree`: a locally free module of constant rank
  `d` has `rankAtStalk` identically `d`, and a finite locally free module is finite
  projective.

## References

* [Stacks Project, Tag 0BD2](https://stacks.math.columbia.edu/tag/0BD2)
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

universe u

namespace ProjectiveDeterminant

end ProjectiveDeterminant

namespace Algebra

variable (R : Type u) {A : Type u} [CommRing R] [CommRing A] [Algebra R A]

end Algebra

namespace Module

/-- A module whose localizations at a spanning family are free is flat. -/
private theorem flat_of_free_away {R M ι : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (f : ι → R) (hspan : Ideal.span (Set.range f) = ⊤)
    (h : ∀ i, Module.Free (Localization.Away (f i)) (LocalizedModule.Away (f i) M)) :
    Module.Flat R M :=
  Module.flat_of_localized_span R M (Set.range f) hspan (by
    rintro ⟨r, ⟨i, rfl⟩⟩
    let := h i
    exact Module.Flat.trans R (Localization.Away (f i)) _)

/-- A finite locally free module is finite and projective. -/
theorem finite_and_projective_of_isFiniteLocallyFree
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (h : Module.IsFiniteLocallyFree R M) :
    Module.Finite R M ∧ Module.Projective R M := by
  classical
  rcases h with ⟨ι, f, hspan, hlocal⟩
  let S : Set R := Set.range f
  have hS : Ideal.span S = ⊤ := by simpa [S] using hspan
  let : Module.Finite R M :=
    Module.Finite.of_localizationSpan S hS (by
      rintro ⟨r, ⟨i, rfl⟩⟩
      exact (hlocal i).2)
  let : Module.FinitePresentation R M :=
    Module.FinitePresentation.of_localizationSpan S hS (by
      rintro ⟨r, ⟨i, rfl⟩⟩
      let : Module.Free (Localization.Away (f i))
          (LocalizedModule.Away (f i) M) := (hlocal i).1
      let : Module.Finite (Localization.Away (f i))
          (LocalizedModule.Away (f i) M) := (hlocal i).2
      exact Module.finitePresentation_of_projective _ _)
  let : Module.Flat R M := flat_of_free_away f hspan fun i => (hlocal i).1
  have hp : Module.Projective R M := by
    apply Module.projective_of_localization_maximal
    intro I hI
    let : I.IsPrime := hI.isPrime
    let : IsLocalRing (Localization.AtPrime I) := Localization.AtPrime.isLocalRing I
    let : Module.Finite (Localization.AtPrime I) (LocalizedModule I.primeCompl M) :=
      inferInstance
    let : Module.Flat (Localization.AtPrime I) (LocalizedModule I.primeCompl M) :=
      Module.Flat.of_isLocalizedModule (Localization.AtPrime I) I.primeCompl
        (LocalizedModule.mkLinearMap I.primeCompl M)
    let : Module.Free (Localization.AtPrime I) (LocalizedModule I.primeCompl M) :=
      Module.free_of_flat_of_isLocalRing
    infer_instance
  exact ⟨inferInstance, hp⟩

end Module

end
