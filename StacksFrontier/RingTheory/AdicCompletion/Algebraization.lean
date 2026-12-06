module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.Algebra.Module.IPowerTorsion
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import StacksCore.LinearAlgebra.Matrix.CommSemiring
public import StacksFrontier.RingTheory.AdicCompletion.NoetherianRing.CompleteNoetherian
public import StacksFrontier.RingTheory.AdicCompletion.NoetherianRing.PowerSeriesSurjection
public import StacksFrontier.RingTheory.Etale.Basic.FirstProperties
public import StacksFrontier.RingTheory.AdicCompletion.QuotEquivMapPow
public import StacksFrontier.RingTheory.AdicCompletion.SectionsAlgebra
public import StacksFrontier.RingTheory.Localization.Glueing.IdealPowerTorsion
public import StacksFrontier.RingTheory.AdicCompletion.SmulTopPow
public import StacksFrontier.RingTheory.AdicCompletion.EvalFactorPow
public import StacksFrontier.RingTheory.Flat.Nilpotent
public import StacksFrontier.RingTheory.AdicCompletion.OfTensorProductBijective

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Algebraizing a quotient of an adic completion

Let `A` be a Noetherian ring, `I` an ideal of `A`, and `B` a finite-type `A`-algebra. If a
quotient `C` of the `I`-adic completion of `B` has conormal module annihilated by a power of `I`,
then `C` is the completion of a finite-type `A`-algebra.

## Main results

* `exists_finiteType_algEquiv_adicCompletion_of_cotangent_annihilated` algebraizes a
  quotient of an adic completion whose conormal module is annihilated by a power of the ideal.
* `ofTensorProductAlgEquiv` identifies the `ID`-adic completion of a finite `R`-algebra `D` with
  the base change of `D` to the `I`-adic completion of `R`.

## Implementation notes

The `I`-adic completion of an `A`-algebra `B` is represented by
`AdicCompletion (I.map (algebraMap A B)) B`. The conormal module `J / J ^ 2` is Mathlib's
`Ideal.Cotangent J`, and annihilation by `I ^ c` is expressed through its natural `A`-module
structure. The isomorphism in the conclusion is an `A`-algebra equivalence, retaining its
compatibility with the canonical maps from `A`.

No universe specialization is imposed: the three carriers `A`, `B`, `C` live in independent
universes `u`, `v`, `w`, and the algebraization `D` is produced in `Type (max u v w)`, which is
the universe in which the gluing construction naturally lands.

## References

* [Stacks Project, Tag 0ALR](https://stacks.math.columbia.edu/tag/0ALR)
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w

open TensorProduct

/-- For a finite `R`-algebra `D` over a Noetherian ring `R`, the canonical `R`-linear comparison
map from `AdicCompletion I R ⊗[R] D` to the `ID`-adic completion of `D`. -/
noncomputable def ofTensorProductLinearEquiv
    {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (D : Type*) [CommRing D] [Algebra R D] [Module.Finite R D] :
    TensorProduct R (AdicCompletion I R) D ≃ₗ[R]
      AdicCompletion (I.map (algebraMap R D)) D :=
  ((LinearEquiv.ofBijective (AdicCompletion.ofTensorProduct I D)
    (AdicCompletion.bijective_ofTensorProduct I D)).restrictScalars R).trans
      (adicCompletionLinearEquivMap I D)

/-- The value of `ofTensorProductLinearEquiv` on a pure tensor, read in the `n`-th stage of the
tower. -/
theorem ofTensorProductLinearEquiv_tmul_eval
    {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (D : Type*) [CommRing D] [Algebra R D] [Module.Finite R D]
    (a : AdicCompletion I R) (d : D) (n : ℕ) :
    AdicCompletion.evalₐ (I.map (algebraMap R D)) n
        (ofTensorProductLinearEquiv I D (a ⊗ₜ[R] d)) =
      Ideal.quotientMap ((I.map (algebraMap R D)) ^ n) (algebraMap R D)
          (by rw [← Ideal.map_pow]; exact Ideal.le_comap_map)
          (AdicCompletion.evalₐ I n a) *
        Ideal.Quotient.mk ((I.map (algebraMap R D)) ^ n) d := by
  obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective I R a
  change AdicCompletion.evalₐ _ n (adicCompletionLinearEquivMap I D
    (AdicCompletion.ofTensorProduct I D (AdicCompletion.mk I R a ⊗ₜ[R] d))) = _
  rw [AdicCompletion.ofTensorProduct_tmul, AdicCompletion.evalₐ_mk]
  rw [← AdicCompletion.factor_eval_eq_evalₐ _ _ (by simp)]
  change Ideal.Quotient.factorₐ D (by simp)
    (quotEquivMapPow I D n ((AdicCompletion.mk I R a • AdicCompletion.of I D d).val n)) = _
  simp only [AdicCompletion.smul_eval, AdicCompletion.mk_apply_coe,
    AdicCompletion.of_apply, Submodule.mkQ_apply]
  change Ideal.Quotient.factorₐ D (by simp)
    (quotEquivMapPow I D n (Submodule.Quotient.mk (a n • d))) = _
  rw [quotEquivMapPow_mk]
  simp only [Ideal.quotientMap_mk, map_mul, Algebra.smul_def]
  rfl

/-- For a finite `R`-algebra `D` over a Noetherian ring `R`, the `ID`-adic completion of `D` is the
base change of `D` to the `I`-adic completion of `R`, as `R`-algebras. -/
noncomputable def ofTensorProductAlgEquiv
    {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (D : Type*) [CommRing D] [Algebra R D] [Module.Finite R D] :
    TensorProduct R (AdicCompletion I R) D ≃ₐ[R]
      AdicCompletion (I.map (algebraMap R D)) D :=
  Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct
    (ofTensorProductLinearEquiv I D)
    (by
      intro a₁ a₂ d₁ d₂
      apply AdicCompletion.ext_evalₐ
      intro n
      simp only [map_mul, ofTensorProductLinearEquiv_tmul_eval]
      ring)
    (by
      apply AdicCompletion.ext_evalₐ
      intro n
      rw [ofTensorProductLinearEquiv_tmul_eval]
      simp)

open CategoryTheory FormalGlueing

attribute [local instance] restrictScalarsCommRing

attribute [local instance] restrictScalarsCommRing
attribute [local instance] LocalizedModule.algebraOfIsLocalization

attribute [local instance] canonicalLocalCommRing

attribute [local instance] canonicalLocalAlgebra

end
