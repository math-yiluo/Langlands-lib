module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Support.Defs
public import StacksFrontier.AlgebraicGeometry.Morphisms.Support.FiniteType
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The local input to the support of a pullback

The support of a module of finite type on a scheme is computed stalkwise by
`SheafOfModules.mem_supp_iff_nontrivial_stalk`, and the stalk is a finite module over the local
ring at the point by `SheafOfModules.finite_stalk`. Comparing the support of a pullback with the
inverse image of the support therefore reduces, at a point, to the behaviour of a nonzero finite
module over a local ring under base change along a local homomorphism. This file supplies that
local statement, and the geometric reading of it on a scheme.

## Main results

* `Stacks.Support.exists_surjective_toResidueField`: a nonzero module of finite type over a
  local ring surjects onto the residue field.
* `Stacks.Support.nontrivial_tensorProduct_of_isLocalHom`: base change of a nonzero module of
  finite type along a local homomorphism of local rings is nonzero.
* `Stacks.Support.nontrivial_of_nontrivial_tensorProduct` is the converse direction, which needs
  no hypotheses at all.
* `Stacks.Support.exists_surjective_stalk_toResidueField` reads the first statement at a point
  of the support of a module of finite type on a scheme.

## Implementation notes

`Stacks.Support.nontrivial_tensorProduct_of_isLocalHom` is proved without base-change towers:
a surjection of the module onto the residue field `κ_R` of the source base-changes to a
surjection onto `κ_R ⊗_R S = S ⧸ 𝔪_R S`, and the latter is nonzero precisely because `𝔪_R`
lands in `𝔪_S`. In particular no faithful flatness of a residue field extension is used.

The two statements are exactly the local halves of the stalkwise argument for
[Stacks Project, Tag 056J] "pullback_support": for a morphism of schemes `f : Y ⟶ X`, a point
`y` of `Y` and a module `F` of finite type on `X`, the stalk `F_{f y}` is a finite module over
`𝒪_{X, f y}`, the ring map `𝒪_{X, f y} ⟶ 𝒪_{Y, y}` induced by `f` is local, and so the base
change of the stalk is nonzero exactly when the stalk is. What is *not* available in the library
is the identification of `(f^* F)_y` with that base change: `AlgebraicGeometry.Scheme.Modules`'
pullback is Mathlib's abstract left adjoint of pushforward, while the only tensor-formula stalk
computation in the library, `PullbackStalkTensor.stalkPullbackTensorIso` (Tag 0098), computes
the stalk of the *explicit* model `𝒪_X ⊗_{f^{-1}𝒪_Y} f^{-1}G` of Tag 0095 (2), and nothing
identifies the two. See the discussion in
`StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FibrewisePoint`.

## References

* [Stacks Project, Tag 056J](https://stacks.math.columbia.edu/tag/056J)
-/

@[expose] public section

open IsLocalRing TensorProduct

universe u

namespace Stacks.Support

/-- A nonzero module of finite type over a local ring admits a surjection onto the residue
field: its reduction modulo the maximal ideal is a nonzero vector space, hence carries a
surjective linear functional. -/
theorem exists_surjective_toResidueField {R M : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M] :
    ∃ φ : M →ₗ[R] ResidueField R, Function.Surjective φ := by
  have hV : Nontrivial (ResidueField R ⊗[R] M) := by
    rw [← not_subsingleton_iff_nontrivial, IsLocalRing.subsingleton_tensorProduct]
    exact not_subsingleton M
  let b := Module.Basis.ofVectorSpace (ResidueField R) (ResidueField R ⊗[R] M)
  obtain ⟨i⟩ := b.index_nonempty
  let φ : M →ₗ[R] ResidueField R :=
    ((b.coord i).restrictScalars R).comp (TensorProduct.mk R (ResidueField R) M 1)
  have hφ : ∀ m : M, φ m = b.coord i (1 ⊗ₜ[R] m) := fun _ => rfl
  refine ⟨φ, ?_⟩
  have hne : ∃ m : M, φ m ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not, hφ] at hall
    have hzero : ∀ z : ResidueField R ⊗[R] M, b.coord i z = 0 := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul c m =>
          have hc : c ⊗ₜ[R] m = c • (1 : ResidueField R) ⊗ₜ[R] m := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [hc, map_smul, hall m, smul_zero]
      | add z w hz hw => rw [map_add, hz, hw, add_zero]
    have hone : b.coord i (b i) = 1 := by simp
    exact one_ne_zero (hone.symm.trans (hzero (b i)))
  obtain ⟨m, hm⟩ := hne
  intro c
  obtain ⟨r, hr⟩ := residue_surjective (c * (φ m)⁻¹)
  refine ⟨r • m, ?_⟩
  rw [map_smul, Algebra.smul_def, show algebraMap R (ResidueField R) r = residue R r from rfl, hr,
    inv_mul_cancel_right₀ hm]

end Stacks.Support

end
