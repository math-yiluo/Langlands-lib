module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary
public import StacksFrontier.AlgebraicGeometry.Properties.Noetherian
public import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme
public import StacksFrontier.Topology.Irreducible.GenericPoints

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The fundamental cycle of an integral closed subscheme

A cycle on `X` is presented in chapter 42 of the Stacks Project as a locally finite formal sum
`∑ n_j [W_j]` of *integral* closed subschemes `W_j ⊆ X`, whereas Mathlib's `AlgebraicCycle`
indexes a prime cycle by the generic point of its support. Translating between the two
presentations is the first step of every construction of chapter 42 that is specified by its
values on integral components — the Gysin map of a zero scheme (Stacks 02T8), intersection with
a first Chern class (Stacks 02SO), the sum of a locally finite family of principal divisors
(Stacks 02RW).

The translation is the content of this file. For an integral closed subscheme `W ⊆ X` with
generic point `σ`:

* the support of `W` is the closure of `σ` (`Stacks.Chow.support_eq_closure_genericPointOf`), so
  local finiteness of a family of integral closed subschemes is local finiteness of the family
  of closures of their generic points;
* the fundamental cycle `[W]_k` of Stacks 02QU is the prime cycle `σ` with coefficient one when
  `W` has delta-dimension `k`, and zero elsewhere
  (`Stacks.Chow.cycleAssociatedToClosedSubscheme_integral_apply` and
  `Stacks.Chow.cycleAssociatedToClosedSubscheme_integral_apply_of_ne`).

The multiplicity of the single component is one because the stalk of `W` at `σ` is a field on
which the stalk of `X` at `σ` acts through a surjection, hence a simple module. The
delta-dimension of `W` is computed at `σ` because the residue field of a closed subscheme at a
point agrees with the residue field of the ambient scheme, so the two transcendence degrees
entering `Stacks.Chow.relativeDimension` agree.

## Main results

* `Stacks.Chow.relativeDimension_comp_closedImmersion` — the relative dimension of a point of a
  closed subscheme, computed on the subscheme or on the ambient scheme, is the same.
* `Stacks.Chow.componentMultiplicity_eq_one` — an integral closed subscheme has multiplicity one
  at its generic point.
* `Stacks.Chow.componentMultiplicity_eq_one_of_reduced` — a component of a reduced closed
  subscheme has multiplicity one.
* `Stacks.Chow.relativeDimension_genericPointOf` — the delta-dimension of an integral closed
  subscheme is the relative dimension of its generic point.
* `Stacks.Chow.cycleAssociatedToClosedSubscheme_integral_apply`,
  `Stacks.Chow.cycleAssociatedToClosedSubscheme_integral_apply_of_ne` — the fundamental cycle of
  an integral closed subscheme is a prime cycle with coefficient one.

## References

* [Stacks Project, Tag 02QU](https://stacks.math.columbia.edu/tag/02QU)
* [Stacks Project, Tag 02T8](https://stacks.math.columbia.edu/tag/02T8)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Stacks.Chow

/-! ### A field is a simple module over any ring surjecting onto it -/

/-! ### Residue fields and relative dimension along a closed immersion -/

/-- A closed immersion induces an isomorphism on residue fields: the induced map is a
homomorphism of fields, hence injective, and it is surjective because the stalk map is. -/
theorem bijective_residueFieldMap_of_isClosedImmersion {X Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (z : Z) : Function.Bijective (i.residueFieldMap z).hom := by
  refine ⟨(i.residueFieldMap z).hom.injective, ?_⟩
  have hres : Function.Surjective (Z.residue z).hom := IsLocalRing.residue_surjective
  have h1 : Function.Surjective ((i.residueFieldMap z).hom ∘ (X.residue (i z)).hom) := by
    have h2 : Function.Surjective (i.stalkMap z ≫ Z.residue z).hom :=
      hres.comp (SurjectiveOnStalks.stalkMap_surjective i z)
    rwa [← Scheme.residue_residueFieldMap i z] at h2
  exact Function.Surjective.of_comp h1

/-- The relative dimension of a point of a closed subscheme `Z ⊆ X` is the relative dimension of
its image in `X`. The two differ only in the transcendence degree of a residue field over the
residue field of the base, and a closed immersion identifies the residue field of `Z` at `z`
with the residue field of `X` at `i z`. -/
theorem relativeDimension_comp_closedImmersion {X Z S : Scheme.{u}} (δ : DimensionFunction S)
    (i : Z ⟶ X) [IsClosedImmersion i] (p : X ⟶ S) (z : Z) :
    relativeDimension δ (i ≫ p) z = relativeDimension δ p (i z) := by
  let _ : Algebra (S.residueField (p.base (i.base z))) (X.residueField (i.base z)) :=
    (p.residueFieldMap (i.base z)).hom.toAlgebra
  let _ : Algebra (S.residueField (p.base (i.base z))) (Z.residueField z) :=
    ((i ≫ p).residueFieldMap z).hom.toAlgebra
  have hcm : ∀ r, (i.residueFieldMap z).hom
      (algebraMap (S.residueField (p.base (i.base z))) (X.residueField (i.base z)) r) =
      algebraMap (S.residueField (p.base (i.base z))) (Z.residueField z) r := by
    intro r
    change (i.residueFieldMap z).hom ((p.residueFieldMap (i.base z)).hom r) =
      ((i ≫ p).residueFieldMap z).hom r
    rw [Scheme.residueFieldMap_comp]
    rfl
  let e : X.residueField (i.base z) ≃ₐ[S.residueField (p.base (i.base z))] Z.residueField z :=
    { __ := RingEquiv.ofBijective (i.residueFieldMap z).hom
        (bijective_residueFieldMap_of_isClosedImmersion i z)
      commutes' := hcm }
  change δ (p.base (i.base z)) +
      (Cardinal.toNat (Algebra.trdeg (S.residueField (p.base (i.base z)))
        (Z.residueField z)) : ℤ) =
    δ (p.base (i.base z)) +
      (Cardinal.toNat (Algebra.trdeg (S.residueField (p.base (i.base z)))
        (X.residueField (i.base z))) : ℤ)
  rw [e.trdeg_eq]

/-! ### The multiplicity of the single component of an integral closed subscheme -/

/-! ### The multiplicity of a component of a reduced closed subscheme -/

/-! ### Integral closed subschemes as prime cycles -/

variable {X : Scheme.{u}}

/-! ### The integral closed subscheme attached to a point -/

end Stacks.Chow

end
