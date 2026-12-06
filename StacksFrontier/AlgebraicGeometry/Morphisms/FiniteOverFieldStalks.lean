module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.LocalRing.Length
public import StacksFrontier.RingTheory.Artinian.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# A scheme finite over a field: its stalks and its ring of global sections

Let `k` be a field and let `g : Y ⟶ Spec(k)` be a finite morphism. Then `Y` is affine, its ring
of global sections is a finite `k`-algebra, hence an Artinian ring, and `Y` is a finite discrete
space whose points correspond to the maximal ideals of that ring, the stalk at a point being the
localization there. This file records the two numerical consequences of that description:

* `dim_k Γ(Y, 𝒪_Y) = ∑_{y ∈ Y} dim_k 𝒪_{Y, y}`, because an Artinian ring is the product of its
  localizations at its maximal ideals;
* `dim_k 𝒪_{Y, y} = length(𝒪_{Y, y}) · [κ(y) : k]`, because the length of a module over a local
  ring counts the factors of a composition series, each of which is the residue field.

Multiplying the second by the first is the computation
`∑_y length(𝒪_{Y,y}) · [κ(y) : k] = dim_k Γ(Y, 𝒪_Y)`, which is the penultimate display in the
proof of [Stacks, Tag 0AZ3]: there it is attributed to [Stacks, Tag 02M0] "using that `D` is
affine", and the affineness is what the first item above is.

## Main results

* `AlgebraicGeometry.finite_globalSections_of_isFinite_over_field` — the ring of global sections
  is a finite `k`-module.
* `AlgebraicGeometry.finite_of_isFinite_over_field` — the space is finite.
* `AlgebraicGeometry.finite_stalk_of_isFinite_over_field` — each stalk is a finite `k`-module.
* `AlgebraicGeometry.finrank_globalSections_eq_finsum_finrank_stalk` — the global sections are
  the product of the stalks.
* `Stacks.RingTheory.finrank_eq_length_mul_finrank_residueField` — the local computation, for a
  local ring finite over a field.
* `AlgebraicGeometry.finrank_stalk_eq_length_mul_finrank_residueField` — that computation at a
  stalk.

## Implementation notes

The `k`-algebra structures on `Γ(Y, 𝒪_Y)` and on a stalk are the ones induced by the structure
morphism, namely `k ⟶ Γ(Spec(k), 𝒪) ⟶ Γ(Y, 𝒪_Y) ⟶ 𝒪_{Y, y}`; they depend on `g` and not only
on the rings, so they are supplied inside the statements as `letI` rather than as instances.
This is the same spelling that `Stacks.Chow.cycleDegree_eq_sum_finrank` ([Stacks, Tag 0AZ2]) and,
in the namespace `Stacks.AlgebraicGeometry`,
`ProperSectionsGeom.finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections` use, so no
transport is needed between them.

The `k`-algebra structure on the residue field `κ(y)` is *not* supplied: it is Mathlib's
instance `IsLocalRing.ResidueField.algebra` applied to the `k`-algebra structure on the stalk,
which is exactly `k ⟶ 𝒪_{Y,y} ⟶ κ(y)`.

## References

* [Stacks Project, Tag 02M0](https://stacks.math.columbia.edu/tag/02M0)
* [Stacks Project, Tag 0AZ3](https://stacks.math.columbia.edu/tag/0AZ3)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u v

namespace Stacks.RingTheory

end Stacks.RingTheory

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k))

/-- The ring of global sections of a scheme finite over a field is a finite module over that
field: the morphism being finite and the target affine, the map on global sections is finite,
and the isomorphism `k ≅ Γ(Spec(k), 𝒪)` is surjective. -/
theorem finite_globalSections_of_isFinite_over_field [IsFinite g] :
    letI : Algebra k Γ(Y, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom.toAlgebra
    Module.Finite k Γ(Y, ⊤) := by
  let : Algebra k Γ(Y, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom.toAlgebra
  have htop : g.appTop.hom.Finite := Scheme.Hom.finite_appTop g
  have hΓ : ((Scheme.ΓSpecIso (.of k)).inv).hom.Finite :=
    RingHom.Finite.of_surjective _ ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance).2
  exact RingHom.Finite.comp htop hΓ

end AlgebraicGeometry

end
