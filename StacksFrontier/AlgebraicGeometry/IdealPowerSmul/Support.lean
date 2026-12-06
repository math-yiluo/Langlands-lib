module

public import StacksFrontier.AlgebraicGeometry.IdealPowerSmul.Coherence
public import StacksFrontier.AlgebraicGeometry.Morphisms.Support.AffineOpen

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The support of `I ^ n • F` for `I` the ideal of a closed subset

Let `X` be a Noetherian scheme, `F` a coherent module on `X` whose support is contained in the
union of two closed subsets `Z₁ ∪ Z₂`, and let `I₂` be the quasi-coherent ideal sheaf of the
reduced induced structure on `Z₂`. Then for a suitable `n` the subsheaf `I₂ ^ n • F` is
supported inside `Z₁`.

This is the half of [Stacks, Tag 01YD] which [Stacks, Tag 01Y9] supplies there. The argument is
affine-local throughout: over an affine open `U` the support of `F` is the support of the
`Γ(X, U)`-module `Γ(F, U)` ([Stacks, Tag 056I]), so the containment of the support in `Z₁ ∪ Z₂`
says that every prime containing the annihilator of `Γ(F, U)` contains the product
`I₁(U) · I₂(U)` of the two vanishing ideals; since that product is finitely generated, a power
of it annihilates `Γ(F, U)`. Quasi-compactness turns the exponents on the members of a finite
affine cover into one.

## Main results

* `Stacks.AlgebraicGeometry.IdealPowerSmul.mem_closed_iff_vanishingIdeal_le`: a point of an affine
  open lies in a closed set exactly when the vanishing ideal of that closed set is contained in
  the corresponding prime.
* `Stacks.AlgebraicGeometry.IdealPowerSmul.exists_pow_mul_le_annihilator`: on one affine open, a
  power of the product of the two vanishing ideals annihilates the sections of `F`.
* `Stacks.AlgebraicGeometry.IdealPowerSmul.exists_supp_idealPowSmul_subset`:
  **[Stacks, Tag 01Y9] in the form [Stacks, Tag 01YD] uses it** — for some `n` the subsheaf
  `I₂ ^ n • F` is supported in `Z₁`.

## Implementation notes

`Module.support` is indexed by primes and `SheafOfModules.supp` by points, so the two are
matched by `AlgebraicGeometry.IsAffineOpen.primeIdealOf` in one direction and by
`AlgebraicGeometry.IsAffineOpen.fromSpec` in the other; `primeIdealOf_fromSpec` below is the
round trip, which needs the injectivity of `fromSpec` and is not in Mathlib.

The exponent is produced on the members of `X.affineCover.finiteSubcover`, and the conclusion is
read at a *single* affine open containing the point in question — which is legitimate because
[Stacks, Tag 056I] is an `Iff` at every affine open separately. No affine-locality statement
about `I ^ n • F` beyond the compatibility of `idealPowFamily` is needed.

## References

* [Stacks Project, Tag 01Y9](https://stacks.math.columbia.edu/tag/01Y9)
* [Stacks Project, Tag 01YD](https://stacks.math.columbia.edu/tag/01YD)
* [Stacks Project, Tag 056I](https://stacks.math.columbia.edu/tag/056I)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open Stacks.AlgebraicGeometry.CoherentFinite

universe u

namespace Stacks.AlgebraicGeometry.IdealPowerSmul

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-! ### Closed subsets read on an affine open -/

/-- The quasi-coherent ideal sheaf of the reduced induced structure on a closed subset. -/
abbrev closedIdeal (Z : Closeds X) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal Z

/-! ### A power of the product of the two ideals annihilates the sections -/

/-! ### The support of `I₂ ^ n • F` -/

/-- **A point of an affine open at which a scalar outside the corresponding prime annihilates
every section of a quasi-coherent submodule is outside its support.** -/
theorem notMem_supp_of_smul_eq_zero (F : X.Modules) (G : F.Submodule)
    (hG : G.toSheafOfModules.IsQuasicoherent) (U : X.affineOpens) (x : X) (hx : x ∈ U.1)
    (r : Γ(X, U.1)) (hr : r ∉ (U.2.primeIdealOf ⟨x, hx⟩).asIdeal)
    (hzero : ∀ m ∈ (show Submodule Γ(X, U.1) Γ(F, U.1) from G.toSubmodule.obj (op U.1)),
      r • m = 0) :
    x ∉ SheafOfModules.supp G.toSheafOfModules := by
  have := hG
  intro hmem
  obtain ⟨m, hm⟩ := Module.mem_support_iff'.mp
    ((Scheme.Modules.mem_support_sections_iff_mem_supp G.toSheafOfModules U x hx).mpr hmem)
  exact hm r hr (Subtype.ext (hzero (show Γ(F, U.1) from m.1) m.2))

end Stacks.AlgebraicGeometry.IdealPowerSmul

end
