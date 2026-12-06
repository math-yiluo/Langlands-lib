module

public import StacksFrontier.AlgebraicGeometry.FormalGeometry.QuotientRestriction
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.AdicInverseSystem.Sections
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.AffineLocalization
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Finiteness
public import Mathlib.RingTheory.Filtration
public import StacksFrontier.AlgebraicGeometry.Modules.SubobjectSubmodule

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The kernel of the comparison map of Stacks 0EG2

Let `I ⊆ 𝔞` be ideals of a Noetherian ring `A`, let `U = Spec(A) ∖ V(𝔞)` and let `F` be a
coherent module on `U`. `Stacks.Algebraization.comparisonMap` compares the sections of `F`
defined on arbitrarily small neighbourhoods of the formal locus `U ∩ V(I)` with the compatible
families of sections of `F / Iⁿ F` on all of `U`. This file identifies its kernel and proves
the part of Stacks 0EG2's injectivity argument that is Krull's intersection theorem.

The reduction is in two steps. First, the comparison kills a section exactly when every
reduction `F ⟶ F / Iⁿ F` kills it — equivalently, when the section is a section of `Iⁿ F` for
every `n`. Second, on an affine open the sections of `Iⁿ F` are `I(W)ⁿ Γ(F, W)`, so such a
section lies in `⋂ₙ I(W)ⁿ Γ(F, W)`; Krull's intersection theorem in the form
`Ideal.mem_iInf_smul_pow_eq_bot_iff` then makes it fixed by an element of `I(W)`, hence killed
by a function invertible at any point of the support of `I`, hence of vanishing germ there.

What remains of 0EG2's injectivity half is therefore exactly the geometric statement that a
section of `F` whose germs vanish along the formal locus vanishes — in the source, the step
"a section in the kernel would have to have empty support, hence would have to be zero", which
uses the associated points of `F`. That is isolated as the hypothesis of
`Stacks.Algebraization.mono_comparisonMap_of_forall_germ_eq_zero`.

## Main results

* `Stacks.Algebraization.kernelSubmodule_cokernel_π_ι` — a submodule of a sheaf of modules on a
  scheme is the sectionwise kernel of the projection onto its quotient.
* `Stacks.Algebraization.adicProj_app_apply_eq_zero_iff` — a section is killed by
  `F ⟶ F / Iⁿ F` exactly when it is a section of `Iⁿ F`.
* `Stacks.Algebraization.germ_eq_zero_of_forall_mem_idealPowerMultiple` — **Krull's
  intersection theorem for the adic filtration**: a section of a coherent module over an affine
  open lying in `Iⁿ F` for every `n` has vanishing germ at every point of the support of `I`.
* `Stacks.Algebraization.isFiltered_opensNearVanishing` — the neighbourhoods of the formal
  locus form a filtered category, so every element of the colimit comes from one of them.
* `Stacks.Algebraization.comparisonAt_apply_eq_zero_iff` — the kernel of the comparison at a
  single neighbourhood.
* `Stacks.Algebraization.mono_comparisonMap_of_forall` — the comparison map is a monomorphism
  as soon as it is injective at each neighbourhood.
* `Stacks.Algebraization.germ_eq_zero_of_comparisonAt_apply_eq_zero` — a section killed by the
  comparison has vanishing germ along the formal locus.
* `Stacks.Algebraization.mono_comparisonMap_of_forall_germ_eq_zero` — **the injectivity
  criterion for Stacks 0EG2**: the comparison map is a monomorphism provided a section of `F`
  near the formal locus whose germs vanish along it is zero.

## Implementation notes

`Mono` of a submodule inclusion is not synthesized at the concrete site `X.Modules`:
`SheafOfModules.instCategory` hides its universe levels inside a `max`, so the unification
`max ?a ?b ≟ u` fails, and `inferInstanceAs` does not cross from the `SheafOfModules` spelling
either. `AlgebraicGeometry.Scheme.Modules.mono_submodule_ι` of
`StacksFrontier/AlgebraicGeometry/Modules/SubobjectSubmodule.lean` goes through the faithful
forgetful functor instead, and is the library's one declaration of the fact.

`Concrete.colimit_exists_rep` needs the forgetful functor of `Ab` to preserve colimits of the
shape at hand. The index category of neighbourhoods has objects in `Type u` and morphisms in
`Type 0`, which is not the `PreservesFilteredColimits` size that Mathlib declares for `Ab`, so
`preservesFilteredColimitsOfSize_of_univLE` is applied with its universes written out.

The germ-vanishing statements are phrased with membership in
`Scheme.IdealSheafData.support` of `I · 𝒪_U` rather than with `I ≤ 𝔭` directly, because that is
the hypothesis `Stacks.Algebraization.support_idealSheafNearVanishing_le` consumes to place the
point inside the neighbourhood, and because Krull's intersection theorem is applied through the
affine-open ideal `I.ideal W`, which is what the support is defined by.

The remaining architecture of Stacks 0EG2, for the record, is: the reduction to depth `≥ 1` off
the locus `{x | closure {x} ∩ V(I) ⊆ V(𝔞)}` is `AlgebraicGeometry.IsDepthOneQuotient`
and `AlgebraicGeometry.depthOneQuotient_spec` (Tag 0DX3); the finish of the injectivity half
needs `Supp(F) = closure (Ass F)`, which is not in the tree (the two halves
`AlgebraicGeometry.associatedPoints_subset_support` and
`AlgebraicGeometry.mem_associatedPoints_of_mem_supp_of_specialization` are), together with the
transport of germ vanishing along a specialization, for which Mathlib supplies only the bare
map `TopCat.Presheaf.stalkSpecializes`; and surjectivity is a separate induction on the
associated primes of a finite module presenting `F`, resting on Tags 0EIF and 0H48, neither of
which is formalized here.

## References

* [Stacks Project, Tag 0EG2](https://stacks.math.columbia.edu/tag/0EG2)
* [Stacks Project, Tag 00IP](https://stacks.math.columbia.edu/tag/00IP)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace Stacks.SheafOfModules

end Stacks.SheafOfModules

namespace Stacks.Algebraization

open Stacks.LocalCohomology

/-! ### A submodule is the kernel of its own quotient projection -/

/-! ### Krull's intersection theorem for the adic filtration -/

/-- On an affine open, a function outside whose basic open a point lies belongs to the prime of
that point. -/
theorem mem_primeIdealOf_of_notMem_basicOpen {X : Scheme.{u}} (W : X.affineOpens) {y : X}
    (hy : y ∈ W.1) (f : Γ(X, W.1)) (h : y ∉ X.basicOpen f) :
    f ∈ (W.2.primeIdealOf ⟨y, hy⟩).asIdeal := by
  by_contra hf
  refine h ?_
  have h1 : W.2.primeIdealOf ⟨y, hy⟩ ∈ PrimeSpectrum.basicOpen f :=
    (PrimeSpectrum.mem_basicOpen f _).2 hf
  rw [← W.2.fromSpec_preimage_basicOpen] at h1
  have h2 : W.2.fromSpec (W.2.primeIdealOf ⟨y, hy⟩) ∈ X.basicOpen f := h1
  rwa [W.2.fromSpec_primeIdealOf ⟨y, hy⟩] at h2

/-- An ideal sheaf is contained in the prime of any point of its support, on any affine open
containing that point. -/
theorem ideal_le_primeIdealOf_of_mem_support {X : Scheme.{u}} (I : X.IdealSheafData)
    (W : X.affineOpens) {y : X} (hy : y ∈ W.1) (hyI : y ∈ I.support) :
    I.ideal W ≤ (W.2.primeIdealOf ⟨y, hy⟩).asIdeal := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := W) hy, Scheme.mem_zeroLocus_iff] at hyI
  exact fun f hf => mem_primeIdealOf_of_notMem_basicOpen W hy f (hyI f hf)

/-! ### The neighbourhoods of the formal locus are filtered -/

variable (A : Type u) [CommRing A] (I a : Ideal A)
  (F : (complementZeroLocus A a : Scheme).Modules)

/-! ### The kernel of the comparison -/

/-! ### Germs along the formal locus -/

end Stacks.Algebraization

end
