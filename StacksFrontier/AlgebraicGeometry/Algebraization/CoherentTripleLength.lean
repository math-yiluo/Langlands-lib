module

public import StacksFrontier.RingTheory.LocalCohomology.Deps.PuncturedSpectrumAffine
public import StacksFrontier.AlgebraicGeometry.IrreducibleDevissage.IntegralSupport
public import StacksFrontier.AlgebraicGeometry.Modules.TildeFiniteness
public import StacksFrontier.AlgebraicGeometry.CoherentPullback.Basic
public import StacksFrontier.AlgebraicGeometry.LocalCohomology.ImprovingCoherentModules.KernelCokernel
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.CoherentAdicSystem.AffineComparison
public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.RestrictExact
public import
  StacksFrontier.AlgebraicGeometry.FormalGeometry.Completion.Quasicoherent.IdealPowerMultiple
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Finiteness of the closed-fibre map of a prepared extension

Let `A` be a Noetherian local ring, `f ∈ A`, and let `T` be a coherent triple for `(A, f)`. A
*prepared extension* of `T` is a coherent `f`-torsion-free module `F'` on `Spec A` together with
an isomorphism with `T.F` over the punctured spectrum, a map to `T.F₀` on the closed fibre, and
the compatibility of the two over the punctured closed fibre.

The map to `T.F₀` on the closed fibre becomes, on global sections and after restriction of
scalars from `A / fA` to `A`, a map of `A`-modules. This file proves that its kernel and its
cokernel have finite length over `A`, which is what makes the Euler characteristic attached to
`T` well defined.

## Main definitions

* `Stacks.Algebraization.PreparedExtension`: the data of a prepared extension.
* `Stacks.Algebraization.PreparedExtension.closedFibreMap`: its closed-fibre map on global
  sections, regarded as a map of `A`-modules.

## Main results

* `Stacks.Algebraization.kernel_finiteLength` and
  `Stacks.Algebraization.cokernel_finiteLength`: the kernel and the cokernel of the closed-fibre
  map have finite length over `A`.

## Implementation notes

The compatibility datum of a prepared extension forces the closed-fibre map to be an isomorphism
over the punctured closed fibre, so its kernel and cokernel are supported at the closed point of
the closed fibre. For a coherent module on the spectrum of a Noetherian local ring, support at
the closed point means that a power of the maximal ideal annihilates the global sections
([Stacks, Tag 01Y9], in the form
`Stacks.AlgebraicGeometry.IrreducibleDevissage.exists_isZero_idealPowSmul`), and a finite module
annihilated by a power of the maximal ideal has finite length. Restriction of scalars from
`A / fA` to `A` preserves finite length because the residue field extension is trivial, by
`IsLocalRing.length_restrictScalars`.

When `f` is a unit the closed fibre is empty and both modules are subsingletons, so the two
statements hold for trivial reasons; that case is separated out because the argument above needs
`f` to lie in the maximal ideal in order to identify the punctured closed fibre with the
punctured spectrum of `A / fA`.

Kernels and cokernels are taken in the category of modules, and transported across the
comparison with the global sections of the sheaf-theoretic kernel and cokernel; this is where
quasi-coherence of the two modules on the closed fibre is used, through
`AlgebraicGeometry.Scheme.Modules.fromTildeΓ` being an isomorphism.

## References

* [Stacks Project, Tag 0F24](https://stacks.math.columbia.edu/tag/0F24)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace Stacks.Algebraization

/-! ### Bridging instances for the scalar action on sections

The sections of a sheaf of modules carry their scalar action over
`X.ringCatSheaf.obj.obj U`, while the sections of the structure sheaf are
`Γ(X, U) = X.presheaf.obj (op U)`; instance search does not cross the `TopCat.Sheaf`
definition that separates the two, nor the two spellings `Γ(M, U)` and `M.val.obj U` of the
sections of `M`. The bridges are the `local` instances of
`StacksFrontier/AlgebraicGeometry/FormalGeometry/Completion/IdealPowerQuasicoherent.lean` and of
`StacksFrontier/AlgebraicGeometry/FormalGeometry/Completion/Quasicoherent/IdealPowerMultiple.lean`,
re-activated here rather than restated; each is `inferInstanceAs` of the canonical instance at
the other spelling. -/

attribute [local instance] sectionsModuleΓ sectionsModuleΓSheaf

/-! ### Finite length after restriction of scalars -/

/-! ### Sections of a module that vanishes on an open -/

/-- A sheaf of modules that is a zero object has only the zero section over every open. -/
public theorem subsingleton_sections_of_isZero {X : Scheme.{u}} {F : X.Modules}
    (hF : IsZero F) (U : X.Opens) : Subsingleton Γ(F, U) := by
  have hid : (𝟙 F : F ⟶ F) = 0 := (IsZero.iff_id_eq_zero F).mp hF
  have h : ∀ x : Γ(F, U), x = 0 := fun x => by
    simpa using congrArg (fun φ : F ⟶ F => φ.app U x) hid
  exact ⟨fun s t => (h s).trans (h t).symm⟩

/-! ### Global sections of a coherent module on an affine scheme -/

/-! ### Kernel and cokernel of a map of quasi-coherent modules on an affine scheme -/

/-! ### Prepared extensions -/

end Stacks.Algebraization

end
