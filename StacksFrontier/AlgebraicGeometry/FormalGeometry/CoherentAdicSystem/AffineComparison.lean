module

public import StacksFrontier.AlgebraicGeometry.FormalGeometry.AdicInverseSystem.Sections
public import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
public import StacksFrontier.AlgebraicGeometry.Modules.TildeFiniteness
public import StacksFrontier.Topology.Sheaves.Modules.FiniteType
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.CategoryTheory.Functor.OfSequence
public import StacksFrontier.RingTheory.AdicCompletion.Basic
public import StacksFrontier.RingTheory.AdicCompletion.Finiteness
public import StacksFrontier.RingTheory.AdicCompletion.Flat.DirectSumToPi
public import StacksFrontier.RingTheory.AdicCompletion.Flat.FlatCompletion
public import StacksFrontier.RingTheory.AdicCompletion.QuotPow
import StacksFrontier.AlgebraicGeometry.InternalHomTilde.Basic
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Modules on an affine scheme and their global sections

Let `X` be an affine scheme. Global sections over `⊤` identify the quasi-coherent modules on `X`
with the modules over `Γ(X, ⊤)`; this file proves the parts of that identification used for
coherent adic systems on affine schemes (Stacks 087W).

The quasi-inverse is `affineTilde`: the module `M` goes to `M̃` on `Spec Γ(X, ⊤)`, restricted back
along `X.isoSpec.hom`. It is left adjoint to global sections (`affineTildeAdjunction`) and fully
faithful, so the unit `M ⟶ Γ(M̃, ⊤)` is an isomorphism; and on a Noetherian affine scheme it sends
finite modules to coherent sheaves and realizes a surjection of finite modules as a sheaf quotient
by an ideal power.

In the other direction, a coherent module on a Noetherian affine scheme has finite global
sections, and a module annihilated by `I ^ n` on global sections has `I ^ n M = 0` as sheaves.

## Main definitions

* `Stacks.Coherent.affineRestrictionEquivalence` — restriction along `X.isoSpec.hom` as an
  equivalence `(Spec Γ(X, ⊤)).Modules ≌ X.Modules`.
* `Stacks.Coherent.affineTilde` — the quasi-inverse of global sections.
* `Stacks.Coherent.affineTildeAdjunction` — its adjunction with global sections.

## Main results

* `Stacks.Coherent.coherentAdicTerm_finiteSections` — a coherent module on a Noetherian affine
  scheme has finite global sections.
* `Stacks.Coherent.affineQuasicoherentSectionsFullyFaithful` — global sections are fully faithful
  on quasi-coherent modules.
* `Stacks.Coherent.affineTildeSectionsIso` — the unit of the adjunction is an isomorphism.
* `Stacks.Coherent.affine_idealPowerMultiple_eq_bot` — a module whose global sections are
  annihilated by `I ^ n` has `I ^ n M = 0`.
* `Stacks.Coherent.affineTildeQuotientIso` — a surjection of modules with kernel `I ^ n` becomes,
  after `affineTilde`, the sheaf quotient by the `n`-th ideal-power multiple.
* `Stacks.Coherent.affineTilde_coherent` — `affineTilde` carries finite modules to coherent
  sheaves.

## Implementation notes

The affine scheme is used as given rather than replaced by a spectrum, so two restrictions appear:
`X.isoSpec.hom : X ⟶ Spec Γ(X, ⊤)` and its inverse `(isAffineOpen_top X).fromSpec`. They are the
same morphism up to `IsAffineOpen.fromSpec_top`, which is what makes
`affineRestrictionEquivalence` an equivalence.

## References

* [Stacks Project, Tag 087W](https://stacks.math.columbia.edu/tag/087W)
* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace Stacks.Coherent

/-! ### Bridging instances for the scalar action on sections

The module structure on sections is declared over `X.ringCatSheaf.obj.obj U` in
`Mathlib.Algebra.Category.ModuleCat.Sheaf` and over `Γ(X, U)` in
`Mathlib.AlgebraicGeometry.Modules.Sheaf`, and instance search cannot cross the `TopCat.Sheaf`
definition to see that the two agree. The bridging instances are stated once in
`Completion.IdealPowerQuasicoherent` and re-enabled here. -/

attribute [local instance] Stacks.Algebraization.sectionsModuleΓ
  Stacks.Algebraization.sectionsModuleΓSheaf

attribute [local instance] Stacks.Algebraization.sectionsSMulCommClassΓ

/-- Being of finite type is invariant under isomorphism, at the universe instantiation that
`X.Modules` for `X : Scheme.{u}` requires. -/
public theorem isFiniteType_of_iso_local {X : Scheme.{u}} {M N : X.Modules}
    (e : M ≅ N) (hM : M.IsFiniteType) : N.IsFiniteType := by
  obtain ⟨σ, hσ⟩ : ∃ σ : M.LocalGeneratorsData.{u, u, u, u}, σ.IsFiniteType :=
    hM.exists_localGeneratorsData
  let τ : N.LocalGeneratorsData.{u, u, u, u} := {
    I := σ.I
    X := σ.X
    coversTop := σ.coversTop
    generators := fun i => (σ.generators i).equivOfIso
      ((SheafOfModules.overFunctor X.ringCatSheaf (σ.X i)).mapIso e) }
  exact SheafOfModules.IsFiniteType.mk (M := N) ⟨τ, ⟨fun i => ⟨(hσ.isFiniteType i).finite⟩⟩⟩

/-- Pullback along an isomorphism of schemes is an equivalence on modules. -/
public alias pullback_isEquivalence_of_iso :=
  AlgebraicGeometry.isEquivalence_modulesPullback_of_iso

/-- A map out of `M` whose target is annihilated by `I ^ n` on every affine open kills the
subsheaf `I ^ n M`: the subsheaf is contained in the sectionwise kernel. -/
public theorem idealPowerMultiple_le_kernelSubmodule {X : Scheme.{u}}
    (I : X.IdealSheafData) (n : ℕ) {M N : X.Modules} (f : M ⟶ N)
    (h : ∀ U : X.affineOpens, I.ideal U ^ n •
      (⊤ : Submodule Γ(X, U) Γ(N, U)) = ⊥) :
    Stacks.Algebraization.idealPowerMultiple I n M ≤ Stacks.Algebraization.kernelSubmodule f := by
  apply (Stacks.Algebraization.idealPowerMultiple_le_iff _ _ _ _).mpr
  intro U
  apply Submodule.smul_le.mpr
  intro a ha x _
  rw [Stacks.Algebraization.kernelSubmodule_toSubmodule_obj]
  change f.app U.1 (a • x) = 0
  rw [Scheme.Modules.Hom.app_smul]
  simpa only [h U, Submodule.mem_bot] using
    Submodule.smul_mem_smul ha (Submodule.mem_top (x := f.app U.1 x))

end Stacks.Coherent

end
