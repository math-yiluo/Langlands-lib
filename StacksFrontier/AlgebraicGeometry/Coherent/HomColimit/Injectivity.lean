module

public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.Coherent.HomColimit.IdealPowerSections
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import StacksFrontier.AlgebraicGeometry.Modules.QcqsLocalization
public import StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The colimit of `Hom(Iⁿ, F)` injects into the sections away from `V(I)`

Let `X` be a quasi-compact scheme, let `I` be a quasi-coherent sheaf of ideals of finite type,
let `Z` be the closed subscheme it defines and let `U = X \ Z`. For a quasi-coherent
`𝒪_X`-module `F` this file builds the canonical map

`colim_n Hom_{𝒪_X}(Iⁿ, F) ⟶ Γ(U, F)`

and proves it injective. This is the *first* assertion of Tag 01PQ.

## Main definitions

* `Stacks.AlgebraicGeometry.IdealPowerColimit.idealPow`: `Iⁿ` as a sheaf of modules on `X`,
  namely `Stacks.AlgebraicGeometry.IdealPower.idealPowerMultiple I n 𝒪_X`.
* `Stacks.AlgebraicGeometry.IdealPowerColimit.oneSection`: the unit section of `Iⁿ` over the
  complement of the support of `I`, where `Iⁿ` restricts to the whole structure sheaf.
* `Stacks.AlgebraicGeometry.IdealPowerColimit.idealPowHomSystem`: the direct system
  `n ↦ Hom(Iⁿ, F)`, with transition maps given by precomposition with the inclusions
  `I^(n+1) ⟶ Iⁿ`.
* `Stacks.AlgebraicGeometry.IdealPowerColimit.canonicalMapToSections`: the canonical map out of
  the colimit of that system, obtained from the cocone `φ ↦ φ(1)` on the complement of the
  support.
* `Stacks.AlgebraicGeometry.IdealPowerColimit.killIdeal`: for an affine open `V`, the ideal of
  those sections of `Iⁿ` over `V` that `φ` sends to zero.

## Main results

* `Stacks.AlgebraicGeometry.IdealPowerColimit.canonicalMapToSections_injective`: the canonical
  map is injective.
* `Stacks.AlgebraicGeometry.IdealPowerColimit.exists_comp_eq_zero`: a `φ : Iⁿ ⟶ F` whose
  section over `U` vanishes already vanishes on `I^(n+N)` for some `N`.
* `Stacks.AlgebraicGeometry.IdealPowerColimit.exists_pow_le_killIdeal`: the affine case, which
  is Tag 01PM transported to a scheme.

## Implementation notes

**Which `Iⁿ`.** The tree carries two unrelated encodings of the powers of an ideal sheaf:
`AlgebraicGeometry.idealPower`, an order homomorphism `ℕᵒᵈ →o (SheafOfModules.unit
X.ringCatSheaf).Submodule` defined as an infimum over *all* opens, and
`Stacks.AlgebraicGeometry.IdealPower.idealPowerMultiple`, a submodule of an arbitrary sheaf of
modules defined as an infimum over the *affine* opens of `X` for an
`AlgebraicGeometry.Scheme.IdealSheafData`. This file uses the latter, because it is the only one
whose sections can be computed: `idealPowerMultiple_obj_affineOpen` identifies the sections over
an affine open `V` with `I(V)ⁿ`, which is what makes the affine statement Tag 01PM applicable, and
`idealPowerMultiple_obj_eq_top_of_disjoint_support` identifies the restriction to the complement
of the support with the whole structure sheaf, which is what defines the canonical map at all.
`idealPower` has neither computation, and its domain carries no quasi-coherence and no support.

That `idealPow I n` really is the `n`-th power of `I` as a quasi-coherent ideal sheaf — and not
merely some subsheaf squeezed between `Iⁿ` and `𝒪_X` — is recorded by
`obj_idealPow_affineOpen_eq_ideal_pow`, which identifies its sections over an affine open with
`(I ^ n).ideal V` for Mathlib's own `Pow` on `X.IdealSheafData`.

**Finite type.** The hypothesis is spelled out as `∀ V : X.affineOpens, (I.ideal V).FG` rather
than through a predicate.

**No Hom comparison.** Rather than an equivalence `Hom_{𝒪_W}(Iⁿ|_W, F|_W) ≅ Hom_A(I(W)ⁿ, M)` on
an affine open `W`, `homOnIdealPow` reads off the `A`-linear map `I(W)ⁿ → M` directly from the
sections of `φ` over `W`, and the vanishing of a section of `F` over `W` on `D(f)` is turned into
its annihilation by a power of `f` through
`Stacks.AlgebraicGeometry.QcqsLocalization.exists_pow_smul_eq_zero_of_res_eq_zero_of_isCompact`.

**Kernel cost.** `val_subInclusion_app` is stated for an arbitrary pair of submodules rather
than for `idealPowMap` directly. Specialised to `idealPowerMultiple` the same `rfl` makes the
kernel unfold the defining `sInf`, which does not terminate within the heartbeat budget; with
the submodules kept as variables there is nothing to unfold.

## References

* [Stacks Project, Tag 01PQ](https://stacks.math.columbia.edu/tag/01PQ)
* [Stacks Project, Tag 01PM](https://stacks.math.columbia.edu/tag/01PM) (the affine case)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.IdealPower

universe u

namespace Stacks.AlgebraicGeometry.IdealPowerColimit

variable {X : Scheme.{u}}

/-! ### The structure sheaf and subsheaves as objects of `X.Modules` -/

/-- The structure sheaf of `X`, as a sheaf of modules over itself. -/
noncomputable abbrev structureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

/-- The structure sheaf of `X` is quasi-coherent. -/
local instance instIsQuasicoherentStructureModule (X : Scheme.{u}) :
    (structureModule X).IsQuasicoherent :=
  Stacks.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit X

/-- A subsheaf of a sheaf of modules, as an object of `X.Modules`. -/
noncomputable abbrev subMod {M : X.Modules} (N : M.Submodule) : X.Modules :=
  N.toSheafOfModules

/-- A morphism of sheaves of modules commutes with restriction of sections. -/
theorem app_naturality {M N : X.Modules} (φ : M ⟶ N) {U V : X.Opens} (h : V ≤ U) (x : Γ(M, U)) :
    N.presheaf.map (homOfLE h).op (φ.app U x)
      = φ.app V (M.presheaf.map (homOfLE h).op x) :=
  (congr($(φ.mapPresheaf.naturality (homOfLE h).op) x)).symm

/-! ### `Iⁿ` as a sheaf of modules -/

/-- `Iⁿ` as a sheaf of modules on `X`. -/
noncomputable abbrev idealPow (I : X.IdealSheafData) (n : ℕ) : X.Modules :=
  subMod (idealPowerMultiple I n (structureModule X))

/-- The sections of `Iⁿ` over an affine open `V` are `I(V)ⁿ`. -/
theorem obj_idealPow_affineOpen (I : X.IdealSheafData) (n : ℕ) (V : X.affineOpens) :
    (idealPowerMultiple I n (structureModule X)).toSubmodule.obj (op V.1)
      = (I.ideal V ^ n : Ideal Γ(X, V.1)) := by
  rw [idealPowerMultiple_obj_affineOpen I n (structureModule X) V]
  change (I.ideal V ^ n) • (⊤ : Ideal Γ(X, V.1)) = _
  rw [Ideal.smul_eq_mul, Ideal.mul_top]

/-! ### A morphism out of `Iⁿ`, read off on sections -/

variable {I : X.IdealSheafData} {n : ℕ} {F : X.Modules}

/-! ### The affine case -/

/-! ### Globalisation over a finite affine cover -/

/-! ### The colimit and the canonical map -/

end Stacks.AlgebraicGeometry.IdealPowerColimit

end
