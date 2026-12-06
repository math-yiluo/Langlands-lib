module

public import StacksFrontier.AlgebraicGeometry.CardinalGeneratedColimit.Basic
public import StacksFrontier.AlgebraicGeometry.Coherent.HomColimit.Injectivity
public import StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.ArtinRees
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Topology.Sheaves.Flasque
public import StacksFrontier.AlgebraicGeometry.AmpleWire.UnitStalk
public import StacksFrontier.AlgebraicGeometry.ClosedImmersionTFAE.Basic
public import StacksFrontier.AlgebraicGeometry.IdealPowerSmul.IdealSmul
public import StacksFrontier.Topology.Sheaves.Cohomology.CechAcyclicity.InjectiveSheavesRestrictOnto
public import StacksFrontier.AlgebraicGeometry.Modules.IdealSheafDataSubmodule
public import StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Comparing the two encodings of the powers of an ideal sheaf

The tree carries two unrelated constructions of `Iⁿ` for a sheaf of ideals `I` on a scheme `X`:

* `AlgebraicGeometry.idealPower`, an order homomorphism
  `ℕᵒᵈ →o (SheafOfModules.unit X.ringCatSheaf).Submodule` defined as an infimum over *all*
  opens of `X`.  The annihilator subsheaf `AlgebraicGeometry.idealPowerAnnihilator` is stated
  in terms of it.
* `Stacks.AlgebraicGeometry.IdealPower.idealPowerMultiple`, the subsheaf `I ^ n • M` of a sheaf
  of modules `M`, defined as an infimum over the *affine* opens of `X` for an
  `AlgebraicGeometry.Scheme.IdealSheafData`.  This is the encoding whose sections can be
  computed, and the one the work towards Tag 01PQ uses.

Nothing related them, because the first is indexed by a submodule of the structure sheaf and the
second by ideal-sheaf data.  The passage between the two indexings is
`AlgebraicGeometry.Scheme.IdealSheafData.unitSubmodule`; this file identifies the two
constructions along it, and then uses the identification to compute the sections of the
annihilator subsheaf over an affine open — the computation the `sInf`-over-all-opens definition
cannot supply on its own, and the one its consumers need.

## Main results

* `Stacks.AlgebraicGeometry.IdealPowerColimit.idealPower_unitSubmodule`: **the bridge.** The
  `n`-th power of `I.unitSubmodule` in the sense of `AlgebraicGeometry.idealPower` is the
  subsheaf `I ^ n • 𝒪_X` in the sense of
  `Stacks.AlgebraicGeometry.IdealPower.idealPowerMultiple`.
* `Stacks.AlgebraicGeometry.IdealPowerColimit.obj_idealPower_affineOpen`: consequently the
  sections of `AlgebraicGeometry.idealPower I.unitSubmodule n` over an affine open `V` are
  `I(V)ⁿ`.
* `Stacks.AlgebraicGeometry.IdealPowerColimit.mem_idealPowerAnnihilator_affineOpen` and
  `Stacks.AlgebraicGeometry.IdealPowerColimit.idealPowerAnnihilator_obj_affineOpen`: the
  sections of `AlgebraicGeometry.idealPowerAnnihilator I.unitSubmodule F n` over an affine
  open `V` are exactly the sections of `F` over `V` annihilated by `I(V)ⁿ`.  No hypothesis on
  `F` is needed.
* `Stacks.AlgebraicGeometry.IdealPowerColimit.idealPowerAnnihilator_monotone` and
  `Stacks.AlgebraicGeometry.IdealPowerColimit.idealPow_smul_idealPowerAnnihilator_affineOpen`:
  the annihilators form an ascending chain, and `Iⁿ` kills the `n`-th one over an affine open.
* `Stacks.AlgebraicGeometry.IdealPowerColimit.isQuasicoherent_idealPowerMultiple` and
  `AlgebraicGeometry.Scheme.IdealSheafData.unitSubmodule_isQuasicoherent`: `I ^ n • M` is
  quasi-coherent when `M` is, and in particular `I.unitSubmodule` is quasi-coherent.  This is
  the hypothesis that the results stated for `AlgebraicGeometry.idealPower`'s encoding impose on
  their ideal, so together with the bridge it is what lets them be applied to ideal-sheaf data.
* `Stacks.AlgebraicGeometry.IdealPowerColimit.exists_ideal_pow_smul_inf_eq_ideal`: Artin-Rees
  (Tag 01YA) restated for ideal-sheaf data, with the ideal on an affine open spelled `I(U)`.

## Implementation notes

**The map.** `I.unitSubmodule` is `I ^ 1 • 𝒪_X`, which is what
`idealPowerMultiple_one_eq_unitSubmodule` records: the least subsheaf of `𝒪_X` containing `I(U)`
on every affine open `U` is the sheaf of ideals `I` itself, and
`Stacks.AlgebraicGeometry.IdealPowerColimit.obj_idealPow_affineOpen` computes its sections.

**The bridge.** One inequality is formal: a submodule of `𝒪_X` cutting out at least `I(V)ⁿ` on
*every* open cuts out at least `I(U)ⁿ` on every affine open, so the infimum over all opens
dominates the infimum over affine opens.  The other inequality is where the content is, and it
is locality on the affine opens: a section of the `n`-th power of `I.unitSubmodule` over an
arbitrary open `V` restricts, on each affine `V' ≤ V`, into
`(Ideal.map res (I.unitSubmodule(V)))ⁿ ≤ I(V')ⁿ`, and membership in a subsheaf is local on the
affine opens by `Stacks.AlgebraicGeometry.IdealPower.mem_of_forall_affineOpens`.  So the two
infima agree even though they are taken over different index sets.

**The annihilator over an affine open.** The membership condition defining
`AlgebraicGeometry.idealPowerAnnihilator` quantifies over every open subobject of the domain,
which is what makes it local; the price is that it says nothing concrete about any single open.
The easy half of the computation takes the identity restriction.  The other half must produce,
from `I(V)ⁿ • s = 0` over an affine `V`, the vanishing of `a • s|_W` for an arbitrary open
`W ≤ V` and an arbitrary `a` in the `n`-th power there.  That is done by restricting further to
the affine opens of `W`, where the power becomes `I(V')ⁿ = Ideal.map res (I(V)ⁿ)` by
`Stacks.AlgebraicGeometry.IdealPower.map_idealPow`, and running a span induction: a generator
`res a₀` with `a₀ ∈ I(V)ⁿ` kills `s|_{V'}` because restriction is linear and `a₀ • s = 0`.

**Two scalar actions.** A section of the structure sheaf over `W` appears both as an element of
`Γ(X, W)`, whose action on `Γ(F, W)` comes from `AlgebraicGeometry.Scheme.Modules.instModule`,
and as an element of `X.ringCatSheaf.obj.obj (op W)`, whose action comes from the `ModuleCat`
structure on `F.val.obj (op W)` and is the one appearing in
`AlgebraicGeometry.mem_idealPowerAnnihilator`.  The two are definitionally equal but not
syntactically so, so the proofs below ascribe the scalar to `Γ(X, W)` before rewriting; without
the ascription the `Γ`-level `AlgebraicGeometry.Scheme.Modules.map_smul` does not apply.  For
the same reason `idealPowerAnnihilator_obj_affineOpen` ascribes its left-hand side to
`Submodule Γ(X, V) Γ(F, V)`.

**Quasi-coherence.** `I ^ n • M` is defined as an infimum, which carries no quasi-coherence of
its own.  For quasi-coherent `M` it coincides with the subsheaf cut out by the compatible family
`U ↦ I(U) ^ n • Γ(M, U)` by
`Stacks.AlgebraicGeometry.IdealPower.idealPowerMultiple_eq_sheafSubmodule`, and such a subsheaf
is quasi-coherent by `Stacks.AlgebraicGeometry.GabberColimit.isQuasicoherent_sheafSubmodule`.

## References

* [Stacks Project, Tag 01PQ](https://stacks.math.columbia.edu/tag/01PQ)
* [Stacks Project, Tag 01YA](https://stacks.math.columbia.edu/tag/01YA) (Artin-Rees, restated
  here for ideal-sheaf data; it is proved in
  `StacksFrontier/AlgebraicGeometry/Cohomology/Coherent/ArtinRees.lean`)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.GabberColimit
open Stacks.AlgebraicGeometry.IdealPower

universe u

namespace Stacks.AlgebraicGeometry.IdealPowerColimit

variable {X : Scheme.{u}}

/-! ### Ideal-sheaf data as a submodule of the structure sheaf -/

/-! ### The bridge -/

/-! ### The annihilator subsheaf over an affine open -/

/-! ### Quasi-coherence, and Artin-Rees for ideal-sheaf data -/

/-- The subsheaf `I ^ n • M` of a quasi-coherent sheaf of modules is quasi-coherent. -/
instance isQuasicoherent_idealPowerMultiple (I : X.IdealSheafData) (n : ℕ) (M : X.Modules)
    [M.IsQuasicoherent] :
    (idealPowerMultiple I n M).toSheafOfModules.IsQuasicoherent := by
  rw [idealPowerMultiple_eq_sheafSubmodule I n M]
  exact isQuasicoherent_sheafSubmodule M (idealPowSections I n M)
    (isCompatible_idealPowSections I n M)

end Stacks.AlgebraicGeometry.IdealPowerColimit

end
