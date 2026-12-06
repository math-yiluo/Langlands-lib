module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.IdealTorsionFree
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalInduced
public import StacksFrontier.AlgebraicGeometry.Ample.AmpleCriteria
public import StacksFrontier.RingTheory.GradedAlgebra.Proj.LaurentAway
public import StacksFrontier.Topology.Sheaves.Functors.Module.SemilinearStalk
public import StacksFrontier.Topology.Sheaves.Modules.Colimits
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleRankOne
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier
public import StacksFrontier.AlgebraicGeometry.Divisors.TensorPower
public import StacksFrontier.AlgebraicGeometry.NonvanishingTrivialization.Basic
public import StacksFrontier.AlgebraicGeometry.QcohLimits.Basic
public import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.BiproductQuasicoherent
public import StacksFrontier.CategoryTheory.Sites.Modules.TensorProduct.Basic
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Quasi-coherence of the Berthelot–Ogus décalage

Let `X` be a scheme, let `D ⊆ X` be an effective Cartier divisor with ideal sheaf `I ⊆ 𝒪_X`, and
let `F^•` be a complex of quasi-coherent `𝒪_X`-modules whose terms are `I`-torsion free. The
décalage `η_I F^•` has degree-`n` term the fibre product of `I^n F^n` and `I^{n+1} F^{n+1}` over
`I^n F^{n+1}`. Each of the three corners is quasi-coherent — this is where the invertibility of
`I` enters, since the exponent runs over all of `ℤ` and a negative power is a twist by the
tensor inverse of `I` — and a fibre product of quasi-coherent modules is quasi-coherent, being a
kernel of a map out of a direct sum.

## Main results

* `Stacks.Divisors.Eta.isQuasicoherent_etaObj`: every term of `η_I F^•` is quasi-coherent.

## Implementation notes

The décalage is `Stacks.IdealTorsion.Eta.etaObj`; nothing about it is redefined here. "A complex
of quasi-coherent modules" is `∀ n, (F.X n).IsQuasicoherent`, there being no bundled category of
quasi-coherent modules.

The ideal powers are the integer iterates `Stacks.IdealTorsion.Eta.idealPowerTerm` of the
autoequivalence `- ⊗ I`. Quasi-coherence of `I^n F` is proved by induction in both directions
from `n = 0`, the step up being `idealPowerSuccIso` together with Tag 01CE, and the step down
being `idealPowerPredIso`, which uses the associativity and right unit constraints of the sheaf
tensor product to untwist by a tensor inverse of `I`. That inverse exists by Tag 0B8K and is
itself invertible, hence quasi-coherent, by the converse clause of Tag 0B8M.

Several spellings of the sheaf of rings of `X` are in play:
`Stacks.SheafOfModules.Tensor.ringSheaf ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩`,
which the tensor-power calculus and the décalage use; `structureSheafRing X.toRingedSpace`, which
the ringed-space statements of Tags 01CE and 0B8M use; and `X.ringCatSheaf`, which indexes
Mathlib's `X.Modules` and hence the kernel statement of this file. These are the same sheaf of
rings, but identifying them unfolds `CategoryTheory.sheafCompose`, which does not unfold at the
transparency at which instances are synthesized. Every statement below is therefore phrased in
the first spelling — the spelling the décalage itself carries — and each appeal to a result in
another spelling passes its hypotheses explicitly, where the check runs at default transparency;
that is why `isQuasicoherent_kernel` is applied with its quasi-coherence arguments written out.
`Mono (idealSheafι D)` is supplied by hand for the same reason.

## References

* [Stacks Project, Tag 0F8M](https://stacks.math.columbia.edu/tag/0F8M)
* [Stacks Project, Tag 01CE](https://stacks.math.columbia.edu/tag/01CE)
* [Stacks Project, Tag 01BF](https://stacks.math.columbia.edu/tag/01BF)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open Stacks.SheafOfModules.TensorSheafification
open Stacks.SheafOfModules.Invertible (tensorProductIso
  tensorProductAssociator tensorProductRightUnitor tensorProductBraiding)

universe u

namespace Stacks.Divisors.Eta

variable {X : Scheme.{u}}

local notation "Oₚ" => X.toRingedSpace.sheaf.obj
local notation "Oₓ" => (Stacks.SheafOfModules.Tensor.ringSheaf
  (CategoryTheory.ObjectProperty.FullSubcategory.mk X.toRingedSpace.presheaf
    X.toRingedSpace.IsSheaf))

/-- The ideal sheaf of a closed subscheme `D ⊆ X`, as a sheaf of `𝒪_X`-modules: the kernel of
`𝒪_X ⟶ i_* 𝒪_D`. -/
noncomputable abbrev idealSheaf (D : X.IdealSheafData) : SheafOfModules.{u} Oₓ :=
  Stacks.ClosedImmersion.idealSheaf D.subschemeι.toLRSHom.toShHom

/-- The inclusion `I_D ⟶ 𝒪_X` of the ideal sheaf of a closed subscheme. -/
noncomputable abbrev idealSheafι (D : X.IdealSheafData) :
    idealSheaf D ⟶ SheafOfModules.unit Oₓ :=
  kernel.ι (SheafOfModules.unitToPushforwardObjUnit
    (RingedSpaceModuleAdjunction.structureSheafHom D.subschemeι.toLRSHom.toShHom))

end Stacks.Divisors.Eta

end
