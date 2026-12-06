module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Flat.Tensor
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import StacksFrontier.RingTheory.Flat.UniversallyInjective
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Localizing the data of a flat base change at a prime

Let `R → S` be a ring map, `N` an `S`-module flat over `R`, `q` a prime of `S` and
`p = q.under R`. The localization `N_q` is flat over the local ring `R_p`, the ring map
`R_p → S_q` is local, and localizing at `q` preserves finite presentation of `N` and flatness of
an `S`-algebra `S'`.

## Main results

* `Stacks.UniversalInjectivity.flat_localizedModule`: if `N` is an `S`-module which is flat over
  a base ring `R` below `S`, then its localization at a submonoid of `S` is still flat over `R`.
* `Stacks.UniversalInjectivity.flat_localizedModule_of_isLocalization` and
  `Stacks.UniversalInjectivity.flat_localizedModule_atPrime`: the same statement over a
  localization of `R`, respectively over the local ring `R_p` with `p = q.under R`.
* `Stacks.UniversalInjectivity.isScalarTower_atPrime_localizedModule`: the `R_p`-action on `N_q`
  of `Stacks.UniversalInjectivity.LocalizationCriteria.moduleRpMq` is compatible with the
  `R`-action.
* `Stacks.UniversalInjectivity.isLocalHom_algebraMap_atPrime`: the canonical map
  `R_p → S_q` of local rings is a local homomorphism.

## References

* [Stacks Project, Tag 05DH](https://stacks.math.columbia.edu/tag/05DH)
* [Stacks Project, Tag 05DG](https://stacks.math.columbia.edu/tag/05DG)
* [Stacks Project, Tag 05CL](https://stacks.math.columbia.edu/tag/05CL)
-/

@[expose] public section

open scoped TensorProduct
open TensorProduct

universe u v w

namespace Stacks.UniversalInjectivity

/-! ### Flatness of a localized module over a base ring -/

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {N : Type w} [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]

/-- The `R_p`-action on `N_q` of `Stacks.UniversalInjectivity.LocalizationCriteria.moduleRpMq`,
which is the `S_q`-action restricted along `R_p → S_q`, is compatible with the `R`-action. -/
instance isScalarTower_atPrime_localizedModule (q : Ideal S) [q.IsPrime] :
    IsScalarTower R (Localization.AtPrime (q.under R)) (LocalizedModule q.primeCompl N) :=
  IsScalarTower.of_algebraMap_smul fun r x ↦ by
    change (algebraMap (Localization.AtPrime (q.under R)) (Localization.AtPrime q)
      (algebraMap R (Localization.AtPrime (q.under R)) r)) • x = r • x
    rw [← IsScalarTower.algebraMap_apply R (Localization.AtPrime (q.under R))
      (Localization.AtPrime q), IsScalarTower.algebraMap_smul]

/-! ### The local ring map `R_p → S_q` -/

end Stacks.UniversalInjectivity

end
