import Langlands.TraceFormula.CyclicFieldGlobalizationStatement
import Langlands.Automorphic.Unramified.NonsplitTwistStablePair

/-!
# Special places for cyclic base change by simple trace formulas

Two predicates used by the statements of cyclic base change of cuspidal classes with two
special supercuspidal places.

* `IsCyclicSpecialPlace σ l v`: the finite place `v` of `K` splits in `L` with `id ⊗ σ` acting
  as the cyclic shift on `K_v ⊗_K L ≅ K_vˡ`, or the degree `l` is prime. In prime degree every
  finite place splits with cyclic shift action or has a single place above it
  (`primeCyclicFinitePlaceDichotomy`).
* `CuspidalOperatorRealization.HasLiftableSupercuspidalComponent S L η v`: the class of `S`
  has a supercuspidal component at `v`, and, if `v` has a single place of `L` above it, no
  spectral presentation of `S` has at `v` a supercuspidal component isomorphic to its twist by
  `η_v ∘ det`.

At a place with a liftable supercuspidal component the simple trace formulas have matching
cusp forms that see the class. The paired Markdown explains the conditions and their origin
in Arthur–Clozel (1989), Chapter III, §4, and Henniart–Lemaire (2011), II.4.12.
-/

noncomputable section

universe uF uE uV

set_option autoImplicit false

open Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped TensorProduct

namespace Langlands.TraceFormula

/-- A finite place `v` of `K` is special for the cyclic `K`-algebra `L` of degree `l` with
generator `σ` when `v` splits with cyclic shift action
(`IsCyclicShiftSplit K L (v.adicCompletion K) σ l`) or the degree `l` is prime. In prime degree
a finite place splits with cyclic shift action or has a single place of `L` above it
(`primeCyclicFinitePlaceDichotomy`). -/
def IsCyclicSpecialPlace {K : Type uF} {L : Type uE} [Field K] [NumberField K] [Field L]
    [Algebra K L] (σ : L ≃ₐ[K] L) (l : ℕ) (v : Langlands.Global.FinitePlace K) : Prop :=
  IsCyclicShiftSplit K L (v.adicCompletion K) σ l ∨ l.Prime

end Langlands.TraceFormula

namespace Langlands.Automorphic.CuspidalOperatorRealization

variable {K : Type uF} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}

/-- The cuspidal realization `S` over `K` has a liftable supercuspidal component at the finite
place `v` for the extension `L` and the Hecke character `η`: the class of `S` has a
supercuspidal component at `v`, and, if `v` has a single place of `L` above it, `S` has no
supercuspidal component at `v` isomorphic to its twist by `η_v ∘ det`
(`HasTwistStableSupercuspidalComponent`). -/
def HasLiftableSupercuspidalComponent (S : CuspidalOperatorRealization K r) (L : Type uE)
    [Field L] [NumberField L] [Algebra K L] (η : HeckeCharacter K) (v : FinitePlace K) :
    Prop :=
  IsoClass.HasSupercuspidalComponent.{uF, uV} S.isoClass v ∧
    ((∃ w₀ : FinitePlacesAbove L v, ∀ w, w = w₀) →
      ¬ S.HasTwistStableSupercuspidalComponent.{uF, uV} η v)

end Langlands.Automorphic.CuspidalOperatorRealization
