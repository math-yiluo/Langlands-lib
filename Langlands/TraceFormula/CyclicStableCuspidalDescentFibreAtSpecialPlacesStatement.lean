import Langlands.TraceFormula.CyclicSpecialPlace
import Langlands.Automorphic.Unramified.WeakTransfer
import Langlands.Automorphic.AssociatedFactorStatement
import Langlands.Automorphic.ArithmeticTransportRelation
import Langlands.Automorphic.FiniteOrderDeterminantTwist
import Langlands.BaseChange.Norm
import Langlands.Global.HeckeCharacterNormKernel

/-!
# The fibre of the descent of a stable cuspidal class with two special supercuspidal places

Statement only (no proof). Under the hypotheses of
`CyclicStableCuspidalDescentAtSpecialPlacesStatement`, and for a Hecke character `η` of `K`
whose kernel is the group of norms from `L`: there is a cuspidal class `c` over `K` of which the
class of `T` is a weak base change, the twists of `c` by `ηⁱ ∘ det` for `i < l` exist, and the
cuspidal classes over `K` of which the class of `T` is a weak base change are exactly these
twists. These are the first three clauses of `CyclicStableDescentTCStatement`.

The fourth clause of that statement, that the `l` twists are pairwise distinct, is left out:
its argument needs the pair multiplicity of a cyclic weak base change in general universes,
which the Library proves only for fields in `Type`. The paired Markdown gives the argument of
the three clauses and the Library theorems that carry it.
-/

noncomputable section

universe u uV uW

set_option autoImplicit false

open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic Langlands.BaseChange
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)

namespace Langlands.TraceFormula

/-- **The fibre of the descent with two special supercuspidal places.** Let `K` and `L` be
number fields in one universe with compact adele quotients, `L` a cyclic `K`-algebra of degree
`l` with generator `σ` (`IsCyclicAlgebra σ l`), every infinite place of `K` split in `L` with
`σ` acting as the cyclic shift, and `η` a Hecke character of `K` whose kernel is the group of
norms from the idele classes of `L` (`η.HasNormKernel L`). Let `T` be a cuspidal operator
realization of `GL_{r+1}` over `L` with unitary central character whose class is stable under
`σ`, and `v₁ ≠ v₂` finite places of `K` special for `σ` and `l` (`IsCyclicSpecialPlace`) such
that the class of `T` has a supercuspidal component at every place of `L` above `v₁` and above
`v₂`. Then there is a cuspidal class `c` of `GL_{r+1}` over `K` such that

* the class of `T` is a weak base change of `c`;
* for every `i < l` the twist of `c` by `ηⁱ ∘ det` exists: some cuspidal class `c'` satisfies
  `IsFiniteOrderDeterminantTwist (η ^ i) c c'`;
* a cuspidal class `c'` over `K` has the class of `T` as a weak base change exactly when
  `IsFiniteOrderDeterminantTwist (η ^ i) c c'` for some `i < l`. -/
def CyclicStableCuspidalDescentFibreAtSpecialPlacesStatement : Prop :=
  ∀ (K : Type u) (L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
    (σ : L ≃ₐ[K] L) (l : ℕ), IsCyclicAlgebra σ l →
    (∀ u : NumberField.InfinitePlace K, IsCyclicShiftSplit K L u.Completion σ l) →
    ∀ η : HeckeCharacter K, η.HasNormKernel L →
    ∀ (r : ℕ) (T : CuspidalOperatorRealization L r), HasUnitaryCentralCharacter T →
      T.isoClass.IsGaloisStable σ →
    ∀ v₁ v₂ : Langlands.Global.FinitePlace K, v₁ ≠ v₂ →
      IsCyclicSpecialPlace σ l v₁ → IsCyclicSpecialPlace σ l v₂ →
      (∀ w : FinitePlacesAbove L v₁,
        CuspidalOperatorRealization.IsoClass.HasSupercuspidalComponent.{u, uW} T.isoClass w.1) →
      (∀ w : FinitePlacesAbove L v₂,
        CuspidalOperatorRealization.IsoClass.HasSupercuspidalComponent.{u, uW} T.isoClass w.1) →
      ∃ c : CuspidalOperatorRealization.IsoClass K r,
        CuspidalOperatorRealization.IsoClass.IsWeakBaseChangeOf.{u, u, uV, uW} T.isoClass c ∧
        (∀ i < l, ∃ c' : CuspidalOperatorRealization.IsoClass K r,
          CuspidalOperatorRealization.IsoClass.IsFiniteOrderDeterminantTwist (η ^ i) c c') ∧
        (∀ c' : CuspidalOperatorRealization.IsoClass K r,
          CuspidalOperatorRealization.IsoClass.IsWeakBaseChangeOf.{u, u, uV, uW}
              T.isoClass c' ↔
            ∃ i < l,
              CuspidalOperatorRealization.IsoClass.IsFiniteOrderDeterminantTwist (η ^ i) c c')

end Langlands.TraceFormula
