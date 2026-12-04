import Langlands.TraceFormula.CyclicSpecialPlace
import Langlands.Automorphic.Unramified.WeakTransfer
import Langlands.Automorphic.AssociatedFactorStatement
import Langlands.Automorphic.ArithmeticTransportRelation
import Langlands.BaseChange.Norm
import Langlands.Global.HeckeCharacterNormKernel

/-!
# Cyclic base change of a cuspidal class with two special supercuspidal places

Statement only (no proof). Let `L/K` be a cyclic algebra of degree `l` with generator `σ`
over a number field, every infinite place of `K` split with cyclic shift action, and `η` a Hecke
character of `K` with kernel the norms from `L`. A cuspidal realization `S` of `GL_{r+1}` over
`K` with unitary central character, with a liftable supercuspidal component at a special place
`v₁` and a supercuspidal component at a second special place `v₂`, has a weak base change to a
cuspidal realization `T` over `L` with unitary central character whose class is stable under
`σ`.

The argument is the comparison of the simple trace formula of `GL_{r+1}` over `K` with the
simple twisted trace formula over `L` (Arthur–Clozel (1989), Chapter 1, §6.3, printed
pp. 54–57; Henniart–Lemaire (2011), II.6, printed pp. 119–135). The paired Markdown writes it
out place by place, names the Library theorems that carry each step and the inputs at a
non-split first place that are statements without proof in the Library, and lists the
existing statements that are instances.
-/

noncomputable section

universe u uV uW

set_option autoImplicit false

open Langlands.Global Langlands.Automorphic Langlands.BaseChange
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)

namespace Langlands.TraceFormula

/-- **Cyclic base change with two special supercuspidal places.** Let `K` and `L` be number
fields in one universe with compact adele quotients, `L` a cyclic `K`-algebra of degree `l`
with generator `σ` (`IsCyclicAlgebra σ l`), every infinite place of `K` split in `L` with `σ`
acting as the cyclic shift, and `η` a Hecke character of `K` whose kernel is the group of norms
from the idele classes of `L` (`η.HasNormKernel L`). Let `S` be a cuspidal operator realization
of `GL_{r+1}` over `K` with unitary central character, and `v₁ ≠ v₂` finite places of `K`
special for `σ` and `l` (`IsCyclicSpecialPlace`) such that `S` has a liftable supercuspidal
component at `v₁` (`HasLiftableSupercuspidalComponent`: supercuspidal, and, if `v₁` has a
single place of `L` above it, not isomorphic to its twist by `η_{v₁} ∘ det`) and a supercuspidal
component at `v₂`. Then there is a cuspidal operator realization `T` of `GL_{r+1}` over `L`
with unitary central character whose class is a weak base change of the class of `S` and is
stable under `σ`. -/
def CuspidalCyclicBaseChangeLiftAtSpecialPlacesStatement : Prop :=
  ∀ (K : Type u) (L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
    (σ : L ≃ₐ[K] L) (l : ℕ), IsCyclicAlgebra σ l →
    (∀ u : NumberField.InfinitePlace K, IsCyclicShiftSplit K L u.Completion σ l) →
    ∀ η : HeckeCharacter K, η.HasNormKernel L →
    ∀ (r : ℕ) (S : CuspidalOperatorRealization K r), HasUnitaryCentralCharacter S →
    ∀ v₁ v₂ : Langlands.Global.FinitePlace K, v₁ ≠ v₂ →
      IsCyclicSpecialPlace σ l v₁ → IsCyclicSpecialPlace σ l v₂ →
      CuspidalOperatorRealization.HasLiftableSupercuspidalComponent.{u, u, uV} S L η v₁ →
      CuspidalOperatorRealization.IsoClass.HasSupercuspidalComponent.{u, uV} S.isoClass v₂ →
      ∃ T : CuspidalOperatorRealization L r, HasUnitaryCentralCharacter T ∧
        CuspidalOperatorRealization.IsoClass.IsWeakBaseChangeOf.{u, u, uV, uW}
          T.isoClass S.isoClass ∧
        T.isoClass.IsGaloisStable σ

end Langlands.TraceFormula
