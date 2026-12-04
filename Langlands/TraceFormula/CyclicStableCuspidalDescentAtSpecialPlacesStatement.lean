import Langlands.TraceFormula.CyclicSpecialPlace
import Langlands.Automorphic.Unramified.WeakTransfer
import Langlands.Automorphic.AssociatedFactorStatement
import Langlands.Automorphic.ArithmeticTransportRelation
import Langlands.BaseChange.Norm

/-!
# Descent of a stable cuspidal class with two special supercuspidal places

Statement only (no proof). Let `L/K` be a cyclic algebra of degree `l` with generator `σ`
over a number field, every infinite place of `K` split with cyclic shift action. A cuspidal
realization `T` of `GL_{r+1}` over `L` with unitary central character, stable under `σ`, with
supercuspidal components at every place above two special places `v₁ ≠ v₂` of `K`, is a weak
base change of a cuspidal realization `S` over `K` with unitary central character. If `vᵢ`
splits with cyclic shift action, then `S` has a supercuspidal component at `vᵢ`.

The supercuspidality conclusion is restricted to split special places. A nonzero trace on a
cusp form forces a supercuspidal component at the place that carries it (Bernstein–Zelevinsky
(1977), §§2.3–2.5). At a split special place the comparison can carry matching cusp forms that
the Library constructs; at a non-split special place matching cusp forms come only from
`TwistedSupercuspidalCuspFormMatchingStatement`, which the Library states without proof, and a
place that carries only elliptic support gives no such detection. In degree one the descent is
the arithmetic pullback along `K ≅ L`, which transports every supercuspidal component. In degree
at least two the argument is the comparison of the simple twisted trace formula over `L` with the
simple trace formula over `K` (Arthur–Clozel (1989), Chapter 1, §6.3, printed pp. 54–57, and
Chapter III, §3 and §6; Henniart–Lemaire (2011), II.6). The paired Markdown writes it out place
by place, names the Library theorems that carry each step and the steps that the Library does
not contain.
-/

noncomputable section

universe u uV uW

set_option autoImplicit false

open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic Langlands.BaseChange
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)

namespace Langlands.TraceFormula

/-- **Descent of a stable cuspidal class with two special supercuspidal places.** Let `K` and
`L` be number fields in one universe with compact adele quotients, `L` a cyclic `K`-algebra of
degree `l` with generator `σ` (`IsCyclicAlgebra σ l`), and every infinite place of `K` split in
`L` with `σ` acting as the cyclic shift. Let `T` be a cuspidal operator realization of
`GL_{r+1}` over `L` with unitary central character whose class is stable under `σ`, and
`v₁ ≠ v₂` finite places of `K` special for `σ` and `l` (`IsCyclicSpecialPlace`) such that the
class of `T` has a supercuspidal component at every place of `L` above `v₁` and above `v₂`.
Then there is a cuspidal operator realization `S` of `GL_{r+1}` over `K` with unitary central
character such that the class of `T` is a weak base change of the class of `S` and, for
`i = 1, 2`, if `vᵢ` splits in `L` with cyclic shift action, then the class of `S` has a
supercuspidal component at `vᵢ`. -/
def CyclicStableCuspidalDescentAtSpecialPlacesStatement : Prop :=
  ∀ (K : Type u) (L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
    (σ : L ≃ₐ[K] L) (l : ℕ), IsCyclicAlgebra σ l →
    (∀ u : NumberField.InfinitePlace K, IsCyclicShiftSplit K L u.Completion σ l) →
    ∀ (r : ℕ) (T : CuspidalOperatorRealization L r), HasUnitaryCentralCharacter T →
      T.isoClass.IsGaloisStable σ →
    ∀ v₁ v₂ : Langlands.Global.FinitePlace K, v₁ ≠ v₂ →
      IsCyclicSpecialPlace σ l v₁ → IsCyclicSpecialPlace σ l v₂ →
      (∀ w : FinitePlacesAbove L v₁,
        CuspidalOperatorRealization.IsoClass.HasSupercuspidalComponent.{u, uW} T.isoClass w.1) →
      (∀ w : FinitePlacesAbove L v₂,
        CuspidalOperatorRealization.IsoClass.HasSupercuspidalComponent.{u, uW} T.isoClass w.1) →
      ∃ S : CuspidalOperatorRealization K r, HasUnitaryCentralCharacter S ∧
        CuspidalOperatorRealization.IsoClass.IsWeakBaseChangeOf.{u, u, uV, uW}
          T.isoClass S.isoClass ∧
        (IsCyclicShiftSplit K L (v₁.adicCompletion K) σ l →
          CuspidalOperatorRealization.IsoClass.HasSupercuspidalComponent.{u, uV}
            S.isoClass v₁) ∧
        (IsCyclicShiftSplit K L (v₂.adicCompletion K) σ l →
          CuspidalOperatorRealization.IsoClass.HasSupercuspidalComponent.{u, uV}
            S.isoClass v₂)

end Langlands.TraceFormula
