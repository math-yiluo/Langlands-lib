import Langlands.Automorphic.Unramified.RestrictedCyclicStableDescentFibreStatement
import Langlands.TraceFormula.CyclicStableCuspidalDescentAtNonsplitPlacesStatement
import Langlands.Automorphic.Unramified.CyclicInductionSupercuspidalReduction

/-!
# Cyclic stable descent with its fibre at two non-split supercuspidal places

Arthur–Clozel (1989), Chapter III, Theorem 4.2(d), printed p. 202, for cusps with two
supercuspidal components at places that do not split. Let `E/F` be a cyclic extension of
number fields of prime degree `l` with generator `σ`, unramified at the infinite places, and
let `v ≠ v'` be finite places of `F` with exactly one place `w`, respectively `w'`, of `E`
above them. Let `η` be a Hecke character of `F` whose kernel is the norm group from `E`. A
cuspidal class `T` over `E` with unitary central character, stable under `σ` and
supercuspidal at `w` and `w'`, is a weak base change of a cuspidal class `c` over `F`; the
twists of `c` by `η ^ i`, `i < l`, exist, they are exactly the cuspidal classes of which `T`
is a weak base change, and their exponents are unique.

The existence clause is `CyclicStableCuspidalDescentAtNonsplitPlacesStatement`, with the
supercuspidal components stated on the class and with two field universes. The module proves
that the statement implies `RestrictedCyclicStableDescentFibreStatement`, its specialization
to a CM field, a place `v₀ ≠ c(v₀)` and its complex conjugate.
-/

noncomputable section

universe uF uE uV uW

set_option autoImplicit false

open Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.BaseChange
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic.CuspidalOperatorRealization
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)

namespace Langlands.TraceFormula

/-- **Cyclic stable descent with its fibre at two non-split supercuspidal places.** Let `E/F`
be a cyclic extension of number fields of prime degree `l` with generator `σ`
(`IsCyclicAlgebra σ l`), unramified at the infinite places, both adele quotients compact. Let
`v ≠ v'` be finite places of `F` with exactly one place `w`, respectively `w'`, of `E` above
them, and `η` a Hecke character of `F` with kernel the norm group from `E`. Let `T` be a
cuspidal operator realization of `GL_{r+1}` over `E` with unitary central character whose
class is stable under `σ` and has supercuspidal components at `w` and `w'`. Then there is a
cuspidal class `c` over `F` such that the class of `T` is a weak base change of `c`, the
twist of `c` by `η ^ i` exists for every `i < l`, a cuspidal class over `F` has the class of
`T` as a weak base change exactly when it is one of these twists, and a class that is the
twist of `c` by `η ^ i` and by `η ^ j` with `i, j < l` has `i = j`. -/
def CyclicStableCuspidalDescentFibreAtNonsplitPlacesStatement : Prop :=
  ∀ (F : Type uF) (E : Type uE) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsUnramifiedAtInfinitePlaces F E]
    [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    (σ : E ≃ₐ[F] E) (l : ℕ), l.Prime → IsCyclicAlgebra σ l →
    ∀ (v : FinitePlace F) (w : FinitePlacesAbove E v),
      (∀ w'' : FinitePlacesAbove E v, w'' = w) →
    ∀ (v' : FinitePlace F) (w' : FinitePlacesAbove E v'),
      v' ≠ v → (∀ w'' : FinitePlacesAbove E v', w'' = w') →
    ∀ η : HeckeCharacter F, η.HasNormKernel E →
    ∀ (r : ℕ) (T : CuspidalOperatorRealization E r),
      HasUnitaryCentralCharacter T →
      T.isoClass.IsGaloisStable σ →
      T.isoClass.HasSupercuspidalComponent.{uE, uW} w.1 →
      T.isoClass.HasSupercuspidalComponent.{uE, uW} w'.1 →
      ∃ c : IsoClass F r,
        IsoClass.IsWeakBaseChangeOf.{uF, uE, uV, uW} T.isoClass c ∧
        (∀ i < l, ∃ c' : IsoClass F r,
          IsoClass.IsFiniteOrderDeterminantTwist (η ^ i) c c') ∧
        (∀ c' : IsoClass F r, IsoClass.IsWeakBaseChangeOf.{uF, uE, uV, uW} T.isoClass c' ↔
          ∃ i < l, IsoClass.IsFiniteOrderDeterminantTwist (η ^ i) c c') ∧
        ∀ (i j : ℕ) (c' : IsoClass F r), i < l → j < l →
          IsoClass.IsFiniteOrderDeterminantTwist (η ^ i) c c' →
          IsoClass.IsFiniteOrderDeterminantTwist (η ^ j) c c' → i = j

/-- The statement at two non-split places implies its restriction to a CM field, a place
`v₀ ≠ c(v₀)` and its complex conjugate. A CM field is totally complex, so `E/F` is
unramified at the infinite places; `Gal(E/F)` has prime order, so it is cyclic, and a
generator presents `E` as a cyclic algebra of degree `[E : F]`. -/
theorem restrictedCyclicStableDescentFibre_of_nonsplitPlaces
    (h : CyclicStableCuspidalDescentFibreAtNonsplitPlacesStatement.{uF, uE, uV, uW}) :
    RestrictedCyclicStableDescentFibreStatement.{uF, uE, uV, uW} := by
  intro F E _ _ _ _ _ _ _ _ _ _ hprime v₀ hv w₀ wc hw hwc η hη r T hT hs hsc hst
  have : Fact (Module.finrank F E).Prime := ⟨hprime⟩
  have : IsCyclic (E ≃ₐ[F] E) :=
    isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank F E)
  have : IsUnramifiedAtInfinitePlaces F E :=
    ⟨fun _ => NumberField.InfinitePlace.isUnramified_iff.mpr
      (Or.inr (NumberField.IsTotallyComplex.isComplex _))⟩
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := E ≃ₐ[F] E)
  exact h F E σ _ hprime (isCyclicAlgebra_of_galois_generator σ hσ) v₀ w₀ hw
    (Harris.conjPlace F v₀) wc (Ne.symm hv) hwc η hη r T hT (hst σ) hs hsc

end Langlands.TraceFormula
