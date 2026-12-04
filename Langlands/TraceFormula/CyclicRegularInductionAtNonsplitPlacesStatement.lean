import Langlands.Automorphic.Unramified.RestrictedCyclicRegularInductionStatement
import Langlands.Automorphic.Unramified.CyclicInductionSupercuspidalReduction

/-!
# Cyclic automorphic induction of a cusp supercuspidal at two non-split places

Arthur–Clozel (1989), Theorem III.6.2, printed p. 215, and Lemma III.6.4, printed p. 217, and
Henniart–Herb (1995), Theorem 7.7, printed pp. 167–169, for cusps with supercuspidal
components at two places that do not split. Let `E/F` be a cyclic extension of number fields
of prime degree `l` with generator `σ`, unramified at the infinite places, and let `v₀ ≠ v₁`
be finite places of `F` with exactly one place `w₀`, respectively `w₁`, of `E` above them. A
cuspidal class `T` over `E` with unitary central character, supercuspidal at `w₀` and `w₁`,
whose conjugates by `σ ^ i`, `0 < i < l`, have supercuspidal components at `w₀` different
from that of `T`, is weakly induced from `E` to a cuspidal class over `F`.

The module proves that the statement implies `RestrictedCyclicRegularInductionStatement`, its
specialization to a CM field, a place `v₀ ≠ c(v₀)` and its complex conjugate.
-/

noncomputable section

universe uF uE uV uW

set_option autoImplicit false

open Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.BaseChange
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic.CuspidalOperatorRealization
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)

namespace Langlands.TraceFormula

/-- **Cyclic automorphic induction at two non-split supercuspidal places.** Let `E/F` be a
cyclic extension of number fields of prime degree `l` with generator `σ`
(`IsCyclicAlgebra σ l`), unramified at the infinite places, both adele quotients compact. Let
`v₀ ≠ v₁` be finite places of `F` with exactly one place `w₀`, respectively `w₁`, of `E` above
them. Let `T` be a cuspidal operator realization of `GL_{m+1}` over `E` with unitary central
character and `P` a spectral presentation of `T` whose component at `w₀` is supercuspidal;
let the class of `T` have a supercuspidal component at `w₁`; and for `0 < i < l` let the
conjugate of the class of `T` by `σ ^ i` have a presentation whose component at `w₀` is
supercuspidal and not isomorphic to that of `P`. Then some cuspidal class over `F` is weakly
induced from the class of `T`. -/
def CyclicRegularInductionAtNonsplitPlacesStatement : Prop :=
  ∀ (F : Type uF) (E : Type uE) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsUnramifiedAtInfinitePlaces F E]
    [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    (σ : E ≃ₐ[F] E) (l : ℕ), l.Prime → IsCyclicAlgebra σ l →
    ∀ (v₀ : FinitePlace F) (w₀ : FinitePlacesAbove E v₀),
      (∀ w : FinitePlacesAbove E v₀, w = w₀) →
    ∀ (v₁ : FinitePlace F) (w₁ : FinitePlacesAbove E v₁),
      v₁ ≠ v₀ → (∀ w : FinitePlacesAbove E v₁, w = w₁) →
    ∀ (m : ℕ) (T : CuspidalOperatorRealization E m)
      (P : CuspidalSpectralPresentation.{uE, uW} T),
      HasUnitaryCentralCharacter T →
      (P.localComponent w₀.1).IsSupercuspidal →
      T.isoClass.HasSupercuspidalComponent.{uE, uW} w₁.1 →
      (∀ i : ℕ, 0 < i → i < l →
        ∃ (U : CuspidalOperatorRealization E m)
          (Q : CuspidalSpectralPresentation.{uE, uW} U),
          T.isoClass.IsGaloisConjugate (σ ^ i) U.isoClass ∧
          (Q.localComponent w₀.1).IsSupercuspidal ∧
          (Q.localComponent w₀.1).isoClass ≠ (P.localComponent w₀.1).isoClass) →
      ∃ (r : ℕ) (c : IsoClass F r), IsoClass.IsWeakInductionOf.{uF, uE, uV, uW} c T.isoClass

/-- The statement at two non-split places implies its restriction to a CM field, a place
`v₀ ≠ c(v₀)` and its complex conjugate. A CM field is totally complex, so `E/F` is
unramified at the infinite places; `Gal(E/F)` has prime order, so it is cyclic, and a
generator `σ` presents `E` as a cyclic algebra of degree `[E : F]`. For `0 < i < [E : F]`,
`σ ^ i ≠ 1`, so the hypothesis on the nontrivial conjugates applies to `σ ^ i`. The
hypotheses that `T` is stable under no nontrivial automorphism and that it is a weak
automorphic induction of a unitary Hecke character are not used. -/
theorem restrictedCyclicRegularInduction_of_nonsplitPlaces
    (h : CyclicRegularInductionAtNonsplitPlacesStatement.{uF, uE, uV, uW}) :
    RestrictedCyclicRegularInductionStatement.{uF, uE, uV, uW} := by
  intro F E _ _ _ _ _ _ _ _ _ hprime v₀ hv w₀ wc hw hwc m T P hT hs hsc _ hconj
    _ _ _ _ _ _ _
  have : Fact (Module.finrank F E).Prime := ⟨hprime⟩
  have : IsCyclic (E ≃ₐ[F] E) :=
    isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank F E)
  have : IsUnramifiedAtInfinitePlaces F E :=
    ⟨fun _ => NumberField.InfinitePlace.isUnramified_iff.mpr
      (Or.inr (NumberField.IsTotallyComplex.isComplex _))⟩
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := E ≃ₐ[F] E)
  have hcyc := isCyclicAlgebra_of_galois_generator σ hσ
  refine h F E σ _ hprime hcyc v₀ w₀ hw (Harris.conjPlace F v₀) wc (Ne.symm hv) hwc
    m T P hT hs hsc fun i hi hil => hconj (σ ^ i) ?_
  have hord : orderOf σ = Module.finrank F E := hcyc.2.2.2.1
  exact pow_ne_one_of_lt_orderOf hi.ne' (hord ▸ hil)

end Langlands.TraceFormula
