import Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparisonStatement
import Langlands.Automorphic.ArithmeticTransportRelation

/-!
# The σ-stable weak lift with two split supercuspidal places, one place at a time

Statement only (no proof). The hypotheses are those of
`Langlands.TraceFormula.CuspidalCyclicStableWeakLiftStatement`. For every finite place `v` of
`K` there are a cuspidal operator realization `T` of `GL_{r+1}` over `L` and a spectral
presentation `P` of `T` with the global properties of that statement (unitary central
character, arithmetic weak base change of `D`, irreducible and admissible finite components, a
`σ`-stable class, supercuspidal components above `v₁` and `v₂`) and with its local properties
at the one place `v`: if `v` is outside the exceptional set of `D` and unramified in `L`, the
local components of `P` above `v` have the residue-degree Satake parameters; if `v` splits with
cyclic shift action, the local components of `P` above `v` are isomorphic to `π_v` through
`K_v ≅ L_w`.

The statement is derived content. It is the conclusion of one comparison of the simple trace
formula with its twisted form in the setting of Arthur–Clozel (1989), Chapter 1, §6.3,
(6.2)–(6.3), adapted as in `CuspidalCyclicStableWeakLiftStatement`, with the local test at the
place `v`. See the paired Markdown.

The module uses, as local instances, the five `AddCommGroup` instances declared in
`Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparisonStatement`.
-/

noncomputable section

universe u uV uW

open NumberField IsDedekindDomain
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic Langlands.BaseChange
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

attribute [local instance] liftComparisonRationalAddCommGroup
  liftComparisonContinuousAddCommGroup liftComparisonSmoothAddCommGroup
  liftComparisonFormsAddCommGroup liftComparisonLocalSpaceAddCommGroup

/-- **The σ-stable weak lift at one finite place.** Assume the hypotheses of
`CuspidalCyclicStableWeakLiftStatement`: `L/K` is cyclic of degree `l ≠ 1` with generator `σ`,
both adele quotients are compact, every infinite place of `K` splits with cyclic shift action,
`r ≠ 0`, `S` is a cuspidal operator realization of `GL_{r+1}` over `K` with unitary central
character, `D` is a spectral presentation of `S` with irreducible and admissible finite local
components, and `v₁ ≠ v₂` are finite places of `K` that split with cyclic shift action and at
which the local components of `D` are supercuspidal.

Then for every finite place `v` of `K` there are a cuspidal operator realization `T` of
`GL_{r+1}` over `L` and a spectral presentation `P` of `T` such that:

1. `T` has unitary central character;
2. `P.spectralSystem.IsArithmeticWeakBaseChangeOf D.spectralSystem`;
3. if `v` is outside `D.spectralSystem.exceptional` and every place `w` of `L` above `v` has
   ramification index one, then for every such `w` the local component of `P` at `w` has the
   spherical Hecke spectrum given by the Satake parameters of `D` at `v` raised to the residue
   degree of `w`;
4. if `IsCyclicShiftSplit K L (v.adicCompletion K) σ l`, then for every `w` above `v` the local
   component of `P` at `w`, pulled back to `GL_{r+1}(K_v)` along the completed embedding
   `K_v → L_w`, is isomorphic to the local component of `D` at `v`;
5. every finite local component of `P` is irreducible and admissible;
6. the class of `T` is `σ`-stable;
7. the local components of `P` at all places above `v₁` and at all places above `v₂` are
   supercuspidal. -/
def CuspidalCyclicStableWeakLiftAtPlaceStatement : Prop :=
  ∀ (K : Type u) (L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
    (σ : L ≃ₐ[K] L) (l : ℕ), IsCyclicAlgebra σ l → l ≠ 1 →
    (∀ u : NumberField.InfinitePlace K, IsCyclicShiftSplit K L u.Completion σ l) →
    ∀ (r : ℕ), r ≠ 0 → ∀ (S : CuspidalOperatorRealization K r)
      (D : CuspidalSpectralPresentation.{u, uV} S),
      ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter S →
      (∀ v, (D.localComponent v).IsIrreducible ∧ (D.localComponent v).IsAdmissible) →
    ∀ v₁ v₂ : Langlands.Global.FinitePlace K, v₁ ≠ v₂ →
      IsCyclicShiftSplit K L (v₁.adicCompletion K) σ l →
      IsCyclicShiftSplit K L (v₂.adicCompletion K) σ l →
      (D.localComponent v₁).IsSupercuspidal → (D.localComponent v₂).IsSupercuspidal →
    ∀ v : Langlands.Global.FinitePlace K,
    ∃ (T : CuspidalOperatorRealization L r) (P : CuspidalSpectralPresentation.{u, uW} T),
      ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter T ∧
      P.spectralSystem.IsArithmeticWeakBaseChangeOf D.spectralSystem ∧
      (∀ hv : v ∉ D.spectralSystem.exceptional,
        (∀ w : FinitePlacesAbove L v, w.1.asIdeal.ramificationIdx (𝓞 K) = 1) →
        ∀ w : FinitePlacesAbove L v,
          (P.localComponent w.1).HasSphericalHeckeSpectrum
            ((D.spectralSystem.eigenvalues v hv).power (w.1.asIdeal.inertiaDeg (𝓞 K)))) ∧
      (IsCyclicShiftSplit K L (v.adicCompletion K) σ l →
        ∀ w : FinitePlacesAbove L v,
          Nonempty ((completionPlaceAboveRepresentation v w
            (P.localComponent w.1).representation).Equiv (D.localComponent v).representation)) ∧
      (∀ w : Langlands.Global.FinitePlace L,
        (P.localComponent w).IsIrreducible ∧ (P.localComponent w).IsAdmissible) ∧
      T.isoClass.IsGaloisStable σ ∧
      (∀ w₁ : FinitePlacesAbove L v₁, (P.localComponent w₁.1).IsSupercuspidal) ∧
      (∀ w₂ : FinitePlacesAbove L v₂, (P.localComponent w₂.1).IsSupercuspidal)

end Langlands.TraceFormula
