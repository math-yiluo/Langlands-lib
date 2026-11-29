import Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparisonStatement
import Langlands.Automorphic.ArithmeticTransportRelation

/-!
# The σ-stable weak lift of a cuspidal representation with two split supercuspidal places

Statement only (no proof). Let `L/K` be a cyclic extension of number fields of degree `l ≠ 1`
with generator `σ`, with compact adele quotients, in which every infinite place of `K` splits
with cyclic shift action. Let `r ≠ 0`, and let `S` be a cuspidal operator realization of
`GL_{r+1}` over `K` with unitary central character and `D` a spectral presentation of `S` whose
finite local components are irreducible and admissible, and supercuspidal at two distinct finite
places `v₁`, `v₂` that split with cyclic shift action. Then there are a cuspidal operator
realization `T` of `GL_{r+1}` over `L` and a spectral presentation `P` of `T` such that `T` has
unitary central character, `P` is an arithmetic weak base change of `D` with the residue-degree
Satake parameters at every place of `K` outside the exceptional set of `D` at which every place
above has ramification index one, the local component of `P` at every place `w` above a split
place `v` is isomorphic to `π_v` through `K_v ≅ L_w`, every finite local component of `P` is
irreducible and admissible, the class of `T` is `σ`-stable, and the local components of `P` above
`v₁` and `v₂` are supercuspidal.

The hypotheses are those of `CuspidalCyclicLiftSpectralComparisonStatement` together with
`r ≠ 0` and `l ≠ 1`. The first five conclusions are clauses 1, 2, 3, 4 and 6 of
`CuspidalCyclicBaseChangeLiftAnyDegreeStatement`, in the same Lean form. The statement is derived
content. It adapts the comparison of Arthur–Clozel (1989), Chapter 1, §6.3, (6.2)–(6.3), which is
made there for the globalization of Lemma 6.5 (a prescribed supercuspidal component at one split
place, an elliptic test at a second split place and a Steinberg component at an inert place), to a
supplied cuspidal representation with two split supercuspidal places and to every cyclic degree
`l ≠ 1`. In prime degree, Arthur–Clozel Chapter III, Theorem 4.2(a), whose hypothesis
`π ≇ π ⊗ η` follows here from supercuspidality at a split place, gives the `σ`-stable cuspidal
lift, and Theorem 5.1 gives its local compatibility. See the paired Markdown.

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

/-- **The σ-stable weak lift with two split supercuspidal places.** Let `L/K` be a cyclic
extension of number fields of degree `l ≠ 1` with generator `σ` (`IsCyclicAlgebra σ l`), both
adele quotients being compact, in which every infinite place `u` of `K` splits with cyclic shift
action (`IsCyclicShiftSplit K L u.Completion σ l`). Let `r ≠ 0`, let `S` be a cuspidal operator
realization of `GL_{r+1}` over `K` with unitary central character, and let `D` be a spectral
presentation of `S` whose finite local components are irreducible and admissible. Let
`v₁ ≠ v₂` be finite places of `K` with `IsCyclicShiftSplit K L (vᵢ.adicCompletion K) σ l` at
which the local components of `D` are supercuspidal.

Then there are a cuspidal operator realization `T` of `GL_{r+1}` over `L` and a spectral
presentation `P` of `T` such that:

1. `T` has unitary central character;
2. `P.spectralSystem.IsArithmeticWeakBaseChangeOf D.spectralSystem`;
3. for every finite place `v` of `K` outside `D.spectralSystem.exceptional` at which every place
   `w` of `L` above `v` has ramification index one, every such `w` is outside
   `P.spectralSystem.exceptional`, and the Satake parameters of `P` at `w` are those of `D` at
   `v` raised to the residue degree of `w`;
4. for every finite place `v` of `K` with `IsCyclicShiftSplit K L (v.adicCompletion K) σ l` and
   every `w` above `v`, the local component of `P` at `w`, pulled back to `GL_{r+1}(K_v)` along
   the completed embedding `K_v → L_w` (`completionPlaceAboveRepresentation`), is isomorphic to
   the local component of `D` at `v`;
5. every finite local component of `P` is irreducible and admissible;
6. the class of `T` is `σ`-stable (`T.isoClass.IsGaloisStable σ`);
7. the local components of `P` at all places above `v₁` and at all places above `v₂` are
   supercuspidal. -/
def CuspidalCyclicStableWeakLiftStatement : Prop :=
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
    ∃ (T : CuspidalOperatorRealization L r) (P : CuspidalSpectralPresentation.{u, uW} T),
      ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter T ∧
      P.spectralSystem.IsArithmeticWeakBaseChangeOf D.spectralSystem ∧
      (∀ (v : Langlands.Global.FinitePlace K) (hv : v ∉ D.spectralSystem.exceptional),
        (∀ w : FinitePlacesAbove L v, w.1.asIdeal.ramificationIdx (𝓞 K) = 1) →
        ∃ hw : ∀ w : FinitePlacesAbove L v, w.1 ∉ P.spectralSystem.exceptional,
          ∀ w : FinitePlacesAbove L v,
            P.spectralSystem.eigenvalues w.1 (hw w) =
              (D.spectralSystem.eigenvalues v hv).power (w.1.asIdeal.inertiaDeg (𝓞 K))) ∧
      (∀ v : Langlands.Global.FinitePlace K, IsCyclicShiftSplit K L (v.adicCompletion K) σ l →
        ∀ w : FinitePlacesAbove L v,
          Nonempty ((completionPlaceAboveRepresentation v w
            (P.localComponent w.1).representation).Equiv (D.localComponent v).representation)) ∧
      (∀ w : Langlands.Global.FinitePlace L,
        (P.localComponent w).IsIrreducible ∧ (P.localComponent w).IsAdmissible) ∧
      T.isoClass.IsGaloisStable σ ∧
      (∀ w₁ : FinitePlacesAbove L v₁, (P.localComponent w₁.1).IsSupercuspidal) ∧
      (∀ w₂ : FinitePlacesAbove L v₂, (P.localComponent w₂.1).IsSupercuspidal)

end Langlands.TraceFormula
