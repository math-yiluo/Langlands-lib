import Langlands.TraceFormula.CyclicScalarSphericalTraceComparisonDischarge

/-! # Test choice at two split auxiliary places for the comparison at a place with one place above

Let `L/K` be a cyclic extension of number fields of degree `l ≥ 2` with generator `σ`, let
`n = r + 1`, and let `v` be a finite place of `K` with exactly one place of `L` above it. Let
`U` be a cuspidal operator realization of `GL_n` over `L` with `σ`-stable class and `P` a
spectral presentation of `U` whose local components above two distinct finite places `v₁`,
`v₂` of `K` are supercuspidal, where `L/K` splits at `v₁` and `v₂` with `σ` acting as the
cyclic shift. This file proves `CyclicScalarPlaceTestChoice` for the family of regularly
supported concordant pairs at `v` (`RegularNormConcordantPair`), with the auxiliary set
`s₁ = {v₁, v₂}`. The tests at the places of a level other than `v` are those of
`cyclicScalarSplitAuxiliaryTests`, and every pair at `v` is inserted by
`cyclicScalarAssembly_insert`.

It adapts the roles of the place `v₀` and of the two split auxiliary places `v₁`, `v₂` in the
choice of test functions in Arthur–Clozel, *Simple algebras, base change, and the advanced
theory of the trace formula*, Chapter 1, §6.3 (pp. 54–57). The book's inert Steinberg place `v₃`
has no counterpart here. At the other places of the level the tests are regularly supported
pairs with nonzero twisted trace, not unramified functions. See the paired Markdown.

## Main declarations

* `ne_of_uniquePlace_of_isCyclicShiftSplit`: a place at which `L/K` splits cyclically with
  `l ≥ 2` differs from a place with only one place of `L` above it.
* `CyclicScalarSplitPlaceTestChoiceStatement` and its proof
  `cyclicScalarSplitPlaceTestChoice`.
-/

noncomputable section

open MeasureTheory AlgebraicGeometry CategoryTheory
open NumberField
open Langlands.Global hiding InfinitePlace FinitePlace
open Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.AdelicFunctoriality.FiniteExtension
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.Analysis
open Langlands.HarmonicAnalysis Langlands.Archimedean Langlands.Global.ArchimedeanGL
open Langlands.Hecke Langlands.Unramified
open Langlands.TraceFormula.AdelicGroupAutomorphism Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported CategoryTheory.MonObj BigOperators

namespace Langlands.TraceFormula

open GlobalizationTensor WeilGeneralLinearCuspidalTransport

universe u uW

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000

private local instance splitTestChoiceMatrixMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance splitTestChoiceMatrixBorel {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : BorelSpace (GeneralLinear n R) := ⟨rfl⟩

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L]

set_option hygiene false in
local notation "Vf" => Langlands.Global.FinitePlace K

private local instance splitTestChoiceUpperAlgebra (p : Vf) :
    Algebra (p.adicCompletion K) (LocalBaseChangeAlgebra K L (.inr p)) :=
  LocalBaseChangeAlgebra.algebra K L (.inr p)
private local instance splitTestChoiceUpperModuleFinite (p : Vf) :
    Module.Finite (p.adicCompletion K) (LocalBaseChangeAlgebra K L (.inr p)) :=
  LocalBaseChangeAlgebra.moduleFinite K L (.inr p)
private local instance splitTestChoiceUpperModuleTopology (p : Vf) :
    IsModuleTopology (p.adicCompletion K) (LocalBaseChangeAlgebra K L (.inr p)) :=
  LocalBaseChangeAlgebra.isModuleTopology K L (.inr p)

variable (r : ℕ) (σ : L ≃ₐ[K] L)

omit [FiniteDimensional K L] in
/-- Let `v` be a finite place of `K` with exactly one place `q` of `L` above it, and `v'` a
finite place of `K` at which `L/K` splits cyclically (`IsCyclicShiftSplit`) for `σ` and a
length `l ≥ 2`. Then `v' ≠ v`.

At `v' = v`, the splitting `K_v ⊗_K L ≃ K_v^l` and the isomorphism `localPlaceAboveEquiv` of
`K_v ⊗_K L` with the completion `L_q` make `K_v^l` isomorphic as a ring to the field `L_q`;
but for `l ≥ 2` the first two coordinate idempotents of `K_v^l` are nonzero with product
zero. -/
theorem ne_of_uniquePlace_of_isCyclicShiftSplit {l : ℕ} (hl : 2 ≤ l) (v v' : Vf)
    (q : FinitePlacesAbove L v) (hq : ∀ q' : FinitePlacesAbove L v, q' = q)
    (hs : IsCyclicShiftSplit K L (v'.adicCompletion K) σ l) : v' ≠ v := by
  rintro rfl
  obtain ⟨e, -⟩ := hs
  let f : (Fin l → v'.adicCompletion K) ≃+* q.1.adicCompletion L :=
    e.symm.toRingEquiv.trans (localPlaceAboveEquiv K L v' q hq).toRingEquiv
  let i₀ : Fin l := ⟨0, by omega⟩
  let i₁ : Fin l := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hmul : (Pi.single i₀ 1 : Fin l → v'.adicCompletion K) * Pi.single i₁ 1 = 0 := by
    funext j
    simp only [Pi.mul_apply, Pi.single_apply, Pi.zero_apply]
    split_ifs with h0 h1 <;> simp_all
  have h := congrArg f hmul
  rw [map_mul, map_zero] at h
  rcases mul_eq_zero.1 h with h | h
  · have h' := congrFun ((map_eq_zero_iff f f.injective).1 h) i₀
    simp at h'
  · have h' := congrFun ((map_eq_zero_iff f f.injective).1 h) i₁
    simp at h'

variable [CompactSpace (AdeleQuotient L)] (l : ℕ) (v : Vf)
  (U : Langlands.Automorphic.CuspidalOperatorRealization L r)
  (P : Langlands.Automorphic.CuspidalSpectralPresentation.{u, uW} U)

set_option hygiene false in
local notation "n" => (r + 1)

/-- **Test choice at two split auxiliary places.** Assume three local statements: the twisted
trace of a pure tensor test at a split cyclic place (`SplitTensorTwistedTraceStatement`), and
the nonvanishing of twisted traces of `σ`-stable supercuspidal representations on
`σ`-elliptically supported tests (`TwistedSupercuspidalEllipticNonvanishingStatement`) and of
twisted traces on `σ`-regularly supported tests (`TwistedTraceRegularNonvanishingStatement`).
Assume that `L` is a cyclic `K`-algebra of group `⟨σ⟩` of order `l` (`IsCyclicAlgebra σ l`)
with `2 ≤ l`, and that the class of `U` is `σ`-stable. Let
`q` be the only place of `L` above `v`, and let `v₁ ≠ v₂` be finite places of `K` at which
`L/K` splits with `σ` acting as the cyclic shift (`IsCyclicShiftSplit`) and such that the
local components of `P` at all places of `L` above `v₁` and above `v₂` are supercuspidal.

Then `CyclicScalarPlaceTestChoice` holds at `v` for the family of regularly supported
concordant pairs at `v` (`RegularNormConcordantPair` for `localGalois K L σ (.inr v)`, `l`,
`finiteIntegralHaar K n v` and `finiteWeilProductHaar K L n v`), with lower tests the second
components and upper tests the first components. -/
def CyclicScalarSplitPlaceTestChoiceStatement : Prop :=
  SplitTensorTwistedTraceStatement.{u, u} →
  TwistedSupercuspidalEllipticNonvanishingStatement.{u, u, u} →
  TwistedTraceRegularNonvanishingStatement.{u, u, u} →
  IsCyclicAlgebra σ l → 2 ≤ l →
  U.isoClass.IsGaloisStable σ →
  ∀ q : FinitePlacesAbove L v, (∀ q' : FinitePlacesAbove L v, q' = q) →
  ∀ v₁ v₂ : Vf, v₁ ≠ v₂ →
    IsCyclicShiftSplit K L (v₁.adicCompletion K) σ l →
    IsCyclicShiftSplit K L (v₂.adicCompletion K) σ l →
    (∀ w : FinitePlacesAbove L v₁, (P.localComponent w.1).IsSupercuspidal) →
    (∀ w : FinitePlacesAbove L v₂, (P.localComponent w.1).IsSupercuspidal) →
    CyclicScalarPlaceTestChoice K L r σ l v U
      (fun x : RegularNormConcordantPair (K := v.adicCompletion K)
          (L := LocalBaseChangeAlgebra K L (.inr v)) (localGalois K L σ (.inr v)) l
          (finiteIntegralHaar K n v) (finiteWeilProductHaar K L n v) => x.val.2)
      (fun x : RegularNormConcordantPair (K := v.adicCompletion K)
          (L := LocalBaseChangeAlgebra K L (.inr v)) (localGalois K L σ (.inr v)) l
          (finiteIntegralHaar K n v) (finiteWeilProductHaar K L n v) => x.val.1)

/-- Proof of `CyclicScalarSplitPlaceTestChoiceStatement`. The places `v₁`, `v₂` differ from
`v` by `ne_of_uniquePlace_of_isCyclicShiftSplit`. The auxiliary set is `s₁ = {v₁, v₂}`. For a
level `s ⊇ s₁` containing `v` and normalized local Haar data `H`, the pairs away from `v` and
their nonvanishing come from `cyclicScalarSplitAuxiliaryTests` (a cusp-form pair at `v₁`, an
elliptic pair at `v₂`), and the insertion of every pair at `v` from
`cyclicScalarAssembly_insert`. -/
theorem cyclicScalarSplitPlaceTestChoice :
    CyclicScalarSplitPlaceTestChoiceStatement.{u, uW} K L r σ l v U P := by
  classical
  intro hT hEll hReg hσ hl hstab q hq v₁ v₂ h12 hs₁ hs₂ hsc₁ hsc₂
  have h₁ : v₁ ≠ v := ne_of_uniquePlace_of_isCyclicShiftSplit K L σ hl v v₁ q hq hs₁
  have h₂ : v₂ ≠ v := ne_of_uniquePlace_of_isCyclicShiftSplit K L σ hl v v₂ q hq hs₂
  intro mF mL D C Q Φ hΦ hRange
  refine ⟨{v₁, v₂}, fun s hv hs H hH => ?_⟩
  have hv₁ : v₁ ∈ s := hs (by simp)
  have hv₂ : v₂ ∈ s := hs (by simp)
  obtain ⟨q₁, F, hF, hE, heF, heE, hloc⟩ := cyclicScalarSplitAuxiliaryTests K L r σ mF mL D C l H
    s ⟨v, hv⟩ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ Q U P Φ (fun h => h₁ (congrArg Subtype.val h))
    (fun h => h₂ (congrArg Subtype.val h)) hT hEll hReg hσ hH hΦ hRange hstab
    (fun h => h12 (congrArg Subtype.val h)) hs₁ hs₂ hsc₁ hsc₂
  exact ⟨F, cyclicScalarAssembly_insert K L r σ l H s ⟨v, hv⟩ F q hq (hH v) ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩
    (fun h => h₁ (congrArg Subtype.val h)) (fun h => h₂ (congrArg Subtype.val h)) q₁ hF hE heF
    heE, hloc⟩

end Langlands.TraceFormula
