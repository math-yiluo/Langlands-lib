import Langlands.TraceFormula.CyclicScalarCuspidalSpectralComparison
import Langlands.TraceFormula.GeneralLinearCuspidalFormDescent
import Langlands.TraceFormula.UnitarySchurHilbertSumProof
import Langlands.Automorphic.GeneralLinearCuspidalRealizationSummandProof
import Langlands.Automorphic.GeneralLinearCuspidalMultiplicityOneProof
import Langlands.Automorphic.GeneralLinearCuspidalSummandRealizationReduction

/-! # The lower summand of a split-centre-trivial cuspidal realization

A cuspidal operator realization `R` of `GL_{r+1}` over `K` that is trivial on the split centre
determines a unique member `Q` of the ordinary cuspidal spectrum `D.ordinary` of fixed scalar
cuspidal spectra `D : CyclicScalarCuspidalSpectra K L r σ`, together with a linear map from the
space of `R` to the cuspidal `L²` space sending every vector to the class of its form and with
dense image in `Q`. See the paired Markdown.
-/

noncomputable section

open MeasureTheory AlgebraicGeometry CategoryTheory
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.CuspidalPairPoles
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.Analysis
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open GlobalizationTensor WeilGeneralLinearCuspidalTransport

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000

/-- An irreducible closed invariant subspace of a unitary representation that is a Hilbert sum
of irreducible closed invariant subspaces, with multiplicity one, is one of the summands. -/
private theorem lowerSelection_mem_of_hilbertSum
    {S M : Type u} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S] [Group M]
    (π : M →* (S →L[ℂ] S)) (hnorm : ∀ g x, ‖π g x‖ = ‖x‖)
    (A : Set (Submodule ℂ S)) [∀ P : A, CompleteSpace P.val]
    (hA : ∀ P ∈ A, IsIrreducibleClosedSummand π P)
    (hSum : IsHilbertSum ℂ (E := S) (fun P : A => P.val) (fun P : A => P.val.subtypeₗᵢ))
    (hOne : ∀ P Q, IsIrreducibleClosedSummand π P → IsIrreducibleClosedSummand π Q →
      ∀ (hP : ∀ g x, x ∈ P → π g x ∈ P) (U : P ≃ₗᵢ[ℂ] Q),
        (∀ g (x : P), (U ⟨π g x, hP g x x.2⟩ : S) = π g (U x)) → P = Q)
    (P : Submodule ℂ S) (hP : IsIrreducibleClosedSummand π P) : P ∈ A := by
  obtain ⟨Q, hQ, U, hU⟩ := unitarySchurHilbertSum.2 S M π hnorm A
    (fun Q hQ => ⟨(hA Q hQ).2.2.1, (hA Q hQ).2.2.2⟩) hSum
    P hP.1 hP.2.1 hP.2.2.1 hP.2.2.2
  rw [hOne P Q hP (hA Q hQ) hP.2.2.1 U hU]
  exact hQ

private local instance lowerSelectionBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance lowerSelectionBaseSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (r : ℕ)

set_option hygiene false in
local notation "G" => cyclicBaseGroup K (r + 1)
set_option hygiene false in
local notation "Z" => Gm (Spec (CommRingCat.of K))
set_option hygiene false in
local notation "zF" => GroupScheme.GeneralLinear.scalarTorus (Fin (r + 1)) (CommRingCat.of K)
set_option hygiene false in
local notation "zIso" => splitTorus.gmIso (Spec (CommRingCat.of K))
set_option hygiene false in
local notation "hGF" => isConnectedReductive_generalLinear K (Fin (r + 1))

private local instance lowerSelectionBaseCharacterIndex :
    (characterRestrict zF).range.FiniteIndex :=
  scalarCharacter_finiteIndex K r
private local instance lowerSelectionBaseUnimodular :
    (Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant :=
  normOneHaarRightInvariant K G (hGF).smooth (hGF).connectedSpace

set_option hygiene false in
local notation "hiF" => scalarCharacter_injective K r
set_option hygiene false in
local notation "hcF" => scalar_isCentral K r
set_option hygiene false in
local notation "SF" => fullAEL2CuspidalSubmodule K G parabolicDynamic hGF Z zF hiF PUnit zIso hcF
set_option hygiene false in
local notation "πF" => fullAEL2CuspidalBoundedRightAction K G parabolicDynamic hGF Z zF hiF PUnit zIso hcF

variable (σ : L ≃ₐ[K] L) [CompactSpace (AdeleQuotient K)]
  (D : CyclicScalarCuspidalSpectra K L r σ) (R : CuspidalOperatorRealization K r)

/-- **The lower summand of a split-centre-trivial cuspidal realization.** If the cuspidal
operator realization `R` of `GL_{r+1}` over `K` is trivial on the split centre, there is exactly
one member `Q` of the ordinary cuspidal spectrum `D.ordinary` for which some linear map `Φ` from
the space of `R` to the cuspidal `L²` space sends every vector to the `L²` class of its form
(`IsGeneralLinearFormClass`) and has image with closure `Q`. -/
def CyclicScalarLowerSummandSelectionStatement : Prop :=
  IsTrivialOnSplitCentre R →
  ∃! Q : D.ordinary, ∃ Φ : R.Space →ₗ[ℂ] SF,
    (∀ f, IsGeneralLinearFormClass K r Z zF (Φ f).val (R.realization.toContinuous f)) ∧
    (LinearMap.range Φ).topologicalClosure = Q.val

omit [NumberField L] in
/-- The forms of `R` descend to the positive quotient
(`generalLinearCuspidalForm_descends_of_splitCentre`), so `generalLinearCuspidalRealizationSummand`
gives an irreducible closed summand with a form-class map of dense image. Schur's lemma for the
Hilbert sum `D.ordinary` and multiplicity one place this summand in `D.ordinary`; a form has at
most one `L²` class, which gives uniqueness. -/
theorem cyclicScalarLowerSummandSelection :
    CyclicScalarLowerSummandSelectionStatement K L r σ D R := by
  intro hR
  let : ∀ Q : D.ordinary, CompleteSpace Q.val := D.ordinary_complete
  have hdesc := generalLinearCuspidalForm_descends_of_splitCentre K r R hR
  obtain ⟨P, Φ, hP, hForms, hClosure⟩ :=
    generalLinearCuspidalRealizationSummand K r parabolicDynamic Z zF hiF PUnit zIso hcF R hdesc
  have hOne := generalLinearCuspidalMultiplicityOne K (r + 1) parabolicDynamic Z zF hiF PUnit
    zIso hcF
  have hnorm : ∀ g x, ‖πF g x‖ = ‖x‖ :=
    norm_fullAEL2CuspidalBoundedRightAction K G parabolicDynamic hGF Z zF hiF PUnit zIso hcF
  have hMem := lowerSelection_mem_of_hilbertSum πF hnorm D.ordinary D.ordinary_irreducible
    D.ordinary_sum hOne P hP
  refine ⟨⟨P, hMem⟩, ⟨Φ, hForms, hClosure⟩, ?_⟩
  rintro Q ⟨Ξ, hForms', hClosure'⟩
  have hΞΦ : Ξ = Φ := LinearMap.ext fun f => Subtype.ext ((hForms' f).unique (hForms f))
  exact Subtype.ext (hClosure'.symm.trans (hΞΦ ▸ hClosure))

end Langlands.TraceFormula
