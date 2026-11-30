import Langlands.TraceFormula.CyclicBaseChangeEllipticTraceIdentityOfSphericalComparison
import Langlands.TraceFormula.CyclicStableCuspidalHeckeExpansionStatement

/-! # The elliptic twisted trace identity from Hecke trace comparisons on regular pairs

This module derives the separated trace relation `CyclicBaseChangeFixedHaarTraceRelation` at a
place `v` with one place `w` above it from a Hecke-weighted trace comparison
(`HasCuspidalHeckeTraceComparison`) whose test family is the family of regularly supported
concordant pairs with norm determinants (`RegularNormConcordantPair`), in the form of the
conclusion of `CyclicStableCuspidalHeckeExpansionStatement`
(`CyclicBaseChangeHeckeExpansionAt`). The elliptic norm test pairs form a subfamily. It then
reduces `CyclicBaseChangeEllipticTraceIdentityStatement` to the fibre statement, elliptic
nonvanishing and these comparisons for all data of the identity
(`CyclicBaseChangeHeckeExpansionProducerStatement`). See the paired Markdown. -/

noncomputable section

universe u uE uV uW

open MeasureTheory
open Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.BaseChange
open Langlands.Global Langlands.HarmonicAnalysis Langlands.Global.AdelicFunctoriality
open scoped TensorProduct

namespace Langlands.TraceFormula

private local instance (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions K n) := Submodule.addCommGroup _
private local instance (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions K n) := Submodule.addCommGroup _
private local instance (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions K n) := Submodule.addCommGroup _
private local instance (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (AutomorphicForms K n) := Submodule.addCommGroup _
private local instance {K : Type u} [Field K] [NumberField K] {n : ℕ} {v : FinitePlace K}
    (A : LocalRealization K n v) : AddCommGroup A.Space := Submodule.addCommGroup _

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
  {r : ℕ} {R : CuspidalOperatorRealization K r} {T : CuspidalOperatorRealization L r}
  {v : FinitePlace K}

local notation "Kᵥ" => v.adicCompletion K
local notation "Eᵥ" => v.adicCompletion K ⊗[K] L
local notation "Gᵥ" => GeneralLinear (r + 1) (v.adicCompletion K)
local notation "Wᵥ" => GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L)

set_option maxRecDepth 4096
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false

/-- A Hecke trace comparison at `v` for the regular norm concordant pairs: the conclusion of
`CyclicStableCuspidalHeckeExpansionStatement` at `v` for `T` and `P`, with one number field
universe. There are an admissibility proof of the component `τ` of `P` at `w` read on
`GL_(r+1)(K_v ⊗_K L)`, an intertwiner `A` of `τ` with its twist by `σ_v`, and Haar measures
`μF`, `μE`, such that `HasCuspidalHeckeTraceComparison` holds at `v` for the measure `μF`, the
test family `RegularNormConcordantPair σ_v l μF μE`, its lower components and the twisted traces
of `A` at its upper components. -/
def CyclicBaseChangeHeckeExpansionAt {σ : L ≃ₐ[K] L} {l : ℕ} (hσ : IsCyclicAlgebra σ l)
    (P : CuspidalSpectralPresentation.{u, uW} T) (w : FinitePlacesAbove L v) : Prop :=
  letI : ValuativeRel Kᵥ := (CompletionPadic.topologicalData v).valuativeRel
  haveI : IsNonarchimedeanLocalField Kᵥ := (CompletionPadic.topologicalData v).localField
  letI : TopologicalSpace Eᵥ := moduleTopology Kᵥ Eᵥ
  haveI : IsModuleTopology Kᵥ Eᵥ := ⟨rfl⟩
  haveI : IsTopologicalRing Eᵥ := IsModuleTopology.isTopologicalRing Kᵥ _
  haveI : Module.Finite K L := hσ.1
  haveI := LocalFieldTopology.generalLinear_t2Space Kᵥ (r + 1)
  haveI := LocalFieldTopology.generalLinear_locallyCompactSpace Kᵥ (r + 1)
  haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Kᵥ (r + 1)
  haveI := generalLinear_t2Space_of_finite Kᵥ Eᵥ (r + 1)
  haveI := generalLinear_locallyCompactSpace_of_finite Kᵥ Eᵥ (r + 1)
  haveI := generalLinear_totallyDisconnectedSpace_of_finite Kᵥ Eᵥ (r + 1)
  letI : MeasurableSpace Gᵥ := borel _
  haveI : BorelSpace Gᵥ := ⟨rfl⟩
  letI : MeasurableSpace Wᵥ := borel _
  haveI : BorelSpace Wᵥ := ⟨rfl⟩
  let σv : Eᵥ ≃ₐ[Kᵥ] Eᵥ := Algebra.TensorProduct.congr AlgEquiv.refl σ
  let τ := (P.localComponent w.1).representation.comp (tensorComponentMap (r + 1) v w)
  ∃ (hτ : IsAdmissible τ) (A : SigmaIntertwiner σv (r + 1) τ)
    (μF : Measure Gᵥ) (hμF : μF.IsHaarMeasure) (μE : Measure Wᵥ) (hμE : μE.IsHaarMeasure),
    letI := hμF
    letI := hμE
    HasCuspidalHeckeTraceComparison.{u, u, uV, uW, u, u, u, u} v T P μF
      (fun x : RegularNormConcordantPair σv l μF μE => x.val.2)
      (fun x => twistedDistribution μE τ hτ A.toLinearMap x.val.1)

set_option maxHeartbeats 5100000 in
/-- **The fixed-Haar trace relation from a Hecke trace comparison on regular pairs.** Assume
the cyclic cuspidal fibre statement. Let `R` be a cuspidal realization over `K` with a
presentation `D` whose component at `v` is irreducible and admissible, and `T` over `L` a weak
base change of `R` with a presentation `P`. A Hecke trace comparison at `v` for the regular
norm concordant pairs gives the trace relation at `v` with multiplier one on the twisted
term. -/
theorem CyclicBaseChangeFixedHaarTraceRelation.of_heckeExpansion
    {σ : L ≃ₐ[K] L} {l : ℕ} (hσ : IsCyclicAlgebra σ l)
    (hfib : CyclicCuspidalFiberStatement.{u, u, uV, uV})
    (w : FinitePlacesAbove L v)
    (P : CuspidalSpectralPresentation.{u, uW} T) (D : CuspidalSpectralPresentation.{u, uV} R)
    (hπ : (D.localComponent v).IsAdmissible) (hirr : (D.localComponent v).IsIrreducible)
    (hW : CuspidalOperatorRealization.IsoClass.IsWeakBaseChangeOf.{u, u, uV, uW}
      T.isoClass R.isoClass)
    (hcomp : CyclicBaseChangeHeckeExpansionAt.{u, uV, uW} hσ P w) :
    CyclicBaseChangeFixedHaarTraceRelation hσ P D hπ w := by
  classical
  let : Module.Finite K L := hσ.1
  let : ValuativeRel Kᵥ := (CompletionPadic.topologicalData v).valuativeRel
  have : IsNonarchimedeanLocalField Kᵥ := (CompletionPadic.topologicalData v).localField
  let : TopologicalSpace Eᵥ := moduleTopology Kᵥ Eᵥ
  have : IsModuleTopology Kᵥ Eᵥ := ⟨rfl⟩
  have : IsTopologicalRing Eᵥ := IsModuleTopology.isTopologicalRing Kᵥ _
  have := LocalFieldTopology.generalLinear_t2Space Kᵥ (r + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace Kᵥ (r + 1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Kᵥ (r + 1)
  have := generalLinear_t2Space_of_finite Kᵥ Eᵥ (r + 1)
  have := generalLinear_locallyCompactSpace_of_finite Kᵥ Eᵥ (r + 1)
  have := generalLinear_totallyDisconnectedSpace_of_finite Kᵥ Eᵥ (r + 1)
  let : MeasurableSpace Gᵥ := borel _
  have : BorelSpace Gᵥ := ⟨rfl⟩
  let : MeasurableSpace Wᵥ := borel _
  have : BorelSpace Wᵥ := ⟨rfl⟩
  have hgal := hσ.isGalois_and_zpowers
  have : IsGalois K L := hgal.1
  have : IsCyclic (L ≃ₐ[K] L) := ⟨⟨σ, hgal.2⟩⟩
  obtain ⟨hτ, A, μF, hμF, μE, hμE, hH⟩ := hcomp
  let : μF.IsHaarMeasure := hμF
  let : μE.IsHaarMeasure := hμE
  obtain ⟨k, S, D', hD', hπ', a, hsum⟩ :=
    cuspidalHeckeTraceAssembly.{u, u, uV, uW, u, u, u, u} hfib K L r T P v μF _ _ _ hH
  refine ⟨hτ, A, μF, hμF, μE, hμE, ∑ i, a i, 1, one_ne_zero, fun φ f hpair => ?_⟩
  obtain ⟨hφ, hf, hdet, hc⟩ := hpair
  have hx := hsum ⟨(φ, f), hc, hφ.isSigmaRegularSupported, hf.isRegularSupported, hdet⟩
  rw [one_mul]
  refine hx.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  obtain ⟨s, s', hs, hs', hsame⟩ :=
    CyclicStableDescentReduction.exists_sameResidueDegreePowers hW (hD' i).2.1
  obtain ⟨χ, hχ, htw⟩ := hfib K L r R.isoClass (S i).isoClass s s' hs hs' hsame
  obtain ⟨e⟩ :=
    CuspidalSpectralPresentation.nonempty_localComponent_equiv_of_finiteOrderDeterminantTwist
      D (D' i) v χ htw hirr (hD' i).2.2.1
  have hκ : (χ.finiteComponent v).toMonoidHom.comp GeneralLinear.determinant =
      (χ.finiteLocalDeterminant (r + 1) v).toMonoidHom :=
    MonoidHom.ext fun g => (χ.finiteLocalDeterminant_eq_finiteComponent_det (r + 1) v g).symm
  rw [hκ] at e
  exact normTrivialDeterminantTrace (E := L) χ (r + 1) v μF (D.localComponent v).representation
    hπ ((D' i).localComponent v).representation (hπ' i) hχ ⟨e.symm⟩ f hdet

/-- For every datum of the elliptic twisted trace identity with both number fields in the
universe `u`, the Hecke trace comparison at the base place `v` for the regular norm concordant
pairs holds (`CyclicBaseChangeHeckeExpansionAt`). -/
def CyclicBaseChangeHeckeExpansionProducerStatement : Prop :=
  ∀ (F : Type u) (E : Type u) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsUnramifiedAtInfinitePlaces F E]
    [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    (σ : E ≃ₐ[F] E) (l : ℕ), l.Prime → ∀ hσ : IsCyclicAlgebra σ l,
    ∀ (v : Langlands.Global.FinitePlace F) (w : FinitePlacesAbove E v),
      (∀ w'' : FinitePlacesAbove E v, w'' = w) →
    ∀ (v' : Langlands.Global.FinitePlace F) (w' : FinitePlacesAbove E v'),
      v' ≠ v → (∀ w'' : FinitePlacesAbove E v', w'' = w') →
    ∀ (r : ℕ) (S : CuspidalOperatorRealization F r) (T : CuspidalOperatorRealization E r)
      (P : CuspidalSpectralPresentation.{u, uW} T),
      ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter S →
      (P.localComponent w.1).IsSupercuspidal →
      (P.localComponent w'.1).IsSupercuspidal →
      CuspidalOperatorRealization.IsoClass.IsWeakBaseChangeOf.{u, u, uV, uW}
        T.isoClass S.isoClass →
    ∀ D : CuspidalSpectralPresentation.{u, uV} S,
      (D.localComponent v).IsIrreducible → (D.localComponent v).IsAdmissible →
      CyclicBaseChangeHeckeExpansionAt.{u, uV, uW} hσ P w

/-- **The elliptic twisted trace identity from Hecke trace comparisons on regular pairs.** The
cyclic cuspidal fibre statement, elliptic nonvanishing for twisted supercuspidal characters and
the Hecke trace comparisons for all data in one universe give the identity for number fields
in independent universes. -/
theorem cyclicBaseChangeEllipticTraceIdentity_of_heckeExpansion
    (hfib : CyclicCuspidalFiberStatement.{u, u, uV, uV})
    (hNV : TwistedSupercuspidalEllipticNonvanishingStatement.{u, u, u})
    (hcomp : CyclicBaseChangeHeckeExpansionProducerStatement.{u, uV, uW}) :
    CyclicBaseChangeEllipticTraceIdentityStatement.{u, uE, uV, uW} := by
  apply cyclicBaseChangeEllipticTraceIdentity_of_sameUniverse
  apply cyclicBaseChangeEllipticTraceIdentity_iff_withConclusion.mpr
  intro F E _ _ _ _ _ _ _ _ σ l hl hσ v w hw v' w' hv' hw' r S T P hunit hsc hsc' hbc
    D hirr hadm
  exact CyclicBaseChangeEllipticConclusion.of_fixedHaar hσ w hw P D hadm hsc hNV
    (CyclicBaseChangeFixedHaarTraceRelation.of_heckeExpansion hσ hfib w P D hadm hirr hbc
      (hcomp F E σ l hl hσ v w hw v' w' hv' hw' r S T P hunit hsc hsc' hbc D hirr hadm))

end Langlands.TraceFormula
