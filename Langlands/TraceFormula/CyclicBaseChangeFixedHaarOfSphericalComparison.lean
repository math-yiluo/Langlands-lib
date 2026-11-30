import Langlands.TraceFormula.CyclicBaseChangeEllipticTraceIdentityFixedHaar
import Langlands.TraceFormula.CuspidalSphericalTraceAssembly
import Langlands.TraceFormula.NormTrivialDeterminantTrace
import Langlands.Automorphic.LocalDeterminantTwist
import Langlands.Automorphic.Unramified.CyclicStableDescentReductionProof
import Langlands.Global.AdelicFunctoriality.UniquePlaceTensor
import Langlands.BaseChange.CyclicNormDeterminant

/-! # The fixed-Haar trace relation from a spherical trace comparison

At a finite place `v` of a number field `K` with one place `w` of a cyclic extension `L` above
it, this module derives the separated trace relation `CyclicBaseChangeFixedHaarTraceRelation`
for a cuspidal realization `R` of `GL_(r+1)` over `K` and a weak base change `T` over `L` from a
spherical trace comparison (`HasCuspidalSphericalTraceComparison`) whose test family is the
family of elliptic norm test pairs at `v` and whose twisted term is the twisted trace of the
local component of `T` at `w`, assuming the cyclic cuspidal fibre statement. The ordinary
summands of the comparison are norm-trivial determinant twists of `R`, whose traces agree with
that of `R` on tests supported on norm determinants. See the paired Markdown. -/

noncomputable section

universe u uV uW uI uJ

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

/-- A spherical trace comparison at `v` for the elliptic norm test pairs: an intertwiner `A`
of the local component of `T` at `w` with its twist by `σ`, two Haar measures, and the
comparison whose test family is the family of elliptic norm test pairs for these measures,
whose ordinary test is the lower function of the pair and whose twisted term is the twisted
trace of `A` at the upper function. -/
def CyclicBaseChangeSphericalComparisonAt {σ : L ≃ₐ[K] L} {l : ℕ} (hσ : IsCyclicAlgebra σ l)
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
    HasCuspidalSphericalTraceComparison.{u, uV, uW, u, uI, uJ} v T P μF
      (fun x : {p : SchwartzBruhat Wᵥ × SchwartzBruhat Gᵥ //
          IsEllipticNormTestPair σv l μF μE p.1 p.2} => x.1.2)
      (fun x => twistedDistribution μE τ hτ A.toLinearMap x.1.1)

set_option maxHeartbeats 5100000 in
/-- **The fixed-Haar trace relation from a spherical trace comparison.** Assume the cyclic
cuspidal fibre statement. Let `R` be a cuspidal realization of `GL_(r+1)` over `K` with a
presentation `D` whose component at `v` is irreducible and admissible, and `T` over `L` a weak
base change of `R` with a presentation `P`. A spherical trace comparison at `v` for the elliptic
norm test pairs gives the trace relation at `v` with multiplier one on the twisted term. -/
theorem CyclicBaseChangeFixedHaarTraceRelation.of_sphericalComparison
    {σ : L ≃ₐ[K] L} {l : ℕ} (hσ : IsCyclicAlgebra σ l)
    (hfib : CyclicCuspidalFiberStatement.{u, u, uV, uV})
    (w : FinitePlacesAbove L v)
    (P : CuspidalSpectralPresentation.{u, uW} T) (D : CuspidalSpectralPresentation.{u, uV} R)
    (hπ : (D.localComponent v).IsAdmissible) (hirr : (D.localComponent v).IsIrreducible)
    (hW : CuspidalOperatorRealization.IsoClass.IsWeakBaseChangeOf.{u, u, uV, uW}
      T.isoClass R.isoClass)
    (hcomp : CyclicBaseChangeSphericalComparisonAt.{u, uV, uW, uI, uJ} hσ P w) :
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
  obtain ⟨hτ, A, μF, hμF, μE, hμE, hS⟩ := hcomp
  let : μF.IsHaarMeasure := hμF
  let : μE.IsHaarMeasure := hμE
  obtain ⟨k, S, D', hD', hπ', a, hsum⟩ :=
    cuspidalHeckeTraceAssembly.{u, u, uV, uW, u, uI, uJ, u} hfib K L r T P v μF _ _ _
      hS.to_heckeComparison
  refine ⟨hτ, A, μF, hμF, μE, hμE, ∑ i, a i, 1, one_ne_zero, fun φ f hpair => ?_⟩
  have hx := hsum ⟨(φ, f), hpair⟩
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
    hπ ((D' i).localComponent v).representation (hπ' i) hχ ⟨e.symm⟩ f hpair.2.2.1

/-- **The elliptic conclusion from a spherical trace comparison.** With elliptic nonvanishing
for twisted supercuspidal characters and a supercuspidal component of `P` at the only place `w`
above `v`, the spherical trace comparison at `v` gives the local elliptic conclusion. -/
theorem CyclicBaseChangeEllipticConclusion.of_sphericalComparison
    {σ : L ≃ₐ[K] L} {l : ℕ} (hσ : IsCyclicAlgebra σ l)
    (hfib : CyclicCuspidalFiberStatement.{u, u, uV, uV})
    (hNV : TwistedSupercuspidalEllipticNonvanishingStatement.{u, u, u})
    (w : FinitePlacesAbove L v) (hw : ∀ w' : FinitePlacesAbove L v, w' = w)
    (P : CuspidalSpectralPresentation.{u, uW} T) (D : CuspidalSpectralPresentation.{u, uV} R)
    (hπ : (D.localComponent v).IsAdmissible) (hirr : (D.localComponent v).IsIrreducible)
    (hsc : (P.localComponent w.1).IsSupercuspidal)
    (hW : CuspidalOperatorRealization.IsoClass.IsWeakBaseChangeOf.{u, u, uV, uW}
      T.isoClass R.isoClass)
    (hcomp : CyclicBaseChangeSphericalComparisonAt.{u, uV, uW, uI, uJ} hσ P w) :
    CyclicBaseChangeEllipticConclusion σ l v w P D :=
  CyclicBaseChangeEllipticConclusion.of_fixedHaar hσ w hw P D hπ hsc hNV
    (CyclicBaseChangeFixedHaarTraceRelation.of_sphericalComparison hσ hfib w P D hπ hirr hW hcomp)

end Langlands.TraceFormula
