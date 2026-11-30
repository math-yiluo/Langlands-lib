import Langlands.TraceFormula.CyclicBaseChangeEllipticTraceIdentityUniverse
import Langlands.TraceFormula.GeneralLinearBaseChangeLocal
import Langlands.BaseChange.EllipticTraceIdentityConstant
import Langlands.BaseChange.UniquePlaceTensorCompletion

/-! # The local elliptic conclusion from a fixed-Haar trace relation -/

noncomputable section

universe u uV uW

open MeasureTheory
open Langlands.Automorphic Langlands.BaseChange Langlands.Global Langlands.HarmonicAnalysis
open Langlands.Global.AdelicFunctoriality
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
  {v : FinitePlace K} {w : FinitePlacesAbove L v}

local notation "Kᵥ" => v.adicCompletion K
local notation "Eᵥ" => v.adicCompletion K ⊗[K] L
local notation "Gᵥ" => GeneralLinear (r + 1) (v.adicCompletion K)
local notation "Wᵥ" => GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L)

set_option maxRecDepth 4096
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false

/-- At the actual base place, the separated trace relation uses one choice of Haar measures
and one nonzero multiplier on the twisted term. -/
def CyclicBaseChangeFixedHaarTraceRelation {σ : L ≃ₐ[K] L} {l : ℕ} (hσ : IsCyclicAlgebra σ l)
    (P : CuspidalSpectralPresentation.{u, uW} T) (D : CuspidalSpectralPresentation.{u, uV} R)
    (hπ : (D.localComponent v).IsAdmissible) (w : FinitePlacesAbove L v) : Prop :=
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
    (μF : Measure Gᵥ) (hμF : μF.IsHaarMeasure) (μE : Measure Wᵥ) (hμE : μE.IsHaarMeasure)
    (a b : ℂ),
    letI := hμF
    letI := hμE
    b ≠ 0 ∧ ∀ (φ : SchwartzBruhat Wᵥ) (f : SchwartzBruhat Gᵥ),
      IsEllipticNormTestPair σv l μF μE φ f →
        b * twistedDistribution μE τ hτ A.toLinearMap φ =
          a * Character.distribution μF (D.localComponent v).representation hπ f

set_option maxHeartbeats 5100000 in
/-- Elliptic nonvanishing at a unique upper place supplies the nonzero test needed
to remove the Haar normalization from the separated relation. -/
theorem CyclicBaseChangeEllipticConclusion.of_fixedHaar
    {σ : L ≃ₐ[K] L} {l : ℕ} (hσ : IsCyclicAlgebra σ l)
    (w : FinitePlacesAbove L v) (hw : ∀ w' : FinitePlacesAbove L v, w' = w)
    (P : CuspidalSpectralPresentation.{u, uW} T) (D : CuspidalSpectralPresentation.{u, uV} R)
    (hπ : (D.localComponent v).IsAdmissible) (hsc : (P.localComponent w.1).IsSupercuspidal)
    (hNV : TwistedSupercuspidalEllipticNonvanishingStatement.{u, u, u})
    (hTrace : CyclicBaseChangeFixedHaarTraceRelation hσ P D hπ w) :
    CyclicBaseChangeEllipticConclusion σ l v w P D := by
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
  have : CharZero Kᵥ := charZero_of_injective_algebraMap (algebraMap K Kᵥ).injective
  let σv : Eᵥ ≃ₐ[Kᵥ] Eᵥ := Algebra.TensorProduct.congr AlgEquiv.refl σ
  have hCyc : IsCyclicAlgebra σv l := isCyclicAlgebra_localGalois K L σ l (.inr v) hσ
  obtain ⟨hτ, A, μF, hμF, μE, hμE, a, b, hb, hid⟩ := hTrace
  let : μF.IsHaarMeasure := hμF
  let : μE.IsHaarMeasure := hμE
  obtain ⟨hIrred, hSuper⟩ := ((P.localComponent w.1).isSupercuspidal_iff_representation).mp hsc
  have hNonzero := exists_sigmaEllipticSupported_twistedDistribution_ne_zero_uniquePlace
    w hw hNV hσ (n := r + 1) (Nat.succ_pos r) (P.localComponent w.1).representation hSuper hIrred hτ A μE
  have hFinal := HasEllipticTraceIdentity.of_fixedHaar hCyc
    (D.localComponent v).representation hπ
    ((P.localComponent w.1).representation.comp (tensorComponentMap (r + 1) v w))
    hτ A μF μE a b hb hid hNonzero
  unfold CyclicBaseChangeEllipticConclusion
  refine ⟨hπ, ?_⟩
  with_reducible exact hFinal

end Langlands.TraceFormula
