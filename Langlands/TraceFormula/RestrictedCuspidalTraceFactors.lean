import Langlands.TraceFormula.GroupSchemeCuspidalRestrictedTraceFactorizationStatement
import Langlands.TraceFormula.CyclicRestrictedSpectralTest
import Langlands.TraceFormula.HilbertSumTwistPermutation

/-! # Fixed local factors of a cuspidal trace and its adelic twist -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open Langlands.QuotientIntegration Langlands.HarmonicAnalysis Langlands.BaseChange
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 400000

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive G)
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I) (hc : IsCentral i)
  [(Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant]

set_option hygiene false in
local notation "Places" => Langlands.Global.FinitePlace F
set_option hygiene false in
local notation "Γ" => positiveRationalSubgroup F G T i
set_option hygiene false in
local notation "mQ" => positiveRationalQuotientHaarMeasure F G T i
set_option hygiene false in
local notation "S" => fullAEL2CuspidalSubmodule F G hPD hG T i hi I e hc
set_option hygiene false in
local notation "π" => fullAEL2CuspidalBoundedRightAction F G hPD hG T i hi I e hc

variable [∀ p : Places, MeasurableSpace (PlaceGroupPoints F G (.inr p))]
  [∀ p : Places, BorelSpace (PlaceGroupPoints F G (.inr p))]
  [∀ p : Places, LocallyCompactSpace (PlaceGroupPoints F G (.inr p))]
  [∀ p : Places, TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr p))]
  (U : ∀ p : Places, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
  (m : ∀ p : Places, Measure (PlaceGroupPoints F G (.inr p))) [∀ p, (m p).IsHaarMeasure]
  (mInf : Measure (InfiniteAdelicGroupPoints F G))
  (ν : Measure (AdelicGroupPoints F G)) [ν.IsHaarMeasure]
  (P : Submodule ℂ S) [CompleteSpace P]

/-- Local and archimedean factors chosen once for one closed cuspidal summand. -/
structure RestrictedCuspidalTraceFactors where
  V : Places → Type u
  [addV : ∀ p, AddCommGroup (V p)]
  [moduleV : ∀ p, Module ℂ (V p)]
  ρ : ∀ p, Representation ℂ (PlaceGroupPoints F G (.inr p)) (V p)
  admissible : ∀ p, IsAdmissible (ρ p)
  irreducible : ∀ p, (ρ p).IsIrreducible
  localOccurrence (p : Places) : ∃ j : V p →ₗ[ℂ] S, j ≠ 0 ∧ LinearMap.range j ≤ P ∧
    ∀ g x, j (ρ p g x) = π (ofPlace F G (.inr p) g) (j x)
  localUniqueness (p : Places) (V' : Type u) [AddCommGroup V'] [Module ℂ V']
      (ρ' : Representation ℂ (PlaceGroupPoints F G (.inr p)) V') :
    IsSmooth ρ' → ρ'.IsIrreducible →
    ∀ j : V' →ₗ[ℂ] S, j ≠ 0 → LinearMap.range j ≤ P →
      (∀ g x, j (ρ' g x) = π (ofPlace F G (.inr p) g) (j x)) →
      Nonempty (ρ'.Equiv (ρ p))
  H : Type u
  [normedH : NormedAddCommGroup H]
  [innerH : InnerProductSpace ℂ H]
  [completeH : CompleteSpace H]
  σ : InfiniteAdelicGroupPoints F G →* (H →L[ℂ] H)
  archNorm (g : InfiniteAdelicGroupPoints F G) (x : H) : ‖σ g x‖ = ‖x‖
  archMeas (x : H) : AEStronglyMeasurable (fun g => σ g x) mInf
  archCont : IsContinuousRepresentation σ
  archIrreducible : IsTopologicallyIrreducible σ
  archOccurrence : ∃ j : H →ₗᵢ[ℂ] S, (∀ x, j x ∈ P) ∧
    ∀ g x, j (σ g x) = π (ofInfinite F G g) (j x)
  exceptional : Finset Places
  unitFixedLine : ∀ p ∉ exceptional,
    m p (U p) = 1 ∧ Module.finrank ℂ (fixedVectors (ρ p) (U p).toSubgroup) = 1
  scale : ℝ
  scale_pos : 0 < scale
  trace_eq :
    ∀ (s : Finset Places), exceptional ⊆ s →
      ∀ (b : InfiniteAdelicGroupPoints F G → ℂ) (hb : Integrable b mInf),
      let B := integratedIsometricAction mInf σ archNorm archMeas b hb
      IsTraceClass B → ∀ f : ∀ p : s, SchwartzBruhat (PlaceGroupPoints F G (.inr p.1)),
        ∀ hf : Integrable (restrictedSpectralTest F s U b f) ν,
          let R := P.orthogonalProjectionOnto ∘L
            fullAEL2CuspidalIntegratedAction F G hPD hG T i hi I e hc ν _ hf ∘L P.subtypeL
          IsTraceClass (E := P) R →
            operatorTrace (E := P) R = (scale : ℂ) * operatorTrace (E := H) B *
              ∏ p : s, Character.distribution (m p.1) (ρ p.1) (admissible p.1) (f p)

attribute [instance] RestrictedCuspidalTraceFactors.addV RestrictedCuspidalTraceFactors.moduleV
  RestrictedCuspidalTraceFactors.normedH RestrictedCuspidalTraceFactors.innerH
  RestrictedCuspidalTraceFactors.completeH

variable (C : RestrictedCuspidalTraceFactors F G hPD hG T i hi I e hc U m mInf ν P)
  (θ : ∀ p : Places, PlaceGroupPoints F G (.inr p) ≃ₜ* PlaceGroupPoints F G (.inr p))
  (θInf : InfiniteAdelicGroupPoints F G ≃ₜ* InfiniteAdelicGroupPoints F G)
  (J : Lp ℂ 2 mQ →L[ℂ] Lp ℂ 2 mQ)

/-- The intertwining factors of the twist can be fixed on the same local representations. -/
structure RestrictedCuspidalTwistFactors where
  A : ∀ p, Representation.Equiv (C.ρ p) ((C.ρ p).comp (θ p).toMonoidHom)
  AInf : C.H →L[ℂ] C.H
  AInf_bijective : Function.Bijective AInf
  AInf_equivariant : ∀ g x, AInf (C.σ g x) = C.σ (θInf g) (AInf x)
  exceptional : Finset Places
  exceptional_mono : C.exceptional ⊆ exceptional
  unitNormalized : ∀ v ∉ exceptional, (∀ x, θ v x ∈ U v ↔ x ∈ U v) ∧
    ∀ x ∈ fixedVectors (C.ρ v) (U v).toSubgroup, A v x = x
  scale : ℂ
  scale_ne_zero : scale ≠ 0
  trace_eq :
    ∀ (s : Finset Places), exceptional ⊆ s →
      ∀ (b : InfiniteAdelicGroupPoints F G → ℂ) (hb : Integrable b mInf),
        let B := integratedIsometricAction mInf C.σ C.archNorm C.archMeas b hb
        IsTraceClass (E := C.H) B → ∀ f : ∀ p : s, SchwartzBruhat (PlaceGroupPoints F G (.inr p.1)),
          ∀ hf : Integrable (restrictedSpectralTest F s U b f) ν,
            let R := haarQuotientL2IntegratedAction F G T i hi I e hc ν _ hf
            let RP := P.orthogonalProjectionOnto ∘L
              ((S).orthogonalProjectionOnto ∘L (R ∘L J) ∘L (S).subtypeL) ∘L P.subtypeL
            IsTraceClass (E := P) RP →
              operatorTrace (E := P) RP = scale * operatorTrace (E := C.H) (B ∘L AInf) *
                ∏ p : s, twistedDistribution (m p.1) (C.ρ p.1) (C.admissible p.1) (A p.1).toLinearMap (f p)

variable [mInf.IsHaarMeasure]

/-- The restricted trace factorization supplies reusable witness data on the
given summand, including the twist factors for any compatible twist. -/
def RestrictedCuspidalTraceFactorsStatement : Prop :=
  have := ‹ν.IsHaarMeasure›;
  have := ‹mInf.IsHaarMeasure›;
  GroupSchemeCuspidalRestrictedTraceFactorizationStatement.{u} →
  (∀ p, IsCompact (U p : Set (PlaceGroupPoints F G (.inr p)))) →
  IsUniformlyIntegral F G (extendFinite F G fun p => (U p).toSubgroup) →
  (∀ g : AdelicGroupPoints F G, ∀ᶠ p in Filter.cofinite, atPlace F G (.inr p) g ∈ U p) →
  (∀ᶠ p in Filter.cofinite, m p (U p) = 1) →
  IsIrreducibleClosedSummand π P →
  ∃ C : RestrictedCuspidalTraceFactors F G hPD hG T i hi I e hc U m mInf ν P,
    ∀ (Θ : AdelicGroupPoints F G ≃ₜ* AdelicGroupPoints F G)
      (hΘ : ∀ x, Θ x ∈ Γ ↔ x ∈ Γ)
      (hΘμ : MeasurePreserving (quotientAutomorphism Γ Θ hΘ).symm mQ mQ)
      (θ : ∀ p : Places, PlaceGroupPoints F G (.inr p) ≃ₜ* PlaceGroupPoints F G (.inr p))
      (θInf : InfiniteAdelicGroupPoints F G ≃ₜ* InfiniteAdelicGroupPoints F G),
      (∀ p g, atPlace F G (.inr p) (Θ g) = θ p (atPlace F G (.inr p) g)) →
      (∀ p g, Θ (ofPlace F G (.inr p) g) = ofPlace F G (.inr p) (θ p g)) →
      (∀ g, infinite F G (Θ g) = θInf (infinite F G g)) →
      (∀ g, Θ (ofInfinite F G g) = ofInfinite F G (θInf g)) →
      (∀ᶠ p in Filter.cofinite, ∀ g, θ p g ∈ U p ↔ g ∈ U p) →
      let J := twistOperator Γ Θ hΘ mQ hΘμ
      (∀ x ∈ P, ∃ y ∈ P, (y : Lp ℂ 2 mQ) = J (x : Lp ℂ 2 mQ)) →
      Nonempty (RestrictedCuspidalTwistFactors F G hPD hG T i hi I e hc U m mInf ν P C θ θInf J)

theorem restrictedCuspidalTraceFactors :
    RestrictedCuspidalTraceFactorsStatement F G hPD hG T i hi I e hc U m mInf ν P := by
  intro hTF hU hInt hMem hm hP
  have hf := hTF F G hPD hG T i hi I e hc U hU hInt hMem m hm mInf ν
    P hP.1 hP.2.2.1 hP.2.2.2
  obtain ⟨V, addV, modV, ρ, hρ, H, normH, innerH, completeH, σ, hn, hmeas, Ebad,
    hiρ, hocc, hlocal, hcont, hI, harch, -, hline, ⟨c, hc₀, hOrd⟩, hTw⟩ := hf
  let _ : ∀ p, AddCommGroup (V p) := addV
  let _ : ∀ p, Module ℂ (V p) := modV
  let _ : NormedAddCommGroup H := normH
  let _ : InnerProductSpace ℂ H := innerH
  let _ : CompleteSpace H := completeH
  let D : RestrictedCuspidalTraceFactors F G hPD hG T i hi I e hc U m mInf ν P :=
    { V := V
      ρ := ρ
      admissible := hρ
      irreducible := hiρ
      localOccurrence := hocc
      localUniqueness := fun p V' _ _ ρ' hSm hIrr j hj hRange hCov => by
        obtain ⟨E, hE⟩ := hlocal p V' ρ' hSm hIrr j hj hRange hCov
        exact ⟨Representation.Equiv.mk E (fun g => LinearMap.ext fun x => hE g x)⟩
      H := H
      σ := σ
      archNorm := hn
      archMeas := hmeas
      archCont := hcont
      archIrreducible := hI
      archOccurrence := harch
      exceptional := Ebad
      unitFixedLine := hline
      scale := c
      scale_pos := hc₀
      trace_eq := hOrd }
  refine ⟨D, ?_⟩
  intro Θ hΘ hΘμ θ θInf hp hLoc hInf hEmb hTail J hJP
  obtain ⟨A, AInf, Ebad', hA, hACov, hInfBij, hInfCov, hEE, hNorm, c', hc', hTrace⟩ :=
    hTw Θ hΘ hΘμ θ θInf hp hLoc hInf hEmb hTail hJP
  let B (p : Places) : Representation.Equiv (ρ p) ((ρ p).comp (θ p).toMonoidHom) :=
    Representation.Equiv.mk (LinearEquiv.ofBijective (A p) (hA p))
      (fun g => LinearMap.ext fun x => hACov p g x)
  exact ⟨⟨B, AInf, hInfBij, hInfCov, Ebad', hEE, hNorm, c', hc', hTrace⟩⟩

end Langlands.TraceFormula
