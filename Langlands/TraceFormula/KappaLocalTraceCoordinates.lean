import Langlands.BaseChange.KappaLift
import Langlands.BaseChange.SigmaLiftTransport
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.TraceFormula.LocalTraceGroupTransport

/-! # Determinant-twisted local traces in matrix coordinates -/

noncomputable section

open MeasureTheory
open Langlands.BaseChange Langlands.HarmonicAnalysis

namespace Langlands.TraceFormula

universe uG uK uV uW

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G]
  {K : Type uK} [Field K] [TopologicalSpace K] [IsTopologicalRing K] {n : ℕ}
  [T2Space (GeneralLinear n K)] [LocallyCompactSpace (GeneralLinear n K)]
  [TotallyDisconnectedSpace (GeneralLinear n K)]
  [MeasurableSpace (GeneralLinear n K)] [BorelSpace (GeneralLinear n K)]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]
  (d : G ≃ₜ* GeneralLinear n K)
  (ν : Measure G) [ν.IsHaarMeasure] (μ : Measure (GeneralLinear n K)) [μ.IsHaarMeasure]
  (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)
  (π : Representation ℂ (GeneralLinear n K) W) (hπ : IsAdmissible π)
  (κ : Kˣ →* Circle)

/-- In matrix coordinates a nonzero character intertwiner gives a κ-intertwiner
with the same twisted distribution on pulled-back tests. -/
def KappaLocalTraceCoordinatesStatement : Prop :=
  MeasurePreserving d ν μ →
  Representation.Equiv (π.comp d.toMonoidHom) ρ →
  ∀ (A : Module.End ℂ V), A ≠ 0 →
    (∀ g x, ρ g (A x) = (κ (GeneralLinear.determinant (d g)) : ℂ) • A (ρ g x)) →
    ∃ B : Module.End ℂ W, IsKappaIntertwiner κ π B ∧
      ∀ f : SchwartzBruhat (GeneralLinear n K),
        twistedDistribution ν ρ hρ A (Hecke.TestFunction.pullback d.toHomeomorph f) =
          twistedDistribution μ π hπ B f

theorem kappaLocalTraceCoordinates :
    KappaLocalTraceCoordinatesStatement d ν μ ρ hρ π hπ κ := by
  intro hd e A hA hcov
  let B := e.symm.toLinearEquiv.conj A
  refine ⟨B, ⟨?_, ?_⟩, ?_⟩
  · intro h
    exact hA (e.symm.toLinearEquiv.conj.injective (h.trans (map_zero _).symm))
  · intro y
    obtain ⟨g, rfl⟩ := d.surjective y
    have he (z : W) : e (π (d g) z) = ρ g (e z) :=
      e.toIntertwiningMap.isIntertwining _ _ g z
    ext z
    apply e.injective
    change e (π (d g) (e.symm (A (e z)))) =
      e ((κ (GeneralLinear.determinant (d g)) : ℂ) • e.symm (A (e (π (d g) z))))
    rw [he, map_smul, he, e.apply_symm_apply, e.apply_symm_apply, hcov]
  · intro f
    have hπd := isAdmissible_comp_continuousMulEquiv π d hπ
    have h₁ := twistedDistribution_eq_of_equivalent ν hρ hπd e.symm A
    exact (DFunLike.congr_fun h₁ (Hecke.TestFunction.pullback d.toHomeomorph f)).symm.trans
      (twistedDistribution_pullback_groupIso ν μ d hd π hπ hπd B f)

end Langlands.TraceFormula
