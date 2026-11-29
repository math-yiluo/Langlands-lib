import Langlands.BaseChange.TwistedLocalGroupTransport
import Langlands.BaseChange.SigmaLiftTransport

/-! # Exact ordinary and twisted traces of local factors in matrix coordinates -/

noncomputable section

open MeasureTheory
open Langlands.BaseChange Langlands.HarmonicAnalysis Langlands.Hecke

namespace Langlands.TraceFormula

universe u v w z

set_option backward.isDefEq.respectTransparency false

variable {G : Type u} {M : Type v} [Group G] [Group M] [TopologicalSpace G] [TopologicalSpace M]
  [IsTopologicalGroup G] [IsTopologicalGroup M]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace M] [BorelSpace M]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
  {V : Type w} [AddCommGroup V] [Module ℂ V]
  {X : Type z} [AddCommGroup X] [Module ℂ X]
  (d : G ≃ₜ* M) (m : Measure M) [m.IsHaarMeasure]
  (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)
  (π : Representation ℂ M X) (hπ : IsAdmissible π)

set_option hygiene false in
local notation "ν" => m.map d.symm
set_option hygiene false in
local notation "pull" => TestFunction.pullback d.toHomeomorph
set_option hygiene false in
local notation "push" => TestFunction.pullback d.symm.toHomeomorph

omit [IsTopologicalGroup G] [IsTopologicalGroup M] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
  [m.IsHaarMeasure] in
private theorem localFactor_measure_map : (ν).map d = m :=
  MeasurableEquiv.map_map_symm d.toHomeomorph.toMeasurableEquiv

omit [IsTopologicalGroup G] [IsTopologicalGroup M]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace M] [BorelSpace M]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M] in
private theorem localFactor_test_push_pull (f : SchwartzBruhat M) : push (pull f) = f := by
  ext x
  exact congrArg f (d.apply_symm_apply x)

/-- Ordinary local traces computed with the pulled-back Haar and test are the
arithmetic local trace after identification of the representations. -/
theorem localFactor_distribution_eq (E : Representation.Equiv (π.comp d.toMonoidHom) ρ)
    (f : SchwartzBruhat M) :
    letI := d.symm.isHaarMeasure_map m
    Character.distribution ν ρ hρ (pull f) = Character.distribution m π hπ f := by
  let : (ν).IsHaarMeasure := d.symm.isHaarMeasure_map m
  let h := isAdmissible_comp_continuousMulEquiv π d hπ
  have hE := Character.distribution_eq_of_equivariant ν (π.comp d.toMonoidHom) h
    ρ hρ E.toLinearEquiv (E.toIntertwiningMap.isIntertwining _ _)
  have hmap (m' : Measure M) [m'.IsHaarMeasure] (hm : (ν).map d = m') :
      Character.distribution ν (π.comp d.toMonoidHom) h (pull f) =
        Character.distribution m' π hπ f := by
    subst m'
    let : ((ν).map d).IsHaarMeasure := d.isHaarMeasure_map ν
    simpa only [localFactor_test_push_pull d f] using
      distribution_comp_equiv d ν π hπ h (pull f)
  rw [← hE]
  exact hmap m (localFactor_measure_map d m)

/-- Compatible local coordinate changes and representation equivalences carry the
chosen twist and the resulting distribution to the matrix group. -/
def LocalFactorTwistedTraceCoordinatesStatement : Prop :=
  Nonempty (Representation.Equiv (π.comp d.toMonoidHom) ρ) →
  ∀ (θ : MulAut G) (η : MulAut M), (∀ g, d (θ g) = η (d g)) →
    ∀ A : ρ.Equiv (ρ.comp θ.toMonoidHom),
      letI := d.symm.isHaarMeasure_map m
      ∃ B : π.Equiv (π.comp η.toMonoidHom),
        ∀ f : SchwartzBruhat M, twistedDistribution ν ρ hρ A.toLinearMap (pull f) =
          twistedDistribution m π hπ B.toLinearMap f

theorem localFactorTwistedTraceCoordinates :
    LocalFactorTwistedTraceCoordinatesStatement d m ρ hρ π hπ := by
  intro ⟨E⟩ θ η hθ A
  let : (ν).IsHaarMeasure := d.symm.isHaarMeasure_map m
  have hE (g : G) (x : X) : E (π (d g) x) = ρ g (E x) :=
    E.toIntertwiningMap.isIntertwining _ _ g x
  let C := (E.toLinearEquiv.trans A.toLinearEquiv).trans E.toLinearEquiv.symm
  let B : π.Equiv (π.comp η.toMonoidHom) := Representation.Equiv.mk C (fun y => by
    ext x
    let g := d.symm y
    have hg : d g = y := d.apply_symm_apply y
    have hθη : d (θ g) = η y := (hθ g).trans (congrArg η hg)
    change E.symm (A (E (π y x))) = π (η y) (E.symm (A (E x)))
    apply E.injective
    change E (E.symm (A (E (π y x)))) = E (π (η y) (E.symm (A (E x))))
    rw [E.apply_symm_apply]
    have hA := A.toIntertwiningMap.isIntertwining _ _ g (E x)
    change A (ρ g (E x)) = ρ (θ g) (A (E x)) at hA
    have h₁ := hE g x
    rw [hg] at h₁
    rw [h₁, hA, ← hθη, hE, E.apply_symm_apply])
  have hc : E.toLinearEquiv.conj B.toLinearMap = A.toLinearMap := by
    ext x
    change E (E.symm (A (E (E.symm x)))) = A x
    rw [E.apply_symm_apply, E.apply_symm_apply]
  refine ⟨B, fun f => ?_⟩
  let h := isAdmissible_comp_continuousMulEquiv π d hπ
  have he := twistedDistribution_eq_of_equivalent ν h hρ E B.toLinearMap
  rw [hc] at he
  have hmap (m' : Measure M) [m'.IsHaarMeasure] (hm : (ν).map d = m') :
      twistedDistribution ν (π.comp d.toMonoidHom) h B.toLinearMap (pull f) =
        twistedDistribution m' π hπ B.toLinearMap f := by
    subst m'
    let : ((ν).map d).IsHaarMeasure := d.isHaarMeasure_map ν
    simpa only [localFactor_test_push_pull d f] using
      twistedDistribution_comp_equiv d ν π hπ h B.toLinearMap (pull f)
  rw [he]
  exact hmap m (localFactor_measure_map d m)

end Langlands.TraceFormula
