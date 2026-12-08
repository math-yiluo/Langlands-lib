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

/-- Conjugate the endomorphism by the representation equivalence and transport
the twisted distribution along the local coordinate isomorphism. -/
theorem localFactor_twistedDistribution_conj (E : Representation.Equiv (π.comp d.toMonoidHom) ρ)
    (B : Module.End ℂ X) (f : SchwartzBruhat M) :
    letI := d.symm.isHaarMeasure_map m
    twistedDistribution ν ρ hρ (E.toLinearEquiv.conj B) (pull f) =
      twistedDistribution m π hπ B f := by
  let : (ν).IsHaarMeasure := d.symm.isHaarMeasure_map m
  let h := isAdmissible_comp_continuousMulEquiv π d hπ
  have he := twistedDistribution_eq_of_equivalent ν h hρ E B
  have hmap (m' : Measure M) [m'.IsHaarMeasure] (hm : (ν).map d = m') :
      twistedDistribution ν (π.comp d.toMonoidHom) h B (pull f) =
        twistedDistribution m' π hπ B f := by
    subst m'
    let : ((ν).map d).IsHaarMeasure := d.isHaarMeasure_map ν
    simpa only [localFactor_test_push_pull d f] using
      twistedDistribution_comp_equiv d ν π hπ h B (pull f)
  rw [he]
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
  rw [← hc]
  exact localFactor_twistedDistribution_conj d m ρ hρ π hπ E B.toLinearMap f

/-- Local coordinates transport a nonzero character intertwiner and its
weighted trace to the equivalent representation on the matrix group. -/
def LocalFactorWeightedTraceCoordinatesStatement : Prop :=
  Nonempty (Representation.Equiv (π.comp d.toMonoidHom) ρ) →
  ∀ (ω : M →* Circle) (A : Module.End ℂ V), A ≠ 0 →
    (∀ g x, ρ g (A x) = (ω (d g) : ℂ) • A (ρ g x)) →
    letI := d.symm.isHaarMeasure_map m
    ∃ B : Module.End ℂ X, B ≠ 0 ∧
      (∀ g, π g ∘ₗ B = (ω g : ℂ) • (B ∘ₗ π g)) ∧
      ∀ f : SchwartzBruhat M, twistedDistribution ν ρ hρ A (pull f) =
        twistedDistribution m π hπ B f

theorem localFactorWeightedTraceCoordinates :
    LocalFactorWeightedTraceCoordinatesStatement d m ρ hρ π hπ := by
  intro ⟨E⟩ ω A hA hCov
  let : (ν).IsHaarMeasure := d.symm.isHaarMeasure_map m
  let B := E.toLinearEquiv.symm.conj A
  have hB (x : X) : E (B x) = A (E x) := E.apply_symm_apply _
  have hE (g : G) (x : X) : E (π (d g) x) = ρ g (E x) :=
    E.toIntertwiningMap.isIntertwining _ _ g x
  have hc : E.toLinearEquiv.conj B = A := by
    ext x
    change E (B (E.symm x)) = A x
    rw [hB, E.apply_symm_apply]
  refine ⟨B, fun h => hA (by rw [← hc, h, map_zero]), ?_, fun f => ?_⟩
  · intro y
    ext x
    let g := d.symm y
    have hg : d g = y := d.apply_symm_apply y
    change π y (B x) = (ω y : ℂ) • B (π y x)
    rw [← hg]
    apply E.injective
    calc
      E (π (d g) (B x)) = ρ g (A (E x)) := (hE g (B x)).trans (congrArg (ρ g) (hB x))
      _ = (ω (d g) : ℂ) • A (ρ g (E x)) := hCov g (E x)
      _ = (ω (d g) : ℂ) • E (B (π (d g) x)) :=
        congrArg (fun z : V => (ω (d g) : ℂ) • z) ((congrArg A (hE g x).symm).trans (hB _).symm)
      _ = E ((ω (d g) : ℂ) • B (π (d g) x)) := (map_smul E.toLinearEquiv _ _).symm
  · rw [← hc]
    exact localFactor_twistedDistribution_conj d m ρ hρ π hπ E B f

end Langlands.TraceFormula
