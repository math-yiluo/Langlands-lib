import Langlands.Stabilization.TwistedElliptic.CriterionScalarDescent
import Langlands.Stabilization.TwistedElliptic.CriterionInvariantEvaluation
import Langlands.Stabilization.TwistedElliptic.CriterionLatticeHasse

/-! # Finite local vanishing for lattice-valued torsion factor sets -/

noncomputable section
universe u

open CategoryTheory NumberField IsDedekindDomain groupCohomology
open scoped MonoidalCategory

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open ClassFieldTheory.Global ClassFieldTheory.Local FundamentalClass Tate Shapiro
open GaloisCohomology.Local Global.CompletionPadic Global.AdelicFunctoriality
open scoped Global.AdelicFunctoriality.FiniteExtension

set_option backward.isDefEq.respectTransparency false

/-- At a finite place it suffices that the field through which the arguments
factor be unramified or that the lattice have no decomposition invariants. -/
def FiniteTorsionTwoStatement : Prop :=
  ∀ {F L E : Type u} [Field F] [NumberField F] [Field L] [NumberField L]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
    [Algebra F L] [Algebra L E] [IsScalarTower F L E] [IsGalois F L]
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)) (q : HeightOneSpectrum (𝓞 E))
    [w.asIdeal.LiesOver v.asIdeal] [q.asIdeal.LiesOver w.asIdeal] [q.asIdeal.LiesOver v.asIdeal]
    (X : Rep.{u} IntegralScalar.{u} Gal(E/F)) [Module.Free IntegralScalar.{u} X]
    [Module.Finite IntegralScalar.{u} X],
    (w.asIdeal.ramificationIdx (𝓞 F) ≠ 1 →
      ∀ x : X, (∀ d : CompletionGalois v q, X.ρ (decompositionHom v q d) x = x) → x = 0) →
    ∀ c : cocycles₂ (unitsRepresentation F E ⊗ X),
    (∀ g j g' j' : Gal(E/F), g.restrictNormal L = g'.restrictNormal L →
      j.restrictNormal L = j'.restrictNormal L → c (g,j) = c (g',j')) →
    ∀ {n : ℕ}, n ≠ 0 → (∀ p, n • c p = 0) →
    groupCohomology.map (decompositionHom v q) (tensorResMap _ X (unitsLocalization v q)) 2
      (H2π _ c) = 0

set_option maxHeartbeats 800000 in
theorem finite_torsion_two : FiniteTorsionTwoStatement.{u} := by
  intro F L E _ _ _ _ _ _ _ _ _ _ _ _ v w q _ _ _ X _ _ h c hc n hn ht
  classical
  let : ValuativeRel (v.adicCompletion F) := (topologicalData v).valuativeRel
  have : IsNonarchimedeanLocalField (v.adicCompletion F) := (topologicalData v).localField
  have := isGalois_adicCompletion v q
  have := FiniteExtension.local_finite v q
  let K := AlgebraicClosure (q.adicCompletion E)
  have : CharZero (v.adicCompletion F) :=
    charZero_of_injective_algebraMap (algebraMap F (v.adicCompletion F)).injective
  have : IsAlgClosure (v.adicCompletion F) K :=
    ⟨inferInstance, Algebra.IsAlgebraic.trans _ (q.adicCompletion E) _⟩
  obtain ⟨a, ha, _⟩ := (finiteInvariantStatement (v.adicCompletion F) (q.adicCompletion E) K).2.2.1
  have hA := localTateClass finiteInvariantStatement (v.adicCompletion F) (q.adicCompletion E) K a ha
  let d := decompositionHom v q
  let Y := Rep.res d X
  have : Module.Free IntegralScalar.{u} Y := inferInstanceAs (Module.Free _ X)
  have : Module.Finite IntegralScalar.{u} Y := inferInstanceAs (Module.Finite _ X)
  by_cases he : w.asIdeal.ramificationIdx (𝓞 F) = 1
  · apply two_zero_of_invariant_forms Y _ a hA
    intro f
    rw [H2π_comp_map_apply, H2π_comp_map_apply]
    let t := tensorResMap d X (unitsLocalization v q)
    let e := invariantEvaluation Y (unitsRepresentation (v.adicCompletion F) (q.adicCompletion E)) f
    refine two_zero_in_tower (v.adicCompletion F) (w.adicCompletion L) (q.adicCompletion E) _ ?_ ?_
      (torsion_unramified_two v w he hn)
    · intro g j g' j' hg hj
      change e.hom (t.hom (c (d g,d j))) = e.hom (t.hom (c (d g',d j')))
      apply congrArg e.hom
      apply congrArg t.hom
      apply hc
      · rw [CompletionTower.decompositionHom_restrictNormal v w q,
          CompletionTower.decompositionHom_restrictNormal v w q, hg]
      · rw [CompletionTower.decompositionHom_restrictNormal v w q,
          CompletionTower.decompositionHom_restrictNormal v w q, hj]
    · rintro ⟨g,j⟩
      change n • e.hom (t.hom (c (d g,d j))) = 0
      rw [← map_nsmul, ← map_nsmul, ht, map_zero, map_zero]
  · suffices hz : ∀ x : Y.ρ.invariants, x ∈ normImage Y from
      (ModuleCat.isZero_iff_subsingleton.mp (tensor_two_zero_of_norms Y _ a hA hz)).elim _ _
    intro x
    have hx : x = 0 := Subtype.ext (h he _ (fun g => x.2 g))
    rw [hx]
    exact Submodule.zero_mem _

end Langlands.Stabilization.TwistedElliptic.Adelic
