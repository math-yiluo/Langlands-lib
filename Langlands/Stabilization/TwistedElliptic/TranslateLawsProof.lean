import Langlands.Stabilization.TwistedElliptic.SpecialBracketReduction
import Langlands.Stabilization.TwistedElliptic.FactorsCycle
import Langlands.Stabilization.TwistedElliptic.LiftedConjugationProof
import Langlands.Stabilization.TwistedElliptic.EnlargementCentreProof
import Langlands.Stabilization.TwistedElliptic.EnlargementToralLift
import Langlands.Stabilization.TwistedElliptic.TransporterClassConcrete

/-! # Lifted conjugation through the enlargement -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

universe u

namespace Enlargement

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i} (P : Enlargement M R)

/-- The inclusion into the enlargement carries central sections to central
sections over every test scheme, including the cover witnessing conjugation. -/
theorem central_j_section {U : Over (Spec (CommRingCat.of F))} {z : U ⟶ L.group.X}
    (hz : z ∈ (center L.group).carrier U) :
    z ≫ P.j.hom.hom ∈ (center P.H).carrier U := by
  have h := P.centralizer_of_comap ⊤ (fun _ {_} _ => Subgroup.mem_top _) (x := z)
    (fun V f g _ => mem_center.mp hz V f g)
  exact mem_center.mpr fun V f g => h V f g (Subgroup.mem_top _)

/-- The same local lift of the conjugating point works after applying `j`. -/
theorem enlConj_of_ambientConj {h : WidePoints L.group} {a y : WidePoints R.CG}
    (e : R.AmbientConj h a y) : P.EnlConj (wideMap P.j h) a y := by
  obtain ⟨U, p, k, hf, hs, hl, hk, hy⟩ := e
  refine ⟨U, p, k, hf, hs, hl, ?_, hy⟩
  have hc := P.central_j_section hk
  simpa only [MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, ambientCover,
    Grp.comp_hom_hom, wideMap, affinePointsTarget_apply] using hc

/-- Conjugation by an enlarged torus point fixes the covering torus. -/
theorem enlConj_torus (s : WidePoints P.T.toGrp) (v : WidePoints R.Tsc.toGrp) :
    P.EnlConj (wideMap P.t s) (wideMap R.tsc v) (wideMap R.tsc v) := by
  obtain ⟨U, p, k, hf, hs, hl, hk⟩ := (enlargementToralLift P).2 s
  refine ⟨U, p, k ≫ R.tsc.hom.hom, hf, hs, hl, hk, ?_⟩
  rw [wideMap, affinePointsTarget_apply, ← Category.assoc, TransporterConcrete.toral_conj]

/-- Conjugation and centrality laws used by right translation. -/
theorem translateLaws : P.TranslateLaws := by
  obtain ⟨hex, hmul, hcomp, hcover, hgal⟩ := liftedConjugation.2.1 P.j P.z R.dG R.πG
    R.coverG P.closedJ P.central P.flat P.surjective P.presentation
  refine ⟨fun h a => (hex h (Subgroup.mem_top _) a).exists,
    fun h a _ _ e e' => (hex h (Subgroup.mem_top _) a).unique e e',
    fun h => hmul h (Subgroup.mem_top _),
    fun h h' => hcomp h (Subgroup.mem_top _) h' (Subgroup.mem_top _), hcover,
    fun σ h => hgal σ h (Subgroup.mem_top _), ?_, P.enlConj_torus,
    fun _ _ _ => P.enlConj_of_ambientConj, fun _ hc => P.commute_constantPoint hc, ?_⟩
  · intro h a y hy
    exact LiftedConjugation.project hy (fun _ _ hz _ => commute_of_mem_center hz _)
  · intro b hb k
    have hc := (enlargementCentre P).2.2 b hb
    have he := hc _ (𝟙 _) _ (P.stableCover_mem k)
    rw [Category.id_comp] at he
    exact he

end Enlargement

/-- The enlarged conjugation laws apply in particular at every special point. -/
theorem translateLaws : TranslateLawsStatement.{u} := by
  intro F _ _ G _ θ L D q M R P _
  exact P.translateLaws

end Langlands.Stabilization.TwistedElliptic
