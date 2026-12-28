import Langlands.Stabilization.TwistedElliptic.SpecialBracketReduction
import Langlands.Stabilization.TwistedElliptic.LiftedConjugationProof
import Langlands.Stabilization.TwistedElliptic.FactorsCycle
import Langlands.Stabilization.TwistedElliptic.TransporterClassConcrete
import Langlands.Stabilization.TwistedElliptic.EnlargementCoverKernel
import Langlands.Stabilization.TwistedElliptic.EnlargementCoverPoints
import Langlands.Stabilization.TwistedElliptic.WideCoverTorusProof
import Langlands.Stabilization.TwistedElliptic.CriterionGalois

/-! # Structural laws for inner abelianization -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

universe u

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F} {q : Geom L.group} {M : StableModel L q}

namespace TorusResolution

variable (R : TorusResolution M.i)

/-- Specialize the connected subgroup action to the whole quasi-split group. -/
theorem ambientConj_action :
    LiftedConjugation.IsAction (R.πG ≫ R.dG) (center L.group) ⊤ := by
  have hi : IsClosedSubgroup (𝟙 L.group) := by
    change IsClosedImmersion (𝟙 L.group.X.left)
    infer_instance
  have h := liftedConjugation.1 (𝟙 L.group) R.dG R.πG hi R.coverG
  have hc : (SubgroupFunctor.range (𝟙 L.group)).centralizer = center L.group := by
    apply le_antisymm
    · intro U z hz
      exact mem_center.mpr fun V p g => hz V p g ⟨g, Category.comp_id g⟩
    · intro U z hz V p g _
      exact mem_center.mp hz V p g
  have ht : (wideMap (𝟙 L.group)).range = ⊤ :=
    top_unique fun x _ => ⟨x, Category.comp_id x⟩
  rw [Category.comp_id, hc, ht] at h
  exact h

/-- The ambiguity of a lifted torus point is central, so its projection
lies in the maximal torus. Its lift therefore lies in the covering torus. -/
theorem ambientConj_torus (s : WidePoints R.T.toGrp) (v : WidePoints R.Tsc.toGrp) :
    R.AmbientConj (wideMap R.t s) (wideMap R.tsc v) (wideMap R.tsc v) := by
  obtain ⟨_, U, p, k, hf, hs, hl, hk, _⟩ :=
    (R.ambientConj_action.1 (wideMap R.t s) (Subgroup.mem_top _) (wideMap R.tsc v)).exists
  refine ⟨U, p, k, hf, hs, hl, hk, ?_⟩
  have h₁ : (p ≫ wideMap R.t s) * (k ≫ (R.πG ≫ R.dG).hom.hom)⁻¹ ∈
      (SubgroupFunctor.range R.t).carrier U := by
    rw [R.centralizes]
    exact TransporterConcrete.center_mem_centralizer _ hk
  have h₂ : p ≫ wideMap R.t s ∈ (SubgroupFunctor.range R.t).carrier U :=
    SubgroupFunctor.mem_range.mpr ⟨p ≫ s, Category.assoc p s R.t.hom.hom⟩
  have hm : k ∈ (SubgroupFunctor.range R.tsc).carrier U := by
    rw [R.preimage]
    change k ≫ (R.πG ≫ R.dG).hom.hom ∈ (SubgroupFunctor.range R.t).carrier U
    simpa only [inv_mul_cancel_left, inv_inv] using
      ((SubgroupFunctor.range R.t).carrier U).inv_mem
        (((SubgroupFunctor.range R.t).carrier U).mul_mem (inv_mem h₂) h₁)
  obtain ⟨l, rfl⟩ := SubgroupFunctor.mem_range.mp hm
  rw [wideMap, affinePointsTarget_apply, ← Category.assoc, TransporterConcrete.toral_conj]

/-- A geometric point of the simply connected cover with central image
is central on the cover. -/
theorem isCentralPoint_of_cover {c : Geom R.CG}
    (hc : IsCentralPoint (GaloisH1.onPoints (R.πG ≫ R.dG) c)) : IsCentralPoint c := by
  have hi := R.coverG.isSimplyConnectedCover
  have : Mono R.dG.hom.hom := R.coverG.isDerivedSubgroup.isRepresentedBy.1
  apply mem_center.mpr
  intro V f y
  have h := Enlargement.commute_lift_of_semisimple hi.isSimplyConnected.isSemisimple
    hi.isCentralIsogeny (𝟙 R.CG) R.dG c (fun T p _ => mem_center.mp hc T p _) V f y
  simpa only [Grp.id_hom_hom, Category.comp_id] using h

/-- The inner-form laws are consequences of conjugation through the
cover, the two cover factorizations and descent for the group chart. -/
theorem innerLaws (hG : IsConnectedReductive G) (D : TwistedInnerForm θ L) :
    R.InnerLaws D := by
  obtain ⟨hex, hmul, hcomp, hcover, hgal⟩ := R.ambientConj_action
  refine ⟨fun h a => (hex h (Subgroup.mem_top _) a).exists,
    fun h a _ _ e e' => (hex h (Subgroup.mem_top _) a).unique e e',
    fun h => hmul h (Subgroup.mem_top _),
    fun h h' => hcomp h (Subgroup.mem_top _) h' (Subgroup.mem_top _), hcover,
    fun σ h => hgal σ h (Subgroup.mem_top _), ?_, ?_, R.ambientConj_torus,
    ?_, ?_, ?_, fun _ => R.isCentralPoint_of_cover, ?_,
    wideCoverTorus R.dG R.πG R.t R.coverG R.maxT, ?_⟩
  · intro h c hc
    obtain ⟨_, U, p, k, hf, hs, hl, hk, _⟩ := (hex h (Subgroup.mem_top _) (diagonal R.CG c)).exists
    refine ⟨U, p, k, hf, hs, hl, hk, ?_⟩
    have hz : diagonal R.CG c ∈ (center R.CG).carrier _ := (center R.CG).comp_mem _ hc
    rw [← (mem_center.mp hz U p k).eq, mul_inv_cancel_right]
  · intro h a y hy
    exact LiftedConjugation.project hy (fun _ _ hz _ => commute_of_mem_center hz _)
  · intro c hc Y
    exact commute_of_mem_center ((center R.CG).comp_mem _ hc) Y
  · intro c hc Y
    exact commute_of_mem_center ((center L.group).comp_mem _ hc) Y
  · intro σ c hc
    exact (center L.group).comp_mem
      ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom σ.toAlgHom).op) hc
  · intro x
    obtain ⟨X, z, hz, hx⟩ := geometricCoverFactorization R x
    change x = GaloisH1.onPoints (R.πG ≫ R.dG) X * z at hx
    refine ⟨X, ?_⟩
    rw [hx, (commute_of_mem_center hz _).symm.eq, mul_inv_cancel_right]
    exact hz
  · intro g σ
    rw [TwistedInnerForm.linearPart, TwistedInnerForm.phiAdelic_eq, mul_inv_cancel_right,
      D.psiAdelic_action_extend hG, mul_assoc _ (D.psiAdelic _) _, mul_inv_cancel_left]

end TorusResolution

/-- The inner-form laws hold in particular at a special point. -/
theorem innerLaws : InnerLawsStatement.{u} := by
  intro F _ _ G hG θ L D q M R _
  exact R.innerLaws hG D

end Langlands.Stabilization.TwistedElliptic
