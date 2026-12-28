import Langlands.Stabilization.TwistedElliptic.SpecialBracketReduction
import Langlands.Stabilization.TwistedElliptic.LiftedConjugationProof
import Langlands.Stabilization.TwistedElliptic.FactorsCycle
import Langlands.Stabilization.TwistedElliptic.AdelicPairTori
import Langlands.Stabilization.TwistedElliptic.EnlargementCoverKernel
import Langlands.Stabilization.TwistedElliptic.EnlargementCoverPoints
import Langlands.Stabilization.TwistedElliptic.WideCoverTorusProof
import Langlands.Stabilization.TwistedElliptic.CriterionGalois
import Langlands.GroupScheme.Derived.CenterReduction
import Langlands.GroupScheme.Rational.SplitTorus

/-! # The structural laws for inner abelianization -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

universe u

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic

variable {F : Type u} [Field F] [NumberField F]
  {H : GroupScheme (Spec (CommRingCat.of F))}
  {L : QuasiSplitChart F} {q : Geom L.group} {M : StableModel L q}

private theorem diagonal_center {c : Geom H} (hc : IsCentralPoint c) :
    diagonal H c ∈ (center H).carrier _ :=
  (center H).comp_mem _ hc

namespace TorusResolution

variable (R : TorusResolution M.i)

private theorem innerAction :
    LiftedConjugation.IsAction (R.πG ≫ R.dG) (center L.group) ⊤ := by
  have A := liftedConjugation.1 (𝟙 L.group) R.dG R.πG
    (IsClosedSubgroup.of_iso (Iso.refl _)) R.coverG
  have he : (wideMap (𝟙 L.group)).range = ⊤ := by
    apply top_unique
    intro x _
    exact ⟨x, by rw [wideMap, affinePointsTarget_apply, Grp.id_hom_hom, Category.comp_id]⟩
  rwa [Category.comp_id, SubgroupFunctor.range_id, SubgroupFunctor.centralizer_top, he] at A

private theorem fixes_center (h : WidePoints L.group) (c : Geom R.CG)
    (hc : IsCentralPoint c) : R.AmbientConj h (diagonal R.CG c) (diagonal R.CG c) := by
  obtain ⟨_, U, p, k, hf, hs, hl, hk, _⟩ :=
    (R.innerAction.1 h (Subgroup.mem_top _) (diagonal R.CG c)).exists
  refine ⟨U, p, k, hf, hs, hl, hk, ?_⟩
  rw [← (mem_center.mp (diagonal_center hc) U p k).eq, mul_inv_cancel_right]

private theorem fixes_ambient_torus (s : WidePoints R.T.toGrp) (v : WidePoints R.Tsc.toGrp) :
    R.AmbientConj (wideMap R.t s) (wideMap R.tsc v) (wideMap R.tsc v) := by
  refine R.innerAction.fixes_torus ?_ (fun _ _ hz V p a => hz V p
    (a ≫ (R.tsc ≫ R.πG ≫ R.dG).hom.hom)) _ (Subgroup.mem_top _) ?_ v
  · have : Mono R.dG.hom.hom := R.coverG.isDerivedSubgroup.isRepresentedBy.1
    have hπ := R.coverG.isSimplyConnectedCover
    rw [← Category.assoc R.tsc R.πG R.dG, SubgroupFunctor.comap_comp R.πG R.dG,
      torusCentralizer_comp_comap_of_mono, hπ.isCentralIsogeny.torusCentralizer_comap R.maxTsc.1]
    exact maximalTorusCentralizer F _ hπ.isSimplyConnected.isSemisimple.isConnectedReductive
      _ _ R.maxTsc
  · rw [← R.r_spec]
    intro V p a
    have e : Commute (p ≫ s) (a ≫ R.r.hom.hom) := mul_comm _ _
    rw [wideMap, affinePointsTarget_apply, Grp.comp_hom_hom, ← Category.assoc,
      ← Category.assoc, commute_iff_eq, ← MonObj.mul_comp, ← MonObj.mul_comp, e.eq]

private theorem reflect_center (c : Geom R.CG)
    (hc : IsCentralPoint (GaloisH1.onPoints (R.πG ≫ R.dG) c)) : IsCentralPoint c := by
  have : Mono R.dG.hom.hom := R.coverG.isDerivedSubgroup.isRepresentedBy.1
  have hπ := R.coverG.isSimplyConnectedCover
  apply mem_center.mpr
  intro V p y
  have he := Enlargement.commute_lift_of_semisimple hπ.isSimplyConnected.isSemisimple
    hπ.isCentralIsogeny (𝟙 R.CG) R.dG c (fun T f _ => mem_center.mp hc T f _) V p y
  simpa only [Grp.id_hom_hom, Category.comp_id] using he

private theorem lift_mod_center (x : Geom L.group) :
    ∃ X, IsCentralPoint (x * (GaloisH1.onPoints (R.πG ≫ R.dG) X)⁻¹) := by
  obtain ⟨X, z, hz, hx⟩ := geometricCoverFactorization R x
  refine ⟨X, ?_⟩
  change x = GaloisH1.onPoints (R.πG ≫ R.dG) X * z at hx
  rw [hx, ← (commute_of_mem_center hz _).eq, mul_inv_cancel_right]
  exact hz

end TorusResolution

/-- Lifted conjugation, factorizations and descent for the ambient group of a special point. -/
theorem innerLaws : InnerLawsStatement.{u} := by
  intro F _ _ G hG θ L D q M R _
  have A := R.innerAction
  refine {
    exists_conj := fun h a => (A.1 h (Subgroup.mem_top _) a).exists
    unique_conj := fun h a _ _ => (A.1 h (Subgroup.mem_top _) a).unique
    mul_conj := fun h => A.2.1 h (Subgroup.mem_top _)
    comp_conj := fun h h' => A.2.2.1 h (Subgroup.mem_top _) h' (Subgroup.mem_top _)
    conj_cover := A.2.2.2.1
    galois_conj := fun σ h => A.2.2.2.2 σ h (Subgroup.mem_top _)
    central_conj := R.fixes_center
    proj_conj := ?_
    torus_conj := R.fixes_ambient_torus
    diag_central_C := fun _ hc => commute_of_mem_center (diagonal_center hc)
    diag_central_L := fun _ hc => commute_of_mem_center (diagonal_center hc)
    smul_central := fun _ _ hc => (center L.group).comp_mem _ hc
    kernel_central := R.reflect_center
    lift_central := R.lift_mod_center
    factor := wideCoverTorus R.dG R.πG R.t R.coverG R.maxT
    descent := ?_ }
  · intro h a y hy
    exact LiftedConjugation.project hy (fun _ _ hz _ => commute_of_mem_center hz _)
  · intro g σ
    rw [TwistedInnerForm.linearPart, D.phiAdelic_eq, mul_inv_cancel_right,
      D.psiAdelic_action_extend hG, ← mul_assoc, mul_inv_cancel_left]

end Langlands.Stabilization.TwistedElliptic
