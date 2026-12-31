import Langlands.Stabilization.TwistedElliptic.AlignmentReduction
import Langlands.Stabilization.TwistedElliptic.ConnectedEnlargementProof
import Langlands.Stabilization.TwistedElliptic.FixedTorusGenerationProof
import Langlands.GroupScheme.Rational.ParabolicAmbientTransport

/-! # Resolving a special point on a prescribed admissible torus -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace EndoscopicTorus

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {q : TwistedElliptic.Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  (T : EndoscopicTorus L) (P : Enlargement M R) (hq : q ∈ T.incl.range)

include P hq

/-- Choose the maximal torus on the stable cover so its centralizer in the
stable group is exactly the fixed subgroup of the prescribed torus. -/
theorem exists_coverTorus_centralizer :
    ∃ (A : CommGroupScheme (Spec (CommRingCat.of F))) (a : A.toGrp ⟶ R.CI),
      IsMaximalTorus a ∧ toralCentralizer M.i (a ≫ R.πI ≫ R.dI ≫ identityComponentι M.I) = T.R.S := by
  have hfixed : SubgroupFunctor.range T.i ≤ SubgroupFunctor.range M.i := by
    apply T.fixed_le_of_generation fixedTorusGeneration _ M.closed M.twistedCenter_le
    exact (T.connected_le_neutral M hq _ T.torusUsc T.fixedCover_le).trans
      (SubgroupFunctor.range_le_of_factor (identityComponentι M.I) rfl)
  obtain ⟨S, s, hs, ht⟩ := T.exists_maximal_of_generation M fixedTorusGeneration hq
  obtain ⟨A, a, ha, hpre⟩ := derivedCoverMaximalTorusComap F _ _ _ _ _ R.coverI S s hs
  refine ⟨A, a, ha, (T.toralCentralizer_eq M P hq hfixed ha ?_).trans T.toral.symm⟩
  have hle : SubgroupFunctor.range (a ≫ R.πI ≫ R.dI) ≤ SubgroupFunctor.range s := by
    rw [range_comp_eq_inf a _ _ hpre]
    intro U x hx
    exact hx.2
  simpa only [Category.assoc] using
    (SubgroupFunctor.range_comp_mono hle (identityComponentι M.I ≫ M.i)).trans ht

set_option maxHeartbeats 1200000 in
/-- The enlargement supplies the centralizer comparison. The new resolution
uses the ambient terms of `T.R` and the stable cover of `R`. -/
theorem exists_alignedResolution :
    ∃ Q : TorusResolution M.i, Nonempty (T.ResolutionAlignment Q) := by
  obtain ⟨A, a, ha, he⟩ := T.exists_coverTorus_centralizer P hq
  obtain ⟨lift, square⟩ := derivedCoverLift F _ L.group _ _ _ _ _ _ _ _ R.coverI T.R.coverG
    (identityComponentι M.I ≫ M.i)
  have him : SubgroupFunctor.range ((a ≫ lift) ≫ T.R.πG ≫ T.R.dG) ≤ T.R.S := by
    rw [Category.assoc, square, ← he]
    simpa only [Category.assoc] using range_comp_le_toralCentralizer M.i
      (a ≫ R.πI ≫ R.dI ≫ identityComponentι M.I)
  have hpre : SubgroupFunctor.range (a ≫ lift) ≤ SubgroupFunctor.range T.R.tsc := by
    rw [T.R.preimage]
    exact range_le_of_comp_le _ _ _ (him.trans T.R.contains)
  let f := T.R.maxTsc.2.1.isRepresentedBy_range.liftOfLE _ hpre
  have hf : f ≫ T.R.tsc = a ≫ lift := T.R.maxTsc.2.1.isRepresentedBy_range.liftOfLE_comp _ hpre
  have hker : SubgroupFunctor.range (f ≫ T.R.r) ≤ SubgroupFunctor.range (kernelι T.R.v) := by
    rw [T.R.quotient.2.2.2]
    apply range_le_of_comp_le
    rw [Category.assoc, T.R.r_spec, ← Category.assoc, hf]
    exact him
  have complex (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ A.toGrp.X) :
      x ≫ f.hom.hom ≫ (T.R.r ≫ T.R.v).hom.hom = 1 := by
    have hx := hker U (SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩)
    simpa only [Grp.comp_hom_hom, Category.assoc] using (mem_range_kernelι_iff T.R.v _).mp hx
  let Q : TorusResolution M.i :=
    ⟨M.closed, R.DI, R.CI, T.R.DG, T.R.CG, R.dI, R.πI, T.R.dG, T.R.πG,
      R.coverI, T.R.coverG, lift, square, A, a, ha, T.R.T, T.R.t, T.R.maxT,
      he.le.trans T.R.contains, by rw [he]; exact T.R.centralizes,
      T.R.Tsc, T.R.tsc, T.R.maxTsc, T.R.preimage, f, hf, T.R.r, T.R.r_spec,
      T.R.V, T.R.torusV, T.R.v, by rw [he]; exact T.R.quotient, complex⟩
  exact ⟨Q, ⟨{
    cover := Iso.refl _
    overGroup := Category.id_comp _
    torus := Iso.refl _
    overTorus := Category.id_comp _
    sc := Iso.refl _
    overSc := (Category.id_comp _).trans (Category.comp_id _).symm
    square := (Category.comp_id _).trans (Category.id_comp _).symm
    quotient := Iso.refl _
    overQuotient := (Category.comp_id _).trans (Category.id_comp _).symm }⟩⟩

end EndoscopicTorus

/-- A special point on an admissible elliptic torus has a stable model with
an aligned resolution, independently of any choice of measure. -/
theorem alignedResolution : AlignedResolutionStatement.{u} := by
  intro F _ _ L G _ θ D T _ q hq hT
  obtain ⟨⟨M⟩, hM⟩ := connectedEnlargement D q hq
  obtain ⟨⟨R⟩, hR⟩ := hM M
  exact ⟨M, (hR R).elim fun P => T.exists_alignedResolution P hT⟩

end Langlands.Stabilization.TwistedElliptic
