import Langlands.Stabilization.TwistedElliptic.AlignedResolution
import Langlands.Stabilization.TwistedElliptic.StableModelResolution
import Langlands.Stabilization.TwistedElliptic.DerivedCoverLiftProof

/-! # Resolving a stable centralizer on a prescribed ambient torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}

set_option maxHeartbeats 1600000 in
/-- Given the prescribed toral centralizer in a stable model, retain its derived
cover and use the ambient terms of the endoscopic torus resolution verbatim. -/
theorem SpecialData.resolutionAlignment_of_toralCentralizer (X : SpecialData D)
    (T : EndoscopicTorus L) {S : CommGroupScheme (Spec (CommRingCat.of F))}
    (s : S.toGrp ⟶ X.R.CI) (hs : IsMaximalTorus s)
    (h : toralCentralizer X.model.i (s ≫ X.R.πI ≫ X.R.dI ≫ identityComponentι X.model.I) =
      SubgroupFunctor.range T.i) :
    ∃ R : TorusResolution X.model.i, Nonempty (T.ResolutionAlignment R) := by
  obtain ⟨lift, square⟩ := derivedCoverLift F _ L.group _ _ _ _ _ _ _ _ X.R.coverI T.R.coverG
    (identityComponentι X.model.I ≫ X.model.i)
  let a := s ≫ X.R.πI ≫ X.R.dI ≫ identityComponentι X.model.I
  have hS : toralCentralizer X.model.i a = T.R.S := h.trans T.toral.symm
  have contains := hS.le.trans T.R.contains
  have hsq : s ≫ lift ≫ T.R.πG ≫ T.R.dG = a ≫ X.model.i := by
    rw [square]
    simp only [a, Category.assoc]
  have hf : SubgroupFunctor.range (s ≫ lift) ≤ SubgroupFunctor.range T.R.tsc := by
    rw [T.R.preimage]
    refine range_le_of_comp_le _ _ _ ?_
    rw [Category.assoc, hsq]
    exact (range_comp_le_toralCentralizer X.model.i a).trans contains
  let f := T.R.maxTsc.2.1.isRepresentedBy_range.liftOfLE (s ≫ lift) hf
  have f_spec : f ≫ T.R.tsc = s ≫ lift :=
    T.R.maxTsc.2.1.isRepresentedBy_range.liftOfLE_comp _ hf
  have complex (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ S.toGrp.X) :
      x ≫ f.hom.hom ≫ (T.R.r ≫ T.R.v).hom.hom = 1 := by
    have hmem : x ≫ f.hom.hom ≫ T.R.r.hom.hom ∈
        (SubgroupFunctor.range (kernelι T.R.v)).carrier U := by
      rw [T.R.quotient.2.2.2, SubgroupFunctor.mem_comap]
      change (x ≫ f.hom.hom ≫ T.R.r.hom.hom) ≫ T.R.t.hom.hom ∈ T.R.S.carrier U
      have he : f.hom.hom ≫ T.R.r.hom.hom ≫ T.R.t.hom.hom = (a ≫ X.model.i).hom.hom := by
        rw [← hsq]
        change (f ≫ T.R.r ≫ T.R.t).hom.hom = (s ≫ lift ≫ T.R.πG ≫ T.R.dG).hom.hom
        rw [T.R.r_spec, ← Category.assoc, f_spec, Category.assoc]
      rw [Category.assoc, Category.assoc, he, ← hS]
      exact range_comp_le_toralCentralizer X.model.i a U (SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩)
    have hv := (mem_range_kernelι_iff T.R.v _).mp hmem
    simpa only [Grp.comp_hom_hom, Category.assoc] using hv
  have centralizes : SubgroupFunctor.range T.R.t = (toralCentralizer X.model.i a).centralizer :=
    by rw [hS]; exact T.R.centralizes
  have quotient : RelativeRoot.IsFppfQuotient ((toralCentralizer X.model.i a).comap T.R.t) T.R.v :=
    by rw [hS]; exact T.R.quotient
  let R : TorusResolution X.model.i :=
    ⟨X.model.closed, X.R.DI, X.R.CI, T.R.DG, T.R.CG, X.R.dI, X.R.πI, T.R.dG, T.R.πG,
      X.R.coverI, T.R.coverG, lift, square, S, s, hs, T.R.T, T.R.t, T.R.maxT, contains,
      centralizes, T.R.Tsc, T.R.tsc, T.R.maxTsc, T.R.preimage, f, f_spec, T.R.r, T.R.r_spec,
      T.R.V, T.R.torusV, T.R.v, quotient, complex⟩
  exact ⟨R, ⟨⟨Iso.refl _, Category.id_comp _, Iso.refl _, Category.id_comp _, Iso.refl _,
    (Category.id_comp _).trans (Category.comp_id _).symm,
    (Category.comp_id _).trans (Category.id_comp _).symm, Iso.refl _,
    (Category.comp_id _).trans (Category.id_comp _).symm⟩⟩⟩

end Langlands.Stabilization.TwistedElliptic
