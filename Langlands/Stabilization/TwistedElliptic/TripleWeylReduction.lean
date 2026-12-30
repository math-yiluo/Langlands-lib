import Langlands.Stabilization.TwistedElliptic.TripleDiscrepancy
import Langlands.Stabilization.TwistedElliptic.TripleWeylCriterion
import Langlands.Stabilization.TwistedElliptic.TripleFrame
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylRelated
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylProof
import Langlands.Stabilization.TwistedElliptic.SpecialInnerComparison
import Langlands.Stabilization.TwistedElliptic.SpecialCentreProof

/-! # The Weyl comparison for admissible triples from the stable centralizer criterion -/

noncomputable section

open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.AdmissibleTriple

open GroupScheme Global GaloisH1 PrenormTransport InnerFormTransport Endoscopy MarkedIndex

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem weylComparison_of_central : WeylComparisonReductionStatement.{u} := by
  intro hk F _ _ L G hG θ D U V x w hx
  constructor
  · rintro ⟨C,hC,hev⟩
    have hq := hC.1.1
    refine ⟨?_,(identifies_iff_discrepancy hG hk U V hx hq).mp hC.1⟩
    obtain ⟨b⟩ := hC.2.1
    let k := onPoints V.pair.base.model.i b.k
    have hmem : k⁻¹ ∈ L.I V.pair.base.point := by
      apply Subgroup.inv_mem
      rw [← V.pair.base.model.range_onPoints]
      exact ⟨b.k,rfl⟩
    have hfix : (geomChart L.twist).conj k⁻¹ V.pair.base.point = V.pair.base.point := by
      obtain ⟨A,hA,_⟩ := V.pair.base.special
      have hp : Nonempty (L.PreservedPair V.pair.base.point) := hA ▸ A.quasiSemisimple
      exact (specialCentre L _ hp).2.1 _ hmem
    have hy : (geomChart L.twist).conj (k * x⁻¹)⁻¹ U.pair.base.point = V.pair.base.point := by
      rw [mul_inv_rev,inv_inv,TwistedSpace.conj_mul,hq,hfix]
    obtain ⟨B,hB⟩ := SpecialTate.exists_frame U V b hy
    have hb := B.carries (k * x⁻¹) (by rw [hB]; exact SpecialTate.full_conjugation U V b)
    have hm : U.A.I.MatchesRoots V.A.I (points B.e) :=
      ⟨B.e,fun _ => rfl,B.endoPairs U.A.I.κ V.A.I.κ (fun ν =>
        SpecialTate.character_eq U V b C hC.2 hev ν _ (SpecialTate.move_matches U V b B hB ν))⟩
    -- Remove the stable centralizer element introduced by the alignment.
    have hc := hb.symm.trans hx
    rw [mul_inv_rev,inv_inv,inv_mul_cancel_left] at hc
    have hw := (hk hG V k⁻¹ _ hfix hc).mp hmem
    have hr := PreIndex.matchesRoots_of_mem_weyl (I := V.A.I) V.A.system.1
      (EllipticEndoscopy.centralWeyl_le endoscopicWeyl V.A V.c hw)
    have he : (points B.e).trans ((points B.e).symm.trans w) = w := by
      ext a
      simp
    have h := hm.trans hr
    rw [he] at h
    exact h
  · intro _ hq hd
    exact (identifies_iff_discrepancy hG hk U V hx hq).mpr hd

end Langlands.Stabilization.TwistedElliptic.AdmissibleTriple
