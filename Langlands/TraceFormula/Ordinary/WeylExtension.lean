import Langlands.BruhatTits.SpecialCompact.Properties
import Langlands.GroupScheme.Rational.SmoothMaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Rational.MaximalSplitTorusCentralizer
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Rational.TorusNormalizer
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.Rational.ReductiveWeylFaithfulness

/-! # Weyl representatives for subtori of a maximal split torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary.Truncation

open GroupScheme

set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k]
  {G M : GroupScheme (Spec (CommRingCat.of k))}
  {S T : CommGroupScheme (Spec (CommRingCat.of k))}
  {s : S.toGrp ⟶ G} {i : T.toGrp ⟶ G} {j : M ⟶ G}

/-- If a subgroup represents every relative Weyl element for a maximal split torus,
then normalizers of any subtorus belong to the product of its centralizer and this subgroup. -/
theorem weyl_factor_of_extension (hs : IsMaximalSplitTorus s) (f : T.toGrp ⟶ S.toGrp)
    (hf : f ≫ s = i) (hM : IsConnectedReductive M) (hj : IsClosedSubgroup j)
    (hZ : (torusCentralizer i).IsRepresentedBy j) (K : Subgroup (rationalPoints G))
    (hK : BruhatTits.SpecialCompact.HasWeylRepresentatives s K) (n : normalizerPoints i) :
    ∃ m : rationalPoints M, (rationalPoints.map j m)⁻¹ * n.val ∈ K := by
  let : Smooth M.X.hom := hM.smooth
  let : IsAffineHom M.X.hom := hM.isAffineHom
  let : ConnectedSpace M.X.left := hM.connectedSpace
  have lift (t : S.toGrp ⟶ G) (ht : IsMaximalSplitTorus t)
      (a : T.toGrp ⟶ S.toGrp) (ha : a ≫ t = i) :
      ∃ b : S.toGrp ⟶ M, IsMaximalSplitTorus b ∧ b ≫ j = t := by
    have hc := range_le_torusCentralizer_of_factor i t a ha
    exact ⟨_, ht.isMaximalSplitTorus_factorHom hZ hj hc, hZ.factorHom_comp _ _⟩
  obtain ⟨t, ht, htj⟩ := lift s hs f hf
  obtain ⟨σ, hσ⟩ := n.property
  obtain ⟨t', ht', htj'⟩ := lift (s ≫ (G.innerIso n.val).hom) (hs.comp_iso (G.innerIso n.val))
    (CommGroupScheme.groupHom σ.inv ≫ f) (by
      rw [Category.assoc, ← Category.assoc f, hf, hσ, ← Category.assoc]
      exact (congrArg (fun a => CommGroupScheme.groupHom a ≫ i) σ.inv_hom_id).trans
        (Category.id_comp i))
  obtain ⟨z, e, he⟩ := smoothMaximalSplitTorusConjugacy k M S S t' t ht' ht
  have hu : (z ≫ j.hom.hom) * n.val ∈ normalizerPoints s := by
    refine ⟨CommGroupScheme.isoOfGroupIso e, ?_⟩
    rw [IsNormalizingPoint, innerIso_mul_hom, ← Category.assoc, ← htj', Category.assoc,
      ← innerIso_hom_comp, ← Category.assoc, he, Category.assoc, htj]
    rfl
  let u : normalizerPoints s := ⟨_, hu⟩
  obtain ⟨p, hp, hep⟩ := hK (QuotientGroup.mk u)
  have hdiff : (u / p).val ∈ centralizerPoints s :=
    (QuotientGroup.eq_iff_div_mem (N := (centralizerPoints s).subgroupOf
      (normalizerPoints s))).mp hep.symm
  have hmem := torusCentralizer_le_of_factor s i f hf _ (centralizerPoints_le_torusCentralizer s hdiff)
  rw [← hZ.2, SubgroupFunctor.mem_range] at hmem
  obtain ⟨a, ha⟩ := hmem
  change rationalPoints.map j a = rationalPoints.map j z * n.val / p.val at ha
  refine ⟨z⁻¹ * a, ?_⟩
  rw [map_mul, map_inv, ha, ← mul_div_assoc, inv_mul_cancel_left, div_eq_mul_inv,
    mul_inv_rev, inv_inv, inv_mul_cancel_right]
  exact hp

end Langlands.TraceFormula.Ordinary.Truncation
