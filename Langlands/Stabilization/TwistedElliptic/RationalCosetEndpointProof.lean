import Langlands.Stabilization.TwistedElliptic.RationalCosetChart
import Langlands.Stabilization.TwistedElliptic.RationalBasePointProof
import Langlands.Stabilization.TwistedElliptic.AdelicChartDescentProof
import Langlands.Stabilization.TwistedElliptic.EnlargementContinuity
import Langlands.Stabilization.TwistedElliptic.EnlargementConjugation

/-! # Comparing endpoints in the rational coset correspondence -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic
open GroupScheme Adelic Enlargement Centralizer
universe u
namespace CosetChart

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L}
  {U : Over (Spec (CommRingCat.of F))}
  {I : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
  {w : Geom L.group} {c : AdelicCoset i} {x : WidePoints P.H}

/-- Split a point of the enlargement locally into central and translated factors. -/
theorem local_translate (P : Enlargement M R) (D : TwistedInnerForm θ L)
    (w : Geom L.group) (x : WidePoints P.H) :
    ∃ (U : Over (Spec (CommRingCat.of F))) (v : U ⟶ geomAdelicSpec F)
      (z : U ⟶ P.Z.toGrp.X) (y : U ⟶ G.X),
      Flat v.left ∧ Surjective v.left ∧ LocallyOfFinitePresentation v.left ∧
      v ≫ x = (z ≫ P.z.hom.hom) * (v ≫ P.constantPoint w) * (chart D v y ≫ P.j.hom.hom) := by
  obtain ⟨U, v, z, g, hf, hs, hp, he⟩ := P.local_factors x
  obtain ⟨y, hy⟩ := chart_surjective D v ((v ≫ diagonal L.group w)⁻¹ * g)
  refine ⟨U, v, z, y, hf, hs, hp, ?_⟩
  change _ = _ * (v ≫ diagonal L.group w ≫ P.j.hom.hom) * _
  rw [he, hy, MonObj.mul_comp, GrpObj.inv_comp, ← Category.assoc v,
    mul_assoc, mul_inv_cancel_left]

theorem local_section (hc : P.Corresponds D w c x)
    {v : U ⟶ geomAdelicSpec F} {z : U ⟶ P.Z.toGrp.X} {y : U ⟶ G.X}
    (he : v ≫ x = (z ≫ P.z.hom.hom) * (v ≫ P.constantPoint w) *
      (chart D v y ≫ P.j.hom.hom)) :
    y ∈ c.sections _ (v ≫ AdelicPair.scalarExtension F) := by
  apply ((corresponds_iff D).mp hc _ v y).mpr
  rw [he, mul_assoc (z ≫ P.z.hom.hom), mul_inv_rev, mul_inv_cancel_left]
  exact ((SubgroupFunctor.range P.i).carrier U).inv_mem (P.contains _ ⟨z, rfl⟩)

theorem chart_conj (D : TwistedInnerForm θ L) (v : U ⟶ geomAdelicSpec F)
    (y : U ⟶ G.X) {p δ : Lie.AffinePoints G 𝔸[F]}
    (he : (v ≫ AdelicPair.scalarExtension F) ≫ δ =
      y⁻¹ * ((v ≫ AdelicPair.scalarExtension F) ≫ p) * (y ≫ θ.hom.hom.hom)) :
    v ≫ D.phiAdelic δ = (chart D v y)⁻¹ * (v ≫ D.phiAdelic p) *
      (chart D v y ≫ L.twist.hom.hom.hom) := by
  rw [Category.assoc, Category.assoc] at he
  change v ≫ extend G δ = y⁻¹ * (v ≫ extend G p) * (y ≫ θ.hom.hom.hom) at he
  rw [D.phiAdelic_eq, D.phiAdelic_eq, MonObj.comp_mul, MonObj.comp_mul, ← chart_wide,
    he, chart_mul, chart_mul, chart_inv, chart_twist, chart_wide]
  group

private theorem twisted_calc {H : Type*} [Group H] (z a g d t u b : H)
    (h : a * d * t⁻¹ = b) (hc : Commute z b) :
    z * a * g * (g⁻¹ * d * u) * (z * t * u)⁻¹ = b := by
  calc
    _ = z * (a * d * t⁻¹) * z⁻¹ := by group
    _ = _ := by rw [h, hc.eq, mul_inv_cancel_right]

theorem endpoint_eq {p : rationalPoints G} {δ : Lie.AffinePoints G 𝔸[F]}
    (hw : P.IsTransporter D (adelicPoint p) (P.constantPoint w))
    (hc : P.Corresponds D w c x) (hδ : c.HasEndpoint θ p δ) :
    x * wideMap P.j (D.phiAdelic δ) * (wideMap P.twist.hom x)⁻¹ = P.constantPoint q := by
  obtain ⟨U, v, z, y, hf, hs, hp, he⟩ := local_translate P D w x
  have hd := chart_conj D v y (hδ _ _ y (local_section hc he))
  have hz : z ≫ P.z.hom.hom ∈ (center P.H).carrier U := P.central _ ⟨z, rfl⟩
  have hb := congrArg (fun t => v ≫ t) hw.1
  change v ≫ (P.constantPoint w * (D.phiAdelic (adelicPoint p) ≫ P.j.hom.hom) *
    (P.constantPoint w ≫ P.twist.hom.hom.hom)⁻¹) = v ≫ P.constantPoint q at hb
  rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv,
    ← Category.assoc v (D.phiAdelic _), ← Category.assoc v (P.constantPoint w)] at hb
  apply AdelicCoset.cancel_left_epi v
  change v ≫ (x * (D.phiAdelic δ ≫ P.j.hom.hom) * (x ≫ P.twist.hom.hom.hom)⁻¹) = _
  rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc v x,
    ← Category.assoc v (D.phiAdelic δ), he, hd, MonObj.mul_comp, MonObj.mul_comp,
    GrpObj.inv_comp, MonObj.mul_comp, MonObj.mul_comp, Category.assoc z,
    ← Grp.comp_hom_hom, P.onCenter, Category.assoc (chart D v y) P.j.hom.hom,
    ← Grp.comp_hom_hom, P.onGroup, Grp.comp_hom_hom,
    ← Category.assoc (chart D v y) L.twist.hom.hom.hom]
  exact twisted_calc _ _ _ _ _ _ _ hb (commute_of_mem_center hz _)

theorem pull_discrepancy (P : Enlargement M R) (D : TwistedInnerForm θ L)
    (x : WidePoints P.H) (v : U ⟶ geomAdelicSpec F) (σ : Gal F) :
    v ≫ P.discrepancy D x σ = (v ≫ x) * ((v ≫ diagonal L.group (D.u σ)) ≫ P.j.hom.hom) *
      ((v ≫ sigmaSpec σ) ≫ x)⁻¹ := by
  rw [discrepancy, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv,
    Category.assoc v (diagonal _ _), Category.assoc v (sigmaSpec σ)]
  rfl

private theorem disc_calc {H : Type*} [Group H] (z a g u a' x' : H)
    (hc : Commute z (a * u * a'⁻¹)⁻¹) :
    (a * u * a'⁻¹)⁻¹ * (z * a * g * u * x'⁻¹) =
      z * (a' * (u⁻¹ * g * u) * x'⁻¹) := by
  simp only [← mul_assoc]
  rw [← hc.eq]
  group

/-- The discrepancy of a corresponding point differs from that of the rational
base point by an element of the enlarged stable group. -/
theorem discrepancy_mem (hG : IsConnectedReductive G) (hc : P.Corresponds D w c x)
    (σ : Gal F) : (P.discrepancy D (P.constantPoint w) σ)⁻¹ * P.discrepancy D x σ ∈
      (wideMap P.i).range := by
  obtain ⟨U, v, z, y, hf, hs, hp, he⟩ := local_translate P D w x
  have hy := local_section hc he
  have hy' : y ∈ c.sections _ ((v ≫ sigmaSpec σ) ≫ AdelicPair.scalarExtension F) := by
    rw [Category.assoc, sigmaSpec_scalar]
    exact hy
  have hm := ((corresponds_iff D).mp hc _ _ _).mp hy'
  rw [chart_galois D hG, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp] at hm
  have hz : z ≫ P.z.hom.hom ∈ (center P.H).carrier U := P.central _ ⟨z, rfl⟩
  have : Mono P.i.hom.hom := P.closedI.mono_overHom
  change _ ∈ (SubgroupFunctor.range P.i).carrier (geomAdelicSpec F)
  apply SubgroupFunctor.mem_range_of_comp_mem_range P.i v
  rw [MonObj.comp_mul, GrpObj.comp_inv, pull_discrepancy, pull_discrepancy, he,
    disc_calc _ _ _ _ _ _ (commute_of_mem_center hz _)]
  exact ((SubgroupFunctor.range P.i).carrier U).mul_mem (P.contains _ ⟨z, rfl⟩) hm

theorem transporter_of_endpoint (hG : IsConnectedReductive G)
    {p : rationalPoints G} {δ : Lie.AffinePoints G 𝔸[F]}
    (hw : P.IsTransporter D (adelicPoint p) (P.constantPoint w))
    (hc : P.Corresponds D w c x) (hδ : c.HasEndpoint θ p δ) :
    P.IsTransporter D δ x := by
  classical
  obtain ⟨b, a, hb, _, hbJ, ha⟩ := hw.2
  have hm : ∀ σ, (P.constantPoint (b σ))⁻¹ * P.discrepancy D x σ ∈ (wideMap P.i).range := by
    intro σ
    have ha' : wideMap P.i (a σ) ∈ (wideMap P.i).range := ⟨a σ, rfl⟩
    have h := (wideMap P.i).range.mul_mem ha'
      (discrepancy_mem hG hc σ)
    have haσ : P.discrepancy D (P.constantPoint w) σ =
        P.constantPoint (b σ) * wideMap P.i (a σ) := ha σ
    rw [haσ, mul_inv_rev, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul] at h
    exact h
  let k := Function.invFun (wideMap P.i)
  have hd : IsLocallyConstant (P.discrepancy D x) :=
    IsLocallyConstant.comp₂ D.u_cont ((enlargementWideContinuity P).1 x)
      fun u y => x * P.constantPoint u * y⁻¹
  refine ⟨endpoint_eq hw hc hδ, b, fun σ => k ((P.constantPoint (b σ))⁻¹ *
    P.discrepancy D x σ), hb, IsLocallyConstant.comp₂ hb hd
      (fun t d => k ((P.constantPoint t)⁻¹ * d)), hbJ, fun σ => ?_⟩
  change _ = P.constantPoint (b σ) * wideMap P.i (Function.invFun (wideMap P.i) _)
  rw [Function.invFun_eq (MonoidHom.mem_range.mp (hm σ)), mul_inv_cancel_left]

end CosetChart

/-- At a rational prenorm the adelic coset and its corresponding point have
exactly the same twisted endpoint. -/
theorem rationalCosetEndpoint : RationalCosetEndpointStatement.{u} := by
  intro F _ _ G hG θ L D q M R P hq p w hp he hA c x δ hc
  have hw := (rationalBasePoint D P hq p w hp he hA).1
  refine ⟨CosetChart.transporter_of_endpoint hG hw hc, fun ht => ?_⟩
  obtain ⟨δ', hδ', _⟩ := existsUnique_endpoint hG θ p c
  have heq : δ = δ' := by
    apply (adelicChartDescent D).2.2.1
    apply TransporterConcrete.wideMap_injective P.closedJ
    exact mul_left_cancel (mul_right_cancel
      (ht.1.trans (CosetChart.endpoint_eq hw hc hδ').symm))
  exact heq.symm ▸ hδ'

end Langlands.Stabilization.TwistedElliptic
