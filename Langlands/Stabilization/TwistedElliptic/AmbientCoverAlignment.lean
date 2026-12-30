import Langlands.Stabilization.TwistedElliptic.StableCoverAlignment
import Langlands.Stabilization.TwistedElliptic.StableModelResolution
import Langlands.GroupScheme.Reductive.SuppliedAdjointTorusChart
import Langlands.GroupScheme.FppfQuotientComparison
import Langlands.GroupScheme.Derived.CentralIntersectionReduction
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.GroupScheme.Rational.MinimalPseudoParabolicRangeReduction

/-! # Transport of the centralizer and ambient tori in the resolution -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution.GeometricCovers

open GroupScheme GaloisH1

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

section

open SubgroupFunctor

private theorem transport_centralizer {S : Scheme.{u}} {G H : GroupScheme S} (e : G ≅ H)
    (P : SubgroupFunctor H) :
    (P.comap e.hom).centralizer = P.centralizer.comap e.hom := by
  ext U x
  rw [mem_comap, mem_centralizer, mem_centralizer]
  constructor
  · intro h V a y hy
    have he : (y ≫ e.inv.hom.hom) ≫ e.hom.hom.hom = y := comp_hom_comp_inv_hom e.symm y
    have hy' : y ≫ e.inv.hom.hom ∈ (P.comap e.hom).carrier V := by
      rw [mem_comap, he]
      exact hy
    have hh := congrArg (· ≫ e.hom.hom.hom) (h V a _ hy').eq
    rw [MonObj.mul_comp, MonObj.mul_comp, he, Category.assoc] at hh
    exact hh
  · intro h V a y hy
    have hh := congrArg (· ≫ e.inv.hom.hom) (h V a (y ≫ e.hom.hom.hom) hy).eq
    rw [MonObj.mul_comp, MonObj.mul_comp, ← Category.assoc, comp_hom_comp_inv_hom,
      comp_hom_comp_inv_hom] at hh
    exact hh

private theorem transport_range {S : Scheme.{u}} {G H P Q : GroupScheme S}
    (e : G ≅ H) (a : P ≅ Q) {i : P ⟶ G} {j : Q ⟶ H} (h : a.hom ≫ j = i ≫ e.hom) :
    (range j).comap e.hom = range i := by
  have hh : j ≫ e.inv = a.inv ≫ i := by
    rw [Iso.eq_inv_comp, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have ht : range (j ≫ e.inv) = (range j).comap e.hom := range_comp_iso j e.symm
  rw [← ht, hh]
  exact range_iso_comp a.symm i

private theorem transport_closed {S : Scheme.{u}} {G H P Q : GroupScheme S}
    (e : G ≅ H) {i : P ⟶ G} {j : Q ⟶ H} (hi : IsClosedSubgroup i) (hj : IsClosedSubgroup j)
    (h : (range j).comap e.hom = range i) :
    ∃ a : P ≅ Q, a.hom ≫ j = i ≫ e.hom := by
  have hh : range (i ≫ e.hom) = range j := by
    rw [range_comp_iso, ← h, ← comap_comp, Iso.inv_hom_id, comap_id]
  exact ⟨(hi.comp_iso e).sourceIsoOfRangeEq hj hh,
    (hi.comp_iso e).sourceIsoOfRangeEq_hom_comp hj hh⟩

end

variable {F : Type u} [Field F] {G H I J : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
  {i : I ⟶ G} {j : J ⟶ H} {T : TorusResolution i} {R : TorusResolution j}
  {e : overClosure G ≅ overClosure H} {f : overClosure I ≅ overClosure J}

local notation "B" => GroupScheme.baseChange (toAlgebraicClosure F)

private theorem transport_S (E : GeometricCovers T R e f)
    (h : f.hom ≫ (B).map j = (B).map i ≫ e.hom)
    (a : overClosure T.Ssc.toGrp ≅ overClosure R.Ssc.toGrp)
    (ha : a.hom ≫ (B).map R.s = (B).map T.s ≫ E.stable.hom) :
    (R.S.baseChange (toAlgebraicClosure F)).comap e.hom = T.S.baseChange (toAlgebraicClosure F) := by
  have hh : a.hom ≫ (B).map (R.s ≫ R.πI ≫ R.dI ≫ identityComponentι J) ≫ (B).map j =
      ((B).map (T.s ≫ T.πI ≫ T.dI ≫ identityComponentι I) ≫ (B).map i) ≫ e.hom := by
    rw [Functor.map_comp, Functor.map_comp (B) T.s, Category.assoc, ← Category.assoc, ha,
      Category.assoc, ← Category.assoc E.stable.hom, E.squareI, Category.assoc, h]
    simp only [Category.assoc]
  unfold TorusResolution.S toralCentralizer
  rw [toralCentralizer_baseChange, toralCentralizer_baseChange, SubgroupFunctor.comap_inf,
    transport_range e f h, ← transport_centralizer, transport_range e a hh]

private theorem transport_T
    (hS : (R.S.baseChange (toAlgebraicClosure F)).comap e.hom = T.S.baseChange (toAlgebraicClosure F)) :
    (SubgroupFunctor.range ((B).map R.t)).comap e.hom = SubgroupFunctor.range ((B).map T.t) := by
  rw [← SubgroupFunctor.range_baseChange, ← SubgroupFunctor.range_baseChange, T.centralizes,
    R.centralizes, SubgroupFunctor.centralizer_baseChange, SubgroupFunctor.centralizer_baseChange,
    ← transport_centralizer]
  exact congrArg SubgroupFunctor.centralizer hS

private theorem transport_Tsc (E : GeometricCovers T R e f)
    (hT : (SubgroupFunctor.range ((B).map R.t)).comap e.hom =
      SubgroupFunctor.range ((B).map T.t)) :
    (SubgroupFunctor.range ((B).map R.tsc)).comap E.ambient.hom =
      SubgroupFunctor.range ((B).map T.tsc) := by
  rw [← SubgroupFunctor.range_baseChange, ← SubgroupFunctor.range_baseChange, T.preimage,
    R.preimage, SubgroupFunctor.comap_baseChange, SubgroupFunctor.comap_baseChange,
    ← SubgroupFunctor.comap_comp, E.squareG, SubgroupFunctor.comap_comp,
    SubgroupFunctor.range_baseChange, SubgroupFunctor.range_baseChange, hT]

private theorem torus_qc {X Y : GroupScheme (Spec (CommRingCat.of F))}
    (hX : IsTorus X) (hY : IsTorus Y) (q : overClosure X ⟶ overClosure Y) :
    QuasiCompact q.hom.hom.left := by
  have := hX.isConnectedReductive_of_fieldSplitting.baseChange_toAlgebraicClosure.isAffineHom
  have := hY.isConnectedReductive_of_fieldSplitting.baseChange_toAlgebraicClosure.isAffineHom
  have : QuasiCompact (q.hom.hom.left ≫ (overClosure Y).X.hom) := by
    rw [Over.w]
    infer_instance
  exact QuasiCompact.of_comp _ (overClosure Y).X.hom

private theorem transport_V
    (hS : (R.S.baseChange (toAlgebraicClosure F)).comap e.hom = T.S.baseChange (toAlgebraicClosure F))
    (t : overClosure T.T.toGrp ≅ overClosure R.T.toGrp)
    (ht : t.hom ≫ (B).map R.t = (B).map T.t ≫ e.hom) :
    ∃ c : overClosure T.V.toGrp ≅ overClosure R.V.toGrp,
      t.hom ≫ (B).map R.v = (B).map T.v ≫ c.hom := by
  have hs : ((R.S.comap R.t).baseChange (toAlgebraicClosure F)).comap t.hom =
      (T.S.comap T.t).baseChange (toAlgebraicClosure F) := by
    rw [SubgroupFunctor.comap_baseChange, SubgroupFunctor.comap_baseChange,
      ← SubgroupFunctor.comap_comp, ht, SubgroupFunctor.comap_comp, hS]
  have hq := T.quotient.baseChange (toAlgebraicClosure F)
  have hr : RelativeRoot.IsFppfQuotient
      (((R.S.comap R.t).baseChange (toAlgebraicClosure F)).comap t.hom)
      (t.hom ≫ (B).map R.v) :=
    (R.quotient.baseChange (toAlgebraicClosure F)).iso_comp t
  rw [hs] at hr
  have := torus_qc T.maxT.1 T.torusV ((B).map T.v)
  have := torus_qc T.maxT.1 R.torusV (t.hom ≫ (B).map R.v)
  exact ⟨FppfQuotientComparison.iso hq hr, (FppfQuotientComparison.iso_fac hq hr).symm⟩

/-- The aligned stable torus determines compatible comparisons on the ambient
torus, its full preimage in the cover and the quotient. -/
theorem align_ambient (E : GeometricCovers T R e f)
    (h : f.hom ≫ (B).map j = (B).map i ≫ e.hom)
    (a : overClosure T.Ssc.toGrp ≅ overClosure R.Ssc.toGrp)
    (ha : a.hom ≫ (B).map R.s = (B).map T.s ≫ E.stable.hom) :
    ∃ (t : overClosure T.T.toGrp ≅ overClosure R.T.toGrp)
      (b : overClosure T.Tsc.toGrp ≅ overClosure R.Tsc.toGrp)
      (c : overClosure T.V.toGrp ≅ overClosure R.V.toGrp),
      t.hom ≫ (B).map R.t = (B).map T.t ≫ e.hom ∧
      b.hom ≫ (B).map R.tsc = (B).map T.tsc ≫ E.ambient.hom ∧
      t.hom ≫ (B).map R.v = (B).map T.v ≫ c.hom := by
  have hS := E.transport_S h a ha
  have hT := transport_T hS
  obtain ⟨t, ht⟩ := transport_closed e (T.maxT.2.1.baseChange _) (R.maxT.2.1.baseChange _) hT
  obtain ⟨b, hb⟩ := transport_closed E.ambient (T.maxTsc.2.1.baseChange _)
    (R.maxTsc.2.1.baseChange _) (E.transport_Tsc hT)
  obtain ⟨c, hc⟩ := transport_V hS t ht
  exact ⟨t, b, c, ht, hb, hc⟩

end Langlands.Stabilization.TwistedElliptic.TorusResolution.GeometricCovers
