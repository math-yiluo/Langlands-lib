import Langlands.Stabilization.TwistedElliptic.RationalTransport
import Langlands.Stabilization.TwistedElliptic.SplitCentreProof
import Langlands.GroupScheme.CentralIsogeny.BaseChange
import Langlands.GroupScheme.Rational.CentralTorusFixedness
import Langlands.GroupScheme.Torus.CompleteLocalDeformation.CoverDescent

/-! # Transport of twisted split components -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

namespace TwistedSplitTransport

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {τ : H ≅ H} {L : QuasiSplitChart F}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "B" => GroupScheme.baseChange (toAlgebraicClosure F)

/-- The origin and the conjugator disappear on central maps. -/
theorem fixed_iff (D : TwistedInnerForm θ L) (w : Geom L.group)
    (a : A.toGrp ⟶ G) (b : A.toGrp ⟶ L.group) (hb : IsCentral b)
    (he : (B).map a ≫ (D.groupIso ≪≫
        (overClosure L.group).innerIso ((geomEquiv L.group).symm w)).hom = (B).map b) :
    a ≫ θ.hom = a ↔ b ≫ L.twist.hom = b := by
  have hbc := hb.baseChange (toAlgebraicClosure F)
  have h : (B).map a ≫ D.groupIso.hom = (B).map b := by
    apply (cancel_mono ((overClosure L.group).innerIso ((geomEquiv L.group).symm w)).hom).mp
    rw [Category.assoc, hbc.comp_innerIso_hom]
    exact he
  let o := (overClosure L.group).innerIso ((geomEquiv L.group).symm D.origin)
  have eq : (B).map θ.hom ≫ D.groupIso.hom =
      D.groupIso.hom ≫ (B).map L.twist.hom ≫ o.hom :=
    congrArg Iso.hom D.compatible
  have ht : (B).map (a ≫ θ.hom) ≫ D.groupIso.hom = (B).map (b ≫ L.twist.hom) ≫ o.hom := by
    rw [Functor.map_comp, Category.assoc, eq, ← Category.assoc, h, Functor.map_comp,
      Category.assoc]
  constructor
  · intro ha
    apply CompleteLocalDeformation.baseChange_map_injective (toAlgebraicClosure F)
    apply (cancel_mono o.hom).mp
    rw [← ht, ha, h, hbc.comp_innerIso_hom]
  · intro hb'
    apply CompleteLocalDeformation.baseChange_map_injective (toAlgebraicClosure F)
    apply (cancel_mono D.groupIso.hom).mp
    rw [ht, hb', hbc.comp_innerIso_hom, h]

private theorem central_twisted {a : A.toGrp ⟶ G}
    (ha : IsCentral a) (hf : a ≫ θ.hom = a) :
    SubgroupFunctor.range a ≤ twistedCenter θ := by
  intro U x hx
  refine ⟨?_, (range_le_endomorphismFixedSubgroup_iff θ.hom a).mpr hf U hx⟩
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  exact ha U y

/-- Maximality transfers by pulling every competing twisted central split
torus back and descending the resulting factorization. -/
theorem transport (hG : IsConnectedReductive G) (e : overClosure G ≅ overClosure H)
    (forward : ∀ {C : CommGroupScheme (Spec (CommRingCat.of F))} (a : C.toGrp ⟶ G),
      IsCentralSplitTorus a → ∃ b : C.toGrp ⟶ H,
        IsCentralSplitTorus b ∧ (B).map a ≫ e.hom = (B).map b)
    (back : ∀ {C : CommGroupScheme (Spec (CommRingCat.of F))} (b : C.toGrp ⟶ H),
      IsCentralSplitTorus b → ∃ a : C.toGrp ⟶ G,
        IsCentralSplitTorus a ∧ (B).map b ≫ e.inv = (B).map a)
    (fixed : ∀ {C : CommGroupScheme (Spec (CommRingCat.of F))}
      (a : C.toGrp ⟶ G) (b : C.toGrp ⟶ H), IsCentral a → IsCentral b →
        (B).map a ≫ e.hom = (B).map b → (a ≫ θ.hom = a ↔ b ≫ τ.hom = b))
    {a : A.toGrp ⟶ G} {b : A.toGrp ⟶ H} (hab : (B).map a ≫ e.hom = (B).map b)
    (ha : IsTwistedSplitComponent θ a) : IsTwistedSplitComponent τ b := by
  obtain ⟨b', hb', hab'⟩ := forward a ha.isCentralSplitTorus
  have hb : IsCentralSplitTorus b := by
    rwa [CompleteLocalDeformation.baseChange_map_injective (toAlgebraicClosure F)
      (hab'.symm.trans hab)] at hb'
  have hf := (fixed a b ha.isCentralSplitTorus.2 hb.2 hab).mp ha.comp_hom_eq
  refine ⟨hb.1, central_twisted hb.2 hf, ?_⟩
  intro C c hc htc
  have hcc : IsCentral c :=
    fun U x => (twistedCenter_le_center τ) U
      (htc U (SubgroupFunctor.mem_range.2 ⟨x, rfl⟩))
  obtain ⟨d, hd, hcd⟩ := back c ⟨hc, hcc⟩
  have hdc : (B).map d ≫ e.hom = (B).map c := by rw [← hcd, Category.assoc, e.inv_hom_id, Category.comp_id]
  have hdf := (fixed d c hd.2 hcc hdc).mpr
    ((range_le_endomorphismFixedSubgroup_iff τ.hom c).mp
      (htc.trans (twistedCenter_le_endomorphismFixedSubgroup τ)))
  obtain ⟨f, hf⟩ := ha.exists_comp_eq hG d hd.1.1 (central_twisted hd.2 hdf)
  apply SubgroupFunctor.range_le_of_factor f
  apply CompleteLocalDeformation.baseChange_map_injective (toAlgebraicClosure F)
  rw [Functor.map_comp, ← hab, ← Category.assoc, ← Functor.map_comp, hf, hdc]

end TwistedSplitTransport

end Langlands.Stabilization.TwistedElliptic
