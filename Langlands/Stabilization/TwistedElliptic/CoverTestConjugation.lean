import Langlands.Stabilization.TwistedElliptic.RationalTestMaps
import Langlands.Stabilization.TwistedElliptic.LiftedConjugationMap

/-! # Lifting Galois conjugation through a cover on tests -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TestIso
open GroupScheme Adelic Global
universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {F : Type u} [Field F] [NumberField F]
    {G H C C' P : GroupScheme (Spec (CommRingCat.of F))}
    {e : TestIso G H} {a : TestIso C C'} {σ : Gal F} {d : WidePoints H}
    {U : Over (Spec (CommRingCat.of F))}

/-- The change of a test isomorphism under a Galois substitution is inner. -/
def Conjugates (e : TestIso G H) (σ : Gal F) (d : WidePoints H) : Prop :=
  ∀ ⦃U : Over (Spec (CommRingCat.of F))⦄ (p : U ⟶ geomAdelicSpec F) (x : U ⟶ G.X),
    e.atTest p x = (p ≫ d) * e.atTest (p ≫ sigmaSpec σ) x * (p ≫ d)⁻¹

namespace Conjugates

theorem wide (h : e.Conjugates σ d) (x : WidePoints G) :
    e.wide (action G σ x) = d * action H σ (e.wide x) * d⁻¹ := by
  have hx := h (𝟙 _) (sigmaSpec σ ≫ x)
  rw [Category.id_comp, Category.id_comp, ← pull_wide] at hx
  exact hx

private theorem conj_of_ratio {K : Type*} [Group K] {d l y : K}
    (h : Commute (d * l⁻¹) (l * y * l⁻¹)) : d * y * d⁻¹ = l * y * l⁻¹ := by
  calc
    _ = (d * l⁻¹) * (l * y * l⁻¹) * (d * l⁻¹)⁻¹ := by group
    _ = _ := by rw [h.eq, mul_inv_cancel_right]

variable {π : C ⟶ G} {π' : C' ⟶ H} {j : H ⟶ P} {l : WidePoints C'}

private theorem project (h : e.Conjugates σ d) (hs : a.Square e π π')
    (hl : wideMap j d * (wideMap (π' ≫ j) l)⁻¹ ∈
      (SubgroupFunctor.range (π' ≫ j)).centralizer.carrier (geomAdelicSpec F))
    (p : U ⟶ geomAdelicSpec F) (x : U ⟶ C.X) :
    a.atTest p x ≫ (π' ≫ j).hom.hom =
      ((p ≫ l) * a.atTest (p ≫ sigmaSpec σ) x * (p ≫ l)⁻¹) ≫ (π' ≫ j).hom.hom := by
  have hc := hl U p _ (show ((p ≫ l) * a.atTest (p ≫ sigmaSpec σ) x * (p ≫ l)⁻¹) ≫
      (π' ≫ j).hom.hom ∈ (SubgroupFunctor.range (π' ≫ j)).carrier U from ⟨_, rfl⟩)
  rw [MonObj.comp_mul, GrpObj.comp_inv, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp,
    show p ≫ wideMap (π' ≫ j) l = (p ≫ l) ≫ (π' ≫ j).hom.hom from
      (Category.assoc _ _ _).symm] at hc
  have he := conj_of_ratio hc
  rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, ← he, Grp.comp_hom_hom,
    ← Category.assoc, ← hs, h, hs, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp,
    Category.assoc, Category.assoc]
  rfl

/-- Lift the conjugation formula through a central kernel. It suffices to
compare the two conjugators modulo the centralizer of the image. -/
theorem lift (h : e.Conjugates σ d) (hs : a.Square e π π')
    (hC : IsSemisimple C)
    (hk : ∀ (W : Over (Spec (CommRingCat.of F))) (x : W ⟶ C'.X),
      x ≫ (π' ≫ j).hom.hom = 1 → x ∈ (center C').carrier W)
    (hl : wideMap j d * (wideMap (π' ≫ j) l)⁻¹ ∈
      (SubgroupFunctor.range (π' ≫ j)).centralizer.carrier (geomAdelicSpec F)) :
    a.Conjugates σ l := by
  intro U u x
  have hx : RelativeDerived.LocallyCommutator x := by
    refine relativeSemisimpleFppfPerfect _ _ hC.isConnectedReductive.isReductive ?_ U x
    intro s
    exact ⟨hC.isConnectedReductive.baseChange_fieldPoint (GroupScheme.geometricPoint _ s),
      hC.hasFiniteCenter.baseChange (GroupScheme.geometricPoint _ s)⟩
  obtain ⟨𝒰, h𝒰⟩ := hx
  apply RelativeDerived.fppfCover_hom_ext 𝒰
  intro i
  let V : Over (Spec (CommRingCat.of F)) := Over.mk (𝒰.f i ≫ U.hom)
  let p : V ⟶ U := Over.homMk (𝒰.f i) rfl
  let b := a.atTest (p ≫ u)
  let c := (a.atTest ((p ≫ u) ≫ sigmaSpec σ)).trans (MulAut.conj ((p ≫ u) ≫ l))
  have hc (y : V ⟶ C.X) : b y * (c y)⁻¹ ∈ Subgroup.center (V ⟶ C'.X) := by
    have hz := hk V (b y * (c y)⁻¹) (by
      rw [MonObj.mul_comp, GrpObj.inv_comp, show b y ≫ (π' ≫ j).hom.hom = c y ≫ (π' ≫ j).hom.hom
        from h.project hs hl _ y, mul_inv_cancel])
    exact Subgroup.mem_center_iff.mpr (fun z => (commute_of_mem_center hz z).eq.symm)
  have he := SL2CentralExtension.eq_on_commutator_of_centralDifference b.toMonoidHom c.toMonoidHom
    hc (p ≫ x) (h𝒰 i)
  change p ≫ a.atTest u x = p ≫ ((u ≫ l) * a.atTest (u ≫ sigmaSpec σ) x * (u ≫ l)⁻¹)
  rw [natural, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, natural,
    ← Category.assoc p u, ← Category.assoc p u]
  exact he

end Conjugates
end Langlands.Stabilization.TwistedElliptic.TestIso
