import Langlands.TraceFormula.Local.ConstantTerm.Archimedean
import Langlands.GroupScheme.Rational.LeviRetraction
import Langlands.Endoscopy.SimultaneousTransfer.RadicalChart

/-! # Twisted Levi charts on real and complex points -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace Langlands.TraceFormula.Local.ConstantTerm
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer
open Langlands.AlgebraicGeometry.PointTopology
open scoped PointInstances Langlands.Endoscopy.Transfer.Archimedean

universe u

variable {F : Type u} [RCLike F] {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] {α : G ≅ G} {β : M ≅ M}

theorem arch_topological (θ : G ≅ G) : (rationalTwist θ).IsTopological :=
  TwistedSpace.ofAut_isTopological
    { toMulEquiv := rationalPoints.mapEquiv θ
      continuous_toFun := continuous_rationalPointMap F θ.hom.hom.hom
      continuous_invFun := continuous_rationalPointMap F θ.inv.hom.hom }

namespace ArchLevi

variable (L : ArchLevi α β)

/-- The inclusion of the rational points of the unipotent radical. -/
abbrev rad := rationalPoints.map (L.radical ≫ L.incl)

theorem rad_closed [IsAffine L.U.X.left] : IsClosedEmbedding L.rad := by
  have : IsClosedImmersion (L.radical ≫ L.incl).hom.hom.left :=
    L.unipotent.1.isClosedSubgroup.comp L.parabolic.isClosedSubgroup
  exact isClosedEmbedding_rationalPointMap F (L.radical ≫ L.incl).hom.hom

/-- Give the radical coordinates in any specified copy of the image subgroup. -/
def radicalEquiv [IsAffine L.U.X.left] {H : Subgroup (rationalPoints G)} (hH : H = L.rad.range) :
    rationalPoints L.U ≃ₜ* H := by
  let g := L.rad.codRestrict H (fun x => by rw [hH]; exact ⟨x, rfl⟩)
  have hg : Function.Bijective g := by
    refine ⟨fun x y h => L.rad_closed.injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨y, hy⟩
    rw [hH] at hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨x, rfl⟩
  let e := MulEquiv.ofBijective g hg
  refine { e with
    continuous_toFun := L.rad_closed.continuous.subtype_mk _
    continuous_invFun := L.rad_closed.isInducing.continuous_iff.mpr ?_ }
  have h : L.rad ∘ e.symm = Subtype.val := funext fun y => congrArg Subtype.val (e.apply_symm_apply y)
  change Continuous (L.rad ∘ e.symm)
  rw [h]
  exact continuous_subtype_val

theorem ad_rad (y : rationalPoints M) (u : rationalPoints L.U) :
    (rationalTwist α).ad (L.j y) (L.rad u) = L.rad (rationalPoints.map (L.action y).hom u) := by
  rw [rationalTwist_ad_eq]
  simp only [rad, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, L.square]
  rfl

theorem stable (y : rationalPoints M) (x : rationalPoints G) :
    (rationalTwist α).ad (L.j y) x ∈ L.rad.range ↔ x ∈ L.rad.range := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨v, rfl⟩ := (rationalPoints.mapEquiv (L.action y)).surjective u
    exact ⟨v, ((rationalTwist α).ad (L.j y)).injective ((L.ad_rad y v).trans hu)⟩
  · rintro ⟨u, rfl⟩
    exact ⟨_, (L.ad_rad y u).symm⟩

theorem normal (m : rationalPoints M) (u : rationalPoints G) (hu : u ∈ L.rad.range) :
    L.i m * u * (L.i m)⁻¹ ∈ L.rad.range := by
  obtain ⟨v, rfl⟩ := ((rationalTwist α).ad (L.j 1)).surjective u
  have h := (L.stable m v).2 ((L.stable 1 v).1 hu)
  have he : L.j m = (rationalTwist α).left (L.i m) (L.j 1) := by
    change L.i m * L.z = L.i m * (L.i 1 * L.z)
    rw [map_one, one_mul]
  rwa [he, TwistedSpace.ad_left, MulEquiv.trans_apply, MulAut.conj_apply] at h

theorem right (y m : rationalPoints M) :
    L.j ((rationalTwist β).right y m) = (rationalTwist α).right (L.j y) (L.i m) := by
  have hh : L.i (rationalPoints.map β.hom m) = (rationalTwist α).ad L.z (L.i m) := by
    rw [rationalTwist_ad_eq]
    simp only [i, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, L.twist]
  change L.i (y * rationalPoints.map β.hom m) * L.z =
    (rationalTwist α).right ((rationalTwist α).left (L.i y) L.z) (L.i m)
  rw [map_mul, hh, mul_assoc, TwistedSpace.commute, TwistedSpace.right_eq_left_ad]
  rfl

private theorem levi_closed [IsAffine L.U.X.left] :
    IsClosedEmbedding (fun p : rationalPoints M × L.rad.range => L.i p.1 * p.2.val) := by
  let : IsAffineHom L.P.X.hom := L.rational.isAffineHom
  let : IsAffine L.P.X.left := isAffine_of_isAffineHom L.P.X.hom
  let : IsIso (subgroupMultiplication L.levi L.radical) := L.decomposition
  let : IsClosedImmersion L.incl.hom.hom.left := L.parabolic.isClosedSubgroup
  let : LocallyOfFiniteType L.P.X.hom := by rw [← Over.w L.incl.hom.hom]; infer_instance
  let e : (rationalPoints M × rationalPoints L.U) ≃ₜ rationalPoints L.P := {
    toFun p := rationalPoints.map L.levi p.1 * rationalPoints.map L.radical p.2
    invFun p := (leviComponent L.levi L.radical p, radicalComponent L.levi L.radical p)
    left_inv p := Prod.ext (leviComponent_product _ _ _ _) (radicalComponent_product _ _ _ _)
    right_inv p := leviComponent_mul_radicalComponent _ _ p
    continuous_toFun := ((continuous_rationalPointMap F L.levi.hom.hom).comp continuous_fst).mul
      ((continuous_rationalPointMap F L.radical.hom.hom).comp continuous_snd)
    continuous_invFun := (continuous_rationalPointMap F
      (inv (subgroupMultiplication L.levi L.radical) ≫ fst M.X L.U.X)).prodMk
      (continuous_rationalPointMap F (inv (subgroupMultiplication L.levi L.radical) ≫ snd M.X L.U.X)) }
  let ρ := L.radicalEquiv (H := L.rad.range) rfl
  let d := (Homeomorph.refl (rationalPoints M)).prodCongr ρ.symm.toHomeomorph
  have h : IsClosedEmbedding (rationalPoints.map L.incl) :=
    isClosedEmbedding_rationalPointMap F L.incl.hom.hom
  have he : (fun p : rationalPoints M × L.rad.range => L.i p.1 * p.2.val) =
      rationalPoints.map L.incl ∘ e ∘ d := by
    funext p
    obtain ⟨m,u⟩ := p
    obtain ⟨v,rfl⟩ := ρ.surjective u
    change L.i m * L.rad v = rationalPoints.map L.incl
      (rationalPoints.map L.levi m * rationalPoints.map L.radical (ρ.symm (ρ v)))
    rw [ContinuousMulEquiv.symm_apply_apply, map_mul]
    simp only [i, rad, rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  rw [he]
  exact h.comp (e.isClosedEmbedding.comp d.isClosedEmbedding)

private theorem twisted_closed [IsAffine L.U.X.left] :
    IsClosedEmbedding (fun p : rationalPoints M × L.rad.range =>
      (rationalTwist α).right (L.j p.1) p.2.val) := by
  let ρ := L.radicalEquiv (H := L.rad.range) rfl
  let a : rationalPoints L.U ≃ₜ* rationalPoints L.U := {
    toMulEquiv := rationalPoints.mapEquiv (L.action 1)
    continuous_toFun := continuous_rationalPointMap F (L.action 1).hom.hom.hom
    continuous_invFun := continuous_rationalPointMap F (L.action 1).inv.hom.hom }
  let e := ρ.symm.trans (a.trans ρ)
  let d := (Homeomorph.refl (rationalPoints M)).prodCongr e.toHomeomorph
  have he : (fun p : rationalPoints M × L.rad.range => (rationalTwist α).right (L.j p.1) p.2.val) =
      Homeomorph.mulRight L.z ∘ (fun p : rationalPoints M × L.rad.range => L.i p.1 * p.2.val) ∘ d := by
    funext p
    obtain ⟨m,u⟩ := p
    obtain ⟨v,rfl⟩ := ρ.surjective u
    have h := L.ad_rad 1 v
    rw [j, map_one, one_mul] at h
    change (rationalTwist α).right ((rationalTwist α).left (L.i m) L.z) (L.rad v) =
      L.i m * L.rad (a (ρ.symm (ρ v))) * L.z
    rw [ContinuousMulEquiv.symm_apply_apply, TwistedSpace.commute, TwistedSpace.right_eq_left_ad,
      h, mul_assoc]
    rfl
  rw [he]
  exact (Homeomorph.mulRight L.z).isClosedEmbedding.comp (L.levi_closed.comp d.isClosedEmbedding)

/-- Realize the given ordinary and twisted coordinates with the specified compact factor. -/
theorem exists_chart : ∃ P, ArchRealizes L P := by
  have : IsAffine L.U.X.left := isAffine_of_isAffineHom L.U.X.hom
  let P : LeviChart (rationalTwist α) (rationalTwist β) := {
    i := ⟨L.i, continuous_rationalPointMap F (L.levi ≫ L.incl).hom.hom⟩
    U := L.rad.range
    K := L.K
    closed := L.rad_closed.isClosed_range
    compact := L.compact
    normal := L.normal
    levi := L.levi_closed
    factor := by
      intro g
      obtain ⟨m,u,k,hk,hg⟩ := L.factor g
      exact ⟨m, _, ⟨u, rfl⟩, k, hk, hg⟩
    ambient := arch_topological α
    leviTopological := arch_topological β
    j := L.j
    left := by
      intro m y
      change L.i (m*y) * L.z = L.i m * (L.i y * L.z)
      rw [map_mul, mul_assoc]
    right := L.right
    product := L.twisted_closed
    stable := L.stable }
  exact ⟨P, fun _ => rfl, rfl, rfl, rfl⟩

end ArchLevi
end Langlands.TraceFormula.Local.ConstantTerm
