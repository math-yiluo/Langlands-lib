import Langlands.GroupScheme.Lie.Functoriality
import Langlands.GroupScheme.Lie.RootOrbitRelativeWeights
import Langlands.GroupScheme.CentralIsogeny.CorootCompatibility
import Langlands.GroupScheme.ConjugacyBaseChange

/-! # Restricting ambient roots and transporting a subgroup reflection -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.StableCoroot

open GroupScheme

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k]
  {H G : GroupScheme (Spec (CommRingCat.of k))}
  {S T : CommGroupScheme (Spec (CommRingCat.of k))}
  {i : S.toGrp ⟶ H} {t : T.toGrp ⟶ G} (j : H ⟶ G) (e : S ⟶ T)
  (he : i ≫ j = CommGroupScheme.groupHom e ≫ t)

include he

/-- A root of the subgroup is a restriction of an ambient root. -/
theorem lift_root [IsAffineHom H.X.hom] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [Mono j.hom.hom] (hS : IsSplitTorus S.toGrp) (hT : IsSplitTorus T.toGrp)
    {α : characterLattice S} (hα : α ∈ roots i) :
    ∃ β ∈ roots t, e ≫ β = α := by
  have h := roots_subset_comp j i hα
  rw [he] at h
  by_contra hn
  apply h.2
  rw [weightSpace_comp_eq_iSup_roots hT hS e t α hα.1]
  refine eq_bot_iff.mpr (iSup_le fun β => ?_)
  exact (hn ⟨β.val.val, β.val.property, β.property⟩).elim

/-- Apply a normalizing point of the subgroup to cocharacters carried
by its torus, then view the conjugacy in the ambient group. -/
theorem reflect {α : characterLattice S} {y : cocharacterLattice S}
    {hα : latticePairing S α y = 2} {n}
    (hn : IsNormalizingPoint i n (latticeReflectionIso α y hα))
    (x : cocharacterLattice S) :
    HomConjugate (CommGroupScheme.groupHom (x ≫ e) ≫ t)
      (CommGroupScheme.groupHom (x ≫ e - latticePairing S α x • (y ≫ e)) ≫ t) := by
  let σ := latticeReflectionIso α y hα
  have hc : HomConjugate (CommGroupScheme.groupHom x ≫ i)
      (CommGroupScheme.groupHom (x ≫ σ.hom) ≫ i) := by
    refine ⟨n, ?_⟩
    rw [Category.assoc, show i ≫ (H.innerIso n).hom = CommGroupScheme.groupHom σ.hom ≫ i from hn,
      ← Category.assoc]
    rfl
  have hx : (x ≫ σ.hom) ≫ e = x ≫ e - latticePairing S α x • (y ≫ e) := by
    rw [latticeReflectionIso_hom, Preadditive.comp_sub, Category.comp_id, ← Category.assoc x α,
      eq_gmEndEquiv_zsmul k (x ≫ α), Preadditive.zsmul_comp, Category.id_comp,
      Preadditive.sub_comp, Preadditive.zsmul_comp]
    rfl
  have h := hc.postcomp j
  rw [Category.assoc, Category.assoc, he, ← Category.assoc, ← Category.assoc] at h
  rw [← hx]
  exact h

/-- An actual reflection for the subgroup is represented, on the smaller
torus, by the restriction of some ambient root and the given coroot image. -/
theorem ambient_reflection [IsAffineHom H.X.hom] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] [Mono j.hom.hom]
    (hS : IsSplitTorus S.toGrp) (hT : IsSplitTorus T.toGrp)
    {J : Type u} {P : RootDatum J (characterLattice T) (cocharacterLattice T)}
    (hP : IsRootDatumOf t P) (y : cocharacterLattice S)
    (hr : ∃ α ∈ roots i, ∃ hα : latticePairing S α y = 2,
      ∃ n, IsNormalizingPoint i n (latticeReflectionIso α y hα)) :
    ∃ a, P.toLinearMap (P.root a) (y ≫ e) = 2 ∧ ∀ x : cocharacterLattice S,
      HomConjugate (CommGroupScheme.groupHom (x ≫ e) ≫ t)
        (CommGroupScheme.groupHom (x ≫ e - P.toLinearMap (P.root a) (x ≫ e) • (y ≫ e)) ≫ t) := by
  obtain ⟨α, hα, h2, n, hn⟩ := hr
  obtain ⟨β, hβ, ha⟩ := lift_root j e he hS hT hα
  rw [← hP.2.1] at hβ
  obtain ⟨a, rfl⟩ := hβ
  have hp (x : cocharacterLattice S) : P.toLinearMap (P.root a) (x ≫ e) = latticePairing S α x := by
    rw [hP.1, latticePairing_apply, Category.assoc, ha, latticePairing_apply]
  refine ⟨a, (hp y).trans h2, fun x => ?_⟩
  rw [hp]
  exact reflect j e he hn x

end Langlands.Stabilization.TwistedElliptic.StableCoroot
