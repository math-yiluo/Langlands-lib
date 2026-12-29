import Langlands.Stabilization.TwistedElliptic.RegularPrenormPair
import Langlands.Stabilization.TwistedElliptic.TorusResolution
import Langlands.GroupScheme.IdentityComponent.Transport
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion
import Langlands.GroupScheme.Torus.BaseChange
import Langlands.GroupScheme.Torus.RelativeCommutativity
import Langlands.GroupScheme.Torus.RelativeReductive
import Langlands.GroupScheme.Torus.Geometry
import Langlands.GroupScheme.Absolute.AlgebraicClosureBaseChange

/-! # The descended stable centralizer at a strongly regular point is quasi-split

Labesse, *Stable twisted trace formula: elliptic terms* (2004), proof of
Theorem III.4.9 in the strongly regular case. The identity component of the
stable centralizer is a torus, hence quasi-split.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy.SimultaneousTransfer Centralizer GroupScheme.GaloisPointComparison
open SpecialPrenormInner

universe u

namespace RegularPrenormQuasiSplit

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section IdentityComponent

/-- A closed subgroup represents its range. -/
theorem isRepresentedBy_range {S : Scheme.{u}} {H G : GroupScheme S} {j : H ⟶ G}
    (hj : IsClosedSubgroup j) : (SubgroupFunctor.range j).IsRepresentedBy j := by
  have : IsClosedImmersion j.hom.hom.left := hj
  exact ⟨Over.mono_of_mono_left _, rfl⟩

variable {k : Type u} [Field k] {G H₁ H₂ : GroupScheme (Spec (CommRingCat.of k))}
  [Smooth H₁.X.hom] [IsAffineHom H₁.X.hom] [Smooth H₂.X.hom] [IsAffineHom H₂.X.hom]

/-- Closed subgroups `H₁ ⊆ H₂` with `H₂⁰ ⊆ H₁` have isomorphic identity components. -/
def identityComponentIsoOfLE {j₁ : H₁ ⟶ G} {j₂ : H₂ ⟶ G} (h₁ : IsClosedSubgroup j₁)
    (h₂ : IsClosedSubgroup j₂) (hle : SubgroupFunctor.range j₁ ≤ SubgroupFunctor.range j₂)
    (hge : SubgroupFunctor.range (identityComponentι H₂ ≫ j₂) ≤ SubgroupFunctor.range j₁) :
    identityComponent H₁ ≅ identityComponent H₂ where
  hom := IdentityComponent.map ((isRepresentedBy_range h₂).liftOfLE j₁ hle)
  inv := IdentityComponent.factor H₁ ((isRepresentedBy_range h₁).liftOfLE _ hge)
  hom_inv_id := by
    apply IdentityComponent.hom_ext_of_isOpenImmersion (identityComponentι H₁)
    apply (isRepresentedBy_range h₁).hom_ext
    simp only [Category.assoc, IdentityComponent.factor_identityComponentι_assoc,
      IdentityComponent.map_identityComponentι_assoc,
      SubgroupFunctor.IsRepresentedBy.liftOfLE_comp, Category.id_comp]
  inv_hom_id := by
    apply IdentityComponent.hom_ext_of_isOpenImmersion (identityComponentι H₂)
    apply (isRepresentedBy_range h₂).hom_ext
    simp only [Category.assoc, IdentityComponent.factor_identityComponentι_assoc,
      IdentityComponent.map_identityComponentι_assoc,
      SubgroupFunctor.IsRepresentedBy.liftOfLE_comp, Category.id_comp]

end IdentityComponent

section QuasiSplit

variable {k : Type u} [Field k]

/-- A commutative connected reductive group is its own Borel subgroup. -/
theorem isBorelSubgroup_id_of_commutative (H : GroupScheme (Spec (CommRingCat.of k)))
    [IsCommMonObj H.X] (hH : IsConnectedReductive H) : IsBorelSubgroup (𝟙 H) := by
  refine ⟨?_, hH.smooth, hH.connectedSpace, isSolvableGroupScheme_of_isCommMonObj H, ?_⟩
  · change IsClosedImmersion (𝟙 H.X.left)
    infer_instance
  · intro B i f hi _ _ _ hf
    have : IsClosedImmersion i.hom.hom.left := hi
    have : Mono i.hom.hom := Over.mono_of_mono_left _
    refine ⟨⟨i, hf, Grp.hom_ext _ _ ?_⟩⟩
    apply (cancel_mono i.hom.hom).mp
    rw [← Grp.comp_hom_hom, Category.assoc, hf, Category.comp_id, Grp.id_hom_hom,
      Category.id_comp]

/-- A torus over a field is quasi-split. -/
theorem isQuasiSplit_of_isTorus {H : GroupScheme (Spec (CommRingCat.of k))} (hT : IsTorus H) :
    IsQuasiSplit H := by
  have : IsCommMonObj H.X := hT.isCommMonObj
  have hH : IsConnectedReductive H := hT.isConnectedReductive_of_fieldSplitting
  let b := toAlgebraicClosure k
  let Hbar := (GroupScheme.baseChange b).obj H
  have : IsCommMonObj Hbar.X := Functor.isCommMonObj_obj (F := Over.pullback b) (M := H.X)
  refine ⟨hH, H, 𝟙 H, isBorelSubgroup_id_of_commutative H hH, ?_⟩
  change IsBorelSubgroup ((GroupScheme.baseChange b).map (𝟙 H))
  rw [(GroupScheme.baseChange b).map_id]
  exact isBorelSubgroup_id_of_commutative Hbar hH.baseChange_toAlgebraicClosure

end QuasiSplit

variable {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F}

/-- At a strongly regular point the identity component of the stable centralizer is the
identity component of the full centralizer, a torus. -/
theorem isTorus_identityComponent_stable (hG : IsConnectedReductive G) {p : rationalPoints G}
    (m : RegularModel θ p) : IsTorus (identityComponent (stable hG θ p)) := by
  have hs := stableCentralizer hG θ p
  have hle : SubgroupFunctor.range (stableι hG θ p) ≤
      SubgroupFunctor.range (full hG θ p).hom :=
    hs.2.2.2.1.trans (full hG θ p).represents.2.ge
  exact IsTorus.of_iso (identityComponentIsoOfLE hs.1 (full hG θ p).closed hle hs.2.1 ≪≫
    (full hG θ p).represents.identityComponentIso m.represents) m.torus

/-- A descended stable centralizer at `q = x φ(p) θ*(x)⁻¹`, for strongly regular `p θ`, has a
torus as identity component; hence `q` satisfies the quasi-split condition. -/
theorem quasiSplitI (hG : IsConnectedReductive G) (D : TwistedInnerForm θ L)
    {p : rationalPoints G} (m : RegularModel θ p) {x q : Geom L.group}
    (hq : D.translate x (geometricPoint p) = q) (hD : L.DescendsI q) : L.QuasiSplitI q := by
  obtain ⟨K, i, hi, hr⟩ := hD
  have : IsAffineHom L.group.X.hom := L.quasiSplit.isConnectedReductive.isAffineHom
  have : Smooth L.group.X.hom := L.quasiSplit.isConnectedReductive.smooth
  have : IsAffineHom K.X.hom := hi.isAffineHom
  have : IsClosedImmersion i.hom.hom.left := hi
  have : LocallyOfFiniteType K.X.hom := by
    rw [← Over.w i.hom.hom]
    infer_instance
  have hKs : Smooth K.X.hom := affineCartierSmooth F _ inferInstance inferInstance
  refine ⟨K, i, hKs, inferInstance, hi, hr, isQuasiSplit_of_isTorus ?_⟩
  apply IsTorus.of_baseChange (K := AlgebraicClosure F)
  refine IsTorus.of_iso (IdentityComponent.baseChangeIso K (algebraMap F (AlgebraicClosure F))) ?_
  have h₁ : (SubgroupFunctor.range (L.stableInclusion q)).IsRepresentedBy
      ((GroupScheme.baseChange (toAlgebraicClosure F)).map i) := by
    rw [← hr]
    exact isRepresentedBy_range (hi.baseChange _)
  have h₂ : (SubgroupFunctor.range (L.stableInclusion q)).IsRepresentedBy
      ((GroupScheme.baseChange (toAlgebraicClosure F)).map (stableι hG θ p) ≫
        (transport D x).hom) := by
    rw [← range_transport_eq hG p D hq]
    exact isRepresentedBy_range
      (((stableCentralizer hG θ p).1.baseChange (toAlgebraicClosure F)).comp_iso (transport D x))
  refine IsTorus.of_iso (h₁.identityComponentIso h₂) ?_
  refine IsTorus.of_iso
    (IdentityComponent.baseChangeIso (stable hG θ p) (algebraMap F (AlgebraicClosure F))).symm ?_
  exact (isTorus_identityComponent_stable hG m).baseChange

end RegularPrenormQuasiSplit

end Langlands.Stabilization.TwistedElliptic
