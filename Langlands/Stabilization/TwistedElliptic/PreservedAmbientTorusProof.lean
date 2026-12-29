import Langlands.Stabilization.TwistedElliptic.PreservedAmbientTorus
import Langlands.Stabilization.TwistedElliptic.StableModelGenerationProof
import Langlands.Stabilization.TwistedElliptic.StableIdentityIsoProof
import Langlands.GroupScheme.QuasiSemisimpleFixedProof
import Langlands.GroupScheme.Dynamic.UnipotentFixedConjugate
import Langlands.GroupScheme.Derived.RelativeMaximalTorusProduct
import Langlands.GroupScheme.Absolute.BorelTransport
import Langlands.GroupScheme.Rational.MaximalTorusFiniteType
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Torus.ImageProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof

/-! # Placing rational tori in a geometrically preserved pair -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Centralizer Endoscopy.SimultaneousTransfer

universe u

set_option backward.isDefEq.respectTransparency false

namespace StableModel

section Geometric

variable {k : Type u} [Field k] [IsAlgClosed k]
    {G H : GroupScheme (Spec (CommRingCat.of k))}
    {A T U : CommGroupScheme (Spec (CommRingCat.of k))}

/-- Move a regular cocharacter into a prescribed maximal torus of the connected
fixed group. Its ambient centralizer determines any maximal torus containing it. -/
private theorem move_regular [IsAffineHom H.X.hom] [Smooth H.X.hom] [ConnectedSpace H.X.left]
    (α : G ≅ G) (j : H ⟶ G) (hj : j ≫ α.hom = j)
    (a : A.toGrp ⟶ H) (ha : IsMaximalTorus a)
    (t : T.toGrp ⟶ G) (ht : IsMaximalTorus t)
    (u : U.toGrp ⟶ G) (hu : IsMaximalTorus u)
    (f : A.toGrp ⟶ T.toGrp) (hf : f ≫ t = a ≫ j)
    (z : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H)
    (hz : Dynamic.centralizer (z ≫ j) = SubgroupFunctor.range u) :
    ∃ e : G ≅ G, e.hom ≫ α.hom = α.hom ≫ e.hom ∧
      SubgroupFunctor.range t = SubgroupFunctor.range (u ≫ e.hom) := by
  obtain ⟨w, g, hg⟩ := exists_homConjugate_of_isMaximalTorus ha z
  let e := G.innerIso (g ≫ j.hom.hom)
  have he : e.hom ≫ α.hom = α.hom ≫ e.hom := by
    dsimp only [e]
    rw [Dynamic.innerIso_hom_comp, Category.assoc, ← Grp.comp_hom_hom, hj]
  have hm : (z ≫ j) ≫ e.hom = (w ≫ f) ≫ t := by
    rw [Category.assoc w, hf, ← Category.assoc w, ← hg, Category.assoc, Category.assoc,
      GroupScheme.innerIso_hom_comp]
  have hr : (Dynamic.centralizer (z ≫ j)).IsRepresentedBy u := ⟨hu.2.1.mono_overHom, hz.symm⟩
  have hr' : (Dynamic.centralizer ((w ≫ f) ≫ t)).IsRepresentedBy (u ≫ e.hom) := by
    rw [← hm, Dynamic.centralizer_eq_comap_of_iso ((z ≫ j) ≫ e.hom) e.symm,
      Iso.symm_hom, Dynamic.comp_hom_comp_inv]
    exact hr.comp_iso e
  have hle : SubgroupFunctor.range t ≤ Dynamic.centralizer ((w ≫ f) ≫ t) :=
    (range_le_torusCentralizer t).trans (torusCentralizer_le_dynamicCentralizer t (w ≫ f))
  let l := hr'.liftOfLE t hle
  have hl : l ≫ (u ≫ e.hom) = t := hr'.liftOfLE_comp t hle
  have : IsIso l := ht.2.2 U _ l hu.1 (hu.comp_iso e).2.1 hl
  refine ⟨e, he, ?_⟩
  rw [← hl]
  exact SubgroupFunctor.range_iso_comp (asIso l) _

omit [IsAlgClosed k] in
private theorem preserves_conjugate {B : GroupScheme (Spec (CommRingCat.of k))}
    (α e : G ≅ G) (he : e.hom ≫ α.hom = α.hom ≫ e.hom)
    (b : B ⟶ G) (hb : SubgroupFunctor.range (b ≫ α.hom) = SubgroupFunctor.range b) :
    SubgroupFunctor.range ((b ≫ e.hom) ≫ α.hom) = SubgroupFunctor.range (b ≫ e.hom) := by
  rw [Category.assoc, he, ← Category.assoc]
  exact SubgroupFunctor.range_comp_eq_of_range_eq _ _ _ hb

end Geometric

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} {q : Geom L.group}
    (M : StableModel L q) {A T : CommGroupScheme (Spec (CommRingCat.of F))}

set_option maxHeartbeats 1500000 in
private theorem preserved_of_contains (P : L.PreservedPair q)
    (a : A.toGrp ⟶ identityComponent M.I) (ha : IsMaximalTorus a)
    (t : T.toGrp ⟶ L.group) (ht : IsMaximalTorus t)
    (f : A.toGrp ⟶ T.toGrp) (hf : f ≫ t = a ≫ identityComponentι M.I ≫ M.i) :
    ∃ Q : L.PreservedPair q,
      SubgroupFunctor.range ((GroupScheme.baseChange (toAlgebraicClosure F)).map t) =
        SubgroupFunctor.range Q.t := by
  let K := AlgebraicClosure F
  let b := toAlgebraicClosure F
  let bc := GroupScheme.baseChange b
  let v := (geomEquiv L.group).symm q
  let C := full L.reductiveClosure L.twistClosure v
  let j := identityComponentι C.group ≫ C.hom
  have := L.quasiSplit.isConnectedReductive.smooth
  have := L.quasiSplit.isConnectedReductive.isAffineHom
  obtain ⟨e, he⟩ := exists_stableIdentityIso L.reductiveClosure L.twistClosure v
  let i := M.identityGeometricIso ≪≫ e
  have hi : i.hom ≫ j = bc.map (identityComponentι M.I ≫ M.i) := by
    rw [show i.hom = M.identityGeometricIso.hom ≫ e.hom from rfl, Category.assoc]
    exact (congrArg (M.identityGeometricIso.hom ≫ ·) he).trans M.identityGeometricIso_hom_comp
  have ha' : IsMaximalTorus (T := (CommGroupScheme.baseChange b).obj A) (bc.map a ≫ i.hom) :=
    ((maximalTorusBaseChange F K _ A a ha.1 ha.2.1).mp ha).comp_iso i
  have ht' : IsMaximalTorus (T := (CommGroupScheme.baseChange b).obj T) (bc.map t) :=
    (maximalTorusBaseChange F K _ T t ht.1 ht.2.1).mp ht
  have hf' : bc.map f ≫ bc.map t = (bc.map a ≫ i.hom) ≫ j := by
    rw [← Functor.map_comp, hf, Functor.map_comp, Category.assoc, hi]
  obtain ⟨z, hfix, hz⟩ := QuasiSemisimpleFixed.exists_fixed_cocharacter L.reductiveClosure
    (L.actionAt q) P.b P.t P.pair P.preservesBorel P.preservesTorus
  have hle := (range_le_endomorphismFixedSubgroup_iff _ z).mpr hfix
  obtain ⟨w, hw, _⟩ := IdentityComponent.existsUnique_factor_of_isSplitTorus C.group
    isSplitTorus_gm (C.represents.liftOfLE _ hle)
  have hz' : Dynamic.centralizer (w ≫ j) = SubgroupFunctor.range P.t := by
    dsimp only [j]
    rw [← Category.assoc, hw, C.represents.liftOfLE_comp]
    exact hz
  have hj : j ≫ (L.actionAt q).hom = j := by
    have hm : C.hom ≫ (L.actionAt q).hom = C.hom :=
      (range_le_endomorphismFixedSubgroup_iff _ _).mp C.represents.2.le
    dsimp only [j]
    rw [Category.assoc, hm]
  obtain ⟨d, hd, heq⟩ := move_regular (L.actionAt q) j hj _ ha' _ ht' P.t P.pair.2.1
    (bc.map f) hf' w hz'
  obtain ⟨l, hl⟩ := P.pair.2.2
  refine ⟨⟨P.borel, P.torus, P.b ≫ d.hom, P.t ≫ d.hom,
    ⟨P.pair.1.comp_iso d, P.pair.2.1.comp_iso d, l, ?_⟩,
    preserves_conjugate _ _ hd P.b P.preservesBorel,
    preserves_conjugate _ _ hd P.t P.preservesTorus⟩, heq⟩
  rw [← Category.assoc, hl]

end StableModel

theorem preservedAmbientTorus : PreservedAmbientTorusStatement.{u} := by
  intro F _ _ L q M hq S a hS
  have := L.quasiSplit.isConnectedReductive.isAffineHom
  have := L.quasiSplit.isConnectedReductive.smooth
  obtain ⟨B, b, p, hB, hb, hp⟩ := torusImageClosedTorusStatement F _ S.toGrp hS a
  obtain ⟨A, u, hu, r, hr⟩ := exists_maximalTorus_extension_of_finiteType _ b hB hb
  have hcl := hu.2.1.comp ((IdentityComponent.isClosedSubgroup_identityComponentι M.I).comp M.closed)
  obtain ⟨T, t, ht, f, hf⟩ := exists_maximalTorus_extension_of_finiteType L.group _ hu.1 hcl
  refine ⟨T, t, ht, ⟨p ≫ r ≫ f, ?_⟩, M.preserved_of_contains hq.some u hu t ht f hf⟩
  rw [Category.assoc, Category.assoc, hf, ← Category.assoc r, hr, ← Category.assoc p, hp]

end Langlands.Stabilization.TwistedElliptic
