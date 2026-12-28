import Langlands.Stabilization.TwistedElliptic.GeometricCharacter
import Langlands.AbelianScheme.KernelBaseChange
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCocharacters

/-! # Functoriality of idele values in the torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Lattice

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  {T T' : CommGroupScheme (Spec (CommRingCat.of k))} (f : T ⟶ T')

/-- A norm-zero cocharacter stays norm zero after pushforward along a homomorphism. -/
theorem sum_galoisRepresentation_comp [Fintype (K ≃ₐ[k] K)]
    (ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)) :
    (∑ g : K ≃ₐ[k] K, cocharacterLattice.galoisRepresentation k K T' g
        (ν ≫ (CommGroupScheme.baseChange (algebraBaseMap k K)).map f)) =
      (∑ g : K ≃ₐ[k] K, cocharacterLattice.galoisRepresentation k K T g ν) ≫
        (CommGroupScheme.baseChange (algebraBaseMap k K)).map f := by
  rw [Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun g _ =>
    cocharacterLattice.galoisRepresentation_postcompose k K f g ν

end Lattice

section Value

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  {G H : GroupScheme (Spec (CommRingCat.of k))} (f : G ⟶ H)
  (A : Type u) [CommRing A] [Algebra k A] [Algebra K A] [IsScalarTower k K A]

theorem affineBaseChangeEquiv_comp
    (p : Lie.AffinePoints ((GroupScheme.baseChange (algebraBaseMap k K)).obj G) A) :
    Lie.affineBaseChangeEquiv k K H A
        (p ≫ ((GroupScheme.baseChange (algebraBaseMap k K)).map f).hom.hom) =
      Lie.affineBaseChangeEquiv k K G A p ≫ f.hom.hom := by
  change (Lie.affineBaseTestIso k K A).inv ≫ baseChangePointsEquiv _ H _ (p ≫ _) =
    ((Lie.affineBaseTestIso k K A).inv ≫ baseChangePointsEquiv _ G _ p) ≫ f.hom.hom
  rw [GroupScheme.baseChangePointsEquiv_comp, Category.assoc]

variable {Z Z' : CommGroupScheme (Spec (CommRingCat.of k))} (g : Z.toGrp ⟶ Z'.toGrp)

theorem cocharacterValue_comp
    (nu : (Gm (Spec (CommRingCat.of K))).toGrp ⟶
      (GroupScheme.baseChange (algebraBaseMap k K)).obj Z.toGrp) (a : Aˣ) :
    WeilGm.cocharacterValue k K Z' (nu ≫ (GroupScheme.baseChange (algebraBaseMap k K)).map g)
        A a =
      WeilGm.cocharacterValue k K Z nu A a ≫ g.hom.hom := by
  change Lie.affineBaseChangeEquiv k K Z'.toGrp A
      ((Gm.algebraPointsEquiv (R := CommRingCat.of K) A).symm a ≫
        (nu ≫ (GroupScheme.baseChange (algebraBaseMap k K)).map g).hom.hom) =
    Lie.affineBaseChangeEquiv k K Z.toGrp A
      ((Gm.algebraPointsEquiv (R := CommRingCat.of K) A).symm a ≫ nu.hom.hom) ≫ g.hom.hom
  rw [Grp.comp_hom_hom, ← Category.assoc, affineBaseChangeEquiv_comp]

end Value

section Tower

open StarActionFiniteStage

theorem towerIsoOf_naturality {B SL SK : Scheme.{u}} (bL : SL ⟶ B) (j : SK ⟶ SL) (bK : SK ⟶ B)
    (hc : j ≫ bL = bK) {T T' : CommGroupScheme B} (g : T ⟶ T') :
    (CommGroupScheme.baseChange bK).map g ≫ (towerIsoOf bL j T' bK hc).hom =
      (towerIsoOf bL j T bK hc).hom ≫
        (CommGroupScheme.baseChange j).map ((CommGroupScheme.baseChange bL).map g) := by
  subst hc
  simp only [towerIsoOf, eqToIso_refl, Iso.refl_trans]
  apply Additive.toMul.injective
  exact ((Functor.mapGrpNatIso (Over.pullbackComp j bL)) ≪≫ Functor.mapGrpCompIso).hom.naturality
    (CommGroupScheme.groupHom g)

variable (F E M : Type u) [Field F] [Field E] [Field M]
  [Algebra F E] [Algebra F M] [Algebra E M] [IsScalarTower F E M]
  {T T' : CommGroupScheme (Spec (CommRingCat.of F))} (g : T ⟶ T')

/-- Extension of cocharacters along a tower of fields commutes with pushforward along a
homomorphism of tori. -/
theorem towerExtension_comp
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T)) :
    cocharacterLattice.towerExtension F E M T'
        (x ≫ (CommGroupScheme.baseChange (algebraBaseMap F E)).map g) =
      cocharacterLattice.towerExtension F E M T x ≫
        (CommGroupScheme.baseChange (algebraBaseMap F M)).map g := by
  have N := towerIsoOf_naturality (algebraBaseMap F E) (algebraBaseMap E M) (algebraBaseMap F M)
    (Lie.algebraBaseMap_tower (k := F) (K := E) (L := M)) g
  change ((Gm.commBaseChangeIso (algebraBaseMap E M)).inv ≫
      (CommGroupScheme.baseChange (algebraBaseMap E M)).map
        (x ≫ (CommGroupScheme.baseChange (algebraBaseMap F E)).map g)) ≫
      (towerIsoOf (algebraBaseMap F E) (algebraBaseMap E M) T' (algebraBaseMap F M)
        (Lie.algebraBaseMap_tower (k := F) (K := E) (L := M))).symm.hom =
    (((Gm.commBaseChangeIso (algebraBaseMap E M)).inv ≫
      (CommGroupScheme.baseChange (algebraBaseMap E M)).map x) ≫
      (towerIsoOf (algebraBaseMap F E) (algebraBaseMap E M) T (algebraBaseMap F M)
        (Lie.algebraBaseMap_tower (k := F) (K := E) (L := M))).symm.hom) ≫
        (CommGroupScheme.baseChange (algebraBaseMap F M)).map g
  simp only [Functor.map_comp, Iso.symm_hom, Category.assoc]
  congr 2
  rw [Iso.comp_inv_eq, Category.assoc, N, Iso.inv_hom_id_assoc]

end Tower

namespace Adelic

open NumberField Global ClassFieldTheory.Global

variable {F : Type u} [Field F] [NumberField F]
  {U V : CommGroupScheme (Spec (CommRingCat.of F))} (f : U.toGrp ⟶ V.toGrp)
  (E : Type u) [Field E] [NumberField E] [Algebra F E]
  [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]

/-- The base change of a homomorphism of tori to `E`, as a homomorphism of commutative group
schemes. -/
abbrev baseMap : (CommGroupScheme.baseChange (algebraBaseMap F E)).obj U ⟶
    (CommGroupScheme.baseChange (algebraBaseMap F E)).obj V :=
  (CommGroupScheme.baseChange (algebraBaseMap F E)).map (Additive.ofMul f)

theorem classMap_proj (p : Points U (GeomAdeles F)) :
    classMap f (proj U p) = proj V (p ≫ f.hom.hom) := rfl

theorem classMap_ideleValue
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U))
    (b : Ideles E) :
    classMap f (ideleValue U E x b) = ideleValue V E (x ≫ baseMap f E) b := by
  rw [ideleValue, ideleValue, classMap_proj]
  congr 1
  change _ = Lie.affineMap V.toGrp _ (WeilGm.cocharacterValue F E V
    (CommGroupScheme.groupHom x ≫ (GroupScheme.baseChange (algebraBaseMap F E)).map f) _ _)
  rw [cocharacterValue_comp, Lie.affineMap_apply, Lie.affineMap_apply, Category.assoc]

theorem classMap_tateCochain [Fintype Gal(E/F)]
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U))
    (b : Gal(E/F) × Gal(E/F) → Ideles E) (g : Gal(E/F)) :
    classMap f (tateCochain U E x b g) = tateCochain V E (x ≫ baseMap f E) b g := by
  rw [tateCochain, tateCochain, map_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [classMap_ideleValue, cocharacterLattice.galoisRepresentation_postcompose F E (Additive.ofMul f)]

end Adelic

end Langlands.Stabilization.TwistedElliptic
