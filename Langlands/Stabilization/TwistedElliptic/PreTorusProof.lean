import Langlands.Stabilization.TwistedElliptic.PreTorus
import Langlands.GroupScheme.Torus.GaloisCocharacterRealizationProof
import Langlands.GroupScheme.Torus.LatticeGaloisContinuityProof
import Langlands.GroupScheme.Torus.LatticeBaseInvariants
import Langlands.GroupScheme.Torus.CocharacterAnisotropy
import Langlands.GroupScheme.Torus.SplittingAssembly
import Langlands.GroupScheme.Torus.SplitSubtorusRetract
import Langlands.GroupScheme.Rational.NontrivialCocharacterRank
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence
import Langlands.Endoscopy.Rigid.RegularTorus
import Langlands.Endoscopy.Rigid.TorusLevelEvaluation

/-! # Galois descent of a cocharacter sublattice of an anisotropic torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GeometricRoot Adelic

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace LatticeTorus

variable {F : Type u} [Field F]

section Faithful

variable [PerfectField F]

/-- A homomorphism out of a torus over `F` is determined by its map on geometric
cocharacters. -/
theorem hom_ext_geometric {A B : CommGroupScheme (Spec (CommRingCat.of F))}
    (hA : IsTorus A.toGrp) {f g : A ⟶ B}
    (h : ∀ x : X A, x ≫ geomTorusMap (CommGroupScheme.groupHom f) =
      x ≫ geomTorusMap (CommGroupScheme.groupHom g)) : f = g := by
  have hs := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
    (E := AlgebraicClosure F) A hA
  have hbc := hs.hom_ext_of_cocharacters_over_field h
  let := GaloisCocharacterDescent.faithful_algebraPullback F (AlgebraicClosure F)
  exact congrArg Additive.ofMul
    ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map_injective
      (congrArg CommGroupScheme.groupHom hbc))

variable {U : CommGroupScheme (Spec (CommRingCat.of F))} {Y : Submodule ℤ (X U)}

/-- The morphism of a realization can be cancelled on the right among morphisms
out of a torus. -/
theorem cancel (P : LatticeTorus U Y) {B : CommGroupScheme (Spec (CommRingCat.of F))}
    (hB : IsTorus B.toGrp) {f g : B.toGrp ⟶ P.A.toGrp} (h : f ≫ P.i = g ≫ P.i) : f = g := by
  have hfg := hom_ext_geometric hB (f := (Additive.ofMul f : B ⟶ P.A))
    (g := Additive.ofMul g) (fun x => P.injective ?_)
  · exact congrArg Additive.toMul hfg
  change (x ≫ geomTorusMap f) ≫ geomTorusMap P.i = (x ≫ geomTorusMap g) ≫ geomTorusMap P.i
  rw [Category.assoc, Category.assoc, geomTorusMap, geomTorusMap, geomTorusMap,
    ← Functor.map_comp, ← Functor.map_comp]
  change x ≫ (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map
      (Additive.ofMul (f ≫ P.i)) =
    x ≫ (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map
      (Additive.ofMul (g ≫ P.i))
  rw [h]

end Faithful

variable {U : CommGroupScheme (Spec (CommRingCat.of F))} {Y : Submodule ℤ (X U)}

/-- The cocharacters of a realization, mapped onto the sublattice. -/
def toLattice (P : LatticeTorus U Y) : X P.A →+ Y where
  toFun x := ⟨x ≫ geomTorusMap P.i, (P.image _).mpr ⟨x, rfl⟩⟩
  map_zero' := Subtype.ext (Limits.zero_comp)
  map_add' _ _ := Subtype.ext (Preadditive.add_comp _ _ _ _ _ _)

/-- The map `toLattice` is bijective: injectivity and the image condition of a
realization. -/
theorem toLattice_bijective (P : LatticeTorus U Y) : Function.Bijective P.toLattice := by
  refine ⟨fun x y h => P.injective (congrArg Subtype.val h), fun m => ?_⟩
  obtain ⟨x, hx⟩ := (P.image m).mp m.2
  exact ⟨x, Subtype.ext hx⟩

/-- A realization identifies its geometric cocharacters with the sublattice. -/
def latticeEquiv (P : LatticeTorus U Y) : X P.A ≃+ Y :=
  AddEquiv.ofBijective P.toLattice P.toLattice_bijective

/-- The value of `latticeEquiv` is the composite with the geometric morphism. -/
theorem latticeEquiv_val (P : LatticeTorus U Y) (x : X P.A) :
    (P.latticeEquiv x : X U) = x ≫ geomTorusMap P.i := rfl

/-- `latticeEquiv` intertwines the Galois actions on the two cocharacter lattices. -/
theorem latticeEquiv_galois (P : LatticeTorus U Y) (σ : Gal F) (x : X P.A) :
    (P.latticeEquiv (latticeAction P.A σ x) : X U) =
      latticeAction U σ (P.latticeEquiv x) :=
  Endoscopy.Rigid.latticeMap_torusAction (K := AlgebraicClosure F) (Additive.ofMul P.i) σ x

section Unique

variable [PerfectField F]

/-- Two realizations of the same sublattice admit a morphism over the ambient torus. -/
theorem exists_hom (P Q : LatticeTorus U Y) : ∃ p : P.A.toGrp ⟶ Q.A.toGrp, p ≫ Q.i = P.i := by
  let l : X P.A ≃+ X Q.A := P.latticeEquiv.trans Q.latticeEquiv.symm
  have hQl (x : X P.A) : Q.latticeEquiv (l x) = P.latticeEquiv x :=
    Q.latticeEquiv.apply_symm_apply (P.latticeEquiv x)
  have hl (σ : Gal F) (x : X P.A) : l (latticeAction P.A σ x) = latticeAction Q.A σ (l x) := by
    apply Q.latticeEquiv.injective
    apply Subtype.ext
    rw [hQl, latticeEquiv_galois, latticeEquiv_galois, hQl]
  obtain ⟨p, hp⟩ := Endoscopy.Rigid.exists_hom_of_latticeMap (K := AlgebraicClosure F)
    P.torus Q.torus l.toIntLinearEquiv.toLinearMap hl
  refine ⟨CommGroupScheme.groupHom p, ?_⟩
  have hpq := hom_ext_geometric P.torus (f := p ≫ Additive.ofMul Q.i)
    (g := Additive.ofMul P.i) (fun x => ?_)
  · exact congrArg Additive.toMul hpq
  have hx : x ≫ geomTorusMap (CommGroupScheme.groupHom p) = l x := LinearMap.congr_fun hp x
  change x ≫ (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map
      (p ≫ Additive.ofMul Q.i) = x ≫ geomTorusMap P.i
  rw [Functor.map_comp, ← Category.assoc]
  change (x ≫ geomTorusMap (CommGroupScheme.groupHom p)) ≫ geomTorusMap Q.i = _
  rw [hx]
  exact congrArg Subtype.val (hQl x)

/-- Two realizations are isomorphic over the ambient torus by a unique isomorphism. -/
theorem existsUnique_iso (P Q : LatticeTorus U Y) :
    ∃! e : P.A.toGrp ≅ Q.A.toGrp, e.hom ≫ Q.i = P.i := by
  obtain ⟨p, hp⟩ := exists_hom P Q
  obtain ⟨q, hq⟩ := exists_hom Q P
  refine ⟨⟨p, q, P.cancel P.torus ?_, Q.cancel Q.torus ?_⟩, hp,
    fun e he => Iso.ext (Q.cancel P.torus (he.trans hp.symm))⟩
  · rw [Category.assoc, hq, hp, Category.id_comp]
  · rw [Category.assoc, hp, hq, Category.id_comp]

end Unique

/-- A realization inside an anisotropic torus is anisotropic. -/
theorem isAnisotropic (P : LatticeTorus U Y) (hU : IsTorus U.toGrp)
    (hA : IsAnisotropic U.toGrp) : IsAnisotropic P.A.toGrp := by
  have : IsAffine U.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hU
  have : IsAffineHom U.toGrp.X.hom := isAffineHom_of_isAffine _
  apply isAnisotropic_of_cocharacter_eq_zero
  intro ν
  have hν : ν ≫ Additive.ofMul P.i = 0 := by
    have h0 := hA.cocharacter_eq_zero (CommGroupScheme.groupHom ν ≫ P.i)
    apply CommGroupScheme.hom_ext_points
    intro V x
    rw [comp_groupHom_zero]
    change x ≫ (CommGroupScheme.groupHom ν ≫ P.i).hom.hom = 1
    rw [h0]
    exact MonObj.comp_one x
  apply cocharacterLattice.algebraBaseChange_injective F (AlgebraicClosure F) P.A
  rw [map_zero]
  apply P.injective
  change cocharacterLattice.baseChange _ P.A ν ≫ geomTorusMap P.i = 0 ≫ geomTorusMap P.i
  rw [Limits.zero_comp]
  have hc : cocharacterLattice.baseChange (algebraBaseMap F (AlgebraicClosure F)) P.A ν ≫
      geomTorusMap P.i = cocharacterLattice.baseChange (algebraBaseMap F (AlgebraicClosure F)) U
        (ν ≫ Additive.ofMul P.i) := by
    change (_ ≫ _) ≫ _ = _ ≫ _
    rw [Category.assoc, Functor.map_comp]
  rw [hc, hν, map_zero]

/-- The Galois action on the geometric cocharacters restricted to a stable sublattice. -/
abbrev subAction (hY : ∀ σ : Gal F, ∀ x ∈ Y, latticeAction U σ x ∈ Y) :
    Representation ℤ (Gal F) Y :=
  (latticeAction U).subrepresentation Y (fun σ x hx => Submodule.mem_comap.mpr (hY σ x hx))

/-- The restricted action is computed in the ambient lattice. -/
theorem subAction_apply (hY : ∀ σ : Gal F, ∀ x ∈ Y, latticeAction U σ x ∈ Y) (σ : Gal F)
    (m : Y) : (subAction hY σ m : X U) = latticeAction U σ m := rfl

section Realization

variable [PerfectField F]

/-- The restricted action has open kernel: it is trivial on the Galois elements fixing
a finite extension over which the action on the whole lattice is trivial. -/
theorem isOpen_ker_subAction (hU : IsTorus U.toGrp)
    (hY : ∀ σ : Gal F, ∀ x ∈ Y, latticeAction U σ x ∈ Y) :
    IsOpen ((subAction hY).asGroupHom.ker : Set (Gal F)) := by
  have hs := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
    (E := AlgebraicClosure F) U hU
  obtain ⟨L, hL, hfix⟩ := torusLatticeGaloisContinuity F (AlgebraicClosure F) U hs
  refine Subgroup.isOpen_mono (fun σ hσ => ?_) L.fixingSubgroup_isOpen
  have h1 := (hfix σ ((IntermediateField.mem_fixingSubgroup_iff L σ).mp hσ)).2
  rw [MonoidHom.mem_ker]
  apply Units.ext
  rw [Representation.asGroupHom_apply]
  apply LinearMap.ext
  intro m
  apply Subtype.ext
  rw [subAction_apply, h1]
  rfl

/-- A sublattice of the geometric cocharacters of a torus is free of finite rank. -/
theorem free_finite (hU : IsTorus U.toGrp) : Module.Free ℤ Y ∧ Module.Finite ℤ Y := by
  have hs := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
    (E := AlgebraicClosure F) U hU
  obtain ⟨hfree, hfin⟩ := hs.free_finite_cocharacterLattice
  have : IsNoetherian ℤ (X U) := isNoetherian_of_isNoetherianRing_of_finite ℤ (X U)
  exact ⟨Module.Free.of_basis (Y.basisOfPid (Module.Free.chooseBasis ℤ (X U))).2,
    Module.Finite.of_injective Y.subtype Subtype.val_injective⟩

/-- Every Galois-stable sublattice of the geometric cocharacters of a torus over a
perfect field is realized. -/
theorem nonempty (hU : IsTorus U.toGrp)
    (hY : ∀ σ : Gal F, ∀ x ∈ Y, latticeAction U σ x ∈ Y) : Nonempty (LatticeTorus U Y) := by
  obtain ⟨hfree, hfin⟩ := free_finite (Y := Y) hU
  obtain ⟨S, f, e, hS, -, hfe⟩ := torusGaloisCocharacterRealization F (AlgebraicClosure F) Y
    (subAction hY) (isOpen_ker_subAction hU hY) U hU Y.subtype.toAddMonoidHom
    (fun σ m => subAction_apply hY σ m)
  have hfe' (m : Y) : e m ≫ geomTorusMap (CommGroupScheme.groupHom f) = m := hfe m
  refine ⟨⟨S, hS, CommGroupScheme.groupHom f, fun x₁ x₂ h => ?_, fun x => ⟨fun hx => ?_, ?_⟩⟩⟩
  · obtain ⟨m₁, rfl⟩ := e.surjective x₁
    obtain ⟨m₂, rfl⟩ := e.surjective x₂
    have hm : (m₁ : X U) = m₂ := by
      rw [← hfe' m₁, ← hfe' m₂]
      exact h
    rw [Subtype.ext hm]
  · exact ⟨e ⟨x, hx⟩, hfe' _⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨m, rfl⟩ := e.surjective y
    rw [hfe' m]
    exact m.2

end Realization

end LatticeTorus

/-- Galois descent of a Galois-stable sublattice of the geometric cocharacters of an
anisotropic torus over a number field. -/
theorem preTorus : PreTorusStatement.{u} := by
  intro F _ _ U Y hU hA hY
  exact ⟨LatticeTorus.nonempty hU hY, fun P => P.isAnisotropic hU hA,
    LatticeTorus.existsUnique_iso⟩

end Langlands.Stabilization.TwistedElliptic
