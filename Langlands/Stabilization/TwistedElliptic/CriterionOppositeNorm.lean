import Langlands.GroupScheme.Rational.QuadraticOppositeBorelPinning
import Langlands.GroupScheme.Rational.GaloisPinningCorootAction
import Langlands.GroupScheme.Torus.FundamentalWeightPermutation
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence

/-! # Norms for a maximal torus obtained from opposite Borels -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open GroupScheme GroupScheme.StarActionFiniteStage GroupScheme.MultiplicativeTypeAbsoluteEquivalence
open Langlands.RootDatumNegation

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

/-- For the negative of a permutation of a basis, the coordinatewise positive
part of an invariant vector has norm equal to the original vector. -/
theorem norm_negative_permutation {I X : Type*} [Finite I] [AddCommGroup X]
    (b : Module.Basis I ℤ X) (f : X →ₗ[ℤ] X) (e : I ≃ I)
    (h : ∀ j, f (b j) = -b (e j)) (x : X) (hx : f x = x) :
    ∃ y : X, y + f y = x := by
  classical
  have hc (i : I) (v : X) : b.equivFun (f v) (e i) = -b.equivFun v i := by
    have hl : (b.coord (e i)).comp f = -b.coord i := by
      apply b.ext
      intro j
      simp only [LinearMap.comp_apply, h, map_neg, LinearMap.neg_apply, Module.Basis.coord_apply,
        Module.Basis.repr_self_apply, Equiv.apply_eq_iff_eq]
    exact LinearMap.congr_fun hl v
  let y := b.equivFun.symm (fun i => max (b.equivFun x i) 0)
  have hy (i : I) : b.equivFun y i = max (b.equivFun x i) 0 := by simp only [y, LinearEquiv.apply_symm_apply]
  refine ⟨y, b.equivFun.injective ?_⟩
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  have h' := hc j x
  rw [hx] at h'
  rw [map_add, Pi.add_apply, hc, hy, hy, h']
  omega

/-- A maximal torus obtained by intersecting opposite conjugate Borels over
a quadratic separable closure of the base field has surjective norm on
invariant cocharacters in a simply connected group. -/
def QuadraticOppositeNormStatement : Prop :=
  ∀ {F E : Type u} [Field F] [Field E] [Algebra F E] [IsSepClosure F E]
    [FiniteDimensional F E] [IsGalois F E]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (t : T.toGrp ⟶ G),
    IsSimplyConnected G → IsQuadraticOppositeBorelTorus E t → ∀ σ : Gal(E/F), σ ≠ 1 →
    ∀ x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T),
      cocharacterLattice.galoisRepresentation F E T σ x = x →
      ∃ y, y + cocharacterLattice.galoisRepresentation F E T σ y = x

section
variable {F E : Type u} [Field F] [Field E] [Algebra F E] [IsSepClosure F E]
  [FiniteDimensional F E] [IsGalois F E]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} (t : T.toGrp ⟶ G)

local notation "c" => algebraBaseMap F E
local notation "GE" => Functor.obj (GroupScheme.baseChange c) G
local notation "TE" => Functor.obj (CommGroupScheme.baseChange c) T
local notation "tE" => CategoryTheory.Functor.map (GroupScheme.baseChange c) t

local instance upperAffine : IsAffineHom (GE).X.hom :=
  inferInstanceAs (IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom c))

local instance upperFiniteType : LocallyOfFiniteType (GE).X.hom :=
  inferInstanceAs (LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd G.X.hom c))

private theorem norm_opposite (hsc : IsSimplyConnected G)
    (ht : IsQuadraticOppositeBorelTorus E t) (σ : Gal(E/F)) (hσ : σ ≠ 1)
    (x : cocharacterLattice (TE)) (hx : cocharacterLattice.galoisRepresentation F E T σ x = x) :
    ∃ y, y + cocharacterLattice.galoisRepresentation F E T σ y = x := by
  have hG := hsc.isSemisimple.isConnectedReductive
  let : Smooth G.X.hom := hG.smooth
  have hGE := connectedReductiveFieldExtensionStatement F E G hG
  let : Smooth (GE).X.hom := hGE.smooth
  have hT := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := E) T ht.2.1.1
  have hMax := (maximalTorusBaseChange F E G T t ht.2.1.1 ht.2.1.2.1).mp ht.2.1
  obtain ⟨δ,ν,hδ,hC,hU⟩ := ht.exists_torusDynamicData hG
  have hν : IsGenericCocharacter (tE) ν :=
    RationalCocharacter.isGenericCocharacter_of_centralizer_eq_torusCentralizer
      hT (tE) ν (hC.trans (maximalTorusCentralizer E (GE) hGE (TE) (tE) hMax).symm)
  have he := (GaloisCocycle.quadratic_aut_eq_one_or ht.1 σ hσ δ).resolve_left hδ
  subst δ
  obtain ⟨J, hJ, P, hP, hRed⟩ := rootDatumExistence E (GE) hGE (TE) hT (tE) hMax
  let : Finite J := hJ
  let : P.IsReduced := hRed
  have hroot (a : J) : P.root a ∈ relativeRoots (tE) := by
    rw [relativeRoots_eq_roots, ← hP.2.1]
    exact Set.mem_range_self a
  have hν' (a : J) : P.root' a ν ≠ 0 := by
    change P.toLinearMap (P.root a) ν ≠ 0
    rw [hP.1]
    exact hν _ (hroot a)
  let Δ := IsRootDatumOf.regularCocharacterBase F E (P := P) ν hν'
  let p : GaloisPinningData F E G :=
    { torus := T
      inclusion := t
      isConnectedReductive := hGE
      isSplitTorus := hT
      isMaximalTorus := hMax
      rootIndex := J
      rootDatum := P
      isRootDatum := hP
      isReduced := hRed
      base := Δ
      pinning := RootPinning.ofSplitMaximalTorus hGE hT _ hMax P hP Δ }
  let A : P.Aut := p.galoisAction σ
  let νσ := cocharacterLattice.galoisRepresentation F E T σ ν
  have hPair (j : J) : latticePairing (TE) (P.root (A.indexEquiv j)) νσ =
      latticePairing (TE) (P.root j) ν := by
    have he : P.root (A.indexEquiv j) =
        characterLattice.galoisRepresentation F E T σ (P.root j) :=
      (A.root_weightMap_apply P P j).symm.trans
        (StarActionIndependence.galoisAction_weightMap_apply p σ (P.root j))
    rw [he, latticePairing_galoisRepresentation]
  have hPos (j : J) : Δ.IsPos j ↔ 0 < latticePairing (TE) (P.root j) ν :=
    IsRootDatumOf.regularCocharacterBase_isPos F E t hP ν hν' j
  have hSupport (C : P.Aut) (hc : ∀ j, Δ.IsPos (C.indexEquiv j) ↔ Δ.IsPos j) (j : J) :
      C.indexEquiv j ∈ Δ.support ↔ j ∈ Δ.support :=
    RootPairing.Base.mem_support_equiv_iff_of_isPos P Δ C.indexEquiv C.weightEquiv
      (fun i => (C.root_weightMap_apply P P i).symm) hc j
  have hSign (z : cocharacterLattice (TE))
      (hz : Dynamic.unipotent (CommGroupScheme.groupHom νσ ≫ tE) =
        Dynamic.unipotent (CommGroupScheme.groupHom z ≫ tE))
      (j : J) :
      0 < latticePairing (TE) (P.root (A.indexEquiv j)) z ↔ Δ.IsPos j := by
    rw [hPos, ← hPair j]
    exact ⟨RelativeRoot.positive_rootSupport_of_unipotent_le hT (tE) z νσ
      hz.symm.le _ (hroot (A.indexEquiv j)),
      RelativeRoot.positive_rootSupport_of_unipotent_le hT (tE) νσ z
        hz.le _ (hroot (A.indexEquiv j))⟩
  have h : Dynamic.unipotent (CommGroupScheme.groupHom νσ ≫ tE) =
      Dynamic.unipotent (CommGroupScheme.groupHom (-ν) ≫ tE) := by
    rw [groupHom_neg_comp_eq_oppositeCocharacter]
    exact (unipotent_galoisRepresentation t σ ν).trans hU
  have hOppPos (a : J) :
      Δ.IsPos ((negAut P * A).indexEquiv a) ↔ Δ.IsPos a := by
    have he : P.root ((negAut P * A).indexEquiv a) = -P.root (A.indexEquiv a) :=
      ((negAut P).root_weightMap_apply P P (A.indexEquiv a)).symm
    rw [hPos, he, map_neg, LinearMap.neg_apply, ← hSign (-ν) h a, map_neg]
  let C := negAut P * A
  let e : Δ.support ≃ Δ.support := C.indexEquiv.subtypeEquiv
    (fun j => (hSupport C hOppPos j).symm)
  have hspan : P.corootSpan ℤ = ⊤ := p.corootSpan_eq_top_of_simplyConnected hsc
  let b := Langlands.RootDatum.simpleCorootBasis P Δ hspan
  refine norm_negative_permutation b _ e ?_ x hx
  intro j
  simp only [b, Langlands.RootDatum.simpleCorootBasis_apply]
  have hc : P.coroot (e j).val = -P.coroot (A.indexEquiv j.val) :=
    ((negAut P).coroot_coweightMap_apply P P (A.indexEquiv j.val)).symm
  rw [hc, neg_neg]
  exact (p.galoisAction_coroot σ j.val).symm

end

theorem quadraticOppositeNorm : QuadraticOppositeNormStatement.{u} := by
  intro F E _ _ _ _ _ _ G T t hG ht
  have := hG.isSemisimple.isConnectedReductive.isAffineHom
  have := hG.isSemisimple.isConnectedReductive.smooth
  exact norm_opposite t hG ht

end Langlands.Stabilization.TwistedElliptic.Adelic
