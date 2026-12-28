import Langlands.Stabilization.TwistedElliptic.PeriodTorus
import Langlands.GroupScheme.Absolute.BorelPairConjugacyProof
import Langlands.GroupScheme.Absolute.WeylBorelSimplyTransitiveProof
import Langlands.GroupScheme.Derived.RelativeMaximalTorusProduct
import Langlands.GroupScheme.ConjugacyBaseChange

/-! # Conjugacy of marked tori with their twists over the algebraic closure -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.Stabilization.TwistedElliptic.EndoscopicTorus

open GroupScheme TorusClass Langlands.Stabilization.Elliptic GeometricRoot

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 3000

section Pair

variable {k : Type} [Field k] [IsAlgClosed k]
  {G B B' : GroupScheme (Spec (CommRingCat.of k))}
  {T T' : CommGroupScheme (Spec (CommRingCat.of k))}

omit [IsAlgClosed k] in
private theorem map_conjugator {i : B ⟶ G} {j : B' ⟶ G}
    (e : G ≅ G) (hi : SubgroupFunctor.range (i ≫ e.hom) = SubgroupFunctor.range i)
    (hj : SubgroupFunctor.range (j ≫ e.hom) = SubgroupFunctor.range j)
    {x : rationalPoints G} (hx : x • SubgroupFunctor.range i = SubgroupFunctor.range j) :
    rationalPoints.mapEquiv e x • SubgroupFunctor.range i = x • SubgroupFunctor.range i := by
  rw [hx, SubgroupFunctor.basePoint_smul_range]
  rw [SubgroupFunctor.basePoint_smul_range] at hx
  have h := SubgroupFunctor.range_comp_eq_of_range_eq _ _ e.hom hx
  rw [Category.assoc, innerIso_hom_comp, ← Category.assoc,
    SubgroupFunctor.range_comp_eq_of_range_eq _ _ _ hi, hj] at h
  exact h

/-- A conjugator of two preserved Borel pairs gives an equivariant isomorphism
on their tori, even if the conjugator itself is moved by the automorphism. -/
private theorem equivariant_pair (hG : IsConnectedReductive G)
    {i : B ⟶ G} {j : T.toGrp ⟶ G} {i' : B' ⟶ G} {j' : T'.toGrp ⟶ G}
    (h : IsBorelPair i j) (h' : IsBorelPair i' j') (e : G ≅ G)
    (hi : SubgroupFunctor.range (i ≫ e.hom) = SubgroupFunctor.range i)
    (hi' : SubgroupFunctor.range (i' ≫ e.hom) = SubgroupFunctor.range i')
    (u : T ≅ T) (v : T' ≅ T')
    (hu : j ≫ e.hom = CommGroupScheme.groupHom u.hom ≫ j)
    (hv : j' ≫ e.hom = CommGroupScheme.groupHom v.hom ≫ j') :
    ∃ (x : rationalPoints G) (w : T ≅ T'),
      j ≫ (G.innerIso x).hom = CommGroupScheme.groupHom w.hom ≫ j' ∧
      u.hom ≫ w.hom = w.hom ≫ v.hom := by
  let := hG.isAffineHom
  let := hG.smooth
  let := hG.connectedSpace
  obtain ⟨x,φ,w,hb,ht⟩ := borelPairConjugacy k G B B' T T' i j i' j' h h'
  refine ⟨x,w,ht,?_⟩
  have hx := map_conjugator e hi hi' (x := x) (by
    rw [SubgroupFunctor.basePoint_smul_range, hb, SubgroupFunctor.range_iso_comp])
  have hy := map_conjugator (i := j) (j := j') e (by
    rw [hu]; exact SubgroupFunctor.range_iso_comp (CommGroupScheme.groupIso u) j) (by
    rw [hv]; exact SubgroupFunctor.range_iso_comp (CommGroupScheme.groupIso v) j') (x := x) (by
    rw [SubgroupFunctor.basePoint_smul_range, ht]
    exact SubgroupFunctor.range_iso_comp (CommGroupScheme.groupIso w) j')
  have hm : IsClosedImmersion j.hom.hom.left := h.2.1.2.1
  have hji : SubgroupFunctor.range j ≤ SubgroupFunctor.range i := by
    obtain ⟨f,hf⟩ := h.2.2
    rw [← hf]
    exact range_comp_le f i
  have hc : x⁻¹ * rationalPoints.mapEquiv e x ∈ centralizerPoints j := by
    apply (weylBorelSimplyTransitive k G T j h.2.1 B i h.1 hji).2.2
    · rw [← stabilizer_range_eq_normalizerPoints, MulAction.mem_stabilizer_iff, mul_smul,
        hy, inv_smul_smul]
    · rw [← SubgroupFunctor.basePoint_smul_range, mul_smul, hx, inv_smul_smul]
  rw [mem_centralizerPoints, innerIso_mul_hom, innerIso_inv_hom, ← Category.assoc,
    Iso.comp_inv_eq] at hc
  have hmono : Mono j'.hom.hom := h'.2.1.2.1.mono_overHom
  suffices CommGroupScheme.groupHom u.hom ≫ CommGroupScheme.groupHom w.hom =
      CommGroupScheme.groupHom w.hom ≫ CommGroupScheme.groupHom v.hom from
    congrArg Additive.ofMul this
  apply Grp.hom_ext
  apply (cancel_mono j'.hom.hom).mp
  simp only [← Grp.comp_hom_hom]
  have he := congrArg (fun f => f ≫ e.hom) ht
  simp only [Category.assoc, innerIso_hom_comp, hv] at he
  change j ≫ (G.innerIso (x ≫ e.hom.hom.hom)).hom = j ≫ (G.innerIso x).hom at hc
  rw [← Category.assoc j e.hom, hu, Category.assoc, hc, ht] at he
  rw [Category.assoc, Category.assoc]
  exact congrArg (fun f => f.hom.hom) he

end Pair

variable {F : Type} [Field F] {L : QuasiSplitChart F} (T U : EndoscopicTorus L)

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

private theorem stable_borel : ∃ (B : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure F))))
    (b : B ⟶ overClosure L.group),
    IsBorelPair (T := geometric T.R.T) b ((bc).map T.R.t) ∧
      SubgroupFunctor.range (b ≫ ((bc).mapIso L.twist).hom) = SubgroupFunctor.range b := by
  obtain ⟨-, P, hr⟩ := T.admissible
  obtain ⟨hb, -, f, hf⟩ := P.pair
  have : IsClosedImmersion P.b.hom.hom.left := hb.isClosedSubgroup
  have : Mono P.b.hom.hom := Over.mono_of_mono_left _
  refine ⟨P.borel,P.b,⟨hb,T.geom_maximal,exists_lift_of_range_le _ _ ?_⟩,?_⟩
  · rw [hr, ← hf]
    exact range_comp_le _ _
  · have hτ : (L.actionAt 1).hom = ((bc).mapIso L.twist).hom := by
      change (L.twistClosure ≪≫ (overClosure L.group).innerIso ((geomEquiv L.group).symm 1)).hom = _
      rw [Iso.trans_hom, map_one, innerIso_one_hom, Category.comp_id]
    rw [← hτ]
    exact P.preservesBorel

/-- A geometric conjugation between the two ambient choices which respects
the restricted twists on the tori. -/
structure TwistComparison where
  iso : geometric T.R.T ≅ geometric U.R.T
  conjugate : ∃ g, T.choice.IsConjugationComparison (AlgebraicClosure F) U.choice g iso
  commutes : T.twistGeom.hom ≫ iso.hom = iso.hom ≫ U.twistGeom.hom

theorem nonempty_twistComparison : Nonempty (T.TwistComparison U) := by
  obtain ⟨_,b,hb,h⟩ := T.stable_borel
  obtain ⟨_,b',hb',h'⟩ := U.stable_borel
  obtain ⟨x,w,hw,hx⟩ := equivariant_pair L.reductiveClosure hb hb' ((bc).mapIso L.twist) h h'
    T.twistGeom U.twistGeom T.tbar_twist U.tbar_twist
  exact ⟨⟨w,⟨x,hw⟩,hx⟩⟩

namespace TwistComparison

open Multiplicative AlgebraicFundamentalGroup

variable {T U} (e : T.TwistComparison U)

/-- Transport on the geometric cocharacter lattices. -/
def lattice : Adelic.X T.R.T ≃ₗ[ℤ] Adelic.X U.R.T :=
  (cocharacterLattice.congr e.iso).toIntLinearEquiv

theorem lattice_twist (x : Adelic.X T.R.T) :
    e.lattice (T.twistX x) = U.twistX (e.lattice x) := by
  change (x ≫ T.twistGeom.hom) ≫ e.iso.hom = (x ≫ e.iso.hom) ≫ U.twistGeom.hom
  rw [Category.assoc, Category.assoc, e.commutes]

variable [NumberField F]

set_option synthInstance.maxHeartbeats 100000 in
private theorem maps_image (f : Adelic.X T.R.T ≃ₗ[ℤ] Adelic.X U.R.T)
    (hf : ∀ x, f (T.twistX x) = U.twistX (f x)) (ht : IsOfFinOrder T.twistX)
    (x : Adelic.X T.R.V) : ∃ y, cocharacterMap U.image y = f (cocharacterMap T.image x) := by
  have : Module.Free ℤ (Adelic.X U.coinv) :=
    (isSplitTorus_baseChange_of_isSepClosure (E := AlgebraicClosure F)
      U.coinv U.torusCoinv).free_finite_cocharacterLattice.1
  obtain ⟨n,hn,hp⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
  obtain ⟨y,hy⟩ := T.multiple_mem_v n hp x
  change cocharacterMap T.R.v y = n • x at hy
  apply (U.cocharacterMap_norm_eq_zero _).mp
  apply (smul_eq_zero_iff_right (Int.ofNat_ne_zero.mpr hn.ne')).mp
  rw [natCast_zsmul, ← map_nsmul, ← map_nsmul f, ← map_nsmul, ← hy,
    T.image_v, map_sub f, hf, ← U.image_v]
  exact (U.cocharacterMap_norm_eq_zero _).mpr ⟨_,rfl⟩

/-- The integral norm kernel is independent of the marked pair under transport. -/
theorem norm_eq_zero_iff (ht : IsOfFinOrder T.twistX) (hu : IsOfFinOrder U.twistX)
    (x : Adelic.X T.R.T) :
    cocharacterMap U.norm (e.lattice x) = 0 ↔ cocharacterMap T.norm x = 0 := by
  rw [U.cocharacterMap_norm_eq_zero, T.cocharacterMap_norm_eq_zero]
  constructor
  · rintro ⟨y,hy⟩
    have h (z) : e.lattice.symm (U.twistX z) = T.twistX (e.lattice.symm z) := by
      apply e.lattice.injective
      rw [e.lattice_twist, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    obtain ⟨w,hw⟩ := maps_image (T := U) (U := T) e.lattice.symm h hu y
    exact ⟨w,by rw [hw,hy,LinearEquiv.symm_apply_apply]⟩
  · rintro ⟨y,rfl⟩
    exact maps_image (T := T) (U := U) e.lattice e.lattice_twist ht y

/-- The dual norm image transports by ordinary geometric pullback. -/
theorem mem_dualNorm_iff (ht : IsOfFinOrder T.twistX) (hu : IsOfFinOrder U.twistX)
    (z : TorusDualPoints U.choice) :
    dualPullback T.choice U.choice e.iso.hom z ∈ T.dualNorm.range ↔ z ∈ U.dualNorm.range := by
  rw [T.mem_dualNorm_range,U.mem_dualNorm_range]
  constructor
  · intro hz y
    obtain ⟨x,hx⟩ := e.lattice.surjective (cocharacterMap U.image y)
    have h := (e.norm_eq_zero_iff ht hu x).mp
      ((U.cocharacterMap_norm_eq_zero _).mpr ⟨y,hx.symm⟩)
    obtain ⟨w,hw⟩ := (T.cocharacterMap_norm_eq_zero _).mp h
    rw [← hx, ← hw]
    exact hz w
  · intro hz x
    obtain ⟨y,hy⟩ := maps_image (T := T) (U := U) e.lattice e.lattice_twist ht x
    change z (ofAdd (e.lattice (cocharacterMap T.image x))) = 1
    rw [← hy]
    exact hz y

end TwistComparison

end Langlands.Stabilization.TwistedElliptic.EndoscopicTorus
