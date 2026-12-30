import Langlands.Stabilization.TwistedElliptic.AmbientPairInput
import Langlands.Stabilization.TwistedElliptic.CorrectionClasses
import Langlands.Stabilization.TwistedElliptic.CorrectionConjugates
import Langlands.Stabilization.TwistedElliptic.GeometricCommutatorLift
import Langlands.Stabilization.TwistedElliptic.FixedTateGeometry
import Langlands.GroupScheme.Torus.PointedMorphismDescent
import Langlands.GroupScheme.AlgebraicFundamentalGroupCorootTransport

/-! # Lifting a geometric conjugation of ambient tori -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution

open GroupScheme GaloisH1 GeometricEvaluation StableIndexCount


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

variable {F : Type u} [Field F] {I J G : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
  {i : I ⟶ G} {j : J ⟶ G} (R : TorusResolution i) (S : TorusResolution j)
  {A : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

namespace AmbientPair

private theorem unit_eq {k : Type u} [Field k] (T : GroupScheme (Spec (CommRingCat.of k))) :
    η[T.X] = (1 : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ T.X) := by
  rw [Hom.one_def, toUnit_unit, Category.id_comp]

/-- Lift a pointed scheme map to the preimage torus and use rigidity to
recover a group scheme morphism. -/
private theorem lift_pointed (hA : IsTorus A.toGrp)
    (y : (overClosure A.toGrp).X ⟶ (overClosure S.CG).X)
    (hy : η[(overClosure A.toGrp).X] ≫ y = η[(overClosure S.CG).X])
    (z : overClosure A.toGrp ⟶ overClosure S.T.toGrp)
    (h : y ≫ ((bc).map (S.πG ≫ S.dG)).hom.hom = (z ≫ (bc).map S.t).hom.hom) :
    ∃ l : overClosure A.toGrp ⟶ overClosure S.Tsc.toGrp, l ≫ (bc).map S.r = z := by
  have hm : Mono ((bc).map S.tsc).hom.hom :=
    (S.maxTsc.2.1.baseChange (toAlgebraicClosure F)).mono_overHom
  have ht : Mono ((bc).map S.t).hom.hom :=
    (S.maxT.2.1.baseChange (toAlgebraicClosure F)).mono_overHom
  have hmem : y ∈ (SubgroupFunctor.range ((bc).map S.tsc)).carrier _ := by
    rw [← SubgroupFunctor.range_baseChange, S.preimage, SubgroupFunctor.comap_baseChange,
      SubgroupFunctor.range_baseChange, SubgroupFunctor.mem_comap, h]
    exact SubgroupFunctor.mem_range.mpr ⟨z.hom.hom,rfl⟩
  obtain ⟨a, ha⟩ := SubgroupFunctor.mem_range.mp hmem
  have hunit : η[(overClosure A.toGrp).X] ≫ a = η[(overClosure S.Tsc.toGrp).X] := by
    apply (cancel_mono ((bc).map S.tsc).hom.hom).mp
    rw [Category.assoc, ha, hy, IsMonHom.one_hom]
  let l := (hA.baseChange (K := AlgebraicClosure F)).homOfPointedMorphism
    (S.maxTsc.1.baseChange (K := AlgebraicClosure F)) a hunit
  refine ⟨l, ?_⟩
  apply Grp.hom_ext
  apply (cancel_mono ((bc).map S.t).hom.hom).mp
  rw [← Grp.comp_hom_hom, Category.assoc, ← Functor.map_comp, S.r_spec,
    Functor.map_comp, ← Category.assoc, Grp.comp_hom_hom, Grp.comp_hom_hom]
  change (a ≫ ((bc).map S.tsc).hom.hom) ≫ ((bc).map (S.πG ≫ S.dG)).hom.hom = _
  rw [ha]
  exact h

/-- A commutator times the projection of an existing lift has a lift
whenever this product takes its values in the target torus. -/
private theorem commutator (hA : IsTorus A.toGrp) (g : Geom G)
    (a : overClosure A.toGrp ⟶ overClosure G) (c : overClosure A.toGrp ⟶ overClosure S.CG)
    (z : overClosure A.toGrp ⟶ overClosure S.T.toGrp)
    (h : ∀ x, g * atGeom a x * g⁻¹ * (atGeom a x)⁻¹ *
      onPoints (S.πG ≫ S.dG) (atGeom c x) = onPoints S.t (atGeom z x)) :
    ∃ l : overClosure A.toGrp ⟶ overClosure S.Tsc.toGrp, l ≫ (bc).map S.r = z := by
  have hc : IsSimplyConnectedDerivedCover ((bc).map S.dG) ((bc).map S.πG) :=
    S.coverG.fieldBaseChange (AlgebraicClosure F)
  obtain ⟨m⟩ := CommutatorLift.exists_of_cover hc
  let p := (overClosure G).constantPoint ((geomEquiv G).symm g) (overClosure A.toGrp).X
  let y := (CartesianMonoidalCategory.lift p a.hom.hom ≫ m.m) * c.hom.hom
  have hy : η[(overClosure A.toGrp).X] ≫ y = η[(overClosure S.CG).X] := by
    unfold y
    rw [MonObj.comp_mul, comp_lift_assoc, IsMonHom.one_hom a.hom.hom, IsMonHom.one_hom c.hom.hom,
      unit_eq (overClosure G), m.unit, one_mul]
  apply lift_pointed S hA y hy z
  have ha := hA.isConnectedReductive_of_fieldSplitting.baseChange_toAlgebraicClosure.smooth
  have hg := S.coverG.isConnectedReductive.baseChange_toAlgebraicClosure.isAffineHom
  have : IsReduced (overClosure A.toGrp).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      (AlgebraicClosure F) _ (overClosure A.toGrp).X.hom
  apply hom_ext_rationalPoints
  intro x
  have hx : x ≫ p = (geomEquiv G).symm g := by
    dsimp only [p]
    rw [constantPoint_naturality]
    exact Category.id_comp _
  have hm := m.proj ((geomEquiv G).symm g) (x ≫ a.hom.hom)
  conv_lhs at hm => rhs; rw [← Functor.map_comp]
  unfold y
  rw [← Category.assoc, MonObj.comp_mul, comp_lift_assoc, hx, MonObj.mul_comp, hm]
  apply (geomEquiv G).injective
  have he := h (geomEquiv A.toGrp x)
  rw [WeylPoints.onPoints_eq_atGeom, WeylPoints.onPoints_eq_atGeom] at he
  simp only [atGeom, MulEquiv.symm_apply_apply] at he
  rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, MulEquiv.apply_symm_apply]
  rw [Grp.comp_hom_hom, ← Category.assoc x z.hom.hom]
  exact he

private theorem geom_zero {D E : GroupScheme (Spec (CommRingCat.of F))} (x : Geom D) :
    atGeom (0 : overClosure D ⟶ overClosure E) x = 1 := by
  rw [atGeom, rationalPoints.map_apply, Grp.zero_hom, Mon.zero_hom, ← Hom.one_def,
    MonObj.comp_one, map_one]

variable {R S}

/-- Lift conjugation on maximal tori by first identifying the two covers
over the same group, then multiplying by a lifted commutator. -/
theorem lift_conjugation (g : Geom G) (b : overClosure R.T.toGrp ⟶ overClosure S.T.toGrp)
    (h : ∀ x, onPoints S.t (atGeom b x) = g * onPoints R.t x * g⁻¹) :
    ∃ a : overClosure R.Tsc.toGrp ⟶ overClosure S.Tsc.toGrp,
      ∀ x, atGeom b (onPoints R.r x) = onPoints S.r (atGeom a x) := by
  obtain ⟨e,he⟩ := CommutatorLift.compare_cover R.coverG S.coverG
  obtain ⟨a,ha⟩ := commutator S R.maxTsc.1 g ((bc).map (R.r ≫ R.t))
    ((bc).map (R.tsc ≫ e.hom)) ((bc).map R.r ≫ b) (by
      intro x
      rw [WeylPoints.atGeom_comp', ← WeylPoints.onPoints_eq_atGeom,
        ← WeylPoints.onPoints_eq_atGeom, ← WeylPoints.onPoints_eq_atGeom, h,
        ← onPoints_comp (R.tsc ≫ e.hom), Category.assoc, he, ← R.r_spec,
        inv_mul_cancel_right, onPoints_comp])
  refine ⟨a, fun x => ?_⟩
  rw [WeylPoints.onPoints_eq_atGeom, ← WeylPoints.atGeom_comp', ← ha,
    WeylPoints.atGeom_comp', ← WeylPoints.onPoints_eq_atGeom]

private theorem lift_inverse (a : overClosure R.Tsc.toGrp ⟶ overClosure R.Tsc.toGrp)
    (h : ∀ x, onPoints R.r (atGeom a x) = onPoints R.r x) : a = 𝟙 _ := by
  apply hom_ext_geom_torus R.maxTsc.1 R.maxTsc.1
  intro x
  obtain ⟨n,hn,hk⟩ := pow_eq_one_of_r_eq_one R
  obtain ⟨y,rfl⟩ := geom_divisible R.maxTsc.1 hn x
  have he := hk (atGeom a y / y) (by rw [map_div, h, div_self'])
  rw [div_pow, div_eq_one] at he
  simpa only [atGeom, rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id,
    MulEquiv.apply_symm_apply, map_pow, MonObj.pow_comp] using he

/-- Applying the lifting construction to inverse conjugation supplies the
inverse map. -/
theorem iso_conjugation (g : Geom G) (b : overClosure R.T.toGrp ≅ overClosure S.T.toGrp)
    (h : ∀ x, onPoints S.t (atGeom b.hom x) = g * onPoints R.t x * g⁻¹) :
    ∃ a : overClosure R.Tsc.toGrp ≅ overClosure S.Tsc.toGrp,
      ∀ x, atGeom b.hom (onPoints R.r x) = onPoints S.r (atGeom a.hom x) := by
  obtain ⟨a,ha⟩ := lift_conjugation (R := R) (S := S) g b.hom h
  obtain ⟨c,hc⟩ := lift_conjugation (R := S) (S := R) g⁻¹ b.inv (by
    intro x
    obtain ⟨y,rfl⟩ := (geomIso b).surjective x
    change onPoints R.t ((geomIso b).symm (geomIso b y)) =
      g⁻¹ * onPoints S.t (atGeom b.hom y) * (g⁻¹)⁻¹
    rw [MulEquiv.symm_apply_apply, h]
    group)
  refine ⟨⟨a,c,lift_inverse (R := R) _ ?_,lift_inverse (R := S) _ ?_⟩,ha⟩
  · intro x
    rw [WeylPoints.atGeom_comp', ← hc, ← ha]
    exact (geomIso b).symm_apply_apply _
  · intro x
    rw [WeylPoints.atGeom_comp', ← ha, ← hc]
    exact (geomIso b).apply_symm_apply _

variable (g : Geom G) (b : overClosure R.T.toGrp ≅ overClosure S.T.toGrp)
  (h : ∀ x, onPoints S.t (atGeom b.hom x) = g * onPoints R.t x * g⁻¹)

private theorem conjugate_at (σ : Gal F) (x : Geom R.T.toGrp) :
    atGeom (FixedTate.conjHom σ b.hom) (σ • x) = σ • atGeom b.hom x :=
  FixedTate.conjugate_at (S := R.T) (U := S.T) σ (Additive.ofMul b.hom) x

include h

private theorem conjugate (σ : Gal F) (x : Geom R.T.toGrp) :
    onPoints S.t (atGeom (FixedTate.conjHom σ b.hom) x) =
      (σ • g) * onPoints R.t x * (σ • g)⁻¹ := by
  obtain ⟨y,rfl⟩ := (MulAction.bijective σ).surjective x
  rw [conjugate_at b, onPoints_smul, h, smul_mul', smul_mul', smul_inv', onPoints_smul]

/-- The mismatch of the two conjugations is a commutator with
`(σ • g) * g⁻¹`. It therefore lifts through the simply connected cover. -/
private theorem discrepancy (σ : Gal F) :
    ∃ l : overClosure R.T.toGrp ⟶ overClosure S.Tsc.toGrp,
      ∀ x, onPoints S.r (atGeom l x) =
        atGeom (FixedTate.conjHom σ b.hom) x / atGeom b.hom x := by
  let z := FixedTate.conjHom σ b.hom / b.hom
  obtain ⟨l,hl⟩ := commutator S R.maxT.1 ((σ • g) * g⁻¹)
    (b.hom ≫ (bc).map S.t) 0 z (by
      intro x
      unfold z
      rw [geom_zero, map_one, mul_one, WeylPoints.atGeom_comp',
        ← WeylPoints.onPoints_eq_atGeom, atGeom_div, map_div, conjugate g b h, h, div_eq_mul_inv]
      group)
  refine ⟨l, fun x => ?_⟩
  rw [WeylPoints.onPoints_eq_atGeom, ← WeylPoints.atGeom_comp', hl]
  exact atGeom_div _ _ _

/-- Conjugation of maximal tori supplies the full geometric lift for the
ambient pair, including a locally constant correction. -/
theorem exists_lift : ∃ M : PairLift R.r S.r, M.b = b := by
  obtain ⟨a,ha⟩ := iso_conjugation (R := R) (S := S) g b h
  choose Z hZ using discrepancy (R := R) (S := S) g b h
  have ht : Mono S.t.hom.hom := S.maxT.2.1.mono_overHom
  have := S.coverG.isConnectedReductive.smooth
  have := S.coverG.isConnectedReductive.isAffineHom
  refine ⟨⟨a,b,ha,Z,?_,?_,pow_eq_one_of_r_eq_one S⟩,rfl⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [(smul_locallyConstant G g).eventually_eq σ] with τ htau
    change τ • g = σ • g at htau
    apply hom_ext_geom_torus R.maxT.1 S.maxTsc.1
    intro x
    obtain ⟨n,hn,hk⟩ := pow_eq_one_of_r_eq_one S
    obtain ⟨y,rfl⟩ := geom_divisible R.maxT.1 hn x
    have he : atGeom (FixedTate.conjHom τ b.hom) y = atGeom (FixedTate.conjHom σ b.hom) y := by
      apply onPoints_injective S.t
      rw [conjugate g b h, conjugate g b h, htau]
    have hd := hk (atGeom (Z τ) y / atGeom (Z σ) y) (by rw [map_div,hZ,hZ,he,div_self'])
    rw [div_pow,div_eq_one] at hd
    simpa only [atGeom, map_pow] using hd
  · intro σ x
    rw [hZ, conjugate_at b, mul_comm, div_mul_cancel]

end AmbientPair
end Langlands.Stabilization.TwistedElliptic.TorusResolution

namespace Langlands.Stabilization.TwistedElliptic

/-- Lift geometric conjugacy to a map of pairs with Galois correction. -/
theorem ambientPairLift : AmbientPairLiftStatement.{u} := by
  intro F _ I J G _ _ _ _ i j R S g b h
  exact TorusResolution.AmbientPair.exists_lift (R := R) (S := S) g b h

end Langlands.Stabilization.TwistedElliptic
