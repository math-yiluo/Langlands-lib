import Langlands.Stabilization.TwistedElliptic.ApproximationCoordinates
import Langlands.Stabilization.TwistedElliptic.ClassVanishing
import Langlands.Stabilization.TwistedElliptic.TateCocycle

/-! # Finite Galois levels and the full archimedean tensors -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.Approximation

open GroupScheme Adelic Global Arch

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 120000

variable {F : Type u} [Field F] [NumberField F]

abbrev Level (F : Type u) [Field F] := FiniteGaloisIntermediateField F (AlgebraicClosure F)

scoped instance numberField (E : Level F) : NumberField E := NumberField.of_module_finite F E

variable (E : Level F)

abbrev res : Gal F →* (E ≃ₐ[F] E) := AlgEquiv.restrictNormalHom E.toIntermediateField

theorem onto : Function.Surjective (res E) := fun s =>
  ⟨GaloisCohomology.Local.restrictSection E.toIntermediateField s,
    GaloisCohomology.Local.restrictNormalHom_restrictSection E.toIntermediateField s⟩

omit [NumberField F] in
theorem lc : IsLocallyConstant (res E) := isLocallyConstant_restrictNormal E.toIntermediateField

local notation "TensorA" => E ⊗[F] 𝔸[F]

/-- Project at one place on the adelic side of the finite-level tensor. -/
def project (v : NumberField.InfinitePlace F) : TensorA →ₐ[E] E ⊗[F] v.Completion :=
  Algebra.TensorProduct.map (AlgHom.id E E) (adeleProjection F (.inl v))

/-- Multiplying by the infinite idempotent makes equality of all archimedean
coordinates an equality in the tensor algebra. -/
theorem project_eq (v : NumberField.InfinitePlace F) (a b : TensorA)
    (h : (numberFieldAdeleTensorEquiv F E a).1 = (numberFieldAdeleTensorEquiv F E b).1) :
    project E v a = project E v b := by
  let e : TensorA := (1 : E) ⊗ₜ[F] ((1,0) : 𝔸[F])
  let φ := numberFieldAdeleTensorEquiv F E
  have he : φ e = ((1,0) : 𝔸[E]) := by
    rw [show φ e = _ from numberFieldAdeleTensorEquiv_tmul F E 1 ((1,0) : 𝔸[F]), map_one, one_mul]
    exact Prod.ext (map_one (AdelicFunctoriality.infiniteAdeleMap (algebraMap F E)))
      (map_zero (AdelicFunctoriality.finiteAdeleInclusion (K := F) (L := E)))
  have hm : a * e = b * e := by
    apply φ.injective
    rw [map_mul, map_mul, he]
    exact Prod.ext (congrArg (· * 1) h) ((mul_zero _).trans (mul_zero _).symm)
  have hp : project E v e = 1 := by
    change (1 : E) ⊗ₜ[F] (1 : v.Completion) = _
    rfl
  simpa only [map_mul,hp,mul_one] using congrArg (project E v) hm

variable {U V : CommGroupScheme (Spec (CommRingCat.of F))}

abbrev Coords (E : Level F) (U : CommGroupScheme (Spec (CommRingCat.of F))) :=
  Pt (lattice E U) (ideles F E)

def chart (h : Split E U) : Points U TensorA ≃* Coords E U :=
  MulEquiv.ofBijective (ideleCoord E U) (ideleCoord_bijective E U h)

def realize (h : Split E U) : Coords E U →* Points U (GeomAdeles F) :=
  (Lie.affineMap U.toGrp (Elliptic.levelMap E.toIntermediateField)).comp
    (chart E h).symm.toMonoidHom

theorem realize_inj (hU : IsTorus U.toGrp) (h : Split E U) :
    Function.Injective (realize E h) := by
  let _ := SplittingAssembly.isAffine_of_isTorus U.toGrp hU
  intro x y he
  apply (chart E h).symm.injective
  apply CocharacterDatum.affineMap_injective (G := U.toGrp)
    (Elliptic.levelMap (A := 𝔸[F]) E.toIntermediateField)
    (Elliptic.levelMap_injective (A := 𝔸[F]) E.toIntermediateField)
  exact he

theorem realize_action (h : Split E U) (s : Gal F) (x : Coords E U) :
    realize E h (((lattice E U).points (ideles F E)).act (res E s) x) =
      action U.toGrp s (realize E h x) := by
  have eq : (chart E h).symm (((lattice E U).points (ideles F E)).act (res E s) x) =
      TensorGaloisPoint.conjugate F E 𝔸[F] U.toGrp (res E s) ((chart E h).symm x) := by
    apply (chart E h).injective
    rw [MulEquiv.apply_symm_apply]
    exact ((ideleCoord_action E U _ _).trans
      (congrArg _ ((chart E h).apply_symm_apply x))).symm
  unfold realize
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, eq]
  exact Elliptic.affineMap_levelMap_conjugate U.toGrp E.toIntermediateField s _

theorem realize_map (f : U.toGrp ⟶ V.toGrp) (h : Split E U) (k : Split E V) (x : Coords E U) :
    realize E k (((restrict E f).pull (ideles F E)).toMonoidHom x) =
      Adelic.map f (realize E h x) := by
  have eq : (chart E k).symm (((restrict E f).pull (ideles F E)).toMonoidHom x) =
      (chart E h).symm x ≫ f.hom.hom := by
    apply (chart E k).injective
    rw [MulEquiv.apply_symm_apply]
    exact ((ideleCoord_map E f _).trans
      (congrArg _ ((chart E h).apply_symm_apply x))).symm
  unfold realize
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, eq]
  rw [Lie.affineMap_apply, ← Category.assoc]
  rfl

theorem realize_diag (h : Split E U) (x : Pt (lattice E U) (fieldUnits F E)) :
    proj U (realize E h ((principal F E).toMonoidHom.comp x)) = 1 := by
  obtain ⟨y,rfl⟩ := (coord_bijective E U E h).2 x
  rw [← ideleCoord_diag]
  change proj U (Lie.affineMap U.toGrp (Elliptic.levelMap E.toIntermediateField)
    ((chart E h).symm (chart E h _))) = 1
  rw [MulEquiv.symm_apply_apply, Elliptic.affineMap_levelMap_includeLeft]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨_,rfl⟩

theorem realize_infinity (h : Split E U) (v : NumberField.InfinitePlace F) {x y : Coords E U}
    (he : ((infinity F E).push (lattice E U)).toMonoidHom x =
      ((infinity F E).push (lattice E U)).toMonoidHom y) :
    atInfinity U.toGrp v (realize E h x) = atInfinity U.toGrp v (realize E h y) := by
  let f : TensorA →ₐ[E] E ⊗[F] v.Completion := project E v
  have eq : Lie.affineMap U.toGrp (B := E ⊗[F] v.Completion)
      (f.restrictScalars F) ((chart E h).symm x) =
      Lie.affineMap U.toGrp (B := E ⊗[F] v.Completion)
      (f.restrictScalars F) ((chart E h).symm y) := by
    apply (coord_bijective E U (E ⊗[F] v.Completion) h).1
    apply MonoidHom.ext
    intro χ
    rw [coord_natural, coord_natural]
    apply Units.ext
    apply project_eq E v
    have hi := infinity_ext F (x := x χ) (y := y χ) (DFunLike.congr_fun he χ)
    rw [← (chart E h).apply_symm_apply x, ← (chart E h).apply_symm_apply y] at hi
    exact hi
  have comp : ((infiniteProjection v).restrictScalars F).comp
      (Elliptic.levelMap (A := 𝔸[F]) E.toIntermediateField) =
      (Elliptic.levelMap (A := v.Completion) E.toIntermediateField).comp (f.restrictScalars F) :=
    Algebra.TensorProduct.ext' fun _ _ => rfl
  unfold realize atInfinity
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← Lie.affineMap_comp, comp]
  let g := Elliptic.levelMap (A := v.Completion) E.toIntermediateField
  have step := Lie.affineMap_comp U.toGrp (A := TensorA) (B := E ⊗[F] v.Completion)
    (C := AlgebraicClosure F ⊗[F] v.Completion) (f.restrictScalars F) g
  rw [step, step, eq]

/-- Choose a common level for any finite set of coefficient values. -/
theorem values_level (hU : IsTorus U.toGrp) (s : Set (Points U (GeomAdeles F))) (hs : s.Finite) :
    ∃ L : Level F, ∀ E : Level F, L ≤ E → ∀ h : Split E U, ∀ x ∈ s, ∃ y, realize E h y = x := by
  classical
  have := SplittingAssembly.isAffine_of_isTorus U.toGrp hU
  have := locallyOfFiniteType_of_isTorus hU
  have ex (x : Points U (GeomAdeles F)) : ∃ L : Level F, ∃ y : Points U (L ⊗[F] 𝔸[F]),
      Lie.affineMap U.toGrp (Elliptic.levelMap L.toIntermediateField) y = x := by
    obtain ⟨L,hfin,hgal,y,hy⟩ := Elliptic.exists_levelMap_eq U.toGrp x
    exact ⟨{ toIntermediateField := L },y,hy⟩
  choose L y hy using ex
  refine ⟨hs.toFinset.sup L, fun E hE h x hx => ?_⟩
  have hl : (L x).toIntermediateField ≤ E.toIntermediateField :=
    show L x ≤ E from (Finset.le_sup (f := L) (hs.mem_toFinset.mpr hx)).trans hE
  let k := Algebra.TensorProduct.map (IntermediateField.inclusion hl) (AlgHom.id F 𝔸[F])
  refine ⟨chart E h (Lie.affineMap U.toGrp k (y x)), ?_⟩
  have hc : (Elliptic.levelMap (A := 𝔸[F]) E.toIntermediateField).comp k =
      Elliptic.levelMap (L x).toIntermediateField := Algebra.TensorProduct.ext' fun _ _ => rfl
  unfold realize
  simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply]
  rw [← Lie.affineMap_comp,hc,hy]

/-- Factor a locally constant two-variable cochain through any sufficiently
large finite Galois group and simultaneously descend its values. -/
theorem cochain_level (hU : IsTorus U.toGrp)
    (a : Gal F × Gal F → Points U (GeomAdeles F)) (ha : IsLocallyConstant a) :
    ∃ L : Level F, ∀ E : Level F, L ≤ E → ∀ h : Split E U,
      ∃ y : (E ≃ₐ[F] E) → (E ≃ₐ[F] E) → Coords E U,
        ∀ s t, realize E h (y (res E s) (res E t)) = a (s,t) := by
  obtain ⟨K,hK⟩ := values_level hU _ ha.range_finite
  obtain ⟨M,hM⟩ := Endoscopy.Rigid.AnisotropicTorusH2.exists_finiteGalois_rightInvariant₂
    F (AlgebraicClosure F) ha
  refine ⟨K ⊔ M, fun E hE h => ?_⟩
  let j := GaloisCohomology.Local.restrictSection E.toIntermediateField
  have hj (s : E ≃ₐ[F] E) : res E (j s) = s :=
    GaloisCohomology.Local.restrictNormalHom_restrictSection E.toIntermediateField s
  choose y hy using fun s t : E ≃ₐ[F] E =>
    hK E (le_sup_left.trans hE) h (a (j s,j t)) ⟨(j s,j t),rfl⟩
  refine ⟨y, fun s t => (hy _ _).trans ?_⟩
  exact GaloisCohomology.Local.eq_of_restrictNormal_eq hM E.toIntermediateField
    (IntermediateField.fixingSubgroup_le (show M.toIntermediateField ≤ E.toIntermediateField from
      le_sup_right.trans hE)) (hj _) (hj _)

end Langlands.Stabilization.TwistedElliptic.Approximation
