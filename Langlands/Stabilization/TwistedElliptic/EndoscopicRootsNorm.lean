import Langlands.Stabilization.TwistedElliptic.EndoscopicRootsCover
import Langlands.GroupScheme.FppfQuotientComparison
import Langlands.GroupScheme.OrthogonalMatrix.CoverTorusTransport
import Langlands.GroupScheme.Torus.RelativeReductive

/-! # Orbit sums descend to the coinvariant torus and to the fixed torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.EndoscopicTorus

open GroupScheme GeometricRoot

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {L : QuasiSplitChart F} (T : EndoscopicTorus L)

/-- The geometric norm map is an fppf quotient by the geometric image of `1 - θ`. -/
theorem norm_geom_quotient :
    RelativeRoot.IsFppfQuotient
      ((SubgroupFunctor.range T.image).baseChange (toAlgebraicClosure F))
      ((GroupScheme.baseChange (toAlgebraicClosure F)).map T.norm) :=
  T.quotient.baseChange _

/-- Pulling back characters along the norm map is injective. -/
theorem norm_comp_injective :
    Function.Injective fun ψ : Ch T.coinv => geomTorusMap T.norm ≫ ψ := by
  intro ψ ψ' h
  have h' : (GroupScheme.baseChange (toAlgebraicClosure F)).map T.norm ≫
      CommGroupScheme.groupHom ψ =
      (GroupScheme.baseChange (toAlgebraicClosure F)).map T.norm ≫
      CommGroupScheme.groupHom ψ' :=
    congrArg CommGroupScheme.groupHom h
  exact congrArg Additive.ofMul (FppfQuotientComparison.hom_ext T.norm_geom_quotient h')

/-- The relation `v ≫ image = 1 - θ` on geometric points. -/
theorem difference_geom {U : Over (Spec (CommRingCat.of (AlgebraicClosure F)))}
    (x : U ⟶ ((GroupScheme.baseChange (toAlgebraicClosure F)).obj T.R.T.toGrp).X) :
    x ≫ ((GroupScheme.baseChange (toAlgebraicClosure F)).map (T.R.v ≫ T.image)).hom.hom =
      x * (x ≫ ((GroupScheme.baseChange (toAlgebraicClosure F)).map T.twistT.hom).hom.hom)⁻¹ := by
  apply (baseChangePointsEquiv (toAlgebraicClosure F) T.R.T.toGrp U).injective
  rw [baseChangePointsEquiv_comp, map_mul, map_inv, baseChangePointsEquiv_comp, Grp.comp_hom_hom]
  exact T.difference _ _

/-- A twist-invariant character kills the image of `1 - θ`. -/
theorem image_comp_eq_zero (χ : Ch T.R.T) (hχ : geomTorusMap T.twistT.hom ≫ χ = χ) :
    geomTorusMap T.image ≫ χ = 0 := by
  have hv := T.R.quotient.baseChange (toAlgebraicClosure F)
  have hχ' : (GroupScheme.baseChange (toAlgebraicClosure F)).map T.twistT.hom ≫
      CommGroupScheme.groupHom χ = CommGroupScheme.groupHom χ :=
    congrArg CommGroupScheme.groupHom hχ
  have key : ∀ {U : Over (Spec (CommRingCat.of (AlgebraicClosure F)))}
      (x : U ⟶ ((GroupScheme.baseChange (toAlgebraicClosure F)).obj T.R.T.toGrp).X),
      x ≫ ((GroupScheme.baseChange (toAlgebraicClosure F)).map T.R.v ≫
        CommGroupScheme.groupHom (geomTorusMap T.image ≫ χ)).hom.hom = 1 := by
    intro U x
    change x ≫ ((GroupScheme.baseChange (toAlgebraicClosure F)).map T.R.v ≫
      (GroupScheme.baseChange (toAlgebraicClosure F)).map T.image ≫
        CommGroupScheme.groupHom χ).hom.hom = 1
    rw [← Category.assoc, ← Functor.map_comp, Grp.comp_hom_hom, ← Category.assoc,
      difference_geom, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, ← Grp.comp_hom_hom,
      hχ', mul_inv_cancel]
  have key0 : ∀ {U : Over (Spec (CommRingCat.of (AlgebraicClosure F)))}
      (x : U ⟶ ((GroupScheme.baseChange (toAlgebraicClosure F)).obj T.R.T.toGrp).X),
      x ≫ ((GroupScheme.baseChange (toAlgebraicClosure F)).map T.R.v ≫
        CommGroupScheme.groupHom (0 : Ch T.R.V)).hom.hom = 1 := by
    intro U x
    rw [Grp.comp_hom_hom, ← Category.assoc]
    exact comp_groupHom_zero (G := geometric T.R.V) (H := Gm _) _
  refine congrArg Additive.ofMul (FppfQuotientComparison.hom_ext hv ?_)
  apply Grp.hom_ext
  have h1 := key (𝟙 _)
  have h2 := key0 (𝟙 _)
  rw [Category.id_comp] at h1 h2
  exact h1.trans h2.symm

theorem quasiCompact_norm_geom :
    QuasiCompact ((GroupScheme.baseChange (toAlgebraicClosure F)).map T.norm).hom.hom.left := by
  have := T.geom_split.isAffineHom
  have := (Stabilization.Elliptic.DualRealization.isSplitTorus_algebraicClosure T.coinv
    T.torusCoinv).isAffineHom
  have : IsAffine (geometric T.R.T).toGrp.X.left :=
    isAffine_of_isAffineHom (geometric T.R.T).toGrp.X.hom
  have : IsAffine (geometric T.coinv).toGrp.X.left :=
    isAffine_of_isAffineHom (geometric T.coinv).toGrp.X.hom
  change QuasiCompact (CommGroupScheme.groupHom (geomTorusMap T.norm)).hom.hom.left
  infer_instance

/-- A twist-invariant character of the torus factors through the norm map. -/
theorem exists_norm_factor (χ : Ch T.R.T) (hχ : geomTorusMap T.twistT.hom ≫ χ = χ) :
    ∃ ψ : Ch T.coinv, geomTorusMap T.norm ≫ ψ = χ := by
  have hq := T.norm_geom_quotient
  have := hq.1
  have := hq.2.1
  have := T.quasiCompact_norm_geom
  have h0 := congrArg CommGroupScheme.groupHom (T.image_comp_eq_zero χ hχ)
  obtain ⟨ψ, hψ⟩ := (characterLattice.exists_comp_eq_iff_kills_kernel (T := geometric T.R.T)
    (Q := geometric T.coinv) ((GroupScheme.baseChange (toAlgebraicClosure F)).map T.norm)
      χ).mpr (by
    intro U t ht
    have hk := (mem_range_kernelι_iff _ t).mpr ht
    rw [hq.2.2.2, ← SubgroupFunctor.range_baseChangeHom] at hk
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hk
    have h1 := congrArg (fun f => y ≫ f.hom.hom) h0
    simp only at h1
    rw [Category.assoc]
    exact h1.trans (comp_groupHom_zero (G := geometric T.R.V) (H := Gm _) y))
  exact ⟨ψ, congrArg Additive.ofMul hψ⟩

/-- The norm map is invariant under the twist. -/
theorem twist_norm : T.twistT.hom ≫ T.norm = T.norm := by
  have hk : ∀ {U : Over (Spec (CommRingCat.of F))} (y : U ⟶ T.R.V.toGrp.X),
      (y ≫ T.image.hom.hom) ≫ T.norm.hom.hom = 1 := by
    intro U y
    apply (mem_range_kernelι_iff T.norm _).mp
    rw [T.quotient.2.2.2]
    exact SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩
  apply Grp.hom_ext
  have h := T.difference _ (𝟙 _)
  have h2 := congrArg (fun z => z ≫ T.norm.hom.hom) h
  simp only at h2
  rw [MonObj.mul_comp, GrpObj.inv_comp, ← Category.assoc, hk] at h2
  have h3 := (mul_inv_eq_one.mp h2.symm)
  rw [Category.id_comp, Category.id_comp] at h3
  rw [Grp.comp_hom_hom]
  exact h3.symm

/-- The fixed torus is fixed by the twist of the simply connected torus. -/
theorem j_twist : T.j ≫ T.twistSc.hom = T.j := by
  apply Grp.hom_ext
  rw [Grp.comp_hom_hom]
  exact (T.fixedSc _ T.j.hom.hom).mp (SubgroupFunctor.mem_range.mpr ⟨𝟙 _, Category.id_comp _⟩)

theorem mono_j_geom :
    Mono ((GroupScheme.baseChange (toAlgebraicClosure F)).map T.j).hom.hom := by
  have hc : IsClosedSubgroup ((GroupScheme.baseChange (toAlgebraicClosure F)).map T.j) :=
    T.closed.baseChange _
  have : IsClosedImmersion ((GroupScheme.baseChange (toAlgebraicClosure F)).map T.j).hom.hom.left :=
    hc
  exact Over.mono_of_mono_left _

/-- Pushing cocharacters forward along the fixed torus is injective. -/
theorem j_comp_injective : Function.Injective fun z : Adelic.X T.Usc => z ≫ geomTorusMap T.j := by
  intro z z' h
  have := T.mono_j_geom
  exact congrArg Additive.ofMul (grp_cancel_mono
    ((GroupScheme.baseChange (toAlgebraicClosure F)).map T.j) _ _
    (congrArg CommGroupScheme.groupHom h))

/-- A cocharacter of the simply connected torus fixed by its twist factors through the fixed
torus. -/
theorem exists_j_factor (y : Adelic.X T.R.Tsc) (hy : y ≫ geomTorusMap T.twistSc.hom = y) :
    ∃ z : Adelic.X T.Usc, z ≫ geomTorusMap T.j = y := by
  have := T.mono_j_geom
  have hy' : CommGroupScheme.groupHom y ≫
      (GroupScheme.baseChange (toAlgebraicClosure F)).map T.twistSc.hom =
      CommGroupScheme.groupHom y := congrArg CommGroupScheme.groupHom hy
  obtain ⟨f, hf⟩ := exists_lift_of_range_le ((GroupScheme.baseChange (toAlgebraicClosure F)).map
    T.j) (CommGroupScheme.groupHom y) (by
      rw [SubgroupFunctor.range_baseChangeHom]
      intro U x hx
      obtain ⟨w, rfl⟩ := SubgroupFunctor.mem_range.mp hx
      change baseChangePointsEquiv (toAlgebraicClosure F) T.R.Tsc.toGrp U
        (w ≫ (CommGroupScheme.groupHom y).hom.hom) ∈ (SubgroupFunctor.range T.j).carrier _
      rw [T.fixedSc, ← baseChangePointsEquiv_comp, Category.assoc, ← Grp.comp_hom_hom, hy'])
  exact ⟨Additive.ofMul f, congrArg Additive.ofMul hf⟩

end Langlands.Stabilization.TwistedElliptic.EndoscopicTorus
