import Langlands.Stabilization.TwistedElliptic.InducedTorusDefect
import Langlands.GroupScheme.CocycleKernelTwist
import Langlands.GroupScheme.CocycleFpqcBaseCover
import Langlands.GroupScheme.FppfAffineModel
import Langlands.GroupScheme.FppfQuotientComparison
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion
import Langlands.GroupScheme.Rational.FppfQuotientSmooth
import Langlands.GroupScheme.Rational.NumberFieldOrthogonalHasseReduction
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.Rational.NumberFieldFiniteGaloisRepresentative
import Langlands.GroupScheme.Rational.NumberFieldHasseKernel
import Langlands.GroupScheme.Rational.QuotientPointCocycle
import Langlands.GroupScheme.Torus.SplittingDescentHelpers
import Langlands.GroupScheme.Torus.WeilRestrictionSemilocalCocycle
import Langlands.GroupScheme.ZExtension

/-! # Lifting the Hasse kernel through a z-extension -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry groupCohomology
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.HasseFinite

open GroupScheme GaloisCocycle

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

section Reflection

/-- Lift the trivializing cochain on an affine refinement. If the kernel has
trivial first cohomology, the trivialization descends back to the given cover. -/
private theorem reflect_trivial {K : Type u} [Field K]
    {H G : GroupScheme (Spec (CommRingCat.of K))} {N : SubgroupFunctor H} {p : H ⟶ G}
    (hp : RelativeRoot.IsFppfQuotient N p)
    (hker : ∀ (W : Over (Spec (CommRingCat.of K))) [IsAffineHom W.hom] [Flat W.hom]
      [Surjective W.hom] (d : Cocycle (GroupScheme.kernel p) W), d.IsTrivial)
    {U : Over (Spec (CommRingCat.of K))} [IsAffineHom U.hom] [Flat U.hom] [Surjective U.hom]
    (ξ : Cocycle H U) (h : (ξ.map p).IsTrivial) : ξ.IsTrivial := by
  obtain ⟨x, hx⟩ := h
  let : IsAffine U.left := isAffine_of_isAffineHom U.hom
  let : Flat p.hom.hom.left := hp.1
  let : Surjective p.hom.hom.left := hp.2.1
  let : LocallyOfFinitePresentation p.hom.hom.left := hp.2.2.1
  obtain ⟨C, t, a, hC, ht, _, hs, he⟩ := FppfAffineModel.exists_affine_refinement
    (pullback.snd p.hom.hom.left x.left)
  let W := Over.mk (t ≫ U.hom)
  let : IsAffineHom W.hom := isAffineHom_of_isAffine (t ≫ U.hom)
  let : Flat W.hom := inferInstanceAs (Flat (t ≫ U.hom))
  let : Surjective W.hom := inferInstanceAs (Surjective (t ≫ U.hom))
  let r : W ⟶ U := Over.homMk t rfl
  let g : W ⟶ H.X := Over.homMk (a ≫ pullback.fst p.hom.hom.left x.left) (by
    rw [Category.assoc, ← Over.w p.hom.hom, pullback.condition_assoc,
      Over.w x, ← Category.assoc, he]
    rfl)
  have hg : g ≫ p.hom.hom = r ≫ x := by
    apply Over.OverMorphism.ext
    change (a ≫ pullback.fst p.hom.hom.left x.left) ≫ p.hom.hom.left = t ≫ x.left
    rw [Category.assoc, pullback.condition, ← Category.assoc, he]
  apply Cocycle.IsTrivial.of_refine_fpqcCover r
  have hc {Z} (u v : Z ⟶ W) : ((ξ.refine r).map p).toFun u v =
      (Cocycle.coboundary (g ≫ p.hom.hom)).toFun u v := by
    rw [hg]
    simpa only [Cocycle.coboundary, Category.assoc] using! hx (u ≫ r) (v ≫ r)
  exact (ξ.refine r).isTrivial_of_kernelTwist p g (fun u v => hc u v) (hker W _)

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} (z : ZExtension G)

private theorem trivial_of_local_weil_iso
    (B : Type u) [CommRing B] [Algebra F B] [Module.Finite F B] [Module.Projective F B]
    {P : GroupScheme (Spec (CommRingCat.of F))} {Q : GroupScheme (Spec (CommRingCat.of K))}
    (e : P ≅ WeilGm.groupScheme (CommRingCat.of F) B)
    (f : (GroupScheme.baseChange (algebraBaseMap F K)).obj P ≅ Q)
    {W : Over (Spec (CommRingCat.of K))} [IsAffineHom W.hom] [Flat W.hom] [Surjective W.hom]
    (d : Cocycle Q W) : d.IsTrivial := by
  let e' : Q ≅ WeilGm.groupScheme (CommRingCat.of K) (K ⊗[F] B) :=
    f.symm ≪≫ (GroupScheme.baseChange (algebraBaseMap F K)).mapIso e ≪≫
      WeilGm.algebraBaseChangeIso (CommRingCat.of F) (CommRingCat.of K) B
  exact Cocycle.isTrivial_of_weilPresentation_of_semilocal
    (A := CommRingCat.of K) (B := CommRingCat.of (K ⊗[F] B)) d e'

private theorem trivial_local_kernel (W : Over (Spec (CommRingCat.of K)))
    [IsAffineHom W.hom] [Flat W.hom] [Surjective W.hom]
    (d : Cocycle (GroupScheme.kernel ((GroupScheme.baseChange (algebraBaseMap F K)).map z.p)) W) :
    d.IsTrivial := by
  let b := algebraBaseMap F K
  have hi : (SubgroupFunctor.range z.i).IsRepresentedBy z.i :=
    ⟨z.isZExtension.closed.mono_overHom, rfl⟩
  have hZ := z.isZExtension.induced
  obtain ⟨E, _, _, hfin, hgal, hsplit, -⟩ := hZ
  obtain ⟨n, M, ⟨e⟩⟩ := inducedTorusWeilDecomposition F E z.Z hsplit z.isZExtension.induced
  exact trivial_of_local_weil_iso (F := F) (K := K) (∀ i, M i)
    (GroupScheme.CommGroupScheme.toGrpIso e)
    ((z.isZExtension.quotient.baseChange b).kernelIso (hi.baseChange b)) d

private theorem reflect_baseChange {L : Type u} [Field L] [Algebra F L]
    (ζ : Cocycle z.H (cover F L))
    (h : ((ζ.map z.p).baseChangePullback (algebraBaseMap F K)).IsTrivial) :
    (ζ.baseChangePullback (algebraBaseMap F K)).IsTrivial := by
  let b := algebraBaseMap F K
  let U := cover F L
  let V := (Over.pullback b).obj U
  let : Flat U.hom := (fieldExtension_fpqc F L).2.1
  let : Surjective U.hom := (fieldExtension_fpqc F L).1
  let : IsAffineHom U.hom := inferInstanceAs (IsAffineHom (Spec.algebraMap F L))
  let : MorphismProperty.IsStableUnderBaseChange (@IsAffineHom : MorphismProperty Scheme.{u}) :=
    isAffineHom_isStableUnderBaseChange
  let : IsAffineHom V.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) U.hom b ‹IsAffineHom U.hom›
  let : Flat V.hom := inferInstanceAs (Flat (pullback.snd U.hom b))
  let : Surjective V.hom := inferInstanceAs (Surjective (pullback.snd U.hom b))
  refine reflect_trivial (U := V) (z.isZExtension.quotient.baseChange b)
    (trivial_local_kernel (K := K) z) (ζ.baseChangePullback b) ?_
  exact Cocycle.IsTrivial.of_toFun_eq (ξ := (ζ.map z.p).baseChangePullback b)
    (fun a c => (ζ.baseChange_map_toFun z.p b V ((Over.mapPullbackAdj b).counit.app U) a c).symm)
    h

private theorem locallyTrivial_lift [NumberField F] {L : Type u} [Field L] [Algebra F L]
    (ζ : Cocycle z.H (cover F L)) (h : (ζ.map z.p).LocallyTrivial) :
    ζ.LocallyTrivial := by
  rintro (v | v)
  · exact reflect_baseChange (K := v.Completion) z ζ (h (.inl v))
  · exact reflect_baseChange (K := Global.FiniteCompletion F v) z ζ (h (.inr v))

end Reflection

section Lifting

variable {F : Type u} [Field F] [NumberField F] {G A : GroupScheme (Spec (CommRingCat.of F))}
  (z : ZExtension G) {m : A ⟶ G} (hm : IsCentralIsogeny m) (r : A ⟶ z.H) (hr : r ≫ z.p = m)

omit [NumberField F] in
include hr in
private theorem kernel_factor :
    ∃ j : GroupScheme.kernel m ⟶ z.Z.toGrp, j ≫ z.i = GroupScheme.kernelι m ≫ r := by
  have hrep : (SubgroupFunctor.range z.i).IsRepresentedBy z.i :=
    ⟨z.isZExtension.closed.mono_overHom, rfl⟩
  have hle : SubgroupFunctor.range (GroupScheme.kernelι m ≫ r) ≤ SubgroupFunctor.range z.i := by
    intro T x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    rw [← z.isZExtension.quotient.2.2.2, mem_range_kernelι_iff, Grp.comp_hom_hom,
      Category.assoc, Category.assoc, ← Grp.comp_hom_hom, hr, ← Category.assoc]
    exact (mem_range_kernelι_iff m _).mp (SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩)
  exact ⟨hrep.liftOfLE _ hle, hrep.liftOfLE_comp _ hle⟩

variable {L : Type u} [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]

include hm hr in
/-- Push the multiplication defect of the central cover into the induced
kernel of the extension and correct the coefficients by a primitive. -/
private theorem lift_split [NumberField L]
    (hs : IsSplitTorus (GaloisPointComparison.baseChanged F L z.Z.toGrp))
    (ξ : Cocycle G (cover F L)) (hξ : ξ.LocallyTrivial) (d : hm.GaloisLift ξ) :
    ∃ ζ : Cocycle z.H (cover F L), ζ.map z.p = ξ := by
  obtain ⟨j, hj⟩ := kernel_factor z r hr
  let R := CommAlgCat.of F L
  let i := affinePointsTarget z.Z.toGrp z.i R
  let p := z.H.affinePointsTarget z.p R
  let t := A.affinePointsTarget r R
  let e : CentralCocycleLift i p (value ξ) :=
    { value := fun σ => t (d.value σ)
      project := fun σ => by
        change (d.value σ ≫ r.hom.hom) ≫ z.p.hom.hom = _
        rw [Category.assoc, ← Grp.comp_hom_hom, hr]
        exact d.project σ
      defect := fun a => d.defect a ≫ j.hom.hom
      defect_spec := fun σ τ => by
        have hji : i (d.defect (σ, τ) ≫ j.hom.hom) =
            t (hm.kernelPointInclusion L (d.defect (σ, τ))) := by
          change (_ ≫ j.hom.hom) ≫ z.i.hom.hom = (_ ≫ (GroupScheme.kernelι m).hom.hom) ≫ r.hom.hom
          rw [Category.assoc, ← Grp.comp_hom_hom, hj, Grp.comp_hom_hom, Category.assoc]
        have ha : t (σ • d.value τ) = σ • t (d.value τ) :=
          Category.assoc (arrow F L σ) (d.value τ) r.hom.hom
        rw [hji, ← map_mul, d.defect_spec, map_mul, ha] }
  have he : IsMulCoboundary₂ e.defect :=
    induced_defect hm j d hξ z.isZExtension.induced hs
  obtain ⟨b, hb, hc⟩ := e.exists_cocycle_lift_of_isMulCoboundary₂
    (fun a b => commute_of_mem_center (z.isZExtension.central _ a) b)
    (fun σ a => Category.assoc (arrow F L σ) a z.i.hom.hom)
    (fun a => QuotientPointCocycle.kernelPoint_comp z.i z.p
      z.isZExtension.quotient.2.2.2.symm a) he
  let ζ := GaloisCocycle.ofValues b hc
  have hv (σ : Gal(L/F)) : value (ζ.map z.p) σ = value ξ σ := by
    change p (value (GaloisCocycle.ofValues b hc) σ) = _
    rw [GaloisCocycle.value_ofValues, hb]
  have ht {Z} (a c : Z ⟶ cover F L) :
      (ζ.map z.p).toFun a c = ξ.toFun a c :=
    GaloisCocycle.toFun_eq_of_value_eq _ _ hv a c
  refine ⟨ζ, ?_⟩
  suffices ∀ (α β : Cocycle G (cover F L)),
      (∀ {Z} (a c : Z ⟶ cover F L), α.toFun a c = β.toFun a c) → α = β from
    this _ _ (fun a c => ht a c)
  intro α β h
  cases α
  cases β
  congr
  funext Z a c
  exact h a c

include hm hr in
private theorem lift_after_refinement (ξ : Cocycle G (cover F L)) (hξ : ξ.LocallyTrivial) :
    ξ.LiftsAfterFiniteGaloisRefinement z.p := by
  obtain ⟨B, _, _, _, _, hs, -⟩ := z.isZExtension.induced
  obtain ⟨K, _, _, _, _, _, _, _, _⟩ := exists_finiteGalois_refinement_with_algebra F B L
  let s := coverMap F L K
  obtain ⟨E, _, _, _, _, _, _, ⟨d⟩⟩ := hm.exists_finiteGalois_refine_galoisLift (ξ.refine s)
  let t := coverMap F K E
  let : NumberField E := NumberField.of_module_finite F E
  have hsK := IsSplitTorus.baseChange_fieldTower F B K z.Z.toGrp hs
  have hsE := IsSplitTorus.baseChange_fieldTower F K E z.Z.toGrp hsK
  obtain ⟨ζ, hζ⟩ := lift_split z hm r hr hsE _ ((hξ.refine s).refine t) d
  apply Cocycle.LiftsAfterFiniteGaloisRefinement.of_refinement (K := K)
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ζ, hζ⟩

include hm hr in
/-- The Hasse kernel of the z-extension maps onto the given Hasse kernel
whenever a central isogeny factors through the extension. -/
theorem surjective_zExtension :
    Function.Surjective (NumberFieldHasseKernel.map (F := F) z.p) := by
  have hG := z.isZExtension.target_reductive
  let := hG.isAffineHom
  let := hG.smooth
  intro a
  obtain ⟨⟨ξ, hξ⟩, rfl⟩ := Quotient.exists_rep a
  obtain ⟨R⟩ := Cocycle.exists_finiteGaloisRepresentative ξ hξ
  obtain ⟨M, _, _, _, _, _, _, ζ, hζ⟩ := lift_after_refinement z hm r hr R.cocycle R.locallyTrivial
  let s := coverMap F R.field M
  have hloc := locallyTrivial_lift z ζ (by rw [hζ]; exact R.locallyTrivial.refine s)
  let t : cover F (AlgebraicClosure F) ⟶ cover F M :=
    (algSpec (CommRingCat.of F)).map
      (CommAlgCat.ofHom (IsAlgClosed.lift : M →ₐ[F] AlgebraicClosure F)).op
  refine ⟨NumberFieldHasseKernel.mk (ζ.refine t) (hloc.refine t), ?_⟩
  have hcmp : ξ.Cohomologous ((ζ.refine t).map z.p) := by
    refine R.cohomologous.trans ((R.cocycle.cohomologous_refine_maps R.refinement (t ≫ s)).trans
      (Cocycle.cohomologous_of_toFun_eq ?_))
    intro Z a b
    change R.cocycle.toFun (a ≫ t ≫ s) (b ≫ t ≫ s) = (ζ.map z.p).toFun (a ≫ t) (b ≫ t)
    rw [hζ]
    simp only [Cocycle.refine_toFun, Category.assoc, s]
  exact Quotient.sound hcmp.symm

end Lifting

end Langlands.Stabilization.TwistedElliptic.HasseFinite
