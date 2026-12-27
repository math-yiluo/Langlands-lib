import Langlands.Stabilization.TwistedElliptic.GeometricAdelePicard
import Langlands.Stabilization.TwistedElliptic.GeomAdelicTorsor
import Langlands.GroupScheme.Torus.SplittingDescentHelpers
import Langlands.GroupScheme.Torus.RelativeCentralizerReductiveProof
import Langlands.GroupScheme.Torus.PicardTrivialFppfCocycle
import Langlands.GroupScheme.PointCentralizer
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.SubgroupFunctor.FppfProductLaws
import Langlands.GroupScheme.Rational.SplitSolvablePicardSection

/-! # Representatives of torus cosets over the geometric adeles -/

noncomputable section

open CategoryTheory CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

namespace GeomAdelicCoset

/-- Correct a local representative by a point of its subgroup. -/
private theorem correct {S : Scheme.{u}} {A H : GroupScheme S} {a : A ⟶ H}
    [Mono a.hom.hom] {U : Over S} [EffectiveEpi U.hom]
    (hv : ∀ ξ : Cocycle A U, ξ.IsTrivial) (x : U ⟶ H.X)
    (hx : ∀ {Z : Over S} (r s : Z ⟶ U),
      (r ≫ x) * (s ≫ x)⁻¹ ∈ (SubgroupFunctor.range a).carrier Z) :
    ∃ y : Over.mk (𝟙 S) ⟶ H.X,
      (toUnit U ≫ y) * x⁻¹ ∈ (SubgroupFunctor.range a).carrier U := by
  have hm : ∀ {Z : Over S} (r s : Z ⟶ U),
      ∃ t : Z ⟶ A.X, t ≫ a.hom.hom = (Cocycle.coboundary x).toFun r s :=
    fun r s => SubgroupFunctor.mem_range.mp (hx r s)
  obtain ⟨f, hf⟩ := hv ((Cocycle.coboundary x).lift a hm)
  let d := f ≫ a.hom.hom
  obtain ⟨u, hu, hus⟩ := exists_section_of_forall_eq (d⁻¹ * x) fun {Z} r s => by
    have h := Cocycle.lift_toFun _ _ hm r s
    rw [hf r s, MonObj.mul_comp, GrpObj.inv_comp] at h
    change ((r ≫ f) ≫ a.hom.hom) * ((s ≫ f) ≫ a.hom.hom)⁻¹ = (r ≫ x) * (s ≫ x)⁻¹ at h
    simp only [MonObj.comp_mul, GrpObj.comp_inv, d, ← Category.assoc]
    calc
      _ = ((r ≫ f) ≫ a.hom.hom)⁻¹ * ((r ≫ x) * (s ≫ x)⁻¹) * (s ≫ x) := by group
      _ = _ := by rw [← h]; group
  let y : Over.mk (𝟙 S) ⟶ H.X := Over.homMk u hus
  have hy : toUnit U ≫ y = d⁻¹ * x := Over.OverMorphism.ext hu
  refine ⟨y, SubgroupFunctor.mem_range.mpr ⟨f⁻¹, ?_⟩⟩
  rw [hy, mul_inv_cancel_right, GrpObj.inv_comp]

variable {F : Type u} [Field F] [NumberField F]
  {A H : GroupScheme (Spec (CommRingCat.of F))} {a : A ⟶ H}

private theorem vanish (hA : IsTorus A) (V : Over (geomAdelicSpec F).left)
    [hf : Flat V.hom] [hsu : Surjective V.hom] [hl : LocallyOfFinitePresentation V.hom]
    (ξ : Cocycle ((GroupScheme.baseChange (geomAdelicSpec F).hom).obj A) V) : ξ.IsTrivial := by
  have hs : IsSplitTorus ((GroupScheme.baseChange (geomAdelicSpec F).hom).obj A) :=
    IsSplitTorus.baseChange_fieldTower F (AlgebraicClosure F) (GeomAdeles F) A
      (hA.baseChange (K := AlgebraicClosure F)).isRelativeTorus.isSplitTorus_of_isAlgClosed
  obtain ⟨I, _, ⟨e⟩⟩ := hs
  have : Subsingleton (CommRing.Pic (GeomAdeles F)) := GeomAdeles.pic F
  apply Cocycle.IsTrivial.of_map_retract e.hom e.inv e.hom_inv_id
  exact @Cocycle.isTrivial_split_fppf_of_pic_trivial (CommRingCat.of (GeomAdeles F))
    V hf hsu hl I _ this (ξ.map e.hom)

set_option maxHeartbeats 800000 in
/-- A coset under a closed torus has a global representative over the geometric adeles. -/
theorem nonempty_of_isTorus (hA : IsTorus A) (ha : IsClosedSubgroup a)
    (c : GeomAdelicCoset a) : (c.sections (geomAdelicSpec F) (𝟙 _)).Nonempty := by
  obtain ⟨U, p, hp, hs, hl, x, hx⟩ := c.localSection
  let b := (geomAdelicSpec F).hom
  let V : Over (geomAdelicSpec F).left := Over.mk p.left
  have : Flat V.hom := hp
  have : Surjective V.hom := hs
  have : LocallyOfFinitePresentation V.hom := hl
  let r : (Over.map b).obj V ⟶ U := Over.homMk (𝟙 U.left)
    ((Category.id_comp U.hom).trans (Over.w p).symm)
  let q : (Over.map b).obj V ⟶ geomAdelicSpec F := Over.homMk V.hom rfl
  have hr : r ≫ p = q := Over.OverMorphism.ext (Category.id_comp _)
  have hxr := c.pull p r x hx
  rw [hr] at hxr
  let j := (GroupScheme.baseChange b).map a
  have : Mono a.hom.hom := ha.mono_overHom
  have : Mono j.hom.hom := by
    change Mono ((Over.pullback b).map a.hom.hom)
    infer_instance
  let g := (baseChangePointsEquiv b H V).symm (r ≫ x)
  have hg : ∀ {Z : Over (geomAdelicSpec F).left} (v w : Z ⟶ V),
      (v ≫ g) * (w ≫ g)⁻¹ ∈ (SubgroupFunctor.range j).carrier Z := by
    intro Z v w
    rw [show SubgroupFunctor.range j = (SubgroupFunctor.range a).baseChange b from
      SubgroupFunctor.range_baseChangeHom b a, SubgroupFunctor.mem_baseChange, map_mul, map_inv,
      baseChangePointsEquiv_naturality, baseChangePointsEquiv_naturality]
    simp only [g, MulEquiv.apply_symm_apply]
    have hq : (Over.map b).map v ≫ q = (Over.map b).map w ≫ q :=
      Over.OverMorphism.ext ((Over.w v).trans (Over.w w).symm)
    have hv := c.pull q ((Over.map b).map v) _ hxr
    rw [hq] at hv
    exact (c.coset _ _ _ (c.pull q ((Over.map b).map w) _ hxr)).mp hv
  obtain ⟨y, hy⟩ := correct (vanish hA V) g hg
  let z := baseChangeBasePointsEquiv b H y
  refine ⟨z, c.descend (𝟙 _) q z hp hs hl ?_⟩
  rw [Category.comp_id]
  apply (c.coset _ _ _ hxr).mpr
  rw [show SubgroupFunctor.range j = (SubgroupFunctor.range a).baseChange b from
    SubgroupFunctor.range_baseChangeHom b a, SubgroupFunctor.mem_baseChange, map_mul, map_inv] at hy
  have he := baseChangePointsEquiv_toUnit_comp_symm H b z V
  simp only [z, MulEquiv.symm_apply_apply] at he
  rw [he] at hy
  simpa only [g, MulEquiv.apply_symm_apply] using hy

end GeomAdelicCoset

end Langlands.Stabilization.TwistedElliptic
