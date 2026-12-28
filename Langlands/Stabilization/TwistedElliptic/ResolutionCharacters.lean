import Langlands.Stabilization.TwistedElliptic.ResolutionKernel
import Langlands.GroupScheme.SimplyConnected.CoverPreimageCharacterExtension
import Langlands.GroupScheme.Derived.KernelAnnihilation

/-! # Integral character extension from the toral subgroup of a resolution -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution

open GroupScheme

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3000

variable {F : Type u} [Field F] {I G : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} (R : TorusResolution i)

/-- An fpqc cover of the resolved group on which the covering homomorphism
splits pointwise into a toral factor and a factor from the derived cover. -/
structure ProductCover where
  H : GroupScheme (Spec (CommRingCat.of F))
  m : H ⟶ I
  z : H ⟶ R.toralPart.toGrp
  d : H ⟶ R.CI
  mul : ∀ {U : Over (Spec (CommRingCat.of F))} (x : U ⟶ H.X), x ≫ m.hom.hom =
    (x ≫ z.hom.hom ≫ R.toralPartι.hom.hom) * (x ≫ d.hom.hom ≫ R.derivedMap.hom.hom)
  qc : QuasiCompact m.hom.hom.left
  flat : Flat m.hom.hom.left
  surj : Surjective m.hom.hom.left

private theorem eval_trivial {A B : GroupScheme (Spec (CommRingCat.of F))}
    {f : A ⟶ B} {χ : rationalCharacters B} (h : characterRestrict f χ = 0)
    {U : Over (Spec (CommRingCat.of F))} (x : U ⟶ A.X) :
    x ≫ f.hom.hom ≫ χ.toMul.hom.hom = 1 := by
  change x ≫ (characterRestrict f χ).toMul.hom.hom = 1
  rw [h, rationalCharacters.comp_zero]

theorem derivedMap_restrict (χ : rationalCharacters I) : characterRestrict R.derivedMap χ = 0 := by
  rw [derivedMap, characterRestrict_comp, characterRestrict_comp, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply, R.coverI.isDerivedSubgroup.characterRestrict_eq_zero, map_zero]

variable {R}

namespace ProductCover

variable (P : R.ProductCover)

/-- Restriction of a character upstairs depends only on the toral factor. -/
theorem restrict_cover (χ : rationalCharacters I) :
    characterRestrict P.m χ = characterRestrict P.z (characterRestrict R.toralPartι χ) := by
  apply CoverPreimage.rationalCharacters_ext_points
  intro U x
  simp only [characterRestrict_apply, Grp.comp_hom_hom]
  rw [← Category.assoc, P.mul, MonObj.mul_comp]
  simp only [Category.assoc, eval_trivial (R.derivedMap_restrict χ), MonObj.comp_one, mul_one]

include P in
theorem injective : Function.Injective (characterRestrict R.toralPartι) := by
  have := P.qc
  have := P.flat
  have := P.surj
  have : Epi P.m.hom.hom := Over.epi_of_epi_left _
  intro χ ψ h
  apply CoverPreimage.characterRestrict_injective_of_epi P.m
  rw [P.restrict_cover, P.restrict_cover, h]

private theorem eval_derived {χ : rationalCharacters R.toralPart.toGrp}
    (hχ : characterRestrict R.derivedTorus χ = 0) {U : Over (Spec (CommRingCat.of F))}
    (c : U ⟶ R.CI.X) (b : U ⟶ R.toralPart.X)
    (hc : c ≫ R.derivedMap.hom.hom = b ≫ R.toralPartι.hom.hom) :
    b ≫ χ.toMul.hom.hom = 1 := by
  have hm : c ∈ ((SubgroupFunctor.range R.toralPartι).comap R.derivedMap).carrier U := by
    change c ≫ R.derivedMap.hom.hom ∈ (SubgroupFunctor.range R.toralPartι).carrier U
    exact SubgroupFunctor.mem_range.mpr ⟨b,hc.symm⟩
  rw [R.toralPart_comap_derived] at hm
  obtain ⟨s, hs⟩ := SubgroupFunctor.mem_range.mp hm
  have : Mono R.toralPartι.hom.hom := R.toralPartι_closed.mono_overHom
  have he : s ≫ R.derivedTorus.hom.hom = b := by
    apply (cancel_mono R.toralPartι.hom.hom).mp
    rw [Category.assoc, ← Grp.comp_hom_hom, R.derivedTorus_comp, Grp.comp_hom_hom,
      ← Category.assoc, hs, hc]
  rw [← he, Category.assoc, eval_trivial hχ]

/-- On the inverse image of the toral subgroup, evaluating the character on
the toral factor agrees with evaluating it on the product. -/
theorem eval_lift {χ : rationalCharacters R.toralPart.toGrp}
    (hχ : characterRestrict R.derivedTorus χ = 0) {U : Over (Spec (CommRingCat.of F))}
    (x : U ⟶ P.H.X) (y : U ⟶ R.toralPart.X) (h : x ≫ P.m.hom.hom = y ≫ R.toralPartι.hom.hom) :
    x ≫ (characterRestrict P.z χ).toMul.hom.hom = y ≫ χ.toMul.hom.hom := by
  let a := x ≫ P.z.hom.hom
  let c := x ≫ P.d.hom.hom
  rw [P.mul, ← Category.assoc, ← Category.assoc x P.d.hom.hom] at h
  have hc : c ≫ R.derivedMap.hom.hom = (a⁻¹ * y) ≫ R.toralPartι.hom.hom := by
    rw [MonObj.mul_comp, GrpObj.inv_comp, ← h]
    exact (inv_mul_cancel_left _ _).symm
  have ht := eval_derived hχ c _ hc
  rw [MonObj.mul_comp, GrpObj.inv_comp, inv_mul_eq_one] at ht
  rw [characterRestrict_apply, Grp.comp_hom_hom, ← Category.assoc]
  exact ht

/-- Integral descent of a character killing the covering torus. -/
theorem descend {χ : rationalCharacters R.toralPart.toGrp}
    (hχ : characterRestrict R.derivedTorus χ = 0) :
    ∃ ψ : rationalCharacters I, characterRestrict P.m ψ = characterRestrict P.z χ := by
  have := P.qc
  have := P.flat
  have := P.surj
  let ξ := characterRestrict P.z χ
  have hk : GroupScheme.kernelι P.m ≫ ξ.toMul = 0 := by
    apply Grp.hom_ext
    let j := (GroupScheme.kernelι P.m).hom.hom
    change j ≫ ξ.toMul.hom.hom = 1
    have hj : j ≫ P.m.hom.hom = 1 :=
      (mem_range_kernelι_iff P.m j).mp (SubgroupFunctor.mem_range.mpr ⟨𝟙 _, Category.id_comp _⟩)
    exact (P.eval_lift hχ j 1 (hj.trans (MonObj.one_comp _).symm)).trans (MonObj.one_comp _)
  exact ⟨Additive.ofMul (FpqcHomDescent.hom P.m ξ.toMul hk),
    congrArg Additive.ofMul (FpqcHomDescent.fac P.m ξ.toMul hk)⟩

include P in
theorem mem_range_iff (χ : rationalCharacters R.toralPart.toGrp) :
    χ ∈ (characterRestrict R.toralPartι).range ↔ characterRestrict R.derivedTorus χ = 0 := by
  constructor
  · rintro ⟨ψ, rfl⟩
    rw [← AddMonoidHom.comp_apply, ← characterRestrict_comp, R.derivedTorus_comp,
      characterRestrict_comp, AddMonoidHom.comp_apply, R.derivedMap_restrict, map_zero]
  intro hχ
  obtain ⟨ψ,hψ⟩ := P.descend hχ
  refine ⟨ψ,?_⟩
  have := P.qc
  have := P.flat
  have := P.surj
  let j := R.toralPartι.hom.hom
  let q := P.m.hom.hom
  let V := Over.mk (pullback.fst j.left q.left ≫ R.toralPart.X.hom)
  let y : V ⟶ R.toralPart.X := Over.homMk (pullback.fst j.left q.left) rfl
  let x : V ⟶ P.H.X := Over.homMk (pullback.snd j.left q.left) (by
    rw [← Over.w q, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w j]
    rfl)
  have he : x ≫ q = y ≫ j := Over.OverMorphism.ext pullback.condition.symm
  have : Epi y.left := by
    change Epi (pullback.fst j.left q.left)
    infer_instance
  have : Epi y := Over.epi_of_epi_left y
  have ht := P.eval_lift hχ x y he
  rw [← hψ, characterRestrict_apply, Grp.comp_hom_hom, ← Category.assoc, he, Category.assoc] at ht
  exact congrArg Additive.ofMul (Grp.hom_ext _ _ ((cancel_epi y).mp ht))

/-- If the covering torus has no nonzero rational characters, restriction
identifies all rational characters of the two groups. -/
def characterEquiv (h : ∀ ξ : rationalCharacters R.Ssc.toGrp, ξ = 0) :
    rationalCharacters I ≃+ rationalCharacters R.toralPart.toGrp :=
  AddEquiv.ofBijective (characterRestrict R.toralPartι)
    ⟨P.injective, fun χ => (P.mem_range_iff χ).mpr (h _)⟩

end ProductCover

end Langlands.Stabilization.TwistedElliptic.TorusResolution
