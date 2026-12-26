import Langlands.Stabilization.Ordinary.Spectral.VisibleClasses
import Langlands.TraceFormula.Ordinary.DiscreteLinear
import Langlands.TraceFormula.Ordinary.NormalizedSystem

/-! # Finitely supported character values and projected labels -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Geometric Langlands.Stabilization.Spectral

namespace Langlands.TraceFormula.Ordinary

universe w

variable {F : Type} [Field F] [NumberField F]

namespace DiscreteComponent

attribute [local instance] haar measurable borel prob quotientMeasurable

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (D : DiscreteComponent.{w} F G)
  (t : ℝ) (h : D.FiniteProfiles t) (g : D.A.D.normOne)

include h in
theorem finite_character_support :
    {π : D.support t | π.val.character D.dg g.val ≠ 0}.Finite := by
  have hf := D.data.family.finite_visible D.dg g.val (D.data.atRadius t)
    (fun i => (D.data.family.term i).finite_translateSpace _ _ _ (h i) g)
  refine (hf.preimage (f := fun π : D.support t => π.val) Subtype.val_injective.injOn).subset ?_
  exact fun π hp => ⟨π.property.1, hp⟩

variable (L : AdelicLevels F G) (V : Finset (Langlands.Global.FinitePlace F))

include h in
theorem finite_label_support :
    {s : D.data.LabelFibre L V t | D.labelTrace L V s.val g ≠ 0}.Finite := by
  let S := D.data.slices L V t
  let I := {s : D.data.LabelFibre L V t | D.labelTrace L V s.val g ≠ 0}
  have hex (s : I) : ∃ π : D.support t, π.val ∈ S.classes s.val ∧
      π.val.character D.dg g.val ≠ 0 := by
    have hs := (D.data.family.projected_expansion (S.classes s.val) _ _ D.dg g.val D.dq
      D.A.central_kernel D.trivialOn D.right D.A.continuous_onKernel D.automorphic
      (D.data.family.estimated_mono _ _ (D.estimated_of_finiteProfiles t h g)
        (S.subset s.val))).2
    by_contra! hz
    apply s.property
    refine hs.unique ?_
    convert hasSum_zero (α := ℂ) using 1
    funext π
    have hp : π.val ∈ D.support t :=
      ⟨⟨S.subset s.val π.property.1.1, π.property.1.2⟩, π.property.2⟩
    rw [hz ⟨π.val, hp⟩ π.property.1.1, mul_zero]
  choose p hp hn using hex
  have hi : Function.Injective p := by
    intro a b hab
    apply Subtype.ext
    exact S.unique (show (p b).val ∈ S.classes a.val by rw [← hab]; exact hp a) (hp b)
  let := (D.finite_character_support t h g).to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_injective
    (fun s : I => (⟨p s, hn s⟩ : {π : D.support t | π.val.character D.dg g.val ≠ 0}))
    (by
      intro a b he
      exact hi (congrArg Subtype.val he)))

end DiscreteComponent

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  componentAffineHom componentFintype DiscreteComponent.haar

namespace DiscreteSystem.Level

variable {G : GlobalKGroup F} {D : DiscreteSystem.{w} G} (L : D.Level) (t : ℝ)
  (h : ∀ i, (D.component i).FiniteProfiles t)

include h in
theorem finite_values (f : L.Tests) :
    (Function.support fun π : D.Support t => L.value (D.tag π) f).Finite := by
  have hf := Set.finite_iUnion fun i =>
    ((D.component i).finite_character_support t (h i) ((L.test i).lift (f i))).image
      (fun π => (⟨i, π⟩ : D.Support t))
  exact hf.subset fun π hπ => Set.mem_iUnion.mpr ⟨π.1, π.2, hπ, rfl⟩

/-- The unweighted character values on the support of the discrete coefficients. -/
def characterTransform : L.Tests →ₗ[ℂ] (D.Support t →₀ ℂ) where
  toFun f := Finsupp.ofSupportFinite _ (L.finite_values t h f)
  map_add' f g := by
    ext π
    exact L.value_add π (D.estimated_of_finiteProfiles t h L f)
      (D.estimated_of_finiteProfiles t h L g)
  map_smul' c f := by
    ext π
    exact L.value_smul π c (D.estimated_of_finiteProfiles t h L f)

@[simp] theorem characterTransform_apply (f : L.Tests) (π : D.Support t) :
    L.characterTransform t h f π = L.value (D.tag π) f := rfl

theorem characterTransform_lift (f : L.Tests) (g : D.Lifts)
    (hl : ∀ i, (D.component i).A.project (g i) = ((L.test i).adelic (f i)).val)
    (π : D.Support t) :
    L.characterTransform t h f π = π.2.val.character (D.component π.1).dg (g π.1).val :=
  ((D.component π.1).character_eq (L.test π.1) (f π.1) π.2.val π.2.property.2
    (g π.1) ((hl π.1).trans ((L.test π.1).adelic_apply _))).1

theorem characterTransform_compare (L' : D.Level) {f : L.Tests} {g : L'.Tests}
    (he : ∀ i, ((L.test i).adelic (f i)).val = ((L'.test i).adelic (g i)).val) :
    L.characterTransform t h f = L'.characterTransform t h g := by
  ext π
  exact L.characterTransform_lift t h f (fun i => (L'.test i).lift (g i))
    (fun i => ((L'.test i).project_lift (g i)).trans (he i).symm) π

theorem label_of_mem_support (f : L.Tests) (π : D.Support t)
    (hp : π ∈ (L.characterTransform t h f).support) :
    ∃! s : L.ComponentLabels t π.1, π.2.val ∈
      (D.component π.1).data.labelled (L.levels π.1) L.finite s.val :=
  L.label_of_value_ne_zero t π f (Finsupp.mem_support_iff.mp hp)

theorem sum_characterTransform (f : L.Tests) :
    discreteAt D L t f = ∑ π ∈ (L.characterTransform t h f).support,
      aDisc D (D.tag π) * L.characterTransform t h f π := by
  refine (discreteAt_expansion D L t f (D.estimated_of_finiteProfiles t h L f)).unique ?_
  refine hasSum_sum_of_ne_finset_zero fun π hp => ?_
  rw [show L.value (D.tag π) f = 0 from Finsupp.notMem_support_iff.mp hp, mul_zero]

include h in
theorem finite_label_values (f : L.Tests) :
    (Function.support fun s : L.Labels t => L.labelValue t s f).Finite := by
  have hf := Set.finite_iUnion fun i =>
    ((D.component i).finite_label_support t (h i) ((L.test i).lift (f i))
      (L.levels i) L.finite).image (fun s => (⟨i, s⟩ : L.Labels t))
  exact hf.subset fun s hs => Set.mem_iUnion.mpr ⟨s.1, s.2, hs, rfl⟩

theorem sum_label_values (f : L.Tests) :
    discreteAt D L t f = ∑ s ∈ (L.finite_label_values t h f).toFinset, L.labelValue t s f := by
  refine (discreteAt_labels D L t f (D.estimated_of_finiteProfiles t h L f)).unique ?_
  refine hasSum_sum_of_ne_finset_zero fun s hs => ?_
  exact by_contra fun hn => hs ((L.finite_label_values t h f).mem_toFinset.mpr hn)

end DiscreteSystem.Level
end Langlands.TraceFormula.Ordinary
