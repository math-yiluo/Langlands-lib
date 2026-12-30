import Langlands.TraceFormula.Ordinary.AdaptedSectionBasis
import Langlands.TraceFormula.Ordinary.CommonSectionRange
import Langlands.TraceFormula.Ordinary.NormOneAdjoint

/-! # Finite test blocks from estimates in a common compact picture -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 4500000

open MeasureTheory Filter
open scoped Classical InnerProductSpace Topology

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level.SectionFamily

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner

universe v w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {N M K : S.Levi} {A : SectionFamily.{v,w} C N}

namespace CommonPicture

variable {h : M ≤ N} {π : (C.component M).unrestricted t}
  (X : A.CommonPicture h π) (U : A.CompactModel M h)
  (hp : (C.component M).FiniteProfiles t) (g : (B.group N).A.D.normOne)

/-- A single reference subspace accounting for both sides of the action. -/
def twoSided : Submodule ℂ (A.model M h π X.base).E :=
  X.commonRange g ⊔ X.commonRange ((B.group N).A.D.adjointTest (C.component N).data.induction.hG g)

include U in
theorem range_le_sections : X.commonRange g ≤ (A.model M h π X.base).sections := by
  apply iSup_le
  intro η
  rintro _ ⟨_, ⟨y,rfl⟩, rfl⟩
  obtain ⟨u,hu,_⟩ := X.transfer η ⟨_, U.smooth π η g y⟩
  exact hu ▸ u.property

include U in
theorem twoSided_le_sections : X.twoSided g ≤ (A.model M h π X.base).sections :=
  sup_le (X.range_le_sections U g) (X.range_le_sections U _)

include U hp in
theorem finite_twoSided : FiniteDimensional ℂ (X.twoSided g) := by
  have := X.finite_commonRange U hp g
  have := X.finite_commonRange U hp ((B.group N).A.D.adjointTest (C.component N).data.induction.hG g)
  unfold twoSided
  infer_instance

theorem mem_twoSided (η : L.RelativeTwists h) (x : (A.model M h π η).E) :
    X.identify η (((A.family M h).op π η).action g x) ∈ X.twoSided g :=
  (le_sup_left : X.commonRange g ≤ X.twoSided g) (X.mem_commonRange g η x)

theorem adjoint_mem_twoSided (η : L.RelativeTwists h) (x : (A.model M h π η).E) :
    X.identify η ((((A.family M h).op π η).action g).adjoint x) ∈ X.twoSided g := by
  rw [← A.adjoint_action h π η g]
  exact (le_sup_right : X.commonRange _ ≤ X.twoSided g) (X.mem_commonRange _ η x)

end CommonPicture

variable (W : A.LocalWeights) (D : OutsideData C) (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M)

/-- Estimates only on sections at a single twist. The vectors in other
fibres are defined by the isometric identifications. -/
structure PictureBounds where
  picture : A.CommonPicture (i.trans k) ⟨σ.val.val, σ.val.property.1⟩
  separable : TopologicalSpace.SeparableSpace (A.selected M (i.trans k) σ.val picture.base).E
  action : ∀ g (x y : (A.selected M (i.trans k) σ.val picture.base).sections),
    Measurable (fun η => ⟪(picture.identify η).symm x.val,
      (A.selected M (i.trans k) σ.val η).ρ g ((picture.identify η).symm y.val)⟫_ℂ)
  entries : ∀ (x y : (A.selected M (i.trans k) σ.val picture.base).sections),
    ControlledScalar (D.parameter (i.trans k)) (fun η => ⟪(picture.identify η).symm x.val,
      W M (i.trans k) i k σ η ((picture.identify η).symm y.val)⟫_ℂ)

namespace PictureBounds

variable {W D i k σ} (Q : PictureBounds W D i k σ)

theorem measurable_action (g) (x y : (A.selected M (i.trans k) σ.val Q.picture.base).E) :
    Measurable (fun η => ⟪(Q.picture.identify η).symm x,
      (A.selected M (i.trans k) σ.val η).ρ g ((Q.picture.identify η).symm y)⟫_ℂ) := by
  let R := A.selected M (i.trans k) σ.val Q.picture.base
  obtain ⟨a,ha,la⟩ := mem_closure_iff_seq_limit.mp (R.dense x)
  obtain ⟨b,hb,lb⟩ := mem_closure_iff_seq_limit.mp (R.dense y)
  refine measurable_of_tendsto_metrizable (fun n => Q.action g ⟨a n,ha n⟩ ⟨b n,hb n⟩)
    (tendsto_pi_nhds.mpr fun η => ?_)
  let e := (Q.picture.identify η).symm
  let r := (A.selected M (i.trans k) σ.val η).isometry g
  exact ((e.continuous.tendsto x).comp la).inner
    ((r.continuous.tendsto (e y)).comp ((e.continuous.tendsto y).comp lb))

/-- The block can depend on the test, while the picture estimates do not. -/
def testBlock (U : A.CompactModel M (i.trans k)) (hp : (C.component M).FiniteProfiles t)
    (f : L.Tests N) : TestBlock W D f i k σ := by
  let g := (L.atLevi N).lift f
  have := Q.separable
  have := Q.picture.finite_twoSided U hp g
  let b := Classical.choice (BlockWeight.AdaptedBasis.exists_basis (Q.picture.twoSided g))
  refine { Index := b.Index
           countable := b.countable
           basis := fun η => b.pull (Q.picture.identify η)
           block := b.block
           action := fun z a c => Q.measurable_action z (b.basis a) (b.basis c)
           left := fun η => b.left (Q.picture.identify η) _ (Q.picture.mem_twoSided g η)
           right := fun η => b.right (Q.picture.identify η) _ (Q.picture.adjoint_mem_twoSided g η)
           entries := fun a ha c hc => ?_ }
  exact Q.entries ⟨_, Q.picture.twoSided_le_sections U g (b.mem a ha)⟩
    ⟨_, Q.picture.twoSided_le_sections U g (b.mem c hc)⟩

/-- Assemble the blocks for all the spherical terms of the split formula. -/
def testBlocks (bounds : ∀ M K (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M),
    PictureBounds W D i k σ) (U : ∀ M h, A.CompactModel M h)
    (hp : ∀ M, (C.component M).FiniteProfiles t) (f : L.Tests N) : TestBlocks W D f :=
  fun M K i k σ => (bounds M K i k σ).testBlock (U M _) (hp M) f

end PictureBounds
end Langlands.TraceFormula.Ordinary.LeviInputs.Level.SectionFamily
