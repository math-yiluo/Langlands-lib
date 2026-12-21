import Langlands.TraceFormula.Ordinary.Archimedean
import Langlands.Representation.RealReductive.KFiniteDistributionAlgebra

/-! # Compact types, ordinary manifold tests and the archimedean Hecke inclusion -/

noncomputable section

open TopologicalSpace Function Langlands.RealReductive Langlands.Analysis
open scoped Manifold

set_option autoImplicit false

namespace Langlands.TraceFormula.Ordinary

universe u v w t

/-- A finite-dimensional bound on the columns gives one on the rows by duality. -/
theorem Arch.finiteRows {X : Type u} {Y : Type v} (F : X → Y → ℂ)
    (E : Submodule ℂ (Y → ℂ)) (hE : E.FG) (hF : ∀ x, F x ∈ E) :
    ∃ W : Submodule ℂ (X → ℂ), W.FG ∧ ∀ y, (fun x => F x y) ∈ W := by
  let : FiniteDimensional ℂ E := Module.Finite.iff_fg.mpr hE
  let T : Module.Dual ℂ E →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun l x => l ⟨F x, hF x⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨T.range, Submodule.fg_range T, fun y => ⟨(LinearMap.proj y).comp E.subtype, rfl⟩⟩

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) (Z : Subgroup G) (ζ : Z →* Circle)

/-- The compact slices have bounded type precisely for a finite two-sided translation span. -/
theorem archTypes_iff (f : G → ℂ) :
    (∃ E, f ∈ archTypes R E) ↔ ∃ W : Submodule ℂ (G → ℂ), W.FG ∧
      ∀ p : R.maximalCompact × R.maximalCompact, (fun x => f ((p.1 : G) * x * (p.2 : G))) ∈ W := by
  let F (x : G) (p : R.maximalCompact × R.maximalCompact) := f ((p.1 : G) * x * (p.2 : G))
  constructor
  · rintro ⟨E, hE⟩
    exact Arch.finiteRows F E.val E.property hE
  · rintro ⟨W, hW, h⟩
    obtain ⟨E, he, he'⟩ := Arch.finiteRows (flip F) W hW h
    exact ⟨⟨E, he⟩, he'⟩

theorem mem_archHecke_iff (f : G → ℂ) :
    f ∈ (archHecke R Z ζ).carrier ↔ f ∈ (archCompact R Z ζ).carrier ∧
      ∃ W : Submodule ℂ (G → ℂ), W.FG ∧
        ∀ p : R.maximalCompact × R.maximalCompact, (fun x => f ((p.1 : G) * x * (p.2 : G))) ∈ W :=
  and_congr_right fun _ => archTypes_iff R f

omit [IsTopologicalGroup G] in
/-- The compact support condition reduces to the ordinary one at trivial center. -/
theorem compactModulo_bot_iff [T2Space G] (f : G → ℂ) :
    CompactModulo ⊥ f ↔ HasCompactSupport f := by
  constructor
  · rintro ⟨C, hC, hf⟩
    let e : G ⧸ (⊥ : Subgroup G) ≃* G := QuotientGroup.quotientBot
    have he : Continuous e := (QuotientGroup.isQuotientMap_mk ⊥).continuous_iff.mpr
      (continuous_id : Continuous (id : G → G))
    exact (hC.image he).of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (fun x hx => ⟨QuotientGroup.mk x, hf x hx, rfl⟩) (hC.image he).isClosed)
  · intro hf
    exact ⟨QuotientGroup.mk '' tsupport f, hf.image QuotientGroup.continuous_mk,
      fun x hx => ⟨x, subset_tsupport f hx, rfl⟩⟩

theorem archCompact_bot : (archCompact R ⊥ 1).carrier = R.smoothTestFunctions := by
  let : T2Space G := R.t2Space
  ext f
  constructor
  · intro h
    exact ⟨h.1, (compactModulo_bot_iff f).mp h.2.2⟩
  · intro h
    refine ⟨h.1, ?_, (compactModulo_bot_iff f).mpr h.2⟩
    intro z x
    simp [show z.val = 1 from z.property]

theorem archHecke_bot : (archHecke R ⊥ 1).carrier = R.biKFiniteTestFunctions := by
  ext f
  rw [mem_archHecke_iff, archCompact_bot]
  rfl

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace

/-- Trivial central subgroup, with no compact type condition. -/
def archManifoldEquiv : (archCompact R ⊥ 1).Tests ≃ₗ[ℂ] ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G :=
  LinearEquiv.ofEq _ _ (archCompact_bot R)

@[simp] theorem archManifoldEquiv_apply (f : (archCompact R ⊥ 1).Tests) (x : G) :
    (archManifoldEquiv R f).val x = f x := rfl

/-- Trivial central subgroup, with both compact finiteness conditions. -/
def archBiKFiniteEquiv : (archHecke R ⊥ 1).Tests ≃ₗ[ℂ] R.biKFiniteTestFunctions :=
  LinearEquiv.ofEq _ _ (archHecke_bot R)

@[simp] theorem archBiKFiniteEquiv_apply (f : (archHecke R ⊥ 1).Tests) (x : G) :
    (archBiKFiniteEquiv R f).val x = f x := rfl

/-- Forget the compact type constraint. -/
def archHeckeInclusion : (archHecke R Z ζ).Tests →L[ℂ] (archCompact R Z ζ).Tests := by
  let j : (archHecke R Z ζ).Tests →ₗ[ℂ] (archCompact R Z ζ).Tests :=
    Submodule.inclusion (show archHeckeFunctions R Z ζ ≤ archCompactFunctions R Z ζ from
      fun _ h => h.1)
  refine ⟨j, ((archHecke R Z ζ).continuous_iff j).mpr ?_⟩
  refine iSup_le fun C => iSup_le fun E => ?_
  refine coinduced_le_iff_le_induced.mpr ?_
  erw [induced_compose]
  let M := archHeckeFunctions R Z ζ ⊓ (supportedOver Z C ⊓ archTypes R E)
  let N := archCompactFunctions R Z ζ ⊓ supportedOver Z C
  have h : M ≤ N := fun _ hf => ⟨hf.1.1, hf.2.1⟩
  let i : N →ₗ[ℂ] archCompactFunctions R Z ζ := Submodule.inclusion inf_le_left
  have hi : coinduced i (Arch.pieceTopology R N fun _ hf => hf.1.1) ≤
      (archCompact R Z ζ).topology :=
    le_trans (le_iSup_of_le C le_rfl) (archCompact R Z ζ).final_le
  have h' := induced_mono (g := Submodule.inclusion h) (coinduced_le_iff_le_induced.mp hi)
  erw [Arch.pieceTopology, induced_compose, induced_compose] at h'
  exact h'

@[simp] theorem archHeckeInclusion_apply (f : (archHecke R Z ζ).Tests) (x : G) :
    archHeckeInclusion R Z ζ f x = f x := rfl

theorem archHeckeInclusion_injective : Injective (archHeckeInclusion R Z ζ) := by
  intro f g h
  exact TestModel.ext fun x => congrArg (fun k : (archCompact R Z ζ).Tests => k x) h

/-- Approximate compact tests by compact tests finite under the two compact actions. -/
def ArchHeckeDensityStatement : Prop :=
  ∀ {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) (Z : Subgroup G) (ζ : Z →* Circle),
    Z ≤ Subgroup.center G → IsClosed (Z : Set G) → Continuous ζ →
    DenseRange (archHeckeInclusion R Z ζ)

/-- Combine compact approximation with compact type approximation. -/
theorem archHecke_dense_of (hc : ArchCompactDensityStatement.{u,v,w,t})
    (hk : ArchHeckeDensityStatement.{u,v}) (hz : Z ≤ Subgroup.center G) (hζ : Continuous ζ)
    {B : Type w} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [TopologicalSpace B] [IsModuleTopology ℝ B]
    {Q : Type t} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (π : G →* Q) {S : RealReductiveGroup B Q} (d : S.IwasawaCoordinates)
    (hp : Continuous π) (ho : IsOpenMap π) (hs : Surjective π) (he : π.ker = Z) :
    (archHecke R Z ζ).DenseInclusion (archSchwartz R Z ζ π d) := by
  let : T2Space Q := S.t2Space
  have hcl : IsClosed (Z : Set G) := he ▸ (isClosed_singleton (x := (1 : Q))).preimage hp
  obtain ⟨L, hL, hinj, hd⟩ := hc R Z ζ hz hζ π d hp ho hs he
  exact ⟨L.comp (archHeckeInclusion R Z ζ), fun f x => hL (archHeckeInclusion R Z ζ f) x,
    hinj.comp (archHeckeInclusion_injective R Z ζ), hd.comp (hk R Z ζ hz hcl hζ) L.continuous⟩

end Langlands.TraceFormula.Ordinary
