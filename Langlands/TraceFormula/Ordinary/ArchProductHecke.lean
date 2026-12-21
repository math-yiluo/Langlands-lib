import Langlands.TraceFormula.Ordinary.ArchProduct
import Langlands.TraceFormula.Ordinary.ArchHecke
import Mathlib.RingTheory.Finiteness.Bilinear

/-! # Two archimedean factors with finite compact types -/

noncomputable section

open Function Langlands.RealReductive TopologicalSpace
open scoped ComplexConjugate

set_option autoImplicit false

namespace Langlands.TraceFormula.Ordinary

universe u v w t

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)
  {B : Type w} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace B] [IsModuleTopology ℝ B]
  {H : Type t} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (T : RealReductiveGroup B H)
  (Z : Subgroup G) (ζ : Z →* Circle) (Y : Subgroup H) (η : Y →* Circle)

namespace ArchProduct

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : ChartedSpace T.lieAlgebra H := T.expChartedSpace

abbrev Pair := R.maximalCompact × R.maximalCompact
abbrev Types := {E : Submodule ℂ (Pair R × Pair T → ℂ) // E.FG}

/-- Compact types for the two pairs of compact actions. -/
def types (E : Types R T) : Submodule ℂ (G × H → ℂ) where
  carrier := {f | ∀ x : G × H, (fun p : Pair R × Pair T =>
    f ((p.1.1 : G) * x.1 * (p.1.2 : G), (p.2.1 : H) * x.2 * (p.2.2 : H))) ∈ E.val}
  zero_mem' _ := zero_mem _
  add_mem' hf hg x := E.val.add_mem (hf x) (hg x)
  smul_mem' c _ hf x := E.val.smul_mem c (hf x)

abbrev Supports := Compacts ((G ⧸ Z) × (H ⧸ Y))

def supported (C : Supports Z Y) : Submodule ℂ (G × H → ℂ) where
  carrier := {f | ∀ x, (QuotientGroup.mk x.1, QuotientGroup.mk x.2) ∉ C → f x = 0}
  zero_mem' _ _ := rfl
  add_mem' hf hg x hx := by simp only [Pi.add_apply, hf x hx, hg x hx, add_zero]
  smul_mem' c f hf x hx := by simp only [Pi.smul_apply, hf x hx, smul_zero]

def heckeFunctions : Submodule ℂ (G × H → ℂ) where
  carrier := {f | f ∈ smooth R T ∧ f ∈ equivariantSpace (Z.prod Y) (prodCharacter ζ η) ∧
    (∃ C, f ∈ supported Z Y C) ∧ ∃ E, f ∈ types R T E}
  zero_mem' := ⟨zero_mem _, zero_mem _, ⟨⟨∅, isCompact_empty⟩, zero_mem _⟩,
    ⟨⊥, Submodule.fg_bot⟩, zero_mem _⟩
  add_mem' {f g} hf hg := by
    obtain ⟨hf, ef, ⟨C, hC⟩, E, hE⟩ := hf
    obtain ⟨hg, eg, ⟨D, hD⟩, F, hF⟩ := hg
    refine ⟨add_mem hf hg, add_mem ef eg, ⟨C ⊔ D, ?_⟩,
      ⟨E.val ⊔ F.val, E.property.sup F.property⟩, fun x => Submodule.add_mem_sup (hE x) (hF x)⟩
    intro x hx
    rw [Pi.add_apply, hC x (fun h => hx (Or.inl h)), hD x (fun h => hx (Or.inr h)), add_zero]
  smul_mem' c f hf := by
    obtain ⟨hf, ef, ⟨C, hC⟩, E, hE⟩ := hf
    exact ⟨Submodule.smul_mem _ c hf, Submodule.smul_mem _ c ef,
      ⟨C, Submodule.smul_mem _ c hC⟩, E, Submodule.smul_mem _ c hE⟩

def derivative (p : Arch.Words R) (q : Arch.Words T) (f : smooth R T) : C(G × H, ℂ) :=
  ⟨(mixed R T p q f).val, ((mem_smooth R T).mp (mixed R T p q f).property).continuous⟩

@[instance_reducible] def smoothTopology : TopologicalSpace (smooth R T) :=
  ⨅ (p : Arch.Words R) (q : Arch.Words T), induced (derivative R T p q) inferInstance

@[instance_reducible] def pieceTopology (M : Submodule ℂ (G × H → ℂ)) (h : M ≤ smooth R T) :
    TopologicalSpace M :=
  induced (Submodule.inclusion h) (smoothTopology R T)

private def multiply {X L : Type*} : (X → ℂ) →ₗ[ℂ] (L → ℂ) →ₗ[ℂ] (X × L → ℂ) where
  toFun f := {
    toFun := fun g x => f x.1 * g x.2
    map_add' := fun _ _ => funext fun _ => mul_add _ _ _
    map_smul' := fun _ _ => funext fun _ => mul_left_comm _ _ _ }
  map_add' _ _ := LinearMap.ext fun _ => funext fun _ => add_mul _ _ _
  map_smul' _ _ := LinearMap.ext fun _ => funext fun _ => mul_assoc _ _ _

theorem tensor_mem_hecke {f : G → ℂ} {g : H → ℂ}
    (hf : f ∈ (archHecke R Z ζ).carrier) (hg : g ∈ (archHecke T Y η).carrier) :
    (fun x : G × H => f x.1 * g x.2) ∈ heckeFunctions R T Z ζ Y η := by
  obtain ⟨⟨hf, ef, C, hC, cf⟩, E, hE⟩ := hf
  obtain ⟨⟨hg, eg, D, hD, dg⟩, F, hF⟩ := hg
  refine ⟨(tensor R T ⟨f, hf⟩ ⟨g, hg⟩).property, IsEquivariant.tensor ef eg,
    ⟨⟨C ×ˢ D, hC.prod hD⟩, ?_⟩,
    ⟨Submodule.map₂ multiply E.val F.val, E.property.map₂ multiply F.property⟩, ?_⟩
  · intro x hx
    by_contra h
    exact hx ⟨cf x.1 (left_ne_zero_of_mul h), dg x.2 (right_ne_zero_of_mul h)⟩
  · intro x
    exact Submodule.apply_mem_map₂ multiply (hE x.1) (hF x.2)

end ArchProduct

open ArchProduct

/-- Inductive limit over compact support bounds in both quotients and joint compact types. -/
def archHeckeProduct : TestModel (G × H) where
  carrier := heckeFunctions R T Z ζ Y η
  finalTopology := ⨆ (C : Supports Z Y) (E : Types R T),
    coinduced (Submodule.inclusion (inf_le_left (a := heckeFunctions R T Z ζ Y η)
      (b := supported Z Y C ⊓ types R T E))) (pieceTopology R T _ fun _ hf => hf.1.1)

theorem conjugate_mem_archHecke {f : G → ℂ} (hf : f ∈ (archHecke R Z ζ).carrier) :
    (fun x => conj (f x)) ∈ (archHecke R Z ζ⁻¹).carrier := by
  obtain ⟨⟨hf, ef, C, hC, cf⟩, E, hE⟩ := hf
  let j := (starLinearEquiv ℂ (A := Pair R → ℂ)).toLinearMap
  refine ⟨⟨(Arch.conjugate R ⟨f, hf⟩).property, IsEquivariant.conj ef, C, hC,
    fun x hx => cf x (fun h => hx (by simp [h]))⟩, ⟨E.val.map j, E.property.map j⟩, ?_⟩
  intro x
  exact ⟨_, hE x, rfl⟩

def archHeckeTensor (f : (archHecke R Z ζ).Tests) (g : (archHecke T Y η).Tests) :
    (archHeckeProduct R T Z ζ Y η).Tests :=
  TestModel.test _ _ (tensor_mem_hecke R T Z ζ Y η (TestModel.mem f) (TestModel.mem g))

@[simp] theorem archHeckeTensor_apply
    (f : (archHecke R Z ζ).Tests) (g : (archHecke T Y η).Tests) (x : G × H) :
    archHeckeTensor R T Z ζ Y η f g x = f x.1 * g x.2 := rfl

def archHeckeTensorConj (f g : (archHecke R Z ζ).Tests) :
    (archHeckeProduct R R Z ζ Z ζ⁻¹).Tests :=
  archHeckeTensor R R Z ζ Z ζ⁻¹ f
    (TestModel.test _ _ (conjugate_mem_archHecke R Z ζ (TestModel.mem g)))

@[simp] theorem archHeckeTensorConj_apply (f g : (archHecke R Z ζ).Tests) (x : G × G) :
    archHeckeTensorConj R Z ζ f g x = f x.1 * conj (g x.2) := rfl

variable {Q : Type t} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  (π : G →* Q) {S : RealReductiveGroup B Q} (d : S.IwasawaCoordinates)

/-- Conjugate tensors can be approximated inside the product space using single-place density. -/
theorem archSchwartzTensorConj_mem_closure
    (hd : (archHecke R Z ζ).DenseInclusion (archSchwartz R Z ζ π d))
    (f g : (archSchwartz R Z ζ π d).Tests) :
    archSchwartzTensorConj R Z ζ π d f g ∈ closure
      {F : (archSchwartzProduct R R Z ζ Z ζ⁻¹ π d π d).Tests |
       ∃ h k : (archHecke R Z ζ).Tests, ∀ x, F x = archHeckeTensorConj R Z ζ h k x} := by
  obtain ⟨L, hL, _, hD⟩ := hd
  have e := mem_closure_image (continuous_archSchwartzTensorConj R Z ζ π d).continuousAt
    ((hD.prodMap hD) (f, g))
  refine closure_mono ?_ e
  rintro _ ⟨_, ⟨⟨h, k⟩, rfl⟩, rfl⟩
  refine ⟨h, k, fun x => ?_⟩
  change archSchwartzTensorConj R Z ζ π d (L h) (L k) x = _
  rw [archSchwartzTensorConj_apply, hL, hL, archHeckeTensorConj_apply]

/-- Continuous inclusion and density on the full two-factor product. -/
def ArchProductDensityStatement : Prop :=
  ∀ {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) (Z : Subgroup G) (ζ : Z →* Circle),
    Z ≤ Subgroup.center G → Continuous ζ →
    ∀ {B : Type w} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
      [TopologicalSpace B] [IsModuleTopology ℝ B]
      {Q : Type t} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
      (π : G →* Q) {S : RealReductiveGroup B Q} (d : S.IwasawaCoordinates),
      Continuous π → IsOpenMap π → Surjective π → π.ker = Z →
    ∀ {C : Type u} [Ring C] [Algebra ℝ C] [FiniteDimensional ℝ C]
      [TopologicalSpace C] [IsModuleTopology ℝ C]
      {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      (T : RealReductiveGroup C H) (Y : Subgroup H) (η : Y →* Circle),
      Y ≤ Subgroup.center H → Continuous η →
    ∀ {D : Type w} [Ring D] [Algebra ℝ D] [FiniteDimensional ℝ D]
      [TopologicalSpace D] [IsModuleTopology ℝ D]
      {P : Type t} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
      (ρ : H →* P) {U : RealReductiveGroup D P} (k : U.IwasawaCoordinates),
      Continuous ρ → IsOpenMap ρ → Surjective ρ → ρ.ker = Y →
      (archHeckeProduct R T Z ζ Y η).DenseInclusion (archSchwartzProduct R T Z ζ Y η π d ρ k)

end Langlands.TraceFormula.Ordinary
