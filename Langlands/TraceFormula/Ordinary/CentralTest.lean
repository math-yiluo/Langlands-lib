import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Basic
import Mathlib.Analysis.Complex.Circle

/-! # Central-character test functions

Generic definitions for Arthur's test spaces with a central character (Arthur, *A stable
trace formula I*, §1, pp. 13–14): for a topological group `G`, a subgroup `Z` (in the
applications a central subgroup, the points of a central induced torus) and a character
`ζ : Z →* Circle`, a function `f : G → ℂ` is `ζ⁻¹`-equivariant if `f (z x) = ζ(z)⁻¹ f(x)`.

* `IsEquivariant`, `equivariantSubmodule`: `ζ⁻¹`-equivariance.
* `HasCompactSupportModulo`: the support is contained in `Z C` for a compact `C`.
* `prodCharacter`, `piCharacter`, `IsEquivariant.tensor`, `IsEquivariant.piTensor`,
  `IsEquivariant.conj`: products of equivariant functions and the complex conjugate,
  equivariant for `ζ` itself.
* `inductiveLimitTopology`, `finestLocallyConvexTopology`: locally convex inductive limits.
* `CentralSchwartz Ξ σ Z ζ`: the `ζ⁻¹`-equivariant Harish-Chandra Schwartz space with weights
  `Ξ`, `σ`, union over compact open subgroups `K` of the levels `CentralSchwartz.Level`, with
  the locally convex inductive-limit topology.
-/

noncomputable section

open scoped ENNReal NNReal Topology Pointwise
open TopologicalSpace

namespace Langlands.TraceFormula.Ordinary

universe u v w

section Equivariance

variable {G : Type u} [Group G]

/-- Arthur's `ζ⁻¹`-equivariance along a subgroup `Z`: `f (z x) = ζ(z)⁻¹ f(x)` for `z ∈ Z`. -/
def IsEquivariant (Z : Subgroup G) (ζ : Z →* Circle) (f : G → ℂ) : Prop :=
  ∀ (z : Z) (x : G), f (z.val * x) = (ζ z : ℂ)⁻¹ * f x

variable {Z : Subgroup G} {ζ : Z →* Circle}

theorem isEquivariant_zero : IsEquivariant Z ζ 0 := fun _ _ => by simp

theorem IsEquivariant.add {f g : G → ℂ} (hf : IsEquivariant Z ζ f) (hg : IsEquivariant Z ζ g) :
    IsEquivariant Z ζ (f + g) := fun z x => by
  simp only [Pi.add_apply, hf z x, hg z x, mul_add]

theorem IsEquivariant.smul {f : G → ℂ} (hf : IsEquivariant Z ζ f) (c : ℂ) :
    IsEquivariant Z ζ (c • f) := fun z x => by
  simp only [Pi.smul_apply, smul_eq_mul, hf z x, mul_left_comm c]

theorem IsEquivariant.mul_left {f : G → ℂ} (hf : IsEquivariant Z ζ f) (z : Z) (x : G) :
    (ζ z : ℂ) * f (z.val * x) = f x := by
  rw [hf z x, ← mul_assoc, mul_inv_cancel₀ (Circle.coe_ne_zero _), one_mul]

/-- The absolute value of a `ζ⁻¹`-equivariant function is invariant under `Z`. -/
theorem IsEquivariant.norm_apply {f : G → ℂ} (hf : IsEquivariant Z ζ f) (z : Z) (x : G) :
    ‖f (z.val * x)‖ = ‖f x‖ := by
  rw [hf z x, norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul]

variable (Z ζ) in
/-- The `ζ⁻¹`-equivariant functions, as a complex subspace of `G → ℂ`. -/
def equivariantSubmodule : Submodule ℂ (G → ℂ) where
  carrier := {f | IsEquivariant Z ζ f}
  zero_mem' := isEquivariant_zero
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

theorem mem_equivariantSubmodule {f : G → ℂ} :
    f ∈ equivariantSubmodule Z ζ ↔ IsEquivariant Z ζ f :=
  Iff.rfl

/-- The complex conjugate of a `ζ⁻¹`-equivariant function is `ζ`-equivariant, that is
`(ζ⁻¹)⁻¹`-equivariant. -/
theorem IsEquivariant.conj {f : G → ℂ} (hf : IsEquivariant Z ζ f) :
    IsEquivariant Z ζ⁻¹ (fun x => (starRingEnd ℂ) (f x)) := fun z x => by
  change (starRingEnd ℂ) (f (z.val * x)) = ((ζ⁻¹ z : Circle) : ℂ)⁻¹ * (starRingEnd ℂ) (f x)
  rw [hf z x, map_mul, map_inv₀, MonoidHom.inv_apply, Circle.coe_inv_eq_conj]

end Equivariance

section Products

variable {G₁ : Type u} [Group G₁] {G₂ : Type v} [Group G₂]
  {Z₁ : Subgroup G₁} {Z₂ : Subgroup G₂}

/-- The character `ζ₁ × ζ₂` of `Z₁ × Z₂ ≤ G₁ × G₂`: `(z₁, z₂) ↦ ζ₁(z₁) ζ₂(z₂)`. -/
def prodCharacter (ζ₁ : Z₁ →* Circle) (ζ₂ : Z₂ →* Circle) : (Z₁.prod Z₂) →* Circle :=
  ((ζ₁.comp (MonoidHom.fst Z₁ Z₂)) * (ζ₂.comp (MonoidHom.snd Z₁ Z₂))).comp
    (Subgroup.prodEquiv Z₁ Z₂).toMonoidHom

@[simp] theorem prodCharacter_apply (ζ₁ : Z₁ →* Circle) (ζ₂ : Z₂ →* Circle) (z : Z₁.prod Z₂) :
    prodCharacter ζ₁ ζ₂ z = ζ₁ ⟨z.val.1, z.2.1⟩ * ζ₂ ⟨z.val.2, z.2.2⟩ :=
  rfl

/-- The tensor product `f₁ ⊗ f₂` of a `ζ₁⁻¹`- and a `ζ₂⁻¹`-equivariant function is
`(ζ₁ × ζ₂)⁻¹`-equivariant on `G₁ × G₂`. -/
theorem IsEquivariant.tensor {ζ₁ : Z₁ →* Circle} {ζ₂ : Z₂ →* Circle} {f₁ : G₁ → ℂ}
    {f₂ : G₂ → ℂ} (h₁ : IsEquivariant Z₁ ζ₁ f₁) (h₂ : IsEquivariant Z₂ ζ₂ f₂) :
    IsEquivariant (Z₁.prod Z₂) (prodCharacter ζ₁ ζ₂) (fun x => f₁ x.1 * f₂ x.2) := by
  intro z x
  have e₁ := h₁ ⟨z.val.1, z.2.1⟩ x.1
  have e₂ := h₂ ⟨z.val.2, z.2.2⟩ x.2
  simp only [Prod.fst_mul, Prod.snd_mul] at e₁ e₂ ⊢
  rw [e₁, e₂, prodCharacter_apply, Circle.coe_mul, mul_inv]
  ring

/-- Arthur's test function `f₁ ⊗ conj(f₂)` on `G × G` (A stable trace formula III, §6,
p. 74): if `f₁` and `f₂` are `ζ⁻¹`-equivariant, it is `(ζ × ζ⁻¹)⁻¹`-equivariant. -/
theorem IsEquivariant.tensor_conj {Z : Subgroup G₁} {ζ : Z →* Circle} {f₁ f₂ : G₁ → ℂ}
    (h₁ : IsEquivariant Z ζ f₁) (h₂ : IsEquivariant Z ζ f₂) :
    IsEquivariant (Z.prod Z) (prodCharacter ζ ζ⁻¹)
      (fun x => f₁ x.1 * (starRingEnd ℂ) (f₂ x.2)) :=
  h₁.tensor h₂.conj

variable {ι : Type w} [Fintype ι] {H : ι → Type u} [∀ i, Group (H i)] {Y : ∀ i, Subgroup (H i)}

/-- The character `∏ᵢ ζᵢ` of `∏ᵢ Yᵢ ≤ ∏ᵢ Hᵢ` for a finite family. -/
def piCharacter (ζ : ∀ i, Y i →* Circle) : (Subgroup.pi Set.univ Y) →* Circle where
  toFun z := ∏ i, ζ i ⟨z.val i, z.2 i (Set.mem_univ i)⟩
  map_one' := by
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← map_one (ζ i)]
    rfl
  map_mul' z₁ z₂ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← map_mul]
    rfl

@[simp] theorem piCharacter_apply (ζ : ∀ i, Y i →* Circle) (z : Subgroup.pi Set.univ Y) :
    piCharacter ζ z = ∏ i, ζ i ⟨z.val i, z.2 i (Set.mem_univ i)⟩ :=
  rfl

/-- The tensor product `⊗ᵢ fᵢ` of a finite family of `ζᵢ⁻¹`-equivariant functions is
`(∏ᵢ ζᵢ)⁻¹`-equivariant on `∏ᵢ Hᵢ`. -/
theorem IsEquivariant.piTensor {ζ : ∀ i, Y i →* Circle} {f : ∀ i, H i → ℂ}
    (hf : ∀ i, IsEquivariant (Y i) (ζ i) (f i)) :
    IsEquivariant (Subgroup.pi Set.univ Y) (piCharacter ζ) (fun x => ∏ i, f i (x i)) := by
  intro z x
  have e (i : ι) := hf i ⟨z.val i, z.2 i (Set.mem_univ i)⟩ (x i)
  simp only [Pi.mul_apply] at e ⊢
  rw [Finset.prod_congr rfl fun i _ => e i, Finset.prod_mul_distrib, piCharacter_apply]
  congr 1
  rw [Finset.prod_inv_distrib]
  congr 1
  exact (map_prod Circle.coeHom _ _).symm

end Products

section Support

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Support compact modulo `Z`: the closed support of `f` lies in `Z C` for a compact
`C ⊆ G`. -/
def HasCompactSupportModulo (Z : Subgroup G) (f : G → ℂ) : Prop :=
  ∃ C : Set G, IsCompact C ∧ tsupport f ⊆ (Z : Set G) * C

variable {Z : Subgroup G}

theorem hasCompactSupportModulo_zero : HasCompactSupportModulo Z (0 : G → ℂ) :=
  ⟨∅, isCompact_empty, by simp⟩

theorem HasCompactSupportModulo.mono {f g : G → ℂ} (hg : HasCompactSupportModulo Z g)
    (h : tsupport f ⊆ tsupport g) : HasCompactSupportModulo Z f :=
  let ⟨C, hC, hgC⟩ := hg
  ⟨C, hC, h.trans hgC⟩

theorem HasCompactSupportModulo.add {f g : G → ℂ} (hf : HasCompactSupportModulo Z f)
    (hg : HasCompactSupportModulo Z g) : HasCompactSupportModulo Z (f + g) := by
  obtain ⟨C, hC, hfC⟩ := hf
  obtain ⟨D, hD, hgD⟩ := hg
  refine ⟨C ∪ D, hC.union hD, (tsupport_add f g).trans ?_⟩
  rw [Set.mul_union]
  exact Set.union_subset_union hfC hgD

theorem HasCompactSupportModulo.smul {f : G → ℂ} (hf : HasCompactSupportModulo Z f) (c : ℂ) :
    HasCompactSupportModulo Z (c • f) :=
  hf.mono (tsupport_smul_subset_right (fun _ => c) f)

theorem _root_.HasCompactSupport.hasCompactSupportModulo {f : G → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupportModulo Z f :=
  ⟨tsupport f, hf, fun x hx => ⟨1, Z.one_mem, x, hx, one_mul x⟩⟩

end Support

section InductiveLimit

variable (V : Type u) [AddCommGroup V] [Module ℂ V] [Module ℝ V]

/-- The locally convex complex vector-space topologies on `V`. -/
def locallyConvexTopologies : Set (TopologicalSpace V) :=
  {t | @IsTopologicalAddGroup V t _ ∧ @ContinuousSMul ℂ V _ _ t ∧
    @LocallyConvexSpace ℝ V _ _ _ _ t}

theorem sInf_mem_locallyConvexTopologies {S : Set (TopologicalSpace V)}
    (hS : S ⊆ locallyConvexTopologies V) : sInf S ∈ locallyConvexTopologies V :=
  ⟨isTopologicalAddGroup_sInf fun _ ht => (hS ht).1,
    continuousSMul_sInf fun _ ht => (hS ht).2.1,
    .sInf fun _ ht => (hS ht).2.2⟩

theorem induced_mem_locallyConvexTopologies [IsScalarTower ℝ ℂ V] {W : Type*} [AddCommGroup W]
    [Module ℂ W]
    [Module ℝ W] [IsScalarTower ℝ ℂ W] [t : TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℂ W] [LocallyConvexSpace ℝ W] (T : V →ₗ[ℂ] W) :
    induced T t ∈ locallyConvexTopologies V :=
  ⟨isTopologicalAddGroup_induced T, continuousSMul_induced T,
    LocallyConvexSpace.induced (T.restrictScalars ℝ)⟩

/-- The finest locally convex vector-space topology on `V`. -/
@[instance_reducible]
def finestLocallyConvexTopology : TopologicalSpace V :=
  sInf (locallyConvexTopologies V)

theorem finestLocallyConvexTopology_mem :
    finestLocallyConvexTopology V ∈ locallyConvexTopologies V :=
  sInf_mem_locallyConvexTopologies V subset_rfl

/-- For the finest locally convex topology every linear map to a locally convex space is
continuous. -/
theorem continuous_of_finestLocallyConvexTopology [IsScalarTower ℝ ℂ V] {W : Type*}
    [AddCommGroup W] [Module ℂ W]
    [Module ℝ W] [IsScalarTower ℝ ℂ W] [t : TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℂ W] [LocallyConvexSpace ℝ W] (T : V →ₗ[ℂ] W) :
    Continuous[finestLocallyConvexTopology V, t] T := by
  rw [continuous_iff_le_induced]
  exact sInf_le (induced_mem_locallyConvexTopologies V T)

variable {V} {ι : Type w} {E : ι → Type v} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
  [∀ i, TopologicalSpace (E i)]

/-- The locally convex inductive limit topology (Bourbaki, EVT II §4.4): the finest locally
convex vector-space topology on `V` making every linear map `j i : E i → V` continuous. -/
@[instance_reducible]
def inductiveLimitTopology (j : ∀ i, E i →ₗ[ℂ] V) : TopologicalSpace V :=
  sInf {t | t ∈ locallyConvexTopologies V ∧ ∀ i, Continuous[inferInstance, t] (j i)}

variable (j : ∀ i, E i →ₗ[ℂ] V)

theorem inductiveLimitTopology_mem :
    inductiveLimitTopology j ∈ locallyConvexTopologies V :=
  sInf_mem_locallyConvexTopologies V fun _ ht => ht.1

theorem continuous_inductiveLimitTopology (i : ι) :
    Continuous[inferInstance, inductiveLimitTopology j] (j i) := by
  rw [continuous_iff_coinduced_le]
  exact le_sInf fun t ht => continuous_iff_coinduced_le.mp (ht.2 i)

/-- The universal property: a linear map from the inductive limit to a locally convex space
is continuous if and only if all its compositions with the maps `j i` are. -/
theorem continuous_inductiveLimitTopology_iff [IsScalarTower ℝ ℂ V] {W : Type*}
    [AddCommGroup W] [Module ℂ W]
    [Module ℝ W] [IsScalarTower ℝ ℂ W] [t : TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℂ W] [LocallyConvexSpace ℝ W] (T : V →ₗ[ℂ] W) :
    Continuous[inductiveLimitTopology j, t] T ↔ ∀ i, Continuous (T ∘ j i) := by
  constructor
  · intro hT i
    let := inductiveLimitTopology j
    exact hT.comp (continuous_inductiveLimitTopology j i)
  · intro hT
    rw [continuous_iff_le_induced]
    refine sInf_le ⟨induced_mem_locallyConvexTopologies V T, fun i => ?_⟩
    rw [continuous_induced_rng]
    exact hT i

end InductiveLimit

section Schwartz

open HarishChandraSchwartz (CompactOpenSubgroup nu IsBiInvariant)

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace CentralSchwartz

variable (Ξ σ : G → ℝ) (Z : Subgroup G) (ζ : Z →* Circle)

/-- The level `C_H(G, ζ)`: `ζ⁻¹`-equivariant functions bi-invariant under `H` all of whose
Harish-Chandra seminorms `ν_r` (weights `Ξ`, `σ`) are finite. -/
def levelSubmodule (H : Subgroup G) : Submodule ℂ (G → ℂ) :=
  HarishChandraSchwartz.levelSubmodule Ξ σ H ⊓ equivariantSubmodule Z ζ

/-- The `ζ⁻¹`-equivariant Harish-Chandra Schwartz functions with weights `Ξ`, `σ`. -/
def submodule : Submodule ℂ (G → ℂ) :=
  HarishChandraSchwartz.schwartzSubmodule Ξ σ ⊓ equivariantSubmodule Z ζ

variable {Ξ σ Z ζ}

omit [TopologicalSpace G] in
theorem mem_levelSubmodule_iff {H : Subgroup G} {f : G → ℂ} :
    f ∈ levelSubmodule Ξ σ Z ζ H ↔
      IsBiInvariant H f ∧ (∀ r : ℝ, nu Ξ σ r f < ⊤) ∧ IsEquivariant Z ζ f :=
  and_assoc

omit [TopologicalSpace G] in
theorem levelSubmodule_antitone {H H' : Subgroup G} (hH : H' ≤ H) :
    levelSubmodule Ξ σ Z ζ H ≤ levelSubmodule Ξ σ Z ζ H' :=
  inf_le_inf_right _ (HarishChandraSchwartz.levelSubmodule_antitone Ξ σ hH)

variable (Ξ σ Z ζ) in
theorem levelSubmodule_le_submodule (K : CompactOpenSubgroup G) :
    levelSubmodule Ξ σ Z ζ K.toSubgroup ≤ submodule Ξ σ Z ζ :=
  inf_le_inf_right _ (HarishChandraSchwartz.levelSubmodule_le_schwartzSubmodule Ξ σ K)

/-- When `G` has a compact open subgroup, `C(G, ζ)` is the union of its levels. -/
theorem mem_submodule_iff [IsTopologicalGroup G] [Nonempty (CompactOpenSubgroup G)]
    {f : G → ℂ} :
    f ∈ submodule Ξ σ Z ζ ↔ ∃ K : CompactOpenSubgroup G, f ∈ levelSubmodule Ξ σ Z ζ K.toSubgroup := by
  simp only [submodule, levelSubmodule, Submodule.mem_inf,
    HarishChandraSchwartz.mem_schwartzSubmodule_iff]
  constructor
  · rintro ⟨⟨K, hK⟩, he⟩
    exact ⟨K, hK, he⟩
  · rintro ⟨K, hK, he⟩
    exact ⟨⟨K, hK⟩, he⟩

variable (Ξ σ Z ζ) in
/-- The level `C_K(G, ζ)` as a type, for a compact open subgroup `K`. -/
def Level (K : CompactOpenSubgroup G) : Type u :=
  levelSubmodule Ξ σ Z ζ K.toSubgroup

end CentralSchwartz

/-- The `ζ⁻¹`-equivariant Harish-Chandra Schwartz space `C(G, ζ)` with weights `Ξ`, `σ`, as a
type. -/
def CentralSchwartz (Ξ σ : G → ℝ) (Z : Subgroup G) (ζ : Z →* Circle) : Type u :=
  CentralSchwartz.submodule Ξ σ Z ζ

namespace CentralSchwartz

variable {Ξ σ : G → ℝ} {Z : Subgroup G} {ζ : Z →* Circle}

namespace Level

variable (K : CompactOpenSubgroup G)

instance : AddCommGroup (Level Ξ σ Z ζ K) :=
  inferInstanceAs (AddCommGroup (levelSubmodule Ξ σ Z ζ K.toSubgroup))

instance : Module ℂ (Level Ξ σ Z ζ K) :=
  inferInstanceAs (Module ℂ (levelSubmodule Ξ σ Z ζ K.toSubgroup))

instance : Module ℝ (Level Ξ σ Z ζ K) :=
  inferInstanceAs (Module ℝ (levelSubmodule Ξ σ Z ζ K.toSubgroup))

instance : IsScalarTower ℝ ℂ (Level Ξ σ Z ζ K) :=
  inferInstanceAs (IsScalarTower ℝ ℂ (levelSubmodule Ξ σ Z ζ K.toSubgroup))

instance : FunLike (Level Ξ σ Z ζ K) G ℂ where
  coe f := (f : levelSubmodule Ξ σ Z ζ K.toSubgroup).1
  coe_injective _ _ h := Subtype.ext h

variable {K}

@[ext] theorem ext {f₁ f₂ : Level Ξ σ Z ζ K} (h : ∀ g, f₁ g = f₂ g) : f₁ = f₂ :=
  DFunLike.ext _ _ h

@[simp] theorem coe_add (f₁ f₂ : Level Ξ σ Z ζ K) :
    ((f₁ + f₂ : Level Ξ σ Z ζ K) : G → ℂ) = f₁ + f₂ :=
  rfl

@[simp] theorem coe_smul (c : ℂ) (f : Level Ξ σ Z ζ K) :
    ((c • f : Level Ξ σ Z ζ K) : G → ℂ) = c • f :=
  rfl

theorem isEquivariant (f : Level Ξ σ Z ζ K) : IsEquivariant Z ζ f :=
  (f : levelSubmodule Ξ σ Z ζ K.toSubgroup).2.2

theorem isBiInvariant (f : Level Ξ σ Z ζ K) : IsBiInvariant K.toSubgroup f :=
  (f : levelSubmodule Ξ σ Z ζ K.toSubgroup).2.1.1

theorem nu_lt_top (f : Level Ξ σ Z ζ K) (r : ℝ) : nu Ξ σ r f < ⊤ :=
  (f : levelSubmodule Ξ σ Z ζ K.toSubgroup).2.1.2 r

variable (K)

/-- The inclusion `C_K(G, ζ) → C_K(G)` into the level of the Schwartz space without central
character. -/
def toLevel : Level Ξ σ Z ζ K →ₗ[ℂ] HarishChandraSchwartz.Level Ξ σ K :=
  Submodule.inclusion inf_le_left

@[simp] theorem coe_toLevel (f : Level Ξ σ Z ζ K) :
    ((toLevel K f : HarishChandraSchwartz.Level Ξ σ K) : G → ℂ) = f :=
  rfl

/-- The topology of `C_K(G, ζ)`: the subspace topology from `C_K(G)`, that is the topology
of the norms `ν_r`, `r ∈ ℝ`. -/
instance topologicalSpace : TopologicalSpace (Level Ξ σ Z ζ K) :=
  induced (toLevel K) inferInstance

/-- The norm `ν_r` on `C_K(G, ζ)`. -/
def seminorm (r : ℝ) : Seminorm ℂ (Level Ξ σ Z ζ K) :=
  (HarishChandraSchwartz.Level.seminorm K r).comp (toLevel K)

@[simp] theorem seminorm_apply (r : ℝ) (f : Level Ξ σ Z ζ K) :
    seminorm K r f = (nu Ξ σ r f).toReal :=
  rfl

/-- The family `(ν_r)_{r ∈ ℝ}` on `C_K(G, ζ)`. -/
def seminormFamily : SeminormFamily ℂ (Level Ξ σ Z ζ K) ℝ :=
  fun r => seminorm K r

theorem withSeminorms : WithSeminorms (seminormFamily (Ξ := Ξ) (σ := σ) (ζ := ζ) K) :=
  LinearMap.withSeminorms_induced (HarishChandraSchwartz.Level.withSeminorms K) (toLevel K)

theorem continuous_toLevel : Continuous (toLevel (Ξ := Ξ) (σ := σ) (ζ := ζ) K) :=
  continuous_induced_dom

instance : IsTopologicalAddGroup (Level Ξ σ Z ζ K) :=
  isTopologicalAddGroup_induced (toLevel K)

instance : ContinuousSMul ℂ (Level Ξ σ Z ζ K) :=
  continuousSMul_induced (toLevel K)

instance : LocallyConvexSpace ℝ (Level Ξ σ Z ζ K) :=
  LocallyConvexSpace.induced ((toLevel K).restrictScalars ℝ)

end Level

instance : AddCommGroup (CentralSchwartz Ξ σ Z ζ) :=
  inferInstanceAs (AddCommGroup (submodule Ξ σ Z ζ))

instance : Module ℂ (CentralSchwartz Ξ σ Z ζ) :=
  inferInstanceAs (Module ℂ (submodule Ξ σ Z ζ))

instance : Module ℝ (CentralSchwartz Ξ σ Z ζ) :=
  inferInstanceAs (Module ℝ (submodule Ξ σ Z ζ))

instance : IsScalarTower ℝ ℂ (CentralSchwartz Ξ σ Z ζ) :=
  inferInstanceAs (IsScalarTower ℝ ℂ (submodule Ξ σ Z ζ))

instance : FunLike (CentralSchwartz Ξ σ Z ζ) G ℂ where
  coe f := (f : submodule Ξ σ Z ζ).1
  coe_injective _ _ h := Subtype.ext h

@[ext] theorem ext {f₁ f₂ : CentralSchwartz Ξ σ Z ζ} (h : ∀ g, f₁ g = f₂ g) : f₁ = f₂ :=
  DFunLike.ext _ _ h

@[simp] theorem coe_zero : ((0 : CentralSchwartz Ξ σ Z ζ) : G → ℂ) = 0 :=
  rfl

@[simp] theorem coe_add (f₁ f₂ : CentralSchwartz Ξ σ Z ζ) :
    ((f₁ + f₂ : CentralSchwartz Ξ σ Z ζ) : G → ℂ) = f₁ + f₂ :=
  rfl

@[simp] theorem coe_sub (f₁ f₂ : CentralSchwartz Ξ σ Z ζ) :
    ((f₁ - f₂ : CentralSchwartz Ξ σ Z ζ) : G → ℂ) = f₁ - f₂ :=
  rfl

@[simp] theorem coe_smul (c : ℂ) (f : CentralSchwartz Ξ σ Z ζ) :
    ((c • f : CentralSchwartz Ξ σ Z ζ) : G → ℂ) = c • f :=
  rfl

theorem coe_mem (f : CentralSchwartz Ξ σ Z ζ) : (f : G → ℂ) ∈ submodule Ξ σ Z ζ :=
  (f : submodule Ξ σ Z ζ).2

theorem isEquivariant (f : CentralSchwartz Ξ σ Z ζ) : IsEquivariant Z ζ f :=
  (coe_mem f).2

/-- The inclusion of a level `C_K(G, ζ) → C(G, ζ)`. -/
def ofLevel (K : CompactOpenSubgroup G) : Level Ξ σ Z ζ K →ₗ[ℂ] CentralSchwartz Ξ σ Z ζ :=
  Submodule.inclusion (levelSubmodule_le_submodule Ξ σ Z ζ K)

@[simp] theorem coe_ofLevel (K : CompactOpenSubgroup G) (f : Level Ξ σ Z ζ K) :
    ((ofLevel K f : CentralSchwartz Ξ σ Z ζ) : G → ℂ) = f :=
  rfl

/-- The topology of `C(G, ζ)`: the locally convex inductive limit of the levels `C_K(G, ζ)`
(the inductive limit of Fréchet spaces of Harish-Chandra, as in Waldspurger III.6 without
central character). -/
instance topologicalSpace : TopologicalSpace (CentralSchwartz Ξ σ Z ζ) :=
  inductiveLimitTopology (ofLevel (Ξ := Ξ) (σ := σ) (Z := Z) (ζ := ζ))

instance : IsTopologicalAddGroup (CentralSchwartz Ξ σ Z ζ) :=
  (inductiveLimitTopology_mem _).1

instance : ContinuousSMul ℂ (CentralSchwartz Ξ σ Z ζ) :=
  (inductiveLimitTopology_mem _).2.1

instance : LocallyConvexSpace ℝ (CentralSchwartz Ξ σ Z ζ) :=
  (inductiveLimitTopology_mem _).2.2

theorem continuous_ofLevel (K : CompactOpenSubgroup G) :
    Continuous (ofLevel (Ξ := Ξ) (σ := σ) (Z := Z) (ζ := ζ) K) :=
  continuous_inductiveLimitTopology (ofLevel (Ξ := Ξ) (σ := σ) (Z := Z) (ζ := ζ)) K

/-- The universal property of `C(G, ζ)`: a linear map to a locally convex space is continuous
if and only if its restriction to every level is. -/
theorem continuous_iff_continuous_comp {W : Type*} [AddCommGroup W] [Module ℂ W] [Module ℝ W]
    [IsScalarTower ℝ ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    [LocallyConvexSpace ℝ W] (T : CentralSchwartz Ξ σ Z ζ →ₗ[ℂ] W) :
    Continuous T ↔ ∀ K : CompactOpenSubgroup G, Continuous (T ∘ ofLevel K) :=
  continuous_inductiveLimitTopology_iff (ofLevel (Ξ := Ξ) (σ := σ) (Z := Z) (ζ := ζ)) T

/-- The inclusion `C(G, ζ) → C(G)` into the Harish-Chandra Schwartz space with the same
weights. -/
def toSpace : CentralSchwartz Ξ σ Z ζ →ₗ[ℂ] HarishChandraSchwartz.Space Ξ σ :=
  Submodule.inclusion inf_le_left

@[simp] theorem coe_toSpace (f : CentralSchwartz Ξ σ Z ζ) :
    ((toSpace f : HarishChandraSchwartz.Space Ξ σ) : G → ℂ) = f :=
  rfl

theorem continuous_toSpace : Continuous (toSpace (Ξ := Ξ) (σ := σ) (Z := Z) (ζ := ζ)) := by
  rw [continuous_iff_continuous_comp]
  intro K
  exact (HarishChandraSchwartz.Space.continuous_ofLevel K).comp (Level.continuous_toLevel K)

/-- The underlying-function map `C(G, ζ) → (G → ℂ)`. -/
def toFunLinear : CentralSchwartz Ξ σ Z ζ →ₗ[ℂ] (G → ℂ) :=
  (submodule Ξ σ Z ζ).subtype

@[simp] theorem toFunLinear_apply (f : CentralSchwartz Ξ σ Z ζ) : toFunLinear f = f :=
  rfl

/-- For positive `Ξ` and nonnegative `σ`, evaluation at every point is continuous on
`C(G, ζ)`, so `C(G, ζ)` is Hausdorff. -/
theorem continuous_toFunLinear (hΞ : ∀ g, 0 < Ξ g) (hσ : ∀ g, 0 ≤ σ g) :
    Continuous (toFunLinear (Ξ := Ξ) (σ := σ) (Z := Z) (ζ := ζ)) :=
  (HarishChandraSchwartz.Space.continuous_toFunLinear hΞ hσ).comp continuous_toSpace

theorem t2Space (hΞ : ∀ g, 0 < Ξ g) (hσ : ∀ g, 0 ≤ σ g) : T2Space (CentralSchwartz Ξ σ Z ζ) :=
  .of_injective_continuous (fun _ _ h => DFunLike.coe_injective h)
    (continuous_toFunLinear hΞ hσ)

end CentralSchwartz

end Schwartz

end Langlands.TraceFormula.Ordinary
