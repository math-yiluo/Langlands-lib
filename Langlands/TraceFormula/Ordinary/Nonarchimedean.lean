import Langlands.TraceFormula.Ordinary.CentralTest
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.TestFunctions
import Langlands.Representation.Hecke.CentralCharacterTest

/-! # The nonarchimedean test spaces `H(G, ζ) ⊆ C(G, ζ)`

For a totally disconnected locally compact group `G`, a central subgroup `Z` and a locally
constant unitary character `ω` of `Z`, Arthur's Hecke space `H(G, ζ)` is the space
`Langlands.Hecke.CentralCharacterTest Z ω` of locally constant `ω⁻¹`-equivariant functions
with compact support modulo `Z`. `NonarchimedeanHecke Z ω` is this space with the finest
locally convex topology. For weights `Ξ`, `σ` invariant under `Z` (in the applications the
Harish-Chandra function and a norm on `G / Z`), `toCentralSchwartz` is the continuous inclusion
`H(G, ζ) → C(G, ζ)` and `denseRange_toCentralSchwartz` its density.
-/

noncomputable section

open scoped ENNReal NNReal Topology Pointwise
open Filter Function TopologicalSpace

namespace Langlands.TraceFormula.Ordinary

universe u

open Hecke (SmoothUnitaryCharacter CentralCharacterTest)
open HarishChandraSchwartz (CompactOpenSubgroup nu IsBiInvariant truncate weight)

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Arthur's Hecke space `H(G, ζ)` at a nonarchimedean place: the locally constant
`ω⁻¹`-equivariant functions with compact support modulo `Z`, with the finest locally convex
topology. -/
def NonarchimedeanHecke (Z : Subgroup G) [Z.Normal] (ω : SmoothUnitaryCharacter Z) : Type u :=
  CentralCharacterTest Z ω

namespace NonarchimedeanHecke

variable {Z : Subgroup G} [Z.Normal] {ω : SmoothUnitaryCharacter Z}

instance : AddCommGroup (NonarchimedeanHecke Z ω) :=
  inferInstanceAs (AddCommGroup (CentralCharacterTest Z ω))

instance : Module ℂ (NonarchimedeanHecke Z ω) :=
  inferInstanceAs (Module ℂ (CentralCharacterTest Z ω))

instance : Module ℝ (NonarchimedeanHecke Z ω) :=
  inferInstanceAs (Module ℝ (CentralCharacterTest Z ω))

instance : IsScalarTower ℝ ℂ (NonarchimedeanHecke Z ω) :=
  inferInstanceAs (IsScalarTower ℝ ℂ (CentralCharacterTest Z ω))

instance : FunLike (NonarchimedeanHecke Z ω) G ℂ where
  coe f := (f : CentralCharacterTest Z ω).val
  coe_injective _ _ h := Subtype.ext h

@[ext] theorem ext {f₁ f₂ : NonarchimedeanHecke Z ω} (h : ∀ g, f₁ g = f₂ g) : f₁ = f₂ :=
  DFunLike.ext _ _ h

/-- The identification with `Langlands.Hecke.CentralCharacterTest Z ω`. -/
def equivCentralCharacterTest : NonarchimedeanHecke Z ω ≃ₗ[ℂ] CentralCharacterTest Z ω :=
  LinearEquiv.refl ℂ _

@[simp] theorem coe_equivCentralCharacterTest (f : NonarchimedeanHecke Z ω) :
    ((equivCentralCharacterTest f : CentralCharacterTest Z ω) : G → ℂ) = f :=
  rfl

/-- The topology of `H(G, ζ)`: the finest locally convex topology. -/
instance topologicalSpace : TopologicalSpace (NonarchimedeanHecke Z ω) :=
  finestLocallyConvexTopology _

instance : IsTopologicalAddGroup (NonarchimedeanHecke Z ω) :=
  (finestLocallyConvexTopology_mem _).1

instance : ContinuousSMul ℂ (NonarchimedeanHecke Z ω) :=
  (finestLocallyConvexTopology_mem _).2.1

instance : LocallyConvexSpace ℝ (NonarchimedeanHecke Z ω) :=
  (finestLocallyConvexTopology_mem _).2.2

/-- Every linear map from `H(G, ζ)` to a locally convex space is continuous. -/
theorem continuous_linearMap {W : Type*} [AddCommGroup W] [Module ℂ W] [Module ℝ W]
    [IsScalarTower ℝ ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    [LocallyConvexSpace ℝ W] (T : NonarchimedeanHecke Z ω →ₗ[ℂ] W) : Continuous T :=
  continuous_of_finestLocallyConvexTopology _ T

theorem locallyConstant (f : NonarchimedeanHecke Z ω) : IsLocallyConstant (f : G → ℂ) :=
  (f : CentralCharacterTest Z ω).property.1

theorem isEquivariant (f : NonarchimedeanHecke Z ω) : IsEquivariant Z ω.toMonoidHom f :=
  (f : CentralCharacterTest Z ω).property.2.2

end NonarchimedeanHecke

namespace CentralCharacterTestSupport

variable {Z : Subgroup G} [Z.Normal]

omit [Z.Normal] in
/-- In a locally compact group, a compact subset of `G ⧸ Z` is the image of a compact subset
of `G`. -/
theorem exists_isCompact_image_superset [IsTopologicalGroup G] [LocallyCompactSpace G]
    {Q : Set (G ⧸ Z)} (hQ : IsCompact Q) :
    ∃ C : Set G, IsCompact C ∧ Q ⊆ (QuotientGroup.mk : G → G ⧸ Z) '' C := by
  choose N hNc hN using fun x : G => exists_compact_mem_nhds x
  let U : G → Set (G ⧸ Z) := fun x => (QuotientGroup.mk : G → G ⧸ Z) '' interior (N x)
  have hU : ∀ x, IsOpen (U x) := fun x => QuotientGroup.isOpenMap_coe _ isOpen_interior
  have hcov : Q ⊆ ⋃ x, U x := by
    rintro q -
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact Set.mem_iUnion.mpr ⟨x, x, mem_interior_iff_mem_nhds.mpr (hN x), rfl⟩
  obtain ⟨t, ht⟩ := hQ.elim_finite_subcover U hU hcov
  refine ⟨⋃ x ∈ t, N x, t.isCompact_biUnion fun x _ => hNc x, fun q hq => ?_⟩
  obtain ⟨x, hx, hqx⟩ := Set.mem_iUnion₂.mp (ht hq)
  obtain ⟨y, hy, rfl⟩ := hqx
  exact ⟨y, Set.mem_iUnion₂.mpr ⟨x, hx, interior_subset hy⟩, rfl⟩

omit [TopologicalSpace G] in
/-- A point of `G` whose class lies in the image of `C` belongs to `Z C`. -/
theorem mem_mul_of_mk_mem_image {C : Set G} {y : G}
    (hy : (QuotientGroup.mk y : G ⧸ Z) ∈ (QuotientGroup.mk : G → G ⧸ Z) '' C) :
    y ∈ (Z : Set G) * C := by
  obtain ⟨c, hc, hcy⟩ := hy
  have hz : c⁻¹ * y ∈ Z := QuotientGroup.eq.mp hcy
  refine ⟨c * (c⁻¹ * y) * c⁻¹, ‹Z.Normal›.conj_mem _ hz c, c, hc, ?_⟩
  group

/-- The support of a locally constant `ω⁻¹`-equivariant function with compact projected
support is contained in `Z C` for a compact `C`. -/
theorem exists_support_subset [IsTopologicalGroup G] [LocallyCompactSpace G]
    {ω : SmoothUnitaryCharacter Z} (f : CentralCharacterTest Z ω) :
    ∃ C : Set G, IsCompact C ∧ support (f : G → ℂ) ⊆ (Z : Set G) * C := by
  obtain ⟨C, hC, hQC⟩ := exists_isCompact_image_superset f.isCompact_quotientSupport
  exact ⟨C, hC, fun y hy => mem_mul_of_mk_mem_image (hQC ⟨y, hy, rfl⟩)⟩

theorem hasCompactSupportModulo [IsTopologicalGroup G] [LocallyCompactSpace G]
    {ω : SmoothUnitaryCharacter Z} (f : CentralCharacterTest Z ω) :
    HasCompactSupportModulo Z (f : G → ℂ) := by
  obtain ⟨C, hC, hfC⟩ := exists_support_subset f
  have hcl : IsClosed (support (f : G → ℂ)) := (f.locallyConstant.isClopen_fiber 0).compl.isClosed
  exact ⟨C, hC, by rw [tsupport, hcl.closure_eq]; exact hfC⟩

end CentralCharacterTestSupport

open CentralCharacterTestSupport

section Invariance

variable [IsTopologicalGroup G] {Z : Subgroup G} [Z.Normal] {ω : SmoothUnitaryCharacter Z}

omit [IsTopologicalGroup G] [Z.Normal] in
/-- Translation invariance on `Z C` from invariance on `C`, for central `Z`. -/
private theorem invariant_on_mul {f : G → ℂ} (hf : IsEquivariant Z ω.toMonoidHom f)
    (hZ : Z ≤ Subgroup.center G) {C : Set G} {h : G}
    (hh : ∀ c ∈ C, f (h * c) = f c ∧ f (c * h) = f c) {x : G} (hx : x ∈ (Z : Set G) * C) :
    f (h * x) = f x ∧ f (x * h) = f x := by
  obtain ⟨z, hz, c, hc, rfl⟩ := hx
  have hcomm : h * z = z * h := Subgroup.mem_center_iff.mp (hZ hz) h
  constructor
  · calc f (h * (z * c)) = f ((⟨z, hz⟩ : Z).val * (h * c)) := by
          rw [← mul_assoc, hcomm, mul_assoc]
      _ = f ((⟨z, hz⟩ : Z).val * c) := by rw [hf, hf, (hh c hc).1]
  · calc f (z * c * h) = f ((⟨z, hz⟩ : Z).val * (c * h)) := by rw [mul_assoc]
      _ = f ((⟨z, hz⟩ : Z).val * c) := by rw [hf, hf, (hh c hc).2]

variable [LocallyCompactSpace G]

/-- A locally constant `ω⁻¹`-equivariant function with compact support modulo a central `Z`
is left and right invariant under a neighbourhood of `1`. -/
theorem CentralCharacterTest.eventually_invariant (hZ : Z ≤ Subgroup.center G)
    (f : CentralCharacterTest Z ω) :
    ∀ᶠ g in 𝓝 (1 : G), ∀ x, f (g * x) = f x ∧ f (x * g) = f x := by
  obtain ⟨C, hC, hfC⟩ := exists_support_subset f
  have hf : IsEquivariant Z ω.toMonoidHom f := f.property.2.2
  have hev : ∀ᶠ g in 𝓝 (1 : G), ∀ c ∈ C, f (g * c) = f c ∧ f (c * g) = f c := by
    refine hC.eventually_forall_of_forall_eventually fun c _ => ?_
    have E := (IsLocallyConstant.iff_eventually_eq (f : G → ℂ)).mp f.locallyConstant c
    have h1 : Tendsto (fun p : G × G => p.1 * p.2) (𝓝 (1, c)) (𝓝 c) := by
      simpa using (continuous_mul.tendsto ((1 : G), c))
    have h2 : Tendsto (fun p : G × G => p.2 * p.1) (𝓝 (1, c)) (𝓝 c) := by
      have h := (continuous_snd.mul continuous_fst :
        Continuous fun p : G × G => p.2 * p.1).tendsto ((1 : G), c)
      convert h using 2
      simp
    have h3 : Tendsto (fun p : G × G => p.2) (𝓝 (1, c)) (𝓝 c) := continuous_snd.tendsto _
    filter_upwards [h1.eventually E, h2.eventually E, h3.eventually E] with p a b d
    exact ⟨a.trans d.symm, b.trans d.symm⟩
  have hinv : Tendsto (fun g : G => g⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using (continuous_inv.tendsto (1 : G))
  filter_upwards [hev, hinv.eventually hev] with g hg hg' x
  have key : ∀ y, f y ≠ 0 → y ∈ (Z : Set G) * C := fun y hy => hfC hy
  constructor
  · by_cases hx : f x = 0
    · by_cases hgx : f (g * x) = 0
      · rw [hx, hgx]
      · have := (invariant_on_mul hf hZ hg' (key _ hgx)).1
        rw [inv_mul_cancel_left] at this
        exact this.symm
    · exact (invariant_on_mul hf hZ hg (key _ hx)).1
  · by_cases hx : f x = 0
    · by_cases hxg : f (x * g) = 0
      · rw [hx, hxg]
      · have := (invariant_on_mul hf hZ hg' (key _ hxg)).2
        rw [mul_inv_cancel_right] at this
        exact this.symm
    · exact (invariant_on_mul hf hZ hg (key _ hx)).2

variable [T2Space G] [TotallyDisconnectedSpace G]

/-- Every element of `H(G, ζ)` is bi-invariant under some compact open subgroup. -/
theorem CentralCharacterTest.exists_isBiInvariant (hZ : Z ≤ Subgroup.center G)
    (f : CentralCharacterTest Z ω) :
    ∃ K : CompactOpenSubgroup G, IsBiInvariant K.toSubgroup (f : G → ℂ) := by
  let S : Subgroup G :=
    { carrier := {g | ∀ x, f (g * x) = f x ∧ f (x * g) = f x}
      one_mem' := fun x => by simp
      mul_mem' := fun {a b} ha hb x => by
        refine ⟨?_, ?_⟩
        · rw [mul_assoc, (ha _).1, (hb _).1]
        · rw [← mul_assoc, (hb _).2, (ha _).2]
      inv_mem' := fun {a} ha x => by
        refine ⟨?_, ?_⟩
        · conv_rhs => rw [← mul_inv_cancel_left a x]
          exact ((ha _).1).symm
        · conv_rhs => rw [← inv_mul_cancel_right x a]
          exact ((ha _).2).symm }
  have hS : IsOpen (S : Set G) :=
    S.isOpen_of_mem_nhds (CentralCharacterTest.eventually_invariant hZ f)
  obtain ⟨K, hKS, -⟩ :=
    HarishChandraSchwartz.exists_isBiInvariant_schwartzBruhat (0 : HarmonicAnalysis.SchwartzBruhat G)
      ⟨S, hS⟩
  refine ⟨K, fun h₁ h₁m h₂ h₂m g => ?_⟩
  have m₁ : h₁ ∈ S := hKS h₁m
  have m₂ : h₂ ∈ S := hKS h₂m
  rw [(m₂ _).2, (m₁ _).1]

end Invariance

section Bounds

variable {Z : Subgroup G} [Z.Normal] {ω : SmoothUnitaryCharacter Z} {Ξ σ : G → ℝ}

/-- For continuous positive `Ξ` and continuous nonnegative `σ`, both invariant under `Z`, every
element of `H(G, ζ)` has finite seminorms `ν_r`. -/
theorem CentralCharacterTest.nu_lt_top [IsTopologicalGroup G] [LocallyCompactSpace G]
    (hΞc : Continuous Ξ) (hΞ : ∀ g, 0 < Ξ g) (hσc : Continuous σ) (hσ : ∀ g, 0 ≤ σ g)
    (hΞZ : ∀ (z : Z) (g : G), Ξ (z.val * g) = Ξ g) (hσZ : ∀ (z : Z) (g : G), σ (z.val * g) = σ g)
    (f : CentralCharacterTest Z ω) (r : ℝ) : nu Ξ σ r f < ⊤ := by
  obtain ⟨C, hC, hfC⟩ := exists_support_subset f
  have hf : IsEquivariant Z ω.toMonoidHom f := f.property.2.2
  set w : G → ℝ := fun g => (Ξ g)⁻¹ * (1 + σ g) ^ r with hw_def
  have hw : Continuous w :=
    (hΞc.inv₀ fun g => (hΞ g).ne').mul
      ((continuous_const.add hσc).rpow_const fun g =>
        Or.inl (ne_of_gt (show 0 < 1 + σ g by linarith [hσ g])))
  have hwnn : ∀ g, 0 ≤ w g := fun g =>
    (mul_pos (inv_pos.mpr (hΞ g)) (Real.rpow_pos_of_pos (by linarith [hσ g]) r)).le
  have hF : Continuous fun g => ‖(f : G → ℂ) g‖ * w g :=
    f.locallyConstant.continuous.norm.mul hw
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hF.continuousOn
  have hle : nu Ξ σ r f ≤ ENNReal.ofReal M := by
    refine iSup_le fun x => ?_
    by_cases hx : (f : G → ℂ) x = 0
    · rw [hx, enorm_zero, zero_mul]
      exact bot_le
    obtain ⟨z, hz, c, hc, rfl⟩ := hfC hx
    have hfz := hf.norm_apply ⟨z, hz⟩ c
    have hΞz := hΞZ ⟨z, hz⟩ c
    have hσz := hσZ ⟨z, hz⟩ c
    simp only at hfz hΞz hσz
    rw [weight, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), hfz, hΞz, hσz]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := hM c hc
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hwnn c))] at h
    exact h
  exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

end Bounds

section Inclusion

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {Z : Subgroup G} [Z.Normal] {ω : SmoothUnitaryCharacter Z} {Ξ σ : G → ℝ}

/-- `H(G, ζ) ⊆ C(G, ζ)`: under the hypotheses of `CentralCharacterTest.nu_lt_top`, every element
of `H(G, ζ)` lies in a level of the `ζ⁻¹`-equivariant Schwartz space. -/
theorem CentralCharacterTest.mem_centralSchwartz (hZ : Z ≤ Subgroup.center G)
    (hΞc : Continuous Ξ) (hΞ : ∀ g, 0 < Ξ g) (hσc : Continuous σ) (hσ : ∀ g, 0 ≤ σ g)
    (hΞZ : ∀ (z : Z) (g : G), Ξ (z.val * g) = Ξ g) (hσZ : ∀ (z : Z) (g : G), σ (z.val * g) = σ g)
    (f : CentralCharacterTest Z ω) :
    (f : G → ℂ) ∈ CentralSchwartz.submodule Ξ σ Z ω.toMonoidHom := by
  obtain ⟨K, hK⟩ := CentralCharacterTest.exists_isBiInvariant hZ f
  exact CentralSchwartz.levelSubmodule_le_submodule Ξ σ Z ω.toMonoidHom K
    ⟨⟨hK, CentralCharacterTest.nu_lt_top hΞc hΞ hσc hσ hΞZ hσZ f⟩, f.property.2.2⟩

/-- The inclusion `H(G, ζ) → C(G, ζ)`. -/
def NonarchimedeanHecke.toCentralSchwartz (hZ : Z ≤ Subgroup.center G)
    (hΞc : Continuous Ξ) (hΞ : ∀ g, 0 < Ξ g) (hσc : Continuous σ) (hσ : ∀ g, 0 ≤ σ g)
    (hΞZ : ∀ (z : Z) (g : G), Ξ (z.val * g) = Ξ g) (hσZ : ∀ (z : Z) (g : G), σ (z.val * g) = σ g) :
    NonarchimedeanHecke Z ω →ₗ[ℂ] CentralSchwartz Ξ σ Z ω.toMonoidHom where
  toFun f := (⟨(f : G → ℂ), CentralCharacterTest.mem_centralSchwartz hZ hΞc hΞ hσc hσ hΞZ hσZ
    (f : CentralCharacterTest Z ω)⟩ : CentralSchwartz.submodule Ξ σ Z ω.toMonoidHom)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
/-- A truncation `F · 1_{σ ≤ N}` of an element of `C(G, ζ)` lies in `H(G, ζ)` when `σ` is
invariant under `Z` and bi-invariant under a compact open subgroup and its sublevel sets are
compact modulo `Z`. -/
theorem truncate_mem_centralCharacterTest
    (hσZ : ∀ (z : Z) (g : G), σ (z.val * g) = σ g) (K₀ : CompactOpenSubgroup G)
    (hσK : ∀ k₁ ∈ K₀.toSubgroup, ∀ k₂ ∈ K₀.toSubgroup, ∀ g, σ (k₁ * g * k₂) = σ g)
    (hσN : ∀ N : ℝ, ∃ C : Set G, IsCompact C ∧ {g | σ g ≤ N} ⊆ (Z : Set G) * C)
    {K : CompactOpenSubgroup G} {F : G → ℂ} (hF : IsBiInvariant K.toSubgroup F)
    (hFe : IsEquivariant Z ω.toMonoidHom F) (N : ℝ) :
    truncate σ N F ∈ CentralCharacterTest.submodule Z ω := by
  have hlc : IsLocallyConstant (truncate σ N F) :=
    (IsBiInvariant.truncate (hF.mono (K.inf_le_left K₀))
      (fun h₁ h₁m h₂ h₂m g => hσK h₁ (K.inf_le_right K₀ h₁m) h₂ (K.inf_le_right K₀ h₂m) g)
      N).isLocallyConstant (K := K.inf K₀)
  have heq : ∀ (z : Z) (g : G), truncate σ N F (z.val * g) =
      (ω z : ℂ)⁻¹ * truncate σ N F g := by
    intro z g
    by_cases hg : σ g ≤ N
    · have hzg : σ (z.val * g) ≤ N := (hσZ z g).symm ▸ hg
      rw [HarishChandraSchwartz.truncate_apply_of_le hzg,
        HarishChandraSchwartz.truncate_apply_of_le hg]
      exact hFe z g
    · have hzg : N < σ (z.val * g) := (hσZ z g).symm ▸ not_le.mp hg
      rw [HarishChandraSchwartz.truncate_apply_of_lt hzg,
        HarishChandraSchwartz.truncate_apply_of_lt (not_le.mp hg), mul_zero]
  obtain ⟨C, hC, hσC⟩ := hσN N
  refine ⟨hlc, ?_, heq⟩
  refine (hC.image continuous_quotient_mk').of_isClosed_subset
    (Hecke.CentralCharacterTest.isClopen_quotientSupport_of_equivariant (ω := ω) hlc heq).isClosed
    ?_
  rintro _ ⟨g, hg, rfl⟩
  have hgN : σ g ≤ N := by
    by_contra h
    exact hg (HarishChandraSchwartz.truncate_apply_of_lt (not_le.mp h))
  obtain ⟨z, hz, c, hc, rfl⟩ := hσC hgN
  refine ⟨c, hc, QuotientGroup.eq.mpr ?_⟩
  have : c⁻¹ * (z * c) = c⁻¹ * z * c := by group
  rw [this]
  simpa using ‹Z.Normal›.conj_mem z hz c⁻¹

variable (hZ : Z ≤ Subgroup.center G)
    (hΞc : Continuous Ξ) (hΞ : ∀ g, 0 < Ξ g) (hσc : Continuous σ) (hσ : ∀ g, 0 ≤ σ g)
    (hΞZ : ∀ (z : Z) (g : G), Ξ (z.val * g) = Ξ g) (hσZ : ∀ (z : Z) (g : G), σ (z.val * g) = σ g)

@[simp] theorem NonarchimedeanHecke.coe_toCentralSchwartz (f : NonarchimedeanHecke Z ω) :
    ((NonarchimedeanHecke.toCentralSchwartz hZ hΞc hΞ hσc hσ hΞZ hσZ f :
      CentralSchwartz Ξ σ Z ω.toMonoidHom) : G → ℂ) = f :=
  rfl

/-- The inclusion `H(G, ζ) → C(G, ζ)` is continuous. -/
theorem NonarchimedeanHecke.continuous_toCentralSchwartz :
    Continuous (NonarchimedeanHecke.toCentralSchwartz (ω := ω) hZ hΞc hΞ hσc hσ hΞZ hσZ) :=
  NonarchimedeanHecke.continuous_linearMap _

theorem NonarchimedeanHecke.injective_toCentralSchwartz :
    Injective (NonarchimedeanHecke.toCentralSchwartz (ω := ω) hZ hΞc hΞ hσc hσ hΞZ hσZ) :=
  fun _ _ h => NonarchimedeanHecke.ext fun g =>
    congrArg (fun f : CentralSchwartz Ξ σ Z ω.toMonoidHom => (f : G → ℂ) g) h

/-- Density of `H(G, ζ)` in `C(G, ζ)` (the central-character form of Waldspurger III.6):
`Ξ` continuous, positive and `Z`-invariant, and `σ` continuous, nonnegative, `Z`-invariant,
bi-invariant under a compact open subgroup `K₀`, with sublevel sets `{σ ≤ N}` compact
modulo `Z`. -/
theorem NonarchimedeanHecke.denseRange_toCentralSchwartz (K₀ : CompactOpenSubgroup G)
    (hσK : ∀ k₁ ∈ K₀.toSubgroup, ∀ k₂ ∈ K₀.toSubgroup, ∀ g, σ (k₁ * g * k₂) = σ g)
    (hσN : ∀ N : ℝ, ∃ C : Set G, IsCompact C ∧ {g | σ g ≤ N} ⊆ (Z : Set G) * C) :
    DenseRange (NonarchimedeanHecke.toCentralSchwartz (ω := ω) hZ hΞc hΞ hσc hσ hΞZ hσZ) := by
  intro F
  have : Nonempty (CompactOpenSubgroup G) := ⟨K₀⟩
  obtain ⟨K, hFK⟩ := CentralSchwartz.mem_submodule_iff.mp (CentralSchwartz.coe_mem F)
  set L := K.inf K₀ with hL
  have hFL : (F : G → ℂ) ∈ CentralSchwartz.levelSubmodule Ξ σ Z ω.toMonoidHom L.toSubgroup :=
    CentralSchwartz.levelSubmodule_antitone (K.inf_le_left K₀) hFK
  let fL : CentralSchwartz.Level Ξ σ Z ω.toMonoidHom L :=
    (⟨(F : G → ℂ), hFL⟩ : CentralSchwartz.levelSubmodule Ξ σ Z ω.toMonoidHom L.toSubgroup)
  have hσL : ∀ h₁ ∈ L.toSubgroup, ∀ h₂ ∈ L.toSubgroup, ∀ g, σ (h₁ * g * h₂) = σ g :=
    fun h₁ h₁m h₂ h₂m g => hσK h₁ (K.inf_le_right K₀ h₁m) h₂ (K.inf_le_right K₀ h₂m) g
  have htrL : ∀ N : ℝ, truncate σ N (F : G → ℂ) ∈
      CentralSchwartz.levelSubmodule Ξ σ Z ω.toMonoidHom L.toSubgroup := fun N =>
    ⟨⟨IsBiInvariant.truncate hFL.1.1 hσL N,
      fun r => lt_of_le_of_lt (HarishChandraSchwartz.nu_truncate_le N r _) (hFL.1.2 r)⟩,
      (truncate_mem_centralCharacterTest hσZ K₀ hσK hσN hFK.1.1 hFK.2 N).2.2⟩
  let uL : ℕ → CentralSchwartz.Level Ξ σ Z ω.toMonoidHom L := fun n =>
    (⟨truncate σ n (F : G → ℂ), htrL n⟩ :
      CentralSchwartz.levelSubmodule Ξ σ Z ω.toMonoidHom L.toSubgroup)
  have hconv : Tendsto uL atTop (𝓝 fL) := by
    rw [(CentralSchwartz.Level.withSeminorms L).tendsto_nhds]
    intro r ε hε
    set C := (nu Ξ σ (r + 1) (F : G → ℂ)).toReal
    have hlim : Tendsto (fun n : ℕ => C * (1 / ((n : ℝ) + 1))) atTop (𝓝 (C * 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
    rw [mul_zero] at hlim
    filter_upwards [(tendsto_order.1 hlim).2 ε hε] with n hn
    refine lt_of_le_of_lt ?_ hn
    change (nu Ξ σ r (truncate σ n (F : G → ℂ) - (F : G → ℂ))).toReal ≤ _
    have hneg : truncate σ n (F : G → ℂ) - (F : G → ℂ) =
        -((F : G → ℂ) - truncate σ n (F : G → ℂ)) := (neg_sub _ _).symm
    rw [hneg, HarishChandraSchwartz.nu_neg]
    have hb := HarishChandraSchwartz.nu_sub_truncate_le (σ := σ) hΞ (Nat.cast_nonneg n) r
      (F : G → ℂ)
    have hfin : ENNReal.ofReal (1 + (n : ℝ))⁻¹ * nu Ξ σ (r + 1) (F : G → ℂ) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hFL.1.2 (r + 1)).ne
    refine le_trans (ENNReal.toReal_mono hfin hb) (le_of_eq ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity))]
    rw [one_div, add_comm (n : ℝ) 1, mul_comm]
  have hmap : Tendsto (fun n : ℕ => CentralSchwartz.ofLevel L (uL n)) atTop
      (𝓝 (CentralSchwartz.ofLevel L fL)) :=
    ((CentralSchwartz.continuous_ofLevel L).tendsto fL).comp hconv
  have hF : CentralSchwartz.ofLevel L fL = F := CentralSchwartz.ext fun _ => rfl
  rw [hF] at hmap
  refine mem_closure_of_tendsto hmap (Eventually.of_forall fun n => ?_)
  exact ⟨(⟨truncate σ n (F : G → ℂ),
    truncate_mem_centralCharacterTest hσZ K₀ hσK hσN hFK.1.1 hFK.2 n⟩ :
      CentralCharacterTest Z ω), CentralSchwartz.ext fun _ => rfl⟩

end Inclusion

end Langlands.TraceFormula.Ordinary
