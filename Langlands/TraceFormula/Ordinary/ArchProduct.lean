import Langlands.TraceFormula.Ordinary.Archimedean
import Langlands.TraceFormula.Ordinary.CentralTest
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! # Archimedean product tests and their mixed invariant derivatives -/

noncomputable section

open Function Langlands.RealReductive Langlands.HarishChandraSchwartz
open scoped ContDiff Manifold NNReal ENNReal ComplexConjugate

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

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "J" => 𝓘(ℝ, T.lieAlgebra)
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup I ∞ G := R.lieGroup ∞
private local instance : ChartedSpace T.lieAlgebra H := T.expChartedSpace
private local instance : LieGroup J ∞ H := T.lieGroup ∞

namespace Arch

def conjugate (f : smooth R) : smooth R :=
  ⟨fun g => conj (f.val g), Complex.conjCLE.contDiff.contMDiff.comp ((mem_smooth R).mp f.property)⟩

theorem mixed_conjugate (p : Words R) (f : smooth R) :
    mixed R p (conjugate R f) = conjugate R (mixed R p f) := by
  obtain ⟨l, r⟩ := p
  induction l with
  | nil =>
    induction r with
    | nil => rfl
    | cons X r ih =>
      change right R X (mixed R ([], r) (conjugate R f)) = _
      rw [ih]
      exact Subtype.ext (funext fun _ => deriv.star)
  | cons X l ih =>
    change left R X (mixed R (l, r) (conjugate R f)) = _
    rw [ih]
    exact Subtype.ext (funext fun _ => deriv.star)

variable (Z : Subgroup G) (ζ : Z →* Circle) (Ξ σ : G → ℝ)

theorem bound_conjugate (i : Words R × ℝ≥0) (f : smooth R) :
    bound R Ξ σ i (conjugate R f) = bound R Ξ σ i f := by
  rw [bound, mixed_conjugate]
  simp only [bound, nu, conjugate, ← ofReal_norm, Complex.norm_conj]

theorem conjugate_mem {f : G → ℂ} (hf : f ∈ weightedFunctions R Z ζ Ξ σ) :
    (fun g => conj (f g)) ∈ weightedFunctions R Z ζ⁻¹ Ξ σ := by
  obtain ⟨he, hs, hb⟩ := hf
  refine ⟨IsEquivariant.conj he, (conjugate R ⟨f, hs⟩).property, fun i => ?_⟩
  exact (bound_conjugate R Ξ σ i ⟨f, hs⟩).trans_lt (hb i)

end Arch

namespace ArchProduct

/-- Joint smoothness in the exponential charts on both factors. -/
def smooth : Submodule ℂ (G × H → ℂ) where
  carrier := {f | ContMDiff ((I).prod J) 𝓘(ℝ, ℂ) ∞ f}
  zero_mem' := contMDiff_const
  add_mem' hf hg := ContMDiff.add hf hg
  smul_mem' c _ hf := ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).contDiff.contMDiff.comp hf

theorem mem_smooth {f : G × H → ℂ} :
    f ∈ smooth R T ↔ ContMDiff ((I).prod J) 𝓘(ℝ, ℂ) ∞ f := Iff.rfl

def swap : smooth R T →ₗ[ℂ] smooth T R where
  toFun f := ⟨fun x => f.val x.swap,
    ((mem_smooth R T).mp f.property).comp (contMDiff_snd.prodMk contMDiff_fst)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def slice (y : H) : smooth R T →ₗ[ℂ] Arch.smooth R where
  toFun f := ⟨fun x => f.val (x, y),
    ((mem_smooth R T).mp f.property).comp (contMDiff_id.prodMk contMDiff_const)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tensor (f : Arch.smooth R) (g : Arch.smooth T) : smooth R T := by
  have h : ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1 * z.2) := contDiff_fst.mul contDiff_snd
  exact ⟨fun x => f.val x.1 * g.val x.2, h.contMDiff.comp
    ((((Arch.mem_smooth R).mp f.property).comp contMDiff_fst).prodMk_space
      (((Arch.mem_smooth T).mp g.property).comp contMDiff_snd))⟩

private theorem curve {q : (G × H) × ℝ → G}
    (hq : ContMDiff (((I).prod J).prod 𝓘(ℝ, ℝ)) I ∞ q) (f : smooth R T) :
    (fun x : G × H => deriv (fun s => f.val (q (x, s), x.2)) 0) ∈ smooth R T := by
  have h := ((mem_smooth R T).mp f.property).comp
    (hq.prodMk (contMDiff_snd.comp contMDiff_fst))
  intro x
  have hd := (h (x, 0)).mfderiv (m := ∞)
    (fun x : G × H => fun s : ℝ => f.val (q (x, s), x.2)) (fun _ => (0 : ℝ))
    contMDiffAt_const (by simp)
  simp only [mfderiv_eq_fderiv] at hd
  erw [inTangentCoordinates_model_space] at hd
  change ContMDiffAt ((I).prod J) 𝓘(ℝ, ℝ →L[ℝ] ℂ) ∞
    (fun x : G × H => fderiv ℝ (fun s : ℝ => f.val (q (x, s), x.2)) 0) x at hd
  have ha := hd.clm_apply (contMDiffAt_const (c := (1 : ℝ)))
  simpa only [fderiv_apply_one_eq_deriv] using ha

private theorem line (X : R.lieAlgebra) :
    ContMDiff (((I).prod J).prod 𝓘(ℝ, ℝ)) I ∞ (fun p : (G × H) × ℝ => R.exp (p.2 • X)) := by
  have h : ContDiff ℝ ∞ (fun s : ℝ => s • X) := contDiff_id.smul contDiff_const
  exact ((Arch.smooth_exp R).comp h.contMDiff).comp contMDiff_snd

private theorem smooth_first (p : Arch.Words R) (f : smooth R T) :
    (fun x : G × H => (Arch.mixed R p (slice R T x.2 f)).val x.1) ∈ smooth R T := by
  obtain ⟨l, r⟩ := p
  induction l with
  | nil =>
    induction r with
    | nil => exact f.property
    | cons X r ih =>
      exact curve R T ((line R T X).mul (contMDiff_fst.comp contMDiff_fst)) ⟨_, ih⟩
  | cons X l ih =>
    exact curve R T ((contMDiff_fst.comp contMDiff_fst).mul (line R T X)) ⟨_, ih⟩

def first (p : Arch.Words R) : Module.End ℂ (smooth R T) where
  toFun f := ⟨_, smooth_first R T p f⟩
  map_add' f g := Subtype.ext (funext fun x => congrArg (fun v : Arch.smooth R => v.val x.1)
    (((Arch.mixed R p).comp (slice R T x.2)).map_add f g))
  map_smul' c f := Subtype.ext (funext fun x => congrArg (fun v : Arch.smooth R => v.val x.1)
    (((Arch.mixed R p).comp (slice R T x.2)).map_smul c f))

/-- Apply the second group words, then the first group words. -/
def mixed (p : Arch.Words R) (q : Arch.Words T) : Module.End ℂ (smooth R T) :=
  (first R T p).comp ((swap T R).comp ((first T R q).comp (swap R T)))

theorem first_tensor (p : Arch.Words R) (f : Arch.smooth R) (g : Arch.smooth T) :
    first R T p (tensor R T f g) = tensor R T (Arch.mixed R p f) g := by
  apply Subtype.ext
  funext x
  have e : slice R T x.2 (tensor R T f g) = g.val x.2 • f :=
    Subtype.ext (funext fun _ => mul_comm _ _)
  change (Arch.mixed R p (slice R T x.2 (tensor R T f g))).val x.1 = _
  rw [e, map_smul]
  exact mul_comm _ _

theorem swap_tensor (f : Arch.smooth R) (g : Arch.smooth T) :
    swap R T (tensor R T f g) = tensor T R g f :=
  Subtype.ext (funext fun _ => mul_comm _ _)

theorem mixed_tensor (p : Arch.Words R) (q : Arch.Words T)
    (f : Arch.smooth R) (g : Arch.smooth T) :
    mixed R T p q (tensor R T f g) = tensor R T (Arch.mixed R p f) (Arch.mixed T q g) := by
  simp only [mixed, LinearMap.comp_apply, swap_tensor, first_tensor]

abbrev Index := (Arch.Words R × ℝ≥0) × (Arch.Words T × ℝ≥0)

variable (Z : Subgroup G) (ζ : Z →* Circle) (Y : Subgroup H) (η : Y →* Circle)
  (Ξ σ : G → ℝ) (Ψ τ : H → ℝ)

/-- Weighted supremum of the joint mixed derivative, with independent exponents. -/
def bound (i : Index R T) (f : smooth R T) : ℝ≥0∞ :=
  ⨆ x : G × H, ‖(mixed R T i.1.1 i.2.1 f).val x‖ₑ *
    (weight Ξ σ i.1.2 x.1 * weight Ψ τ i.2.2 x.2)

theorem bound_add (i : Index R T) (f g : smooth R T) :
    bound R T Ξ σ Ψ τ i (f + g) ≤ bound R T Ξ σ Ψ τ i f + bound R T Ξ σ Ψ τ i g := by
  unfold bound
  refine iSup_le fun x => ?_
  rw [map_add, Submodule.coe_add, Pi.add_apply]
  refine (mul_le_mul_of_nonneg_right (enorm_add_le _ _) zero_le).trans ?_
  rw [add_mul]
  exact add_le_add (le_iSup_of_le x le_rfl) (le_iSup_of_le x le_rfl)

theorem bound_smul (i : Index R T) (c : ℂ) (f : smooth R T) :
    bound R T Ξ σ Ψ τ i (c • f) = ‖c‖ₑ * bound R T Ξ σ Ψ τ i f := by
  simp only [bound, map_smul, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
    enorm_mul, ENNReal.mul_iSup, mul_assoc]

theorem bound_tensor (i : Index R T) (f : Arch.smooth R) (g : Arch.smooth T) :
    bound R T Ξ σ Ψ τ i (tensor R T f g) =
      Arch.bound R Ξ σ i.1 f * Arch.bound T Ψ τ i.2 g := by
  rw [bound, mixed_tensor]
  simp only [tensor, enorm_mul, Arch.bound, nu, iSup_prod, ENNReal.iSup_mul, ENNReal.mul_iSup]
  rw [iSup_comm]
  apply iSup_congr
  intro x
  apply iSup_congr
  intro y
  exact mul_mul_mul_comm _ _ _ _

def weighted : Submodule ℂ (G × H → ℂ) where
  carrier := {f | f ∈ equivariantSpace (Z.prod Y) (prodCharacter ζ η) ∧
    ∃ hf : f ∈ smooth R T, ∀ i, bound R T Ξ σ Ψ τ i ⟨f, hf⟩ < ⊤}
  zero_mem' := by
    refine ⟨zero_mem _, zero_mem _, fun i => ?_⟩
    change bound R T Ξ σ Ψ τ i 0 < ⊤
    simp [bound]
  add_mem' {f g} hf hg := by
    obtain ⟨ef, hf, pf⟩ := hf
    obtain ⟨eg, hg, pg⟩ := hg
    exact ⟨add_mem ef eg, add_mem hf hg, fun i =>
      (bound_add R T Ξ σ Ψ τ i ⟨f, hf⟩ ⟨g, hg⟩).trans_lt (ENNReal.add_lt_top.mpr ⟨pf i, pg i⟩)⟩
  smul_mem' c f hf := by
    obtain ⟨ef, hf, pf⟩ := hf
    refine ⟨Submodule.smul_mem _ c ef, Submodule.smul_mem _ c hf, fun i => ?_⟩
    change bound R T Ξ σ Ψ τ i (c • (⟨f, hf⟩ : smooth R T)) < ⊤
    rw [bound_smul]
    exact ENNReal.mul_lt_top enorm_lt_top (pf i)

local notation "W" => weighted R T Z ζ Y η Ξ σ Ψ τ

theorem tensor_mem {f : G → ℂ} {g : H → ℂ}
    (hf : f ∈ Arch.weightedFunctions R Z ζ Ξ σ)
    (hg : g ∈ Arch.weightedFunctions T Y η Ψ τ) :
    (fun x : G × H => f x.1 * g x.2) ∈ W := by
  obtain ⟨ef, hf, pf⟩ := hf
  obtain ⟨eg, hg, pg⟩ := hg
  refine ⟨IsEquivariant.tensor ef eg, (tensor R T ⟨f, hf⟩ ⟨g, hg⟩).property, fun i => ?_⟩
  exact (bound_tensor R T Ξ σ Ψ τ i ⟨f, hf⟩ ⟨g, hg⟩).trans_lt
    (ENNReal.mul_lt_top (pf i.1) (pg i.2))

def asSmooth : W →ₗ[ℂ] smooth R T :=
  Submodule.inclusion fun _ h => h.2.choose

local notation "D" => asSmooth R T Z ζ Y η Ξ σ Ψ τ

theorem bound_ne_top (i : Index R T) (f : W) :
    bound R T Ξ σ Ψ τ i (D f) ≠ ⊤ := (f.property.2.choose_spec i).ne

def seminorms : SeminormFamily ℂ W (Index R T) := fun i =>
  Seminorm.of (fun f => (bound R T Ξ σ Ψ τ i (D f)).toReal)
    (fun f g => by
      have h := bound_ne_top R T Z ζ Y η Ξ σ Ψ τ i
      rw [map_add, ← ENNReal.toReal_add (h f) (h g)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h f, h g⟩) (bound_add R T Ξ σ Ψ τ i _ _))
    (fun c f => by rw [map_smul, bound_smul, ENNReal.toReal_mul, toReal_enorm])

/-- The full smooth product space equipped with mixed derivative seminorms. -/
def schwartz : TestModel (G × H) where
  carrier := W
  finalTopology := (seminorms R T Z ζ Y η Ξ σ Ψ τ).moduleFilterBasis.topology

def family : SeminormFamily ℂ (schwartz R T Z ζ Y η Ξ σ Ψ τ).Tests (Index R T) :=
  seminorms R T Z ζ Y η Ξ σ Ψ τ

theorem withSeminorms : WithSeminorms (family R T Z ζ Y η Ξ σ Ψ τ) := by
  let M := schwartz R T Z ζ Y η Ξ σ Ψ τ
  have e : M.topology = M.finalTopology := by
    let : TopologicalSpace M.Tests := M.finalTopology
    have h : WithSeminorms (family R T Z ζ Y η Ξ σ Ψ τ) := ⟨rfl⟩
    exact le_antisymm (sInf_le ⟨le_rfl, h.isTopologicalAddGroup, h.continuousSMul,
      h.toLocallyConvexSpace⟩) M.final_le
  exact ⟨e⟩

private theorem continuousAt_zero_of_seminorms
    {E F ι : Type*} [TopologicalSpace E] [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    {q : SeminormFamily ℂ F ι} (hq : WithSeminorms q)
    {f : E → F} {x : E} (h : f x = 0) (hc : ∀ i, Continuous fun y => q i (f y)) :
    ContinuousAt f x := by
  have := hq.isTopologicalAddGroup
  rw [ContinuousAt, h, q.withSeminorms_iff_nhds_eq_iInf.mp hq]
  simp only [Filter.tendsto_iInf, Filter.tendsto_comap_iff]
  intro i
  have hi := ((hc i).continuousAt (x := x)).tendsto
  simp only [h, map_zero] at hi
  exact hi

theorem continuous_biadditive
    {E F P ι : Type*}
    [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [AddCommGroup P] [Module ℂ P] [TopologicalSpace P] [IsTopologicalAddGroup P]
    {q : SeminormFamily ℂ P ι} (hq : WithSeminorms q) (f : E →+ F →+ P)
    (hc : ∀ i, Continuous fun x : E × F => q i (f x.1 x.2)) :
    Continuous fun x : E × F => f x.1 x.2 := by
  refine continuous_of_continuousAt_zero₂ f ?_ (fun x => ?_) (fun y => ?_)
  · exact continuousAt_zero_of_seminorms hq (map_zero _) hc
  · exact continuousAt_zero_of_seminorms hq (map_zero _)
      fun i => (hc i).comp (continuous_const.prodMk continuous_id)
  · exact continuousAt_zero_of_seminorms hq (by simp)
      fun i => (hc i).comp (continuous_id.prodMk continuous_const)

end ArchProduct

universe a b c e

variable (Z : Subgroup G) (ζ : Z →* Circle) (Y : Subgroup H) (η : Y →* Circle)
  {C : Type a} [Ring C] [Algebra ℝ C] [FiniteDimensional ℝ C]
  [TopologicalSpace C] [IsModuleTopology ℝ C]
  {Q : Type b} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  (π : G →* Q) {S : RealReductiveGroup C Q} (d : S.IwasawaCoordinates)
  {D : Type c} [Ring D] [Algebra ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace D] [IsModuleTopology ℝ D]
  {P : Type e} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  (ρ : H →* P) {U : RealReductiveGroup D P} (k : U.IwasawaCoordinates)

open RealReductiveGroup

local notation "M₁" => archSchwartz R Z ζ π d
local notation "M₂" => archSchwartz T Y η ρ k

/-- Complex conjugation reverses the central character and preserves every seminorm. -/
def archSchwartzConj : (M₁).Tests →ₗ⋆[ℂ] (archSchwartz R Z ζ⁻¹ π d).Tests where
  toFun f := TestModel.test _ _ (Arch.conjugate_mem R Z ζ _ _ (TestModel.mem f))
  map_add' f g := TestModel.ext fun x => map_add (starRingEnd ℂ) (f x) (g x)
  map_smul' z f := TestModel.ext fun x => map_mul (starRingEnd ℂ) z (f x)

theorem continuous_archSchwartzConj : Continuous (archSchwartzConj R Z ζ π d) := by
  refine WithSeminorms.continuous_of_continuous_comp (archSchwartz_withSeminorms R Z ζ⁻¹ π d)
    _ fun i => ?_
  have he : ((archSchwartzSeminorms R Z ζ⁻¹ π d i).comp (archSchwartzConj R Z ζ π d)) =
      archSchwartzSeminorms R Z ζ π d i := by
    ext f
    exact congrArg ENNReal.toReal (Arch.bound_conjugate R (sphericalXi d ∘ π) (S.cartanLength ∘ π)
      i (Arch.asSmooth R Z ζ _ _ f))
  rw [he]
  exact (archSchwartz_withSeminorms R Z ζ π d).continuous_seminorm i

/-- The product Schwartz space for the two quotient realizations. -/
abbrev archSchwartzProduct : TestModel (G × H) :=
  ArchProduct.schwartz R T Z ζ Y η (sphericalXi d ∘ π) (S.cartanLength ∘ π)
    (sphericalXi k ∘ ρ) (U.cartanLength ∘ ρ)

local notation "M₁₂" => archSchwartzProduct R T Z ζ Y η π d ρ k

def archSchwartzTensor : (M₁).Tests →+ (M₂).Tests →+ (M₁₂).Tests where
  toFun f := {
    toFun := fun g => TestModel.test _ _
      (ArchProduct.tensor_mem R T Z ζ Y η _ _ _ _ (TestModel.mem f) (TestModel.mem g))
    map_zero' := TestModel.ext fun x => mul_zero (f x.1)
    map_add' := fun g h => TestModel.ext fun x => mul_add (f x.1) (g x.2) (h x.2) }
  map_zero' := AddMonoidHom.ext fun g => TestModel.ext fun x => zero_mul (g x.2)
  map_add' f h := AddMonoidHom.ext fun g =>
    TestModel.ext fun x => add_mul (f x.1) (h x.1) (g x.2)

@[simp] theorem archSchwartzTensor_apply (f : (M₁).Tests) (g : (M₂).Tests) (x : G × H) :
    archSchwartzTensor R T Z ζ Y η π d ρ k f g x = f x.1 * g x.2 := rfl

theorem archSchwartzTensor_seminorm (i : ArchProduct.Index R T) (f : (M₁).Tests) (g : (M₂).Tests) :
    ArchProduct.family R T Z ζ Y η (sphericalXi d ∘ π) (S.cartanLength ∘ π)
      (sphericalXi k ∘ ρ) (U.cartanLength ∘ ρ) i (archSchwartzTensor R T Z ζ Y η π d ρ k f g) =
    archSchwartzSeminorms R Z ζ π d i.1 f * archSchwartzSeminorms T Y η ρ k i.2 g :=
  (congrArg ENNReal.toReal (ArchProduct.bound_tensor R T (sphericalXi d ∘ π) (S.cartanLength ∘ π)
    (sphericalXi k ∘ ρ) (U.cartanLength ∘ ρ) i (Arch.asSmooth R Z ζ _ _ f)
    (Arch.asSmooth T Y η _ _ g))).trans ENNReal.toReal_mul

theorem continuous_archSchwartzTensor :
    Continuous fun x : (M₁).Tests × (M₂).Tests => archSchwartzTensor R T Z ζ Y η π d ρ k x.1 x.2 := by
  refine ArchProduct.continuous_biadditive (ArchProduct.withSeminorms R T Z ζ Y η
    (sphericalXi d ∘ π) (S.cartanLength ∘ π) (sphericalXi k ∘ ρ) (U.cartanLength ∘ ρ)) _ fun i => ?_
  simp only [archSchwartzTensor_seminorm]
  exact (((archSchwartz_withSeminorms R Z ζ π d).continuous_seminorm i.1).comp continuous_fst).mul
    (((archSchwartz_withSeminorms T Y η ρ k).continuous_seminorm i.2).comp continuous_snd)

/-- The conjugate tensor on two copies of the group. -/
def archSchwartzTensorConj (f g : (M₁).Tests) :
    (archSchwartzProduct R R Z ζ Z ζ⁻¹ π d π d).Tests :=
  archSchwartzTensor R R Z ζ Z ζ⁻¹ π d π d f (archSchwartzConj R Z ζ π d g)

@[simp] theorem archSchwartzTensorConj_apply (f g : (M₁).Tests) (x : G × G) :
    archSchwartzTensorConj R Z ζ π d f g x = f x.1 * conj (g x.2) := rfl

theorem continuous_archSchwartzTensorConj :
    Continuous fun x : (M₁).Tests × (M₁).Tests => archSchwartzTensorConj R Z ζ π d x.1 x.2 :=
  (continuous_archSchwartzTensor R R Z ζ Z ζ⁻¹ π d π d).comp
    (continuous_fst.prodMk ((continuous_archSchwartzConj R Z ζ π d).comp continuous_snd))

end Langlands.TraceFormula.Ordinary
