import Langlands.TraceFormula.Ordinary.ArchProductInclusion
import Langlands.TraceFormula.Ordinary.ArchWeightApproximation
import Langlands.Analysis.CompactManifoldVectorIntegral

/-! # Differentiation of compact averages on a product of two real reductive groups -/

noncomputable section

open MeasureTheory TopologicalSpace Topology Function Set Langlands.RealReductive
open scoped ContDiff Manifold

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

namespace ArchProduct

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "J" => 𝓘(ℝ, T.lieAlgebra)
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup I ∞ G := R.lieGroup ∞
private local instance : ChartedSpace T.lieAlgebra H := T.expChartedSpace
private local instance : LieGroup J ∞ H := T.lieGroup ∞

/-! ## Derivatives along smooth curves -/

section Curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {HP : Type*}
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ E HP} {P : Type*} [TopologicalSpace P]
  [ChartedSpace HP P] [IsManifold IP ∞ P]

/-- The derivative at `0` along a smooth family of curves of a smooth function is smooth. -/
theorem contMDiff_curveDeriv {f : P → ℂ} (hf : ContMDiff IP 𝓘(ℝ, ℂ) ∞ f)
    {q : P × ℝ → P} (hq : ContMDiff (IP.prod 𝓘(ℝ, ℝ)) IP ∞ q) :
    ContMDiff IP 𝓘(ℝ, ℂ) ∞ (fun x => deriv (fun s => f (q (x, s))) 0) := by
  have h := hf.comp hq
  intro x
  have hd := (h (x, 0)).mfderiv (m := ∞)
    (fun x : P => fun s : ℝ => f (q (x, s))) (fun _ => (0 : ℝ))
    contMDiffAt_const (by simp)
  simp only [mfderiv_eq_fderiv] at hd
  erw [inTangentCoordinates_model_space] at hd
  change ContMDiffAt IP 𝓘(ℝ, ℝ →L[ℝ] ℂ) ∞
    (fun x : P => fderiv ℝ (fun s : ℝ => f (q (x, s))) 0) x at hd
  have ha := hd.clm_apply (contMDiffAt_const (c := (1 : ℝ)))
  simpa only [fderiv_apply_one_eq_deriv] using ha

omit [IsManifold IP ∞ P] in
/-- One-parameter subgroups depend smoothly on a smooth real parameter. -/
theorem contMDiff_exp_smul (X : R.lieAlgebra) {v : P → ℝ}
    (hv : ContMDiff IP 𝓘(ℝ, ℝ) ∞ v) : ContMDiff IP I ∞ (fun z => R.exp (v z • X)) := by
  have h : ContDiff ℝ ∞ (fun s : ℝ => s • X) := contDiff_id.smul contDiff_const
  exact (Arch.smooth_exp R).comp (h.contMDiff.comp hv)

end Curve

/-! ## Invariant derivatives of functions on the product -/

/-- Left invariant derivative along `X` in the first variable. -/
def leftFst (X : R.lieAlgebra) (f : G × H → ℂ) : G × H → ℂ :=
  fun x => deriv (fun s : ℝ => f (x.1 * R.exp (s • X), x.2)) 0

/-- Right invariant derivative along `X` in the first variable. -/
def rightFst (X : R.lieAlgebra) (f : G × H → ℂ) : G × H → ℂ :=
  fun x => deriv (fun s : ℝ => f (R.exp (s • X) * x.1, x.2)) 0

/-- Left invariant derivative along `Y` in the second variable. -/
def leftSnd (Y : T.lieAlgebra) (f : G × H → ℂ) : G × H → ℂ :=
  fun x => deriv (fun s : ℝ => f (x.1, x.2 * T.exp (s • Y))) 0

/-- Right invariant derivative along `Y` in the second variable. -/
def rightSnd (Y : T.lieAlgebra) (f : G × H → ℂ) : G × H → ℂ :=
  fun x => deriv (fun s : ℝ => f (x.1, T.exp (s • Y) * x.2)) 0

/-- The word operator in the first variable, in the order of `Arch.mixed`. -/
def opFst (p : Arch.Words R) : (G × H → ℂ) → G × H → ℂ :=
  p.1.foldr (fun X D => leftFst R X ∘ D) (p.2.foldr (fun X D => rightFst R X ∘ D) id)

/-- The word operator in the second variable, in the order of `Arch.mixed`. -/
def opSnd (q : Arch.Words T) : (G × H → ℂ) → G × H → ℂ :=
  q.1.foldr (fun Y D => leftSnd T Y ∘ D) (q.2.foldr (fun Y D => rightSnd T Y ∘ D) id)

theorem first_val (p : Arch.Words R) (F : smooth R T) :
    (first R T p F).val = opFst R p F.val := by
  obtain ⟨l, r⟩ := p
  induction l with
  | cons X l ih =>
    change leftFst R X (first R T (l, r) F).val = _
    rw [ih]
    rfl
  | nil =>
    induction r with
    | nil => rfl
    | cons X r ih =>
      change rightFst R X (first R T ([], r) F).val = _
      rw [ih]
      rfl

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem opFst_swap (q : Arch.Words T) (f : G × H → ℂ) (z : H × G) :
    opFst T q (f ∘ Prod.swap) z = opSnd T q f z.swap := by
  obtain ⟨l, r⟩ := q
  induction l generalizing z with
  | cons Y l ih =>
    change deriv (fun s : ℝ => opFst T (l, r) (f ∘ Prod.swap) (z.1 * T.exp (s • Y), z.2)) 0 =
      deriv (fun s : ℝ => opSnd T (l, r) f (z.2, z.1 * T.exp (s • Y))) 0
    simp only [ih]
    rfl
  | nil =>
    induction r generalizing z with
    | nil => rfl
    | cons Y r ih =>
      change deriv (fun s : ℝ => opFst T ([], r) (f ∘ Prod.swap) (T.exp (s • Y) * z.1, z.2)) 0 =
        deriv (fun s : ℝ => opSnd T ([], r) f (z.2, T.exp (s • Y) * z.1)) 0
      simp only [ih]
      rfl

/-- The joint mixed derivative is the composite of the two word operators. -/
theorem mixed_val (p : Arch.Words R) (q : Arch.Words T) (F : smooth R T) :
    (mixed R T p q F).val = opFst R p (opSnd T q F.val) := by
  change (first R T p (swap T R (first T R q (swap R T F)))).val = _
  rw [first_val]
  congr 1
  funext x
  change (first T R q (swap R T F)).val x.swap = _
  rw [first_val]
  exact opFst_swap T q F.val x.swap

/-! ## Smooth families -/

section Family

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {N : Type*}
  [TopologicalSpace N] [ChartedSpace EN N]

/-- Apply an operator on functions of `G × H` to each member of a family indexed by `N`. -/
def fam (D : (G × H → ℂ) → G × H → ℂ) (h : (G × H) × N → ℂ) : (G × H) × N → ℂ :=
  fun z => D (fun x => h (x, z.2)) z.1

variable [IsManifold 𝓘(ℝ, EN) ∞ N]

theorem contMDiff_fam_leftFst (X : R.lieAlgebra) {h : (G × H) × N → ℂ}
    (hh : ContMDiff (((I).prod J).prod 𝓘(ℝ, EN)) 𝓘(ℝ, ℂ) ∞ h) :
    ContMDiff (((I).prod J).prod 𝓘(ℝ, EN)) 𝓘(ℝ, ℂ) ∞ (fam (leftFst R X) h) := by
  have hq : ContMDiff ((((I).prod J).prod 𝓘(ℝ, EN)).prod 𝓘(ℝ, ℝ)) (((I).prod J).prod 𝓘(ℝ, EN)) ∞
      (fun w : ((G × H) × N) × ℝ => ((w.1.1.1 * R.exp (w.2 • X), w.1.1.2), w.1.2)) := by
    refine ((ContMDiff.mul ?_ (contMDiff_exp_smul R X contMDiff_snd)).prodMk ?_).prodMk ?_
    · exact contMDiff_fst.comp (contMDiff_fst.comp contMDiff_fst)
    · exact contMDiff_snd.comp (contMDiff_fst.comp contMDiff_fst)
    · exact contMDiff_snd.comp contMDiff_fst
  exact contMDiff_curveDeriv hh hq

theorem contMDiff_fam_rightFst (X : R.lieAlgebra) {h : (G × H) × N → ℂ}
    (hh : ContMDiff (((I).prod J).prod 𝓘(ℝ, EN)) 𝓘(ℝ, ℂ) ∞ h) :
    ContMDiff (((I).prod J).prod 𝓘(ℝ, EN)) 𝓘(ℝ, ℂ) ∞ (fam (rightFst R X) h) := by
  have hq : ContMDiff ((((I).prod J).prod 𝓘(ℝ, EN)).prod 𝓘(ℝ, ℝ)) (((I).prod J).prod 𝓘(ℝ, EN)) ∞
      (fun w : ((G × H) × N) × ℝ => ((R.exp (w.2 • X) * w.1.1.1, w.1.1.2), w.1.2)) := by
    refine ((ContMDiff.mul (contMDiff_exp_smul R X contMDiff_snd) ?_).prodMk ?_).prodMk ?_
    · exact contMDiff_fst.comp (contMDiff_fst.comp contMDiff_fst)
    · exact contMDiff_snd.comp (contMDiff_fst.comp contMDiff_fst)
    · exact contMDiff_snd.comp contMDiff_fst
  exact contMDiff_curveDeriv hh hq

theorem contMDiff_fam_leftSnd (Y : T.lieAlgebra) {h : (G × H) × N → ℂ}
    (hh : ContMDiff (((I).prod J).prod 𝓘(ℝ, EN)) 𝓘(ℝ, ℂ) ∞ h) :
    ContMDiff (((I).prod J).prod 𝓘(ℝ, EN)) 𝓘(ℝ, ℂ) ∞ (fam (leftSnd T Y) h) := by
  have hq : ContMDiff ((((I).prod J).prod 𝓘(ℝ, EN)).prod 𝓘(ℝ, ℝ)) (((I).prod J).prod 𝓘(ℝ, EN)) ∞
      (fun w : ((G × H) × N) × ℝ => ((w.1.1.1, w.1.1.2 * T.exp (w.2 • Y)), w.1.2)) := by
    refine ((ContMDiff.prodMk ?_ (ContMDiff.mul ?_ (contMDiff_exp_smul T Y contMDiff_snd)))).prodMk ?_
    · exact contMDiff_fst.comp (contMDiff_fst.comp contMDiff_fst)
    · exact contMDiff_snd.comp (contMDiff_fst.comp contMDiff_fst)
    · exact contMDiff_snd.comp contMDiff_fst
  exact contMDiff_curveDeriv hh hq

theorem contMDiff_fam_rightSnd (Y : T.lieAlgebra) {h : (G × H) × N → ℂ}
    (hh : ContMDiff (((I).prod J).prod 𝓘(ℝ, EN)) 𝓘(ℝ, ℂ) ∞ h) :
    ContMDiff (((I).prod J).prod 𝓘(ℝ, EN)) 𝓘(ℝ, ℂ) ∞ (fam (rightSnd T Y) h) := by
  have hq : ContMDiff ((((I).prod J).prod 𝓘(ℝ, EN)).prod 𝓘(ℝ, ℝ)) (((I).prod J).prod 𝓘(ℝ, EN)) ∞
      (fun w : ((G × H) × N) × ℝ => ((w.1.1.1, T.exp (w.2 • Y) * w.1.1.2), w.1.2)) := by
    refine ((ContMDiff.prodMk ?_ (ContMDiff.mul (contMDiff_exp_smul T Y contMDiff_snd) ?_))).prodMk ?_
    · exact contMDiff_fst.comp (contMDiff_fst.comp contMDiff_fst)
    · exact contMDiff_snd.comp (contMDiff_fst.comp contMDiff_fst)
    · exact contMDiff_snd.comp contMDiff_fst
  exact contMDiff_curveDeriv hh hq

theorem contMDiff_fam_opFst (p : Arch.Words R) {h : (G × H) × N → ℂ}
    (hh : ContMDiff (((I).prod J).prod 𝓘(ℝ, EN)) 𝓘(ℝ, ℂ) ∞ h) :
    ContMDiff (((I).prod J).prod 𝓘(ℝ, EN)) 𝓘(ℝ, ℂ) ∞ (fam (opFst R p) h) := by
  obtain ⟨l, r⟩ := p
  induction l with
  | cons X l ih => exact contMDiff_fam_leftFst R T X ih
  | nil =>
    induction r with
    | nil => exact hh
    | cons X r ih => exact contMDiff_fam_rightFst R T X ih

theorem contMDiff_fam_opSnd (q : Arch.Words T) {h : (G × H) × N → ℂ}
    (hh : ContMDiff (((I).prod J).prod 𝓘(ℝ, EN)) 𝓘(ℝ, ℂ) ∞ h) :
    ContMDiff (((I).prod J).prod 𝓘(ℝ, EN)) 𝓘(ℝ, ℂ) ∞ (fam (opSnd T q) h) := by
  obtain ⟨l, r⟩ := q
  induction l with
  | cons Y l ih => exact contMDiff_fam_leftSnd R T Y ih
  | nil =>
    induction r with
    | nil => exact hh
    | cons Y r ih => exact contMDiff_fam_rightSnd R T Y ih

/-! ## Weighted averages of families -/

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ] (a : C(X, ℂ)) (j : C(X, N))

/-- The weighted average `x ↦ ∫ a(m) h(x, j(m)) dμ(m)` of a family. -/
def avg (h : (G × H) × N → ℂ) : G × H → ℂ := fun x => ∫ m, a m * h (x, j m) ∂μ

theorem contMDiff_avg {h : (G × H) × N → ℂ}
    (hh : ContMDiff (((I).prod J).prod 𝓘(ℝ, EN)) 𝓘(ℝ, ℂ) ∞ h) :
    ContMDiff ((I).prod J) 𝓘(ℝ, ℂ) ∞ (avg μ a j h) := by
  let cs : ChartedSpace (R.lieAlgebra × T.lieAlgebra) (G × H) :=
    prodChartedSpace R.lieAlgebra G T.lieAlgebra H
  have hM : IsManifold 𝓘(ℝ, R.lieAlgebra × T.lieAlgebra) ∞ (G × H) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod G H
  have hh' : ContMDiff (𝓘(ℝ, R.lieAlgebra × T.lieAlgebra).prod 𝓘(ℝ, EN)) 𝓘(ℝ, ℂ) ∞ h := by
    rw [modelWithCornersSelf_prod]
    exact hh
  have hs := (Langlands.Analysis.compactManifoldVectorIntegral X (R.lieAlgebra × T.lieAlgebra)
    (G × H) EN N ℂ μ a j h hh').2.1
  rw [modelWithCornersSelf_prod] at hs
  simp only [smul_eq_mul] at hs
  exact hs

omit [IsManifold 𝓘(ℝ, EN) ∞ N] in
theorem deriv_avg {h : (G × H) × N → ℂ}
    (hh : ContMDiff (((I).prod J).prod 𝓘(ℝ, EN)) 𝓘(ℝ, ℂ) ∞ h)
    {γ : ℝ → G × H} (hγ : ContMDiff 𝓘(ℝ, ℝ) ((I).prod J) ∞ γ) [IsManifold 𝓘(ℝ, EN) ∞ N] :
    deriv (fun s => avg μ a j h (γ s)) 0 = ∫ m, a m * deriv (fun s => h (γ s, j m)) 0 ∂μ := by
  have hh' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EN)) 𝓘(ℝ, ℂ) ∞
      (fun z : ℝ × N => h (γ z.1, z.2)) :=
    hh.comp ((hγ.comp contMDiff_fst).prodMk contMDiff_snd)
  have hd := (Langlands.Analysis.compactManifoldVectorIntegral X ℝ ℝ EN N ℂ μ a j _ hh').2.2.2 0 1
  simp only [mfderiv_eq_fderiv, smul_eq_mul] at hd
  exact hd

theorem leftFst_avg (X' : R.lieAlgebra) {h : (G × H) × N → ℂ}
    (hh : ContMDiff (((I).prod J).prod 𝓘(ℝ, EN)) 𝓘(ℝ, ℂ) ∞ h) :
    leftFst R X' (avg μ a j h) = avg μ a j (fam (leftFst R X') h) := by
  funext x
  have hγ : ContMDiff 𝓘(ℝ, ℝ) ((I).prod J) ∞ (fun s : ℝ => (x.1 * R.exp (s • X'), x.2)) :=
    (contMDiff_const.mul (contMDiff_exp_smul R X' contMDiff_id)).prodMk contMDiff_const
  exact deriv_avg R T μ a j hh hγ

theorem rightFst_avg (X' : R.lieAlgebra) {h : (G × H) × N → ℂ}
    (hh : ContMDiff (((I).prod J).prod 𝓘(ℝ, EN)) 𝓘(ℝ, ℂ) ∞ h) :
    rightFst R X' (avg μ a j h) = avg μ a j (fam (rightFst R X') h) := by
  funext x
  have hγ : ContMDiff 𝓘(ℝ, ℝ) ((I).prod J) ∞ (fun s : ℝ => (R.exp (s • X') * x.1, x.2)) :=
    ((contMDiff_exp_smul R X' contMDiff_id).mul contMDiff_const).prodMk contMDiff_const
  exact deriv_avg R T μ a j hh hγ

theorem leftSnd_avg (Y : T.lieAlgebra) {h : (G × H) × N → ℂ}
    (hh : ContMDiff (((I).prod J).prod 𝓘(ℝ, EN)) 𝓘(ℝ, ℂ) ∞ h) :
    leftSnd T Y (avg μ a j h) = avg μ a j (fam (leftSnd T Y) h) := by
  funext x
  have hγ : ContMDiff 𝓘(ℝ, ℝ) ((I).prod J) ∞ (fun s : ℝ => (x.1, x.2 * T.exp (s • Y))) :=
    contMDiff_const.prodMk (contMDiff_const.mul (contMDiff_exp_smul T Y contMDiff_id))
  exact deriv_avg R T μ a j hh hγ

theorem rightSnd_avg (Y : T.lieAlgebra) {h : (G × H) × N → ℂ}
    (hh : ContMDiff (((I).prod J).prod 𝓘(ℝ, EN)) 𝓘(ℝ, ℂ) ∞ h) :
    rightSnd T Y (avg μ a j h) = avg μ a j (fam (rightSnd T Y) h) := by
  funext x
  have hγ : ContMDiff 𝓘(ℝ, ℝ) ((I).prod J) ∞ (fun s : ℝ => (x.1, T.exp (s • Y) * x.2)) :=
    contMDiff_const.prodMk ((contMDiff_exp_smul T Y contMDiff_id).mul contMDiff_const)
  exact deriv_avg R T μ a j hh hγ

theorem opFst_avg (p : Arch.Words R) {h : (G × H) × N → ℂ}
    (hh : ContMDiff (((I).prod J).prod 𝓘(ℝ, EN)) 𝓘(ℝ, ℂ) ∞ h) :
    opFst R p (avg μ a j h) = avg μ a j (fam (opFst R p) h) := by
  obtain ⟨l, r⟩ := p
  induction l with
  | cons X' l ih =>
    change leftFst R X' (opFst R (l, r) (avg μ a j h)) = _
    rw [ih]
    exact leftFst_avg R T μ a j X' (contMDiff_fam_opFst R T (l, r) hh)
  | nil =>
    induction r with
    | nil => rfl
    | cons X' r ih =>
      change rightFst R X' (opFst R ([], r) (avg μ a j h)) = _
      rw [ih]
      exact rightFst_avg R T μ a j X' (contMDiff_fam_opFst R T ([], r) hh)

theorem opSnd_avg (q : Arch.Words T) {h : (G × H) × N → ℂ}
    (hh : ContMDiff (((I).prod J).prod 𝓘(ℝ, EN)) 𝓘(ℝ, ℂ) ∞ h) :
    opSnd T q (avg μ a j h) = avg μ a j (fam (opSnd T q) h) := by
  obtain ⟨l, r⟩ := q
  induction l with
  | cons Y l ih =>
    change leftSnd T Y (opSnd T (l, r) (avg μ a j h)) = _
    rw [ih]
    exact leftSnd_avg R T μ a j Y (contMDiff_fam_opSnd R T (l, r) hh)
  | nil =>
    induction r with
    | nil => rfl
    | cons Y r ih =>
      change rightSnd T Y (opSnd T ([], r) (avg μ a j h)) = _
      rw [ih]
      exact rightSnd_avg R T μ a j Y (contMDiff_fam_opSnd R T ([], r) hh)

end Family

/-! ## Two-sided averages in both factors -/

/-- A product of manifolds modelled on vector spaces is modelled on the product space. -/
theorem isManifold_self_prod {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (M M' : Type*) [TopologicalSpace M]
    [TopologicalSpace M'] [ChartedSpace E M] [ChartedSpace F M'] [IsManifold 𝓘(ℝ, E) ∞ M]
    [IsManifold 𝓘(ℝ, F) ∞ M'] :
    @IsManifold ℝ _ (E × F) _ _ (E × F) _ 𝓘(ℝ, E × F) ∞ (M × M') _
      (prodChartedSpace E M F M') := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod M M'

/-- Two-sided translates in both factors, as a family over `(G × G) × (H × H)`. -/
def biTranslate (f : G × H → ℂ) : (G × H) × ((G × G) × (H × H)) → ℂ :=
  fun z => f (z.2.1.1 * z.1.1 * z.2.1.2, z.2.2.1 * z.1.2 * z.2.2.2)

theorem contMDiff_biTranslate (F : smooth R T) :
    ContMDiff (((I).prod J).prod (((I).prod I).prod ((J).prod J))) 𝓘(ℝ, ℂ) ∞
      (biTranslate F.val) := by
  have h₁ : ContMDiff (((I).prod J).prod (((I).prod I).prod ((J).prod J))) I ∞
      (fun z : (G × H) × ((G × G) × (H × H)) => z.2.1.1 * z.1.1 * z.2.1.2) :=
    ((contMDiff_fst.comp (contMDiff_fst.comp contMDiff_snd)).mul
      (contMDiff_fst.comp contMDiff_fst)).mul
        (contMDiff_snd.comp (contMDiff_fst.comp contMDiff_snd))
  have h₂ : ContMDiff (((I).prod J).prod (((I).prod I).prod ((J).prod J))) J ∞
      (fun z : (G × H) × ((G × G) × (H × H)) => z.2.2.1 * z.1.2 * z.2.2.2) :=
    ((contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd)).mul
      (contMDiff_snd.comp contMDiff_fst)).mul
        (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd))
  exact ((mem_smooth R T).mp F.property).comp (h₁.prodMk h₂)

section BiAverage

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ]

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [CompactSpace X] [BorelSpace X]
  [IsFiniteMeasure μ] in
/-- The average `x ↦ ∫ a(m) f(g₁ x₁ g₂, h₁ x₂ h₂) dμ(m)`, where `j(m) = ((g₁, g₂), (h₁, h₂))`. -/
def biAverage (j : X → (G × G) × (H × H)) (a : X → ℂ) (f : G × H → ℂ) : G × H → ℂ :=
  fun x => ∫ m, a m * f ((j m).1.1 * x.1 * (j m).1.2, (j m).2.1 * x.2 * (j m).2.2) ∂μ

/-- Differentiation through two-sided averages: the kernels are continuous, and every mixed
derivative of an average is the average of the corresponding kernel. -/
theorem biAverage_calculus (j : C(X, (G × G) × (H × H))) (F : smooth R T) :
    (∀ (p : Arch.Words R) (q : Arch.Words T), Continuous (fun z : X × (G × H) =>
      fam (opFst R p ∘ opSnd T q) (biTranslate F.val) (z.2, j z.1))) ∧
    ∀ a : C(X, ℂ), ∃ hs : biAverage μ j a F.val ∈ smooth R T,
      ∀ (p : Arch.Words R) (q : Arch.Words T), (mixed R T p q ⟨_, hs⟩).val =
        fun x => ∫ m, a m * fam (opFst R p ∘ opSnd T q) (biTranslate F.val) (x, j m) ∂μ := by
  let c₁ : ChartedSpace (R.lieAlgebra × R.lieAlgebra) (G × G) :=
    prodChartedSpace R.lieAlgebra G R.lieAlgebra G
  let c₂ : ChartedSpace (T.lieAlgebra × T.lieAlgebra) (H × H) :=
    prodChartedSpace T.lieAlgebra H T.lieAlgebra H
  have m₁ : IsManifold 𝓘(ℝ, R.lieAlgebra × R.lieAlgebra) ∞ (G × G) := isManifold_self_prod G G
  have m₂ : IsManifold 𝓘(ℝ, T.lieAlgebra × T.lieAlgebra) ∞ (H × H) := isManifold_self_prod H H
  let c₃ : ChartedSpace ((R.lieAlgebra × R.lieAlgebra) × (T.lieAlgebra × T.lieAlgebra))
      ((G × G) × (H × H)) :=
    prodChartedSpace (R.lieAlgebra × R.lieAlgebra) (G × G) (T.lieAlgebra × T.lieAlgebra) (H × H)
  have m₃ : IsManifold 𝓘(ℝ, (R.lieAlgebra × R.lieAlgebra) × (T.lieAlgebra × T.lieAlgebra)) ∞
      ((G × G) × (H × H)) := isManifold_self_prod (G × G) (H × H)
  have hh : ContMDiff (((I).prod J).prod
      𝓘(ℝ, (R.lieAlgebra × R.lieAlgebra) × (T.lieAlgebra × T.lieAlgebra))) 𝓘(ℝ, ℂ) ∞
      (biTranslate F.val) := by
    rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod, modelWithCornersSelf_prod]
    exact contMDiff_biTranslate R T F
  have hk (p : Arch.Words R) (q : Arch.Words T) := contMDiff_fam_opFst R T p
    (contMDiff_fam_opSnd R T q hh)
  refine ⟨fun p q => (hk p q).continuous.comp
    (continuous_snd.prodMk (j.continuous.comp continuous_fst)), fun a => ?_⟩
  have e : biAverage μ j a F.val = avg μ a j (biTranslate F.val) := rfl
  refine ⟨e ▸ contMDiff_avg R T μ a j hh, fun p q => ?_⟩
  rw [mixed_val]
  change opFst R p (opSnd T q (avg μ a j (biTranslate F.val))) = _
  rw [opSnd_avg R T μ a j q hh, opFst_avg R T μ a j p (contMDiff_fam_opSnd R T q hh)]
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H] in
theorem biTranslate_one (f : G × H → ℂ) (x : G × H) :
    biTranslate f (x, ((1, 1), (1, 1))) = f x := by
  simp only [biTranslate, one_mul, mul_one]

/-- At the identity parameter the kernel is the mixed derivative itself. -/
theorem fam_biTranslate_one (F : smooth R T) (p : Arch.Words R) (q : Arch.Words T)
    (x : G × H) :
    fam (opFst R p ∘ opSnd T q) (biTranslate F.val) (x, ((1, 1), (1, 1))) =
      (mixed R T p q F).val x := by
  rw [mixed_val]
  have e : (fun y => biTranslate F.val (y, ((1, 1), (1, 1)))) = F.val :=
    funext fun y => biTranslate_one F.val y
  change opFst R p (opSnd T q (fun y => biTranslate F.val (y, ((1, 1), (1, 1))))) x = _
  rw [e]

end BiAverage

end ArchProduct

end Langlands.TraceFormula.Ordinary
