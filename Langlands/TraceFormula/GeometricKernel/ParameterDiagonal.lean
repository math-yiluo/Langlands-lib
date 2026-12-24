import Langlands.TraceFormula.GeometricKernel.RelativeIntegral
import Langlands.TraceFormula.TwistedParabolic.OrbitVolume

/-! # Change of parameter in the geometric diagonal -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation TwistedParabolic RestrictionSplitCentre
  TwistedParabolic.OrbitCones

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}
  [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) {θ : G ≅ G} (b : BasedAction i ν θ)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "R" => roots b.perm
local notation "ht" => height hi hK hρ
local notation "P₀" => fun I => parabolicRationalSubgroup F (Standard.parabolicHom i ν (R I))
local notation "B₀" => OrbitCones.dual hG hi hν D b
local notation "Γ₀" => OrbitCones.gamma hG hi hν D b
local notation "L₀" => project hG hi D b.perm
local notation "k₀" => fun I => kernel i ν hG (R I) θ
local notation "p₀" => relativePiece hG hi hν D b hK hρ
local notation "D₀" => relativeDiagonal hG hi hν D b hK hρ

/-- The top Gamma factor for a fixed displacement of the parameter. -/
def parameterGamma (J : Index b.perm) (t X : V T) (x : A) : ℂ :=
  (Γ₀ (ht x - t) X J Set.univ : ℂ)

local notation "g₀" => parameterGamma hG hi hν D b hK hρ

/-- The relative diagonal multiplied by the change-of-parameter cutoff. -/
def parameterIntegrand (J : Index b.perm) (t X : V T) (ω : A →* Circle) (f : A → ℂ)
    (s : Set A) (x : A) : ℂ := D₀ J t ω f s x * g₀ J t X x

local notation "u₀" => parameterIntegrand hG hi hν D b hK hρ
local notation "c₀" => fun I J t X (x : A) => (B₀ (ht x - t) I J : ℂ) * g₀ J t X x

omit [LocallyOfFiniteType G.X.hom] in
theorem parameterGamma_mul (J : Index b.perm) (t X : V T) {a : Γ} (ha : a ∈ P₀ J) (x : A) :
    g₀ J t X (a.val * x) = g₀ J t X x := by
  unfold parameterGamma
  apply congrArg (Int.cast : ℤ → ℂ)
  apply gamma_congr <;> simp only [map_sub, project_mul hG hi hν D b hK hρ J ha]

omit [LocallyOfFiniteType G.X.hom] in
theorem measurable_parameterGamma (J : Index b.perm) (t X : V T) :
    Measurable (g₀ J t X) := by
  let := orbitFintype hG hi b
  have hc : Continuous (fun x : A => L₀ J (ht x - t)) := by
    refine continuous_pi fun o => ?_
    simp only [map_sub, Pi.sub_apply]
    exact (continuous_orbitWeight_height hG hi hν D b hK hρ o.val).sub continuous_const
  unfold parameterGamma
  simp_rw [gamma_eq_gammaProd]
  exact (Analysis.ConeIntegral.measurable_gammaProd _ _ _).comp hc.measurable

private theorem finite_parameterTerm (hcut : CutoffBoundsStatement)
    (I J : Index b.perm) (t X : V T) (x : A) :
    {c : Cosets b.perm I | c₀ I J t X (c.out.val * x) ≠ 0}.Finite := by
  let C := displacementSize hG hi hν D b J X
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨q,hq⟩ := exists_dominating_shift hG hi hν D b I J C hC
  apply ((hcut F G hG T i hi ν hν D b.perm I K hK hρ (t + q)).2.2.2
    {x} isCompact_singleton).subset
  intro c hc
  refine ⟨x,rfl,?_⟩
  have hn : B₀ (ht (c.out.val * x) - t) I J * Γ₀ (ht (c.out.val * x) - t) X J Set.univ ≠ 0 := by
    intro hz
    apply hc
    simp only [parameterGamma, ← Int.cast_mul, hz, Int.cast_zero]
  have h := hq _ X le_rfl hn
  rw [← sub_add_eq_sub_sub] at h
  beta_reduce
  rw [h, Int.cast_one]
  exact one_ne_zero

theorem finite_parameterGamma (hcut : CutoffBoundsStatement) (J : Index b.perm) (t X : V T) (x : A) :
    {c : Cosets b.perm J | g₀ J t X (c.out.val * x) ≠ 0}.Finite := by
  simpa only [dual, ConeMatrices.signedDual, ConeMatrices.transition_diag, Int.cast_one,
    one_mul] using finite_parameterTerm hG hi hν D b hK hρ hcut J J t X x

variable {ω : AdelicGroupPoints F G →* Circle} {f : AdelicGroupPoints F G → ℂ}
  {s : Set (AdelicGroupPoints F G)}
  (hk : ∀ I : Index b.perm, ∀ a ∈ parabolic i ν (roots b.perm I), ∀ x : AdelicGroupPoints F G,
    kernel i ν hG (roots b.perm I) θ ω f s (a * x) (a * x) =
      kernel i ν hG (roots b.perm I) θ ω f s x x)

theorem measurable_parameterIntegrand
    (hc : ∀ I : Index b.perm, Continuous (Function.uncurry (k₀ I ω f s)))
    (J : Index b.perm) (t X : V T) : Measurable (u₀ J t X ω f s) :=
  (measurable_relativeDiagonal hG hi hν D b hK hρ hc J t).mul
    (measurable_parameterGamma hG hi hν D b hK hρ J t X)

include hk

theorem parameterIntegrand_mul (J : Index b.perm) (t X : V T) {a : Γ} (ha : a ∈ P₀ J) (x : A) :
    u₀ J t X ω f s (a.val * x) = u₀ J t X ω f s x := by
  unfold parameterIntegrand
  rw [relativeDiagonal_mul hG hi hν D b hK hρ hk J t ha,
    parameterGamma_mul hG hi hν D b hK hρ J t X ha]

private theorem regroup_parameterPiece (hcut : CutoffBoundsStatement)
    (I J : Index b.perm) (t X : V T) (x : A) :
    parabolicDiagonal Γ (parabolic i ν (R I)) (c₀ I J t X) (k₀ I ω f s) x =
      ∑' c : Cosets b.perm J,
        (∑' d : NestedCosets (P₀ I) (P₀ J), p₀ I J t ω f s (d.out.val.val * (c.out.val * x))) *
          g₀ J t X (c.out.val * x) := by
  by_cases hIJ : I ⊆ J
  · have hle : P₀ I ≤ P₀ J := by
      apply parabolicRationalSubgroup_mono hG hi hν _ (roots_subset b.perm J)
      rintro _ ⟨hα,ho⟩
      exact ⟨hα,hIJ ho⟩
    let u (a : Γ) := p₀ I J t ω f s (a.val * x)
    let v (a : Γ) := g₀ J t X (a.val * x)
    have hu : ∀ a ∈ P₀ I, ∀ y, u (a * y) = u y := by
      intro a ha y
      simp only [u, Subgroup.coe_mul, mul_assoc, relativePiece_mul hG hi hν D b hK hρ hk I J t ha]
    have hv : ∀ a ∈ P₀ J, ∀ y, v (a * y) = v y := by
      intro a ha y
      simp only [v, Subgroup.coe_mul, mul_assoc, parameterGamma_mul hG hi hν D b hK hρ J t X ha]
    have he (a : Γ) : u a * v a = c₀ I J t X (a.val * x) * k₀ I ω f s (a.val * x) (a.val * x) :=
      mul_right_comm _ _ _
    have hf : (Function.support fun c : Cosets b.perm I => u c.out * v c.out).Finite := by
      apply (finite_parameterTerm hG hi hν D b hK hρ hcut I J t X x).subset
      intro c hc
      exact left_ne_zero_of_mul (show c₀ I J t X (c.out.val * x) *
        k₀ I ω f s (c.out.val * x) (c.out.val * x) ≠ 0 from (he c.out) ▸
          (show u c.out * v c.out ≠ 0 from hc))
    refine (tsum_congr fun c : Cosets b.perm I => (he c.out).symm).trans ?_
    refine (regroup_cosets hle u v hu hv hf).trans ?_
    simp only [u, v, Subgroup.coe_mul, mul_assoc]
  · have hz (y : V T) : B₀ y I J = 0 := by
      let := orbitFintype hG hi b
      exact ConeMatrices.transition_of_not_subset _ _ hIJ
    simp only [parabolicDiagonal, relativePiece, hz, zero_mul, Int.cast_zero, tsum_zero]

set_option maxHeartbeats 800000 in
/-- Change of parameter, regrouped over the outer parabolic quotient. -/
theorem diagonal_add (hcut : CutoffBoundsStatement) (t X : V T) (x : A) :
    let := indices hG hi b.perm
    diagonal hG hi D b hK hρ (t + X) ω f s x =
      ∑ J, ∑' c : Cosets b.perm J, u₀ J t X ω f s (c.out.val * x) := by
  let := indices hG hi b.perm
  let w (I J : Index b.perm) := parabolicDiagonal Γ (parabolic i ν (R I))
    (c₀ I J t X) (k₀ I ω f s) x
  dsimp only
  trans ∑ I, ∑ J, w I J
  · dsimp only [diagonal, modifiedDiagonal]
    refine Finset.sum_congr rfl fun I _ => parabolicDiagonal_sum Γ _ _ _ _ _
      (fun J => c₀ I J t X) (fun g => ?_)
      (fun J => finite_parameterTerm hG hi hν D b hK hρ hcut I J t X x)
    rw [sub_add_eq_sub_sub]
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      parameterGamma] using congrArg (Int.cast : ℤ → ℂ) (tauHat_sub hG hi hν D b (ht g - t) X I)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  let a (I : Index b.perm) (c : Cosets b.perm J) :=
    (∑' d : NestedCosets (P₀ I) (P₀ J), p₀ I J t ω f s (d.out.val.val * (c.out.val * x))) *
      g₀ J t X (c.out.val * x)
  have ha : ∀ I ∈ Finset.univ, Summable (a I) := by
    intro I _
    apply summable_of_hasFiniteSupport
    exact (finite_parameterGamma hG hi hν D b hK hρ hcut J t X x).subset
      fun c hc => right_ne_zero_of_mul hc
  calc
    _ = ∑ I, ∑' c, a I c := Finset.sum_congr rfl fun I _ =>
      regroup_parameterPiece hG hi hν D b hK hρ hk hcut I J t X x
    _ = ∑' c, ∑ I, a I c := (Summable.tsum_finsetSum ha).symm
    _ = _ := by
      refine tsum_congr fun c => ?_
      dsimp only [a, parameterIntegrand, relativeDiagonal]
      rw [Finset.sum_mul]

end Langlands.TraceFormula.GeometricKernel.Adelic
