import Langlands.TraceFormula.TwistedParabolic.ConeSupport
import Langlands.Global.ArthurTruncationCutoffCovariance

/-! # Descent of the two cone factors in a translated cutoff -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical Pointwise

namespace Langlands.TraceFormula.TwistedParabolic.OrbitCones

open GroupScheme GroupScheme.RealTorusSpace GroupScheme.ArthurRelative
  ProjectionProof ConeMatrices Global AdelicGroupPoints ArthurTruncation ArthurParabolicSpaces

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {θ : G ≅ G} (b : BasedAction i ν θ)

local notation "Δ" => simpleRelativeRoots i ν
local notation "R" => roots b.perm
local notation "πₐ" => levelProjection hG hi ν D
local notation "W" => orbitWeight hG hi D b.perm
local notation "fixH" => fixedHeight hG hi hν D b
local notation "B₀" => dual hG hi hν D b
local notation "Γ₀" => gamma hG hi hν D b
local notation "L₀" => project hG hi D b.perm

/-- Component of the fixed height at parabolic level `I`. -/
def fixedLevel (I : Index b.perm) (H : V T) : V T := πₐ (R I) (fixH H)

local notation "H₁" => fixedLevel hG hi hν D b

theorem fixedLevel_mem (I : Index b.perm) (H : V T) :
    H₁ I H ∈ b.fixedRelative D (R I) Δ := by
  have hx := fixedHeight_mem hG hi hν D b H
  refine ⟨⟨levelProjection_mem_rootAnnihilator hG hi D hν (roots_subset b.perm I) _, ?_⟩,
    fixed_level hG hi hν D b (roots_subset b.perm I) (image_roots b I) hx.2⟩
  have hz : fixH H - H₁ I H ∈ corootSubspace D Δ := by
    apply Submodule.span_mono _ (sub_levelProjection_mem_span hG hi (ν := ν) D (R I) (fixH H))
    rintro _ ⟨α,hα,rfl⟩
    exact ⟨α, roots_subset b.perm I hα, rfl⟩
  have h := (corootSubspace D Δ).sub_mem hx.1.2 hz
  rw [sub_sub_cancel] at h
  exact h

theorem project_fixedLevel (I : Index b.perm) (H : V T) : L₀ I (H₁ I H) = L₀ I H := by
  have hz := project_zero hG hi hν D b I (Submodule.mem_sup_left
    (sub_levelProjection_mem_span hG hi (ν := ν) D (R I) (fixH H)))
  have he := LinearMap.mem_ker.mp hz
  rw [map_sub, sub_eq_zero] at he
  refine he.symm.trans ?_
  funext o
  exact congrFun (project_fixedHeight hG hi hν D b H) ⟨o.val, by simp⟩

theorem fixedLevel_congr {I : Index b.perm} {H H' : V T} (he : L₀ I H = L₀ I H') :
    H₁ I H = H₁ I H' := by
  have h : (⟨H₁ I H, fixedLevel_mem hG hi hν D b I H⟩ : b.fixedRelative D (R I) Δ) =
      ⟨H₁ I H', fixedLevel_mem hG hi hν D b I H'⟩ := by
    apply (bijective_ker hG hi hν D b I).1.injective
    exact (project_fixedLevel hG hi hν D b I H).trans
      (he.trans (project_fixedLevel hG hi hν D b I H').symm)
  exact congrArg Subtype.val h

private theorem weightTest_congr {I J : Index b.perm} {H H' : V T}
    (he : L₀ I H = L₀ I H') (hIJ : I ⊆ J) (o : Orbit b.perm) (ho : o ∉ I) :
    weightTest hG hi hν D b H J o = weightTest hG hi hν D b H' J o := by
  have hj : L₀ J H = L₀ J H' := funext fun a =>
    congrFun he ⟨a.val, fun h => a.property (hIJ h)⟩
  have hw : W o (fixH H) = W o (fixH H') := by
    refine (congrFun (project_fixedHeight hG hi hν D b H) ⟨o,by simp⟩).trans ?_
    exact (congrFun he ⟨o,ho⟩).trans
      (congrFun (project_fixedHeight hG hi hν D b H') ⟨o,by simp⟩).symm
  have hl := fixedLevel_congr hG hi hν D b hj
  unfold fixedLevel at hl
  simp only [weightTest, weightValue, map_sub, hw, hl]

theorem dual_congr {I : Index b.perm} (J : Index b.perm) {H H' : V T}
    (he : L₀ I H = L₀ I H') : B₀ H I J = B₀ H' I J := by
  let := orbitFintype hG hi b
  dsimp only [dual, signedDual]
  by_cases hIJ : I ⊆ J
  · rw [transition_apply _ _ hIJ, transition_apply _ _ hIJ]
    refine Finset.prod_congr rfl fun o ho => ?_
    rw [weightTest_congr hG hi hν D b he hIJ o (Set.mem_toFinset.mp ho).2]
  · rw [transition_of_not_subset _ _ hIJ, transition_of_not_subset _ _ hIJ]

theorem gamma_congr {I : Index b.perm} (J : Index b.perm) {H H' X X' : V T}
    (he : L₀ I H = L₀ I H') (hx : L₀ I (H - X) = L₀ I (H' - X')) :
    Γ₀ H X I J = Γ₀ H' X' I J := by
  let := orbitFintype hG hi b
  dsimp only [gamma]
  by_cases hIJ : I ⊆ J
  · rw [transition_apply _ _ hIJ, transition_apply _ _ hIJ]
    refine Finset.prod_congr rfl fun o ho => ?_
    have hl := fixedLevel_congr hG hi hν D b he
    unfold fixedLevel at hl
    rw [weightTest_congr hG hi hν D b hx hIJ o (Set.mem_toFinset.mp ho).2]
    simp only [rootTest, rootValue, hl]
    rfl
  · rw [transition_of_not_subset _ _ hIJ, transition_of_not_subset _ _ hIJ]

variable [NumberField F]
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "A" => AdelicGroupPoints F G
local notation "ht" => height hi hK hρ
local notation "P₀" => fun I => parabolicRationalSubgroup F (Standard.parabolicHom i ν (R I))

include hν in
theorem project_mul (I : Index b.perm) {a : rationalSubgroup F G} (ha : a ∈ P₀ I) (x : A) :
    L₀ I (ht (a.val * x)) = L₀ I (ht x) := by
  have hd := Idempotence.height_sub_mem_span hG hi hν D hK hρ (roots_subset b.perm I)
    (show a.val ∈ parabolicRationalImage (Standard.parabolicHom i ν (R I)) from ⟨a,ha,rfl⟩) x
  have hz := LinearMap.mem_ker.mp (project_zero hG hi hν D b I (Submodule.mem_sup_left hd))
  rwa [map_sub, sub_eq_zero] at hz

theorem dual_mul (I J : Index b.perm) {a : rationalSubgroup F G} (ha : a ∈ P₀ I) (x : A)
    (t : V T) : B₀ (ht (a.val * x) - t) I J = B₀ (ht x - t) I J := by
  apply dual_congr
  rw [map_sub, map_sub, project_mul hG hi hν D b hK hρ I ha]

/-- Gamma evaluated at the parabolic height and the negative displacement. -/
def shiftGamma (J : Index b.perm) (t : V T) (x z : A) : ℤ :=
  Γ₀ (ht x - t) (ht x - ht (x * z)) J Set.univ

local notation "g₀" => shiftGamma hG hi hν D b hK hρ

theorem shiftGamma_mul (J : Index b.perm) {a : rationalSubgroup F G} (ha : a ∈ P₀ J)
    (t : V T) (x z : A) : g₀ J t (a.val * x) z = g₀ J t x z := by
  apply gamma_congr
  · rw [map_sub, map_sub, project_mul hG hi hν D b hK hρ J ha]
  · simp only [map_sub, mul_assoc, project_mul hG hi hν D b hK hρ J ha]

theorem finite_shiftGamma [LocallyOfFiniteType G.X.hom] (hcut : GeometricKernel.CutoffBoundsStatement)
    (J : Index b.perm) (t : V T) {Ω U : Set A} (hΩ : IsCompact Ω) (hU : IsCompact U) :
    {c : Cosets b.perm J | ∃ x ∈ Ω, ∃ z ∈ U,
      g₀ J t ((c.out : rationalSubgroup F G).val * x) z ≠ 0}.Finite := by
  simpa only [translatedTerm, dual, signedDual, transition_diag, one_mul, shiftGamma] using
    finite_translatedTerm hG hi hν D b hK hρ hcut J J t hΩ hU

end Langlands.TraceFormula.TwistedParabolic.OrbitCones
