import Langlands.TraceFormula.GeometricKernel.RelativeDiagonal
import Langlands.TraceFormula.GeometricKernel.CutoffBoundsProof
import Langlands.TraceFormula.GeometricKernel.ExpansionProof
import Langlands.TraceFormula.GeometricKernel.IntervalDecay

/-! # Inserting a partition into a relative parabolic sum -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation TwistedParabolic RestrictionSplitCentre

open AdelicSiegelFactors TwistedParabolic.OrbitCones

/-- Insert a finite partition into a sum over `M \ N` and collapse each pair of
coset sums to one sum over `L j \ N`. -/
theorem tsum_nested_partition {A Idx : Type*} [Group A] (L : Idx → Subgroup A)
    (M N : Subgroup A) (S : Finset Idx) (hLM : ∀ j ∈ S, L j ≤ M) (hMN : M ≤ N)
    (f : Idx → A → ℂ) (g : A → ℂ) (hf : ∀ j ∈ S, ∀ a ∈ L j, ∀ z, f j (a * z) = f j z)
    (hg : ∀ a ∈ M, ∀ z, g (a * z) = g z)
    (hgfin : (Function.support fun c : NestedCosets M N => g (c.out : A)).Finite)
    (hp : ∀ c : NestedCosets M N,
      (∀ j ∈ S, (Function.support fun d : NestedCosets (L j) M =>
        f j ((d.out : A) * (c.out : A))).Finite) ∧
      ∑ j ∈ S, ∑' d : NestedCosets (L j) M, f j ((d.out : A) * (c.out : A)) = 1) :
    (∀ j ∈ S, (Function.support fun e : NestedCosets (L j) N =>
      f j (e.out : A) * g (e.out : A)).Finite) ∧
    (∑' c : NestedCosets M N, g (c.out : A)) =
      ∑ j ∈ S, ∑' e : NestedCosets (L j) N, f j (e.out : A) * g (e.out : A) := by
  have ht (j : Idx) (hj : j ∈ S) := tsum_nestedCosets (L j) M N (hLM j hj) hMN (f j) g
    (hf j hj) hg hgfin (fun c => (hp c).1 j hj)
  refine ⟨fun j hj => (ht j hj).1, ?_⟩
  let b (j : Idx) (c : NestedCosets M N) :=
    (∑' d : NestedCosets (L j) M, f j ((d.out : A) * (c.out : A))) * g (c.out : A)
  have hs (j : Idx) : Summable (b j) := by
    apply summable_of_hasFiniteSupport
    exact hgfin.subset fun c hc => right_ne_zero_of_mul hc
  calc
    _ = ∑' c, ∑ j ∈ S, b j c := by
      refine tsum_congr fun c => ?_
      simp only [b, ← Finset.sum_mul, (hp c).2, one_mul]
    _ = ∑ j ∈ S, ∑' c, b j c := Summable.tsum_finsetSum fun j _ => hs j
    _ = _ := Finset.sum_congr rfl fun j hj => (ht j hj).2

namespace Adelic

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

local notation "L₀" => fixedLevel hG hi hν D b
local notation "W₀" => orbitWeight hG hi D b.perm

omit [LocallyOfFiniteType G.X.hom] in
theorem fixedLevel_mul (U : Index b.perm) {a : Γ} (ha : a ∈ P₀ U) (x : A) (p : V T) :
    L₀ U (ht (a.val * x) - p) = L₀ U (ht x - p) := by
  apply fixedLevel_congr
  rw [map_sub, map_sub, project_mul hG hi hν D b hK hρ U ha]

omit [LocallyOfFiniteType G.X.hom] in
theorem fixedBand_mul (U : Index b.perm) {a : Γ} (ha : a ∈ P₀ U) (x : A) (p : V T) (L : ℝ) :
    ht (a.val * x) - p ∈ fixedBand hG hi hν D b U L ↔
      ht x - p ∈ fixedBand hG hi hν D b U L := by
  simp only [fixedBand, Set.mem_ofPred, fixedLevel_mul hG hi hν D b hK hρ U ha]

/-- For each fixed base point, one translate of the full cutoff contains the
support of the relative dual cutoff on the nested cosets. -/
theorem finite_relativePiece (I U : Index b.perm) (p : V T) (ω : A →* Circle)
    (f : A → ℂ) (s : Set A) (x : A) :
    (Function.support fun d : NestedCosets (P₀ I) (P₀ U) =>
      relativePiece hG hi hν D b hK hρ I U p ω f s (d.out.val.val * x)).Finite := by
  obtain ⟨q,hq⟩ := ProjectionProof.project_surjective hG hi hν D b I (fun o => W₀ o.val (L₀ U (ht x - p)) - 1)
  let e := nestedCosetsEmbedding (P₀ I) (P₀ U)
  have hf := (cutoffBounds F G hG T i hi ν hν D b.perm I K hK hρ (p + q)).2.2.2
    {x} isCompact_singleton
  apply Set.Finite.of_finite_image (f := e) _ e.injective.injOn
  apply hf.subset
  rintro _ ⟨d,hd,rfl⟩
  refine ⟨x,rfl,?_⟩
  have hn : B₀ (ht (d.out.val.val * x) - p) I U ≠ 0 := by
    intro hz
    apply hd
    simp only [relativePiece, hz, Int.cast_zero, zero_mul]
  have hτ : tauHat hG hi D b.perm I (ht (d.out.val.val * x) - (p + q)) = 1 := by
    rw [sub_add_eq_sub_sub, TwistedParabolic.tauHat, strict, ite_eq_left]
    intro o
    rw [map_sub, hq, Pi.sub_apply, sub_pos]
    have hle : W₀ o.val (L₀ U (ht (d.out.val.val * x) - p)) ≤ W₀ o.val (ht (d.out.val.val * x) - p) :=
      dual_weight_le hG hi hν D b _ hn o.val o.property
    rw [fixedLevel_mul hG hi hν D b hK hρ U d.out.property] at hle
    exact (sub_lt_self _ zero_lt_one).trans_le hle
  have hinv (a : Γ) (ha : a ∈ P₀ I) (z : Γ) :
      tauHat hG hi D b.perm I (ht ((a * z).val * x) - (p + q)) =
        tauHat hG hi D b.perm I (ht (z.val * x) - (p + q)) := by
    rw [Subgroup.coe_mul, mul_assoc]
    exact ExpansionProof.twistedTauHat_mul_left hG hi hν D hK hρ b.perm I
      (show a.val ∈ parabolic i ν (R I) from ha) (p + q) _
  have he := nestedCosetsEmbedding_out (P₀ I) (P₀ U)
    (f := fun a : Γ => tauHat hG hi D b.perm I (ht (a.val * x) - (p + q))) hinv d
  change (tauHat hG hi D b.perm I (ht ((e d).out.val * x) - (p + q)) : ℂ) ≠ 0
  rw [Int.cast_ne_zero]
  exact (he.trans hτ).trans_ne one_ne_zero

end Adelic
end Langlands.TraceFormula.GeometricKernel
