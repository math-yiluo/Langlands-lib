import Langlands.TraceFormula.GeometricKernel.Diagonal
import Langlands.Global.AdelicInducedInnerProductIntegrable
import Langlands.Global.AdelicSplitCentreUnitaryCharacter

/-! # Descent of the locally finite geometric diagonal -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Pointwise

namespace Langlands.TraceFormula.GeometricKernel

open Global GroupScheme ArthurTruncation

section Parabolic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "Z" => RestrictionSplitCentre.canonicalSubgroup F G

/-- A single term of the outer sum, before insertion of the sign. -/
private theorem parabolicDiagonal_descent (P : Subgroup A) (cut : A → ℂ) (K : A → A → ℂ)
    (hc : IsLocallyBoundedInvariant P cut) (hK : Continuous (Function.uncurry K))
    (hP : ∀ t ∈ P, ∀ x, K (t * x) (t * x) = K x x)
    (hZ : ∀ z ∈ Z, ∀ x, cut (z * x) = cut x ∧ K (z * x) (z * x) = K x x)
    (hfin : ∀ C : Set A, IsCompact C →
      {c : LeftCosetSpace (P.subgroupOf Γ) | ∃ x ∈ C, cut ((c.out : Γ).val * x) ≠ 0}.Finite) :
    (∀ r : LeftCosetSpace (P.subgroupOf Γ) → Γ,
      (∀ c, LeftCosetSpace.mk (P.subgroupOf Γ) (r c) = c) →
      ∀ x : A, HasSum (fun c =>
        let y := (r c).val * x
        cut y * K y y) (parabolicDiagonal Γ P cut K x)) ∧
    IsLocallyBoundedInvariant (Z ⊔ Γ) (parabolicDiagonal Γ P cut K) := by
  classical
  let Q := LeftCosetSpace (P.subgroupOf Γ)
  let rep (c : Q) : A := (c.out : Γ).val
  let f (y : A) := cut y * K y y
  let term (c : Q) (x : A) := f (rep c * x)
  have hd : Continuous (fun y => K y y) := hK.comp (continuous_id.prodMk continuous_id)
  have hrep (g : Γ) (x : A) : f (g.val * x) = term (LeftCosetSpace.mk (P.subgroupOf Γ) g) x := by
    symm
    refine LeftCosetSpace.out_mk_of_invariant (P.subgroupOf Γ) (fun b : Γ => f (b.val * x)) ?_ g
    intro t ht b
    have ht' : t.val ∈ P := Subgroup.mem_subgroupOf.mp ht
    simp only [Subgroup.coe_mul, mul_assoc, f, hc.2.2 _ ht', hP _ ht']
  have hsupport (C : Set A) (hC : IsCompact C) :
      ∃ E : Finset Q, ∀ c ∉ E, ∀ x ∈ C, term c x = 0 := by
    refine ⟨(hfin C hC).toFinset, fun c hc' x hx => ?_⟩
    have hz : cut (rep c * x) = 0 := by
      by_contra hne
      exact hc' ((hfin C hC).mem_toFinset.mpr ⟨x, hx, hne⟩)
    exact mul_eq_zero_of_left hz _
  refine ⟨?_, ?_, ?_, LeftCosetSpace.invariant_sup Z (Δ := Γ) _ ?_ ?_⟩
  · intro r hr x
    obtain ⟨E, hE⟩ := hsupport {x} isCompact_singleton
    have hs : Summable (fun c => term c x) := summable_of_ne_finset_zero (s := E)
      (fun c he => hE c he x rfl)
    refine hs.hasSum.congr_fun fun c => ?_
    exact (hrep (r c) x).trans (congrArg (fun q => term q x) (hr c))
  · let : Countable Q := (LeftCosetSpace.mk_surjective (P.subgroupOf Γ)).countable
    have hm : Measurable f := hc.1.mul hd.measurable
    exact Measurable.tsum (f := term) fun c => hm.comp (measurable_const.mul measurable_id)
  · intro C hC
    obtain ⟨E, hE⟩ := hsupport C hC
    -- A common compact set for all arguments that can contribute on C.
    let R := rep '' (E : Set Q) * C
    have hR : IsCompact R := (E.finite_toSet.image rep).isCompact.mul hC
    obtain ⟨B, hB⟩ := hc.2.1 R hR
    obtain ⟨D, hD⟩ := hR.exists_bound_of_continuousOn hd.continuousOn
    refine ⟨∑ _c ∈ E, B * D, fun x hx => ?_⟩
    change ‖∑' c, term c x‖ ≤ _
    rw [tsum_eq_sum (s := E) (fun c h => hE c h x hx)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c he => ?_)
    have hy : rep c * x ∈ R := Set.mul_mem_mul ⟨c, he, rfl⟩ hx
    unfold term f
    rw [norm_mul]
    exact mul_le_mul (hB _ hy) (hD _ hy) (norm_nonneg _)
      ((norm_nonneg _).trans (hB _ hy))
  · intro z hz x
    have hcomm := Subgroup.mem_center_iff.mp (RestrictionSplitCentre.canonicalSubgroup_le_center F G hz)
    refine tsum_congr fun c => ?_
    change f (rep c * (z * x)) = f (rep c * x)
    rw [← mul_assoc, hcomm, mul_assoc]
    exact congrArg₂ (· * ·) (hZ z hz _).1 (hZ z hz _).2
  · intro g hg x
    let g₀ : Γ := ⟨g, hg⟩
    let e := (LeftCosetSpace.rightTranslateHomeomorph (P.subgroupOf Γ) g₀).toEquiv
    refine Eq.trans (tsum_congr ?_) (e.tsum_eq (fun c => term c x))
    intro c
    have he : LeftCosetSpace.mk (P.subgroupOf Γ) (c.out * g₀) = e c :=
      congrArg e (Quotient.out_eq c)
    change f (rep c * (g * x)) = term (e c) x
    rw [← mul_assoc]
    exact (hrep (c.out * g₀) x).trans (congrArg (fun q => term q x) he)

end Parabolic

/-- The signed diagonal descends measurably to the split-centre rational quotient. -/
theorem diagonalDescent : DiagonalDescentStatement := by
  intro F _ _ G _ _ _ A Γ Z H I _ P dim cut K _ hc hK hP hZ hfin k kQ
  have hpar (i : I) := parabolicDiagonal_descent (P i) (cut i) (K i)
    (hc i) (hK i) (hP i) (hZ i) (hfin i)
  have hk : IsLocallyBoundedInvariant H k := by
    refine ⟨Finset.measurable_fun_sum Finset.univ (fun i _ => measurable_const.mul (hpar i).2.1),
      fun C hC => ?_, fun g hg x => ?_⟩
    · choose B hB using fun i => (hpar i).2.2.1 C hC
      refine ⟨∑ i, B i, fun x hx => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)⟩
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact hB i x hx
    · exact Finset.sum_congr rfl fun i _ => congrArg ((-1 : ℂ) ^ dim i * ·) ((hpar i).2.2.2 g hg x)
  exact ⟨fun i => (hpar i).1, hk, LeftCosetSpace.measurable_out_of_invariant H hk.1 hk.2.2,
    LeftCosetSpace.out_mk_of_invariant H k hk.2.2⟩

end Langlands.TraceFormula.GeometricKernel
