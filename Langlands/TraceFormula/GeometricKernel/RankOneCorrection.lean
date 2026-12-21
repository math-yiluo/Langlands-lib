import Langlands.TraceFormula.GeometricKernel.ShiftedIntegral
import Langlands.TraceFormula.GeometricKernel.CutoffBounds
import Langlands.TraceFormula.TwistedParabolic.RankOneGamma

/-! # The rank-one term in geometric conjugation -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation TwistedParabolic RestrictionSplitCentre

section Group

variable {A : Type*} [Group A] (Γ P : Subgroup A)

/-- The difference of two truncations with pointwise finite coset support. -/
theorem parabolicDiagonal_sub (cut : A → ℂ) (K : A → A → ℂ) (x z : A)
    (h : ∀ u, {c : LeftCosetSpace (P.subgroupOf Γ) | cut ((c.out : Γ).val * u) ≠ 0}.Finite) :
    parabolicDiagonal Γ P cut K x - parabolicDiagonal Γ P (fun y => cut (y * z)) K x =
      parabolicDiagonal Γ P (fun y => cut y - cut (y * z)) K x := by
  unfold parabolicDiagonal
  simp only [sub_mul]
  symm
  apply Summable.tsum_sub
  · apply summable_of_hasFiniteSupport
    exact (h x).subset fun _ hc => left_ne_zero_of_mul hc
  · apply summable_of_hasFiniteSupport
    refine (h (x * z)).subset fun c hc => ?_
    rw [Set.mem_ofPred, ← mul_assoc]
    exact left_ne_zero_of_mul hc

end Group

namespace Adelic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}
  [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i)
  (D : RelativeRootReflectionData i) {θ : G ≅ G} (b : BasedAction i ν θ)
  (o : Orbit b.perm) {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => rationalSubgroup F G

/-- The minimal parabolic term weighted by the signed interval at each coset. -/
def rankOneCorrection (t : V T) (ω : A →* Circle) (f : A → ℂ) (s : Set A) (z : A) : A → ℂ :=
  parabolicDiagonal Γ (parabolic i ν (roots b.perm ∅))
    (fun g => (RankOne.gamma (RankOne.shift hG hi D o hK hρ g z)
      (orbitWeight hG hi D b.perm o (height hi hK hρ g - t)) : ℂ))
    (kernel i ν hG (roots b.perm ∅) θ ω f s)

theorem shiftedDiagonal_sub_diagonal (hcut : CutoffBoundsStatement)
    (hν : IsGenericCocharacter i ν) (hσ : Nat.card (Orbit b.perm) = 1)
    (t : V T) (ω : A →* Circle) (f : A → ℂ) (s : Set A) (z x : A) :
    shiftedDiagonal hG hi D b hK hρ t ω f s z x - diagonal hG hi D b hK hρ t ω f s x =
      rankOneCorrection hG hi D b o hK hρ t ω f s z x := by
  have := (Nat.card_eq_one_iff_unique.mp hσ).1
  let := indices hG hi b.perm
  unfold shiftedDiagonal diagonal modifiedDiagonal
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ∅]
  · have he : exponent b.perm ∅ = 1 := by simp [exponent, hσ]
    simp only [he, pow_one, neg_one_mul, sub_neg_eq_add, neg_add_eq_sub]
    rw [parabolicDiagonal_sub]
    · simp only [RankOne.tauHat_mul hG hi D hσ o hK hρ, sub_sub_cancel, rankOneCorrection]
    · intro u
      apply ((hcut F G hG T i hi ν hν D b.perm ∅ K hK hρ t).2.2.2 {u}
        isCompact_singleton).subset
      exact fun _ hc => ⟨u, rfl, hc⟩
  · intro I _ hI
    rw [(Set.nonempty_iff_ne_empty.mpr hI).eq_univ]
    simp only [RankOne.tauHat_univ, sub_self]
  · simp

end Adelic

end Langlands.TraceFormula.GeometricKernel

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G)

attribute [local instance] Data.mono

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => canonicalRationalSubgroup F G
local notation "Q" => CanonicalQuotient F G
local notation "μ" => canonicalMeasure F G

variable {θ : G ≅ G} (b : BasedAction D.i D.ν θ) (ω : AdelicGroupPoints F G →* Circle)
  (o : Orbit b.perm)

/-- Minimal parabolic correction evaluated on a quotient representative. -/
def correction (s : Set A) (f : A → ℂ) (z : A) (t : V D.torus) (q : Q) : ℂ :=
  rankOneCorrection D.reductive D.maximal D.reflections b o D.iwasawa D.restriction
    t ω f s z (q.out : A)

/-- Integral of the rank-one correction before polynomial continuation. -/
def correctionIntegral (s : Set A) (f : A → ℂ) (z : A) (t : V D.torus) : ℂ :=
  ∫ q, D.correction b ω o s f z t q ∂μ

variable {D b ω} {d : ℕ} {s : Set (AdelicGroupPoints F G)}

namespace HasExpansion

variable (h : D.HasExpansion b ω d) (hcut : CutoffBoundsStatement)
  (hσ : Nat.card (Orbit b.perm) = 1) (hs : s = Set.univ ∨ ∃ O : Classes θ, s = O.val)

include h hcut hσ in
/-- Uniform descent and integrability of the interval correction. -/
theorem correction_integrable {Ω U : Set A} (hΩ : IsCompact Ω) (hU : IsCompact U) :
    ∃ c : ℝ, ∀ f : tests F G, Function.support f.val ⊆ Ω → ∀ z ∈ U,
    ∀ s : Set A, s = Set.univ ∨ (∃ O : Classes θ, s = O.val) →
    ∀ t, D.chamber.Deep c t →
      (∀ x : A, D.correction b ω o s f.val z t (LeftCosetSpace.mk Γ x) =
        rankOneCorrection D.reductive D.maximal D.reflections b o D.iwasawa D.restriction
          t ω f.val s z x) ∧
      Integrable (D.correction b ω o s f.val z t) μ ∧
      D.correctionIntegral b ω o s f.val z t =
        D.shiftedIntegral b ω s f.val z t - D.integrated b ω s f.val t := by
  obtain ⟨c, hc⟩ := h.shifted_integrable hΩ (hU.insert 1)
  refine ⟨c, ?_⟩
  intro f hf z hz s hs t ht
  obtain ⟨hzq, hzint, _⟩ := hc f hf z (Set.mem_insert_of_mem _ hz) s hs t ht
  obtain ⟨h1q, h1int, _⟩ := hc f hf 1 (Set.mem_insert _ _) s hs t ht
  have he := shiftedDiagonal_sub_diagonal D.reductive D.maximal D.reflections b o
    D.iwasawa D.restriction hcut D.generic hσ t ω f.val s z
  have h1 := shiftedDiagonal_of_mem D.reductive D.maximal D.reflections b D.iwasawa
    D.restriction t ω f.val s (D.K.one_mem)
  have hcq : D.correction b ω o s f.val z t =
      D.shifted b ω s f.val z t - D.shifted b ω s f.val 1 t := by
    funext q
    simp only [correction, Pi.sub_apply, shifted, h1, he]
  refine ⟨fun x => ?_, hcq.symm ▸ hzint.sub h1int, ?_⟩
  · rw [hcq, Pi.sub_apply, hzq, h1q, h1, he]
  · simp only [correctionIntegral, hcq, Pi.sub_apply, integral_sub hzint h1int]
    change D.shiftedIntegral b ω s f.val z t - D.shiftedIntegral b ω s f.val 1 t = _
    rw [D.shiftedIntegral_of_mem b ω s f.val D.K.one_mem]

include h hcut hσ hs

theorem correction_continues (f : tests F G) (z : A) :
    D.chamber.Continues d (D.correctionIntegral b ω o s f.val z)
      ((ω z : ℂ)⁻¹ • D.continued b ω d s (conjugation D.reductive θ z f).val -
        D.continued b ω d s f.val) := by
  obtain ⟨c, hc⟩ := h.correction_integrable o hcut hσ (Ω := tsupport f.val) (U := {z})
    f.property.2.1 isCompact_singleton
  have hp := (h.shifted_continues hs f z).add ((h.continues hs f.property).smul (-1))
  simp only [neg_one_smul, ← sub_eq_add_neg] at hp
  exact hp.congr ⟨c, fun t ht => (hc f (subset_tsupport _) z rfl s hs t ht).2.2.symm⟩

/-- Evaluation on a conjugate test, with the only proper parabolic contribution. -/
theorem evaluation_conjugation_rankOne (f : tests F G) (z : A) (t : V D.torus) :
    h.evaluation hs t (conjugation D.reductive θ z f) = (ω z : ℂ) *
      (h.evaluation hs t f + D.chamber.polynomial d (D.correctionIntegral b ω o s f.val z) t) := by
  rw [(h.correction_continues o hcut hσ hs f z).polynomial_eq, Pi.sub_apply,
    evaluation_apply, evaluation_apply, add_sub_cancel, Pi.smul_apply, smul_eq_mul,
    mul_inv_cancel_left₀ (Circle.coe_ne_zero (ω z))]

end HasExpansion

end Langlands.TraceFormula.Ordinary.Truncation.Data
