import Langlands.TraceFormula.GeometricKernel.IntervalCoefficient
import Langlands.TraceFormula.GeometricKernel.RelativeDecayProof
import Langlands.TraceFormula.GeometricKernel.SiegelSupportProof
import Langlands.TraceFormula.GeometricKernel.RadicalDecayProof
import Langlands.TraceFormula.GeometricKernel.KernelGrowthProof

/-! # Rapid decay of mixed cone sums below a twisted parabolic -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation AdelicSiegelFactors TwistedParabolic

open OrbitCones

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T}

local notation "A₀" => AdelicGroupPoints F G

section Definitions

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {θ : G ≅ G} (b : BasedAction i ν θ) {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

/-- Heights whose upper fixed projection has bounded orbit weights. -/
def fixedBand (U : Index b.perm) (L : ℝ) : Set (V T) :=
  {v | ∀ o, |orbitWeight hG hi D b.perm o (fixedLevel hG hi hν D b U v)| ≤ L}

/-- Sum at one ordinary parabolic, before the common truncated Siegel indicator. -/
def intervalKernel (Q : Finset (characterLattice T)) (U : Index b.perm) (p : V T)
    (ω : A₀ →* Circle) (f : A₀ → ℂ) (s : Set A₀) (x : A₀) : ℂ :=
  let := indices hG hi b.perm
  ∑ I, (intervalCoefficient hG hi hν D b Q I U (height hi hK hρ x - p) : ℂ) *
    kernel i ν hG (roots b.perm I) θ ω f s x x

theorem intervalKernel_top (Q : Finset (characterLattice T)) (p : V T)
    (ω : A₀ →* Circle) (f : A₀ → ℂ) (s : Set A₀) (x : A₀) :
    intervalKernel hG hi hν D b hK hρ Q Set.univ p ω f s x =
      relativeKernel hG hi D b hK hρ Q p ω f s x := by
  simp only [intervalKernel, intervalCoefficient_top, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, relativeKernel]

end Definitions

/-- Uniform rapid decay for norm-one points of the truncated Siegel set with bounded
upper fixed projection of the shifted height. -/
theorem intervalDecay [IsAffine G.X.left]
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    (D : RelativeRootReflectionData i) (θ : G ≅ G) (hθ : FixesPair i ν θ)
    (b : BasedAction i ν θ) (hb : b.Transports) (K : Subgroup A₀)
    (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (hρ : Function.Bijective (restrictToTorus F i ν ∅))
    (C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅))
    (hC : C.compactSubgroup = K) (N : ℕ) (ρ : MatrixRepresentation G (Fin N))
    (hN : 0 < N) (hρcl : IsClosedSubgroup ρ) (f : A₀ → ℂ) (hf : IsAdelicTestFunction F G f)
    (T₁ p : V T) (m : ℕ)
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (ω : A₀ →* Circle) (s : Set A₀),
    (∀ I : Index b.perm, let J := roots b.perm I
      ∀ d ∈ parabolic i ν J, ∀ u : lattice i ν J,
        d * adelicPointsIso F θ u.val.val ∈ s ↔ d ∈ s) →
    ∀ Q : Finset (characterLattice T), (Q : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν →
    ∀ U : Index b.perm, ∀ x ∈ truncatedSiegelSet hG hi D hK hρ C Q T₁ p,
    x ∈ normOneSubgroup F G → height hi hK hρ x - p ∈ fixedBand hG hi hν D b U L →
    ‖intervalKernel hG hi hν D b hK hρ Q U p ω f s x‖ *
      RepresentationGrowth.adelicHeight F G ρ x ^ m ≤ B := by
  unfold intervalKernel
  refine pairedDecay siegelSupport kernelGrowthStatement radicalDecay hG hi hν D θ hθ b hb K hK hρ
    C hC N ρ hN hρcl f hf T₁ p m (fun Q I U v => (intervalCoefficient hG hi hν D b Q I U v : ℂ))
    (fun U v => v ∈ fixedBand hG hi hν D b U L) (norm_intervalCoefficient_le hG hi hν D b) ?_
  obtain ⟨r, hr, h⟩ := intervalPairing hG hi hν D b T₁ p L hL
  refine ⟨r,hr,fun d t₀ => ?_⟩
  obtain ⟨B,hB,hpair⟩ := h d t₀
  refine ⟨B,hB,fun Q hQ U H hT hw hU => ?_⟩
  obtain ⟨hlow,hcase⟩ := hpair Q hQ U H hT hw hU
  simp only [ne_eq, Int.cast_eq_zero]
  refine ⟨hlow, ?_⟩
  intro hd hact
  rcases hcase hd hact with hsmall | ⟨o,t,-,ht,-,hto,htB,hinv⟩
  · exact Or.inl hsmall
  refine Or.inr ⟨o,t,ht,hto,htB,fun I hI => ?_⟩
  exact (congrArg (Int.cast : ℤ → ℂ) (hinv I hI)).trans (Int.cast_neg _)

end Langlands.TraceFormula.GeometricKernel.Adelic
