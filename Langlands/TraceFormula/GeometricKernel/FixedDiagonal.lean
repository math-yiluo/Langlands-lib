import Langlands.TraceFormula.GeometricKernel.CorootCharacter
import Langlands.TraceFormula.GeometricKernel.RadicalFactor
import Langlands.Global.AdelicLeadingCuspidalPairing
import Langlands.Global.AdelicSplitComponentShifts
import Langlands.Global.AdelicWeakConstantTermHalfModulusProof

/-! # Translation of the relative diagonal in fixed directions -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic ArthurParabolicSpaces
  TwistedParabolic.ProjectionProof TwistedParabolic.OrbitCones RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)

attribute [local instance] Data.mono
local notation "A" => AdelicGroupPoints F G
local notation "Y" => Relative b.perm
local notation "R" => roots b.perm
local notation "fam₀" => StandardParabolicFamily.ofMaximalSplitTorus D.reductive D.i D.maximal
  D.ν D.generic
local notation "j₀" => connectedIndex b
local notation "s₀" => splitSection D b
local notation "a₀" => fixedShift D b
local notation "P" => fun I => StandardParabolicFamily.P fam₀ (j₀ I)
local notation "p₀" => fun I => AdelicGroupPoints.map F (P I) G (StandardParabolicFamily.p fam₀ (j₀ I))
local notation "C" => fun I => StandardParabolicFamily.positiveSplitComponent fam₀ (j₀ I)
local notation "δ" => fun J => StandardParabolicFamily.halfModulus fam₀ (j₀ J)

/-- The fixed translation as a point of the positive split component of the parabolic. -/
def fixedShiftPoint (J : Index b.perm) (y : Y J) : C J :=
  ⟨(fam₀).relativeParabolicSplitPoint (j₀ J)
    (((fam₀).relativeSplitCoordinatesEquiv (j₀ J)).symm (s₀ J y)),
    (fam₀).relativeParabolicSplitPoint_mem (j₀ J) _⟩

local notation "c₀" => fixedShiftPoint D b

theorem map_fixedShiftPoint (J : Index b.perm) (y : Y J) :
    p₀ J (c₀ J y).val = a₀ J y :=
  (fam₀).map_relativeParabolicSplitPoint (j₀ J) (s₀ J y)

theorem exists_fixedShiftLift {I J : Index b.perm} (hIJ : I ⊆ J) (y : Y J) :
    ∃ p : C I, p₀ I p.val = a₀ J y ∧ δ I p.val = δ J (c₀ J y).val := by
  have h : j₀ I ≤ j₀ J := by
    change R I ⊆ R J
    rintro _ ⟨hα, ho⟩
    exact ⟨hα, hIJ ho⟩
  obtain ⟨p,hp⟩ := (fam₀).exists_splitLift (Q := j₀ I) («R» := j₀ J) h (c₀ J y)
  exact ⟨p, hp.trans (D.map_fixedShiftPoint b J y),
    standardNestedHalfModulusCompatibility F G fam₀ (j₀ I) (j₀ J) h (c₀ J y) p hp⟩

theorem commute_levi_splitPoint (I : Index b.perm) (p : C I) (m : levi D.i D.ν (R I)) :
    Commute m.val (p₀ I p.val) := by
  obtain ⟨z,_,hz⟩ := m.property
  rw [← hz]
  have h := (fam₀).commute_positiveSplitComponent_levi (j₀ I) p z
  change Commute _ (AdelicGroupPoints.map F (Standard.leviScheme D.i D.ν (R I)) G
    (Standard.leviToParabolic D.i D.ν (R I) ≫ Standard.parabolicHom D.i D.ν (R I)) z) at h
  rw [Standard.leviToParabolic_comp] at h
  exact h.symm

local notation "B₀" => dual D.reductive D.maximal D.generic D.reflections b
local notation "k₀" => fun I => kernel D.i D.ν D.reductive (R I) θ
local notation "u₀" => relativePiece D.reductive D.maximal D.generic D.reflections b
  D.iwasawa D.restriction
local notation "D₀" => relativeDiagonal D.reductive D.maximal D.generic D.reflections b
  D.iwasawa D.restriction

variable (hb : b.Transports) {ω : AdelicGroupPoints F G →* Circle}
  {f : AdelicGroupPoints F G → ℂ} {s : Set (AdelicGroupPoints F G)}
  (hω : Continuous ω) (hωΓ : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ω a = 1)
  (hωZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1)
  (hf : Continuous f) (hc : HasCompactSupport f)
  (hr : ∀ I : Index b.perm, ∀ q ∈ parabolic D.i D.ν (roots b.perm I),
    ∀ r : lattice D.i D.ν (roots b.perm I),
    q * adelicPointsIso F θ r.val.val ∈ s ↔ q ∈ s)

include hb hω hωΓ hωZ hf hc hr

set_option maxHeartbeats 1000000 in
theorem kernel_fixedShift_mul {I J : Index b.perm} (hIJ : I ⊆ J) (y : Y J) (x z : A) :
    k₀ I ω f s (a₀ J y * x) (a₀ J y * z) =
      δ J (c₀ J y).val ^ 2 * k₀ I ω f s x z := by
  obtain ⟨p,hp,hd⟩ := D.exists_fixedShiftLift b hIJ y
  rw [← hp, ← hd]
  exact kernel_split_mul D.reductive D.maximal D.generic b hb hω hωΓ hωZ hf hc I (hr I)
    p.val (by rw [hp, D.fixedShift_fixed]) (by rw [hp, D.character_fixedShift])
    (D.commute_levi_splitPoint b I p) x z

theorem relativePiece_fixedShift_mul (I J : Index b.perm) (y : Y J) (t : V D.torus) (x : A) :
    u₀ I J t ω f s (a₀ J y * x) = δ J (c₀ J y).val ^ 2 * u₀ I J t ω f s x := by
  by_cases hIJ : I ⊆ J
  · unfold relativePiece
    rw [D.dual_fixedShift_mul, D.kernel_fixedShift_mul b hb hω hωΓ hωZ hf hc hr hIJ, mul_left_comm]
  · have hz (w : V D.torus) : B₀ w I J = 0 := by
      let := orbitFintype D.reductive D.maximal b
      exact ConeMatrices.transition_of_not_subset _ _ hIJ
    simp only [relativePiece, hz, Int.cast_zero, zero_mul, mul_zero]

set_option maxHeartbeats 1200000 in
theorem relativePiece_mul_fixedShift (I J : Index b.perm) (y : Y J) (t : V D.torus)
    (q : parabolic D.i D.ν (R J)) (x : A) :
    u₀ I J t ω f s (q.val * (a₀ J y * x)) = δ J (c₀ J y).val ^ 2 * u₀ I J t ω f s (q.val * x) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,⟨e,he⟩,_⟩ :=
    kernelStructure F G D.reductive D.torus D.i D.maximal D.ν D.generic θ b hb J
  obtain ⟨⟨m,r⟩,rfl⟩ := e.surjective q
  have hm := D.commute_levi_splitPoint b J (c₀ J y) m
  rw [D.map_fixedShiftPoint] at hm
  have hu := relativePiece_radical_mul D.reductive D.maximal D.generic D.reflections b
    D.iwasawa D.restriction hb hω hωΓ hωZ hf hc hr I J r.val m.val
    (levi_le_parabolic D.i D.ν (R J) m.property) t
  rw [he, mul_assoc, mul_assoc _ _ x, hu, hu, ← mul_assoc m.val, hm.eq, mul_assoc,
    D.relativePiece_fixedShift_mul b hb hω hωΓ hωZ hf hc hr, mul_left_comm]

/-- The multiplier is independent of both the lower index and the relative coset. -/
theorem relativeDiagonal_fixedShift_mul (J : Index b.perm) (y : Y J) (t : V D.torus) (x : A) :
    D₀ J t ω f s (a₀ J y * x) = δ J (c₀ J y).val ^ 2 * D₀ J t ω f s x := by
  unfold relativeDiagonal
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun d => D.relativePiece_mul_fixedShift b hb hω hωΓ hωZ hf hc hr I J y t
    ⟨d.out.val.val,d.out.property⟩ x

end Langlands.TraceFormula.Ordinary.Truncation.Data
