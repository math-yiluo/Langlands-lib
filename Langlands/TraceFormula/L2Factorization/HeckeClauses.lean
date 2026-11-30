import Langlands.TraceFormula.L2Factorization.FiniteClauses
import Langlands.TraceFormula.L2Factorization.HeckeScalar
import Langlands.Representation.Hecke.CommutativeCornerFixedLine
import Langlands.Representation.Smooth.SmoothPart.BasicProof
import Langlands.Global.AdelicConstantTermAverage
import Langlands.TraceFormula.RestrictedTensor.Projection

/-!
# Unramified lines and Hecke characters of an irreducible summand of `L²([G])`

Let `ρ` be the irreducible admissible local factor at a finite place `p` of an irreducible
summand `P` of the canonical `L²([G])`, with an occurrence `j` in `P`. For a compact open
subgroup `K` of `G(F_p)`:

* if the Hecke corner of `K` is commutative and `P` has a nonzero `K`-fixed vector, the
  `K`-fixed vectors of `ρ` form a line (`finrank_fixedVectors_eq_one`);
* if they form a line, the character `χ` by which the corner acts on it acts in the same way on
  the `K`-fixed smooth vectors of `P` (`cornerAction_smoothPart_eq`), is bounded by the `L¹`
  norm (`norm_cornerCharacter_le`) and is compatible with the involution
  (`cornerCharacter_star`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj ComplexConjugate
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.IsotypicTrace Langlands.HarmonicAnalysis

namespace Langlands.TraceFormula.L2Factorization

variable (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  [∀ v : Langlands.Global.FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]

variable (P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) [CompleteSpace P]
  (hP : Langlands.Analysis.IsIrreducibleSubrepresentation
    (RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG) P)

variable (p : Langlands.Global.FinitePlace F) {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (PlaceGroupPoints F G (.inr p)) V) (hρ : IsAdmissible ρ)
  (hρirr : ρ.IsIrreducible) (j : V →ₗ[ℂ] P) (hj0 : j ≠ 0)
  (hj : ∀ y x, j (ρ y x) =
    restrictAction (Rb F G hG) P (summand_invariant F G hG P hP) (ofPlace F G (.inr p) y) (j x))

variable (ν : Measure (PlaceGroupPoints F G (.inr p))) [ν.IsHaarMeasure]

include hρirr hj0 hj in
/-- Hecke operators act on the `K`-fixed vectors of `P` through `ρ`. -/
theorem summand_integral_eq_smul (K : OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (f : SchwartzBruhat (PlaceGroupPoints F G (.inr p))) (c : ℂ)
    (hc : ∀ v ∈ fixedVectors ρ K.toSubgroup, Hecke.integratedAction ν ρ hρ.1 f v = c • v)
    (x : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) (hxP : x ∈ P)
    (hx : ∀ k ∈ K, αq F G hG p k x = x) :
    ∫ y, f y • αq F G hG p y x ∂ν = c • x := by
  set π := restrictAction (Rb F G hG) P (summand_invariant F G hG P hP)
  have h := integral_eq_smul_of_fixed π (ofPlace F G (.inr p)) ρ ν
    (summand_restrict_inner F G hG P hP) (summand_restrict_continuous_place F G hG P hP p)
    (exists_split F G p) (summand_restrict_irreducible F G hG P hP) hρ hρirr j hj hj0 K f c hc
    ⟨x, hxP⟩ (fun k hk => Subtype.ext (hx k hk))
  have hint := testFunction_orbit_integrable (π.comp (ofPlace F G (.inr p))) ν
    (summand_restrict_continuous_place F G hG P hP p) f ⟨x, hxP⟩
  calc ∫ y, f y • αq F G hG p y x ∂ν
      = ∫ y, P.subtypeL (f y • (π.comp (ofPlace F G (.inr p))) y ⟨x, hxP⟩) ∂ν := rfl
    _ = P.subtypeL (∫ y, f y • (π.comp (ofPlace F G (.inr p))) y ⟨x, hxP⟩ ∂ν) :=
        P.subtypeL.integral_comp_comm hint
    _ = P.subtypeL (c • (⟨x, hxP⟩ : P)) := congrArg P.subtypeL h
    _ = c • x := rfl

include hρ hρirr hj0 hj in
/-- **The unramified line.** -/
theorem finrank_fixedVectors_eq_one (K : OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (hK : IsCompact (K : Set (PlaceGroupPoints F G (.inr p))))
    (hcomm : ∀ f g : Hecke.HeckeAlgebra.Corner ν K hK, f * g = g * f)
    (x₀ : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) (hx₀P : x₀ ∈ P) (hx₀ : x₀ ≠ 0)
    (hfix : ∀ k ∈ K, αq F G hG p k x₀ = x₀) :
    Module.finrank ℂ (fixedVectors ρ K.toSubgroup) = 1 := by
  have := hρ.2 K
  refine Hecke.finrank_fixedVectors_eq_one_of_corner_comm ν ρ hρ.1 K hK hcomm hρirr (hρ.2 K) ?_
  exact fixedVectors_ne_bot_of_fixed (restrictAction (Rb F G hG) P (summand_invariant F G hG P hP))
    (ofPlace F G (.inr p)) ρ ν (summand_restrict_inner F G hG P hP)
    (summand_restrict_continuous_place F G hG P hP p) (exists_split F G p)
    (summand_restrict_irreducible F G hG P hP) hρ hρirr j hj hj0 K ⟨x₀, hx₀P⟩
    (fun h => hx₀ (congrArg Subtype.val h)) (fun k hk => Subtype.ext (hfix k hk))

section Character

variable (K : OpenSubgroup (PlaceGroupPoints F G (.inr p)))
  (hK : IsCompact (K : Set (PlaceGroupPoints F G (.inr p))))
  (hL : Module.finrank ℂ (fixedVectors ρ K.toSubgroup) = 1)

/-- The right regular representation of `G(F_p)` on `L²([G])`. -/
abbrev Rloc : Representation ℂ (PlaceGroupPoints F G (.inr p))
    (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) :=
  (RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG).comp
    (ofPlace F G (.inr p))

omit [LocallyOfFiniteType G.X.hom]
  [∀ v : Langlands.Global.FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))] in
theorem integratedAction_eq_cornerCharacter_smul (h : Hecke.HeckeAlgebra.Corner ν K hK)
    (v : V) (hv : v ∈ fixedVectors ρ K.toSubgroup) :
    Hecke.integratedAction ν ρ hρ.1
        (Hecke.HeckeAlgebra.toTestFunction ν (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra ν K hK h))
        v = cornerCharacter ν hρ.1 K hK hL h • v :=
  congrArg Subtype.val (cornerAction_eq_cornerCharacter_smul ν hρ.1 K hK hL h ⟨v, hv⟩)

include hρirr hj0 hj in
/-- **The Hecke character acts on the fixed smooth vectors of `P`.** -/
theorem cornerAction_smoothPart_eq (h : Hecke.HeckeAlgebra.Corner ν K hK)
    (x : fixedVectors (smoothPart (Rloc F G hG p)) K.toSubgroup)
    (hxP : ((x : smoothVectors (Rloc F G hG p)) :
      Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) ∈ P) :
    Hecke.cornerAction ν (smoothPart (Rloc F G hG p)) (isSmooth_smoothPart (Rloc F G hG p)) K hK
      h x = cornerCharacter ν hρ.1 K hK hL h • x := by
  apply Subtype.ext
  apply Subtype.ext
  have hmap := map_integratedAction (αq F G hG p) (smoothPart (Rloc F G hG p)) ν
    (continuous_αq F G hG p) (isSmooth_smoothPart (Rloc F G hG p))
    (smoothVectors (Rloc F G hG p)).subtype (fun y x => rfl)
    (Hecke.HeckeAlgebra.toTestFunction ν (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra ν K hK h))
    (x : smoothVectors (Rloc F G hG p))
  refine hmap.trans ?_
  exact summand_integral_eq_smul F G hG P hP p ρ hρ hρirr j hj0 hj ν K _ _
    (integratedAction_eq_cornerCharacter_smul F G p ρ hρ ν K hK hL h) _ hxP
    (fun k hk => congrArg Subtype.val (x.2 ⟨k, hk⟩))

include hρirr hj0 hj hL in
/-- A nonzero `K`-fixed vector of `P` in the image of `j`. -/
theorem exists_fixed_image :
    ∃ x : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G), x ∈ P ∧ x ≠ 0 ∧
      (∀ k ∈ K, αq F G hG p k x = x) ∧ ∃ v ∈ fixedVectors ρ K.toSubgroup, ((j v : P) : _) = x := by
  obtain ⟨⟨v, hv⟩, hv0, -⟩ := finrank_eq_one_iff'.mp hL
  have hinj := injective_of_isIrreducible
    ((restrictAction (Rb F G hG) P (summand_invariant F G hG P hP)).comp (ofPlace F G (.inr p)))
    ρ hρirr j hj hj0
  refine ⟨(j v : _), (j v).2, ?_, fun k hk => ?_, v, hv, rfl⟩
  · intro h0
    apply hv0
    apply Subtype.ext
    apply hinj
    change j v = j 0
    rw [map_zero]
    exact Subtype.ext h0
  · have h1 := congrArg Subtype.val (hj k v)
    rw [show ρ k v = v from hv ⟨k, hk⟩] at h1
    exact h1.symm

include hρirr hj0 hj in
/-- **The Hecke character is bounded by the `L¹` norm.** -/
theorem norm_cornerCharacter_le (h : Hecke.HeckeAlgebra.Corner ν K hK) :
    ‖cornerCharacter ν hρ.1 K hK hL h‖ ≤ ∫ g, ‖h g‖ ∂ν := by
  obtain ⟨x, hxP, hx0, hxfix, -⟩ := exists_fixed_image F G hG P hP p ρ hρirr j hj0 hj K hL
  set f := Hecke.HeckeAlgebra.toTestFunction ν (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra ν K hK h)
  have hX := summand_integral_eq_smul F G hG P hP p ρ hρ hρirr j hj0 hj ν K f _
    (integratedAction_eq_cornerCharacter_smul F G p ρ hρ ν K hK hL h) x hxP hxfix
  have hle : ‖∫ y, f y • αq F G hG p y x ∂ν‖ ≤ ∫ y, ‖h y‖ * ‖x‖ ∂ν := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1
    funext y
    rw [norm_smul, show ‖αq F G hG p y x‖ = ‖x‖ from norm_Rb F G hG _ x]
    rfl
  rw [hX, norm_smul, integral_mul_const] at hle
  exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hx0)

include hρirr hj0 hj in
/-- **The Hecke character is compatible with the involution.** -/
theorem cornerCharacter_star (h : Hecke.HeckeAlgebra.Corner ν K hK) :
    cornerCharacter ν hρ.1 K hK hL (star h) = conj (cornerCharacter ν hρ.1 K hK hL h) := by
  have := placeHaar_isMulRightInvariant F G hG (.inr p) ν
  have := Langlands.Global.ConstantTermAverage.isInvInvariant_of_isMulRightInvariant ν
  obtain ⟨x, hxP, hx0, hxfix, -⟩ := exists_fixed_image F G hG P hP p ρ hρirr j hj0 hj K hL
  set f := Hecke.HeckeAlgebra.toTestFunction ν (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra ν K hK h)
  set fs := Hecke.HeckeAlgebra.toTestFunction ν
    (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra ν K hK (star h))
  have hA := summand_integral_eq_smul F G hG P hP p ρ hρ hρirr j hj0 hj ν K fs _
    (integratedAction_eq_cornerCharacter_smul F G p ρ hρ ν K hK hL (star h)) x hxP hxfix
  have hB := summand_integral_eq_smul F G hG P hP p ρ hρ hρirr j hj0 hj ν K f _
    (integratedAction_eq_cornerCharacter_smul F G p ρ hρ ν K hK hL h) x hxP hxfix
  have hintA := testFunction_orbit_integrable (αq F G hG p) ν (continuous_αq F G hG p) fs x
  have hintB := testFunction_orbit_integrable (αq F G hG p) ν (continuous_αq F G hG p) f x
  have hinv : ∀ y, inner ℂ x (αq F G hG p y⁻¹ x) = conj (inner ℂ x (αq F G hG p y x)) := by
    intro y
    calc inner ℂ x (αq F G hG p y⁻¹ x)
        = inner ℂ (αq F G hG p y x) x :=
          (RestrictedTensor.inner_act_left (τ := αq F G hG p)
            (fun k x => norm_Rb F G hG _ x) y x x).symm
      _ = conj (inner ℂ x (αq F G hG p y x)) := (inner_conj_symm _ _).symm
  have key : inner ℂ x (∫ y, fs y • αq F G hG p y x ∂ν) =
      conj (inner ℂ x (∫ y, f y • αq F G hG p y x ∂ν)) := by
    rw [← integral_inner hintA, ← integral_inner hintB, ← integral_conj]
    simp_rw [inner_smul_right]
    rw [← integral_inv_eq_self (fun y => fs y * inner ℂ x (αq F G hG p y x)) ν]
    congr 1
    funext y
    change (star h) y⁻¹ * inner ℂ x (αq F G hG p y⁻¹ x) = _
    rw [Hecke.HeckeAlgebra.Corner.star_apply, inv_inv, hinv, map_mul]
    rfl
  rw [hA, hB, inner_smul_right, inner_smul_right, map_mul, inner_self_eq_norm_sq_to_K,
    map_pow, RCLike.conj_ofReal] at key
  · have hn : ((‖x‖ : ℂ) ^ 2) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hx0)
    have hc := mul_right_cancel₀ hn key
    exact hc

end Character

end Langlands.TraceFormula.L2Factorization
