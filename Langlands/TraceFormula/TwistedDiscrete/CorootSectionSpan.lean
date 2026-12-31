import Langlands.TraceFormula.TwistedDiscrete.CorootSectionProfiles
import Langlands.TraceFormula.TwistedDiscrete.RadialSectionRange
import Langlands.TraceFormula.TwistedDiscrete.MaximalFaceSpan
import Langlands.TraceFormula.TwistedDiscrete.NormOneSpectrum

/-! # A polynomial bound for the span of coroot section values -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option maxRecDepth 5500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical InnerProductSpace
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.RestrictionSplitCentre
open Langlands.Stabilization.Spectral Langlands.QuotientIntegration

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open ProperLevi

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (𝓓 : InductionData F G) (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {n d : ℕ}
local notation "A" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "B" => (fam.relativeSimpleRoots J → ℝ)
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
set_option quotPrecheck false
local notation "K∞" => 𝓓.K.comap (ofInfinite F G).toMonoidHom
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter 𝓓.hG
local notation "H" => normOneTangent 𝓓.hsmooth 𝓓.hG

/-- The constant term of a represented discrete eigenrow for which all
strict subface terms vanish. -/
def IsCuspidalFaceTerm (X : Fin n → smoothModel F 𝓓.d) (U : OpenSubgroup Hf)
    (s : ℝ) (ψ : A → ℂ) : Prop :=
  ∃ (x : E) (f : FinitePlotSmoothRationalFunctions F G),
    x ∈ discreteEigenblock 𝓓.hsmooth (H ∘ X) π₀ U s ∧ RepresentsEigenrow 𝓓 X U x s f ∧
    (∀ I, I < J → fam.constantTerm I (evaluate F G f.val) = 0) ∧
    ψ = fam.constantTerm J (evaluate F G f.val)

variable {𝓓} {X : Fin n → smoothModel F 𝓓.d} {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
  {D : Finset (Fin n)} (hK : IsIwasawaCompact (fam.p J) 𝓓.K)
local notation "Y" => InducingParabolic.ofStandard 𝓓 fam J hK

/-- Uniformly over the height and the original spectral window, the sections
are in the image of a single low spectral subspace of the inducing space. -/
theorem polynomial_coroot_sections (hir : InducingRadialStatement)
    (hI : IsIwasawaCompact (fam.p fam.bot) 𝓓.K)
    (hM : ∀ L, IsMaximalCompactSubgroup F (fam.M L)
      (𝓓.K.comap (AdelicGroupPoints.map F (fam.M L) G (fam.l L ≫ fam.p L)).toMonoidHom))
    (hX : AdaptedFrame 𝓓.hsmooth K∞ X D) (hle : finiteLevel U ≤ 𝓓.K)
    (hU : IsCompact (U : Set Hf)) {v : Module.Basis (Fin d) ℝ B}
    (hv : CorootHeightEquation (D := 𝓓) X fam J hK v)
    (htrace : CanonicalDiscreteTraceClass (Y).r.isCompatible.levi.isConnectedReductive) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∃ W : Submodule ℂ (A → ℂ),
      FiniteDimensional ℂ W ∧ (Module.finrank ℂ W : ℝ) ≤ C * R ^ k ∧
      ∀ (s : ℝ) (ψ : A → ℂ), ‖(s : ℂ)‖ ≤ R → IsCuspidalFaceTerm 𝓓 fam J X U s ψ →
        ∀ b : B, corootSection fam J hK ψ b ∈ W := by
  obtain ⟨-, ⟨ρ, hρ⟩, hm⟩ := inducedRealization F G Y
  let Γ := parabolicQuotientSubgroup F (Y).p (Y).iU (Y).l
  obtain ⟨⟨M, hM'⟩, _, _, hm'⟩ := hm hρ 1 (by exact continuous_const) Γ rfl (fun _ _ => rfl)
  let T : (Y).RealizedAction 1 Γ := ⟨ρ, hρ, M, hM', hm'⟩
  obtain ⟨P, _, hP⟩ := exists_section_maps T
  have ht := (Y).hasHilbertSchmidtTests hρ htrace
  have hd := hX.discretePart_le_normOne 𝓓.hG 𝓓.hmax.isMaximalCompact_comap_ofInfinite.1
    hρ.norm (fun y => (hρ.continuous y).comp (ofInfinite F G).continuous)
  have htop := ht.discretePart_eq_top hρ.norm hρ.continuous 𝓓.hsmooth
  obtain ⟨C, k, hC, hb⟩ := ht.eigenrowBound 𝓓.hG hρ.norm hρ.continuous
    (Ordinary.induced_centre T) hU 𝓓.hsmooth hX.1
  obtain ⟨a, ha⟩ := exists_relative_growth fam J 𝓓
  let r (j : Fin d) := a (v j)
  let L := 1 + ∑ j, r j ^ 2
  have hsum : 0 ≤ ∑ j, r j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hL : 1 ≤ L := le_add_of_nonneg_right hsum
  refine ⟨C * L ^ k, k, mul_nonneg hC (pow_nonneg (zero_le_one.trans hL) _), fun R hR => ?_⟩
  let V := lowEigenblocks 𝓓.hsmooth (H ∘ X) ρ U (L * R)
  obtain ⟨hfin, hdim⟩ := hb.low hρ.norm (one_le_mul_of_one_le_of_one_le hL hR)
  rw [mul_pow, ← mul_assoc] at hdim
  refine ⟨V.map P, inferInstance, (Nat.cast_le.mpr (Submodule.finrank_map_le P V)).trans hdim, ?_⟩
  rintro s _ hs ⟨x, f, -, hf, hz, rfl⟩ b
  obtain ⟨u, hu, hc, he⟩ := hir 𝓓 fam J hK hI hM hv hf hz
  obtain ⟨hfix, heq⟩ := he ρ hρ
  have hrad : HasRadialSections 𝓓.hsmooth (H ∘ X) ρ s (fun j => v j) u :=
    ⟨fun c j => (hc c (v j)).1, heq⟩
  let ψ := fam.constantTerm J (evaluate F G f.val)
  have hW := (hf.relative_modes fam J hI hM).1
  have hs' : s + ∑ j, r j ^ 2 ≤ L * R := by
    rw [Complex.norm_real, Real.norm_eq_abs] at hs
    unfold L
    nlinarith [le_abs_self s, mul_nonneg hsum (sub_nonneg.mpr hR)]
  refine ⟨u b, ?_, (hP _ _ (hu b)).1⟩
  refine hrad.mem_low hρ.norm (relativeHeightModes fam J ψ) (relativeHeightModes.shift fam J)
    (a := r) (fun p hp j => ha hf p hp (v j)) (fun y => ?_) hd hfin hs' b
    ⟨htop.symm ▸ Submodule.mem_top, ?_⟩
  · exact corootSection_linear_profile fam J hK T (ψ := ψ) (u := u) hu (innerSL ℂ y).toLinearMap
  · rintro g ⟨k, hk, rfl⟩
    exact hfix b k hk (hle ⟨k, hk, rfl⟩)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
