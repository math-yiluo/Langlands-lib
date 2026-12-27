import Langlands.TraceFormula.TwistedDiscrete.RankOneRadialPart
import Langlands.TraceFormula.TwistedDiscrete.EllipticFlow
import Langlands.TraceFormula.TwistedDiscrete.RadialChainRule

/-! # A geometric criterion for the radial part -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj InnerProductSpace Topology
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.ArthurTruncation Langlands.Global.ArthurParabolicSpaces
open Langlands.Global.AdelicSiegelFactors

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {n : ℕ}
  [IsAffineHom G.X.hom] {𝓓 : ProperLevi.InductionData F G}

open ProperLevi
local notation "A" => AdelicGroupPoints F G
local notation "ιi" => ContinuousMonoidHom.toMonoidHom (ofInfinite F G)
open Langlands.Stabilization.Spectral
local notation "K∞" => 𝓓.K.comap ιi
open scoped ContDiff
variable (fam : StandardParabolicFamily F G) (Q : StandardIndex F G fam.i fam.ν)
  (hK : IsIwasawaCompact (fam.p Q) 𝓓.K)
local notation "H" => RealCharacterDual F (fam.P Q)
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "S" => heightSection fam Q hK
local notation "Aut" => fam.IsAutomorphicOn 𝓓.hsmooth K∞ 𝓓.rho Q
local notation "π" => AdelicGroupPoints.map F (fam.P Q) G (fam.p Q)
local notation "ρ" => halfModulusParameter F (fam.P Q)

/-- Along the given flows all height increments are parallel to `v`, their
speeds have unit squared sum, and the first-order terms balance on smooth
normalized sections. -/
def BalancedHeightFlows (v : H) (c : Fin n → ℝ → M) : Prop :=
  ∀ g : A, ∃ q : Fin n → ℝ → ℝ,
    (∀ i, ContDiff ℝ 2 (q i)) ∧ (∀ i, q i 0 = 0) ∧
    (∀ i s, hK.height (adelicFlowPath g (c i) s) = hK.height g + q i s • v) ∧
    (∑ i, deriv (q i) 0 ^ 2 = 1) ∧
    ∀ φ : A → ℂ, Aut φ → IsSplitComponentEquivariant (fam.p Q) (fam.l Q) φ →
      RadialPathBalance q (fun i => adelicFlowPath g (c i)) g φ

variable {fam Q hK} {X : Fin n → smoothModel F 𝓓.d}
  {c : Fin n → ℝ → InfiniteAdelicGroupPoints F G} {v : RealCharacterDual F (fam.P Q)}

private theorem moving_heightSection (b : H) (g : A) {q : Fin n → ℝ → ℝ}
    (h : ∀ i s, hK.height (adelicFlowPath g (c i) s) = hK.height g + q i s • v)
    {x : AdelicGroupPoints F (fam.P Q)} (hx : x ∈ fam.positiveSplitComponent Q)
    (t : ℝ) (hl : characterLog F (fam.P Q) x + hK.height g = b + t • v)
    (ψ : A → ℂ) (i : Fin n) (s : ℝ) :
    S ψ (b + (t + q i s) • v) (adelicFlowPath g (c i) s) =
      parameterPower F (fam.P Q) (-ρ) x * ψ (adelicFlowPath (π x * g) (c i) s) := by
  have he : characterLog F (fam.P Q) x + hK.height (adelicFlowPath g (c i) s) =
      b + (t + q i s) • v := by rw [h, ← add_assoc, hl, add_smul, add_assoc]
  rw [heightSection_eq fam Q hK ψ _ _ hx he, StandardParabolicFamily.normalizedAction,
    adelicFlowPath, adelicFlowPath, mul_assoc]

/-- The radial part follows from the geometric balance on the actual fixed
sections, using the finite exponent decomposition on the parabolic quotient. -/
theorem BalancedHeightFlows.radialPart (h : BalancedHeightFlows (𝓓 := 𝓓) fam Q hK v c)
    (hc : ∀ i, DirectionalFlow 𝓓.hsmooth (X i) (c i)) (ha : HeightSectionAutomorphyStatement)
    (hI : IsIwasawaCompact (fam.p fam.bot) 𝓓.K)
    (hM : ∀ J, IsMaximalCompactSubgroup F (fam.M J)
      (𝓓.K.comap (AdelicGroupPoints.map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom))
    (b : H) : HasEllipticRadialPart (𝓓 := 𝓓) fam Q hK X (fun t => b + t • v) := by
  intro ψ hψ hu g t
  obtain ⟨q, hq, hzero, hinc, hn, hbal⟩ := h g
  let u : ℝ → (⊤ : Submodule ℂ (A → ℂ)) := fun a => ⟨S ψ (b + a • v), Submodule.mem_top⟩
  have hline : IsSplitHeightLine fam Q ψ v u :=
    heightSection_line fam Q hK b v (fun _ => Submodule.mem_top)
  obtain ⟨r, m, hr⟩ := hline.radialFamily_of_automorphic fam Q 𝓓.hmax hI hM 𝓓.hsmooth 𝓓.hrho hψ
  have hb (a : ℝ) : RadialPathBalance q (fun i => adelicFlowPath g (c i)) g (u a).val := by
    let := fam.isClosedImmersion_p Q
    exact hbal _ (ha fam Q hK hI 𝓓.hmax hM 𝓓.rho 𝓓.hsmooth 𝓓.hrho hψ _)
      (heightSection_equivariant fam Q hK ψ _)
  have he := hr.deriv_twice_paths (g := g) («γ» := fun i => adelicFlowPath g (c i))
    (fun i => (hc i).adelicFlowPath_zero g)
    (fun a i => ((hc i).contDiff_adelicFlowPath (hu a) g).of_le (by simp)) hq hzero hn hb t
  obtain ⟨e, he'⟩ := (fam.standardPositiveLog Q).2
  let x := e.symm (Multiplicative.ofAdd (b + t • v - hK.height g))
  have hl : characterLog F (fam.P Q) x.val + hK.height g = b + t • v := by
    rw [← he', show e x = _ from e.apply_symm_apply _, toAdd_ofAdd, sub_add_cancel]
  dsimp only [u] at he
  simp_rw [moving_heightSection b g hinc x.property t hl ψ, deriv_const_mul_field',
    ← Finset.mul_sum] at he
  rw [sliceEllipticAction_flow 𝓓.hcalc hc (hu t),
    heightSection_eq fam Q hK (sliceEllipticAction _ _ _ _) _ g x.property hl,
    StandardParabolicFamily.normalizedAction, sliceEllipticAction_flow 𝓓.hcalc hc hψ.2.1,
    heightSection_eq fam Q hK ψ (b + t • v) g x.property hl,
    StandardParabolicFamily.normalizedAction, mul_sub, he]
  ring

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
