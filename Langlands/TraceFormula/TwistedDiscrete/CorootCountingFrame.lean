import Langlands.TraceFormula.TwistedDiscrete.MaximalFaceSector
import Langlands.Stabilization.Spectral.CorootRadial

/-! # A common frame for maximal and lower faces -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj Classical
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces Langlands.Global.AdelicSiegelFactors
open Langlands.GroupScheme.RealTorusSpace


namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open Langlands.Stabilization.Spectral
open ProperLevi

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {𝓓 : InductionData F G} {n : ℕ} {X : Fin n → smoothModel F 𝓓.d}
  {J : Finset (Fin n)}

/-- A fixed frame admitting a coroot basis for the radial equation on every
parabolic compatible with the compact. -/
def IsCorootCountingFrame (D : InductionData F G) (X : Fin n → smoothModel F D.d)
    (J : Finset (Fin n)) : Prop :=
  AdaptedFrame D.hsmooth (D.K.comap (ofInfinite F G).toMonoidHom) X J ∧
  ∀ (fam : StandardParabolicFamily F G) (Q : StandardIndex F G fam.i fam.ν)
      (hK : IsIwasawaCompact (fam.p Q) D.K),
    IsIwasawaCompact (fam.p fam.bot) D.K →
    (∀ L, IsMaximalCompactSubgroup F (fam.M L)
      (D.K.comap (AdelicGroupPoints.map F (fam.M L) G (fam.l L ≫ fam.p L)).toMonoidHom)) →
    ∃ (d : ℕ) (v : Module.Basis (Fin d) ℝ (fam.relativeSimpleRoots Q → ℝ)),
      CorootHeightEquation (D := D) X fam Q hK v

theorem exists_corootCountingFrame (hr : CorootRadialStatement) (D : InductionData F G) :
    ∃ (n : ℕ) (X : Fin n → smoothModel F D.d) (J : Finset (Fin n)),
      IsCorootCountingFrame D X J := hr D

private theorem second_on_line {V : Type} [AddCommGroup V] [Module ℝ V]
    (f : V → ℂ) (b v w : V) (h : v = w ∨ v = -w) (t : ℝ) :
    deriv (deriv (fun a : ℝ => f (b + t • w + a • v))) 0 =
      deriv (deriv (fun a : ℝ => f (b + a • w))) t := by
  let u (a : ℝ) := f (b + a • w)
  rcases h with h | h
  · subst w
    have he : (fun a : ℝ => f (b + t • v + a • v)) = fun a => u (t + a) := by
      simp only [u, add_smul, add_assoc]
    rw [he, show deriv (fun a => u (t + a)) = fun a => deriv u (t + a) from
      funext (deriv_comp_const_add u t), deriv_comp_const_add, add_zero]
  · subst v
    have he : (fun a : ℝ => f (b + t • w + a • -w)) = fun a => u (t - a) := by
      simp only [u, add_smul, neg_smul, sub_eq_add_neg, smul_neg, add_assoc]
    rw [he, show deriv (fun a => u (t - a)) = -(fun a => deriv u (t - a)) from
      funext (deriv_comp_const_sub u t), deriv.neg, deriv_comp_const_sub, sub_zero, neg_neg]

/-- In one dimension, orient the basis vector in the positive direction.
The second derivative is unchanged by a reversal of sign. -/
theorem maximalHeightEquation_of_coroot (fam : StandardParabolicFamily F G)
    (Q : StandardIndex F G fam.i fam.ν) [Unique ↥(fam.relativeSimpleRoots Q)]
    (hK : IsIwasawaCompact (fam.p Q) 𝓓.K) {d : ℕ}
    {v : Module.Basis (Fin d) ℝ (fam.relativeSimpleRoots Q → ℝ)}
    (hv : CorootHeightEquation (D := 𝓓) X fam Q hK v) :
    ∃ w : ℝ, 0 < w ∧ MaximalHeightEquation (D := 𝓓) X fam Q hK w := by
  have hd := Module.finrank_eq_card_basis v
  rw [Module.finrank_pi, Fintype.card_unique, Fintype.card_fin] at hd
  subst d
  let a := v 0 default
  have ha : v 0 = fun _ => a := funext fun j => congrArg (v 0) (Subsingleton.elim j default)
  have hn : a ≠ 0 := by
    intro hz
    exact v.ne_zero 0 (ha.trans (by rw [hz]; rfl))
  let w := fun _ : fam.relativeSimpleRoots Q => |a|
  have hor : v 0 = w ∨ v 0 = -w := by
    rcases lt_or_gt_of_ne hn with h | h
    · right
      simpa only [w, abs_of_neg h, Pi.neg_def, neg_neg] using ha
    · left
      simpa only [w, abs_of_pos h] using ha
  refine ⟨|a|, abs_pos.mpr hn, ?_⟩
  intro b U x s f hf ψ c u Kinf
  obtain ⟨⟨hA, he⟩, heq, hfix, hb, hline⟩ := hv hf
  refine ⟨⟨fun t => hA (c t), ?_⟩, fun t => heq (c t), fun t => hfix (c t),
    fun t => hb (c t), hline b w⟩
  intro t g
  have h := he (c t) g
  rw [Fintype.sum_unique] at h
  exact h.trans (congrArg ((s : ℂ) * u t g + ·)
    (second_on_line (fun y => heightSection fam Q hK ψ (corootHeight fam Q y) g) b (v 0) w hor t))

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {hi : IsMaximalSplitTorus i} {hν : IsGenericCocharacter i ν}
set_option quotPrecheck false in
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus 𝓓.hG i hi ν hν
set_option quotPrecheck false in
local notation "Faces" => ↥(maximalCutoffFaces ν 𝓓.hG hi)

/-- The maximal sector estimate on the same adapted frame used for the
higher dimensional coroot equations. -/
theorem IsCorootCountingFrame.sector_count (hX : IsCorootCountingFrame 𝓓 X J)
    (h : IsMaximalFaceCompact hi hν 𝓓) (hs : InducedFormSmoothStatement)
    (hb : BoundaryRestrictionStatement) (hc : CuspidalHeightSectionStatement)
    (hI : MaximalCutoffIntegrabilityStatement)
    (ht : ∀ S : Faces, CanonicalDiscreteTraceClass
      ((𝓕).isCompatible (maximalFaceIndex 𝓓.hG hi S)).levi.isConnectedReductive) :
    HasMaximalSectorCount 𝓓 hi ν X := by
  intro U hle hU W I e s f he hcover hrow hf hz
  have hρ := bijective_restrictToTorus_minimal F G T i ν 𝓓.hG hi hν
  let D : RelativeRootReflectionData i := (𝓕).coroots
  have hint := h.high_integrals hI D hρ hf hz
  refine hint.eigenrowBound (hν := hν) hle hU hX.1 he hcover hrow hf hz ?_
  intro S b
  let := maximalFaceUnique 𝓓.hG hi hν S
  obtain ⟨_, _, hv⟩ := hX.2 (𝓕) (maximalFaceIndex 𝓓.hG hi S) (h.iwasawa S)
    (isIwasawaCompact_familyBot 𝓓.hG hi hν h.1) h.2.2.2
  obtain ⟨w, hw, hheight⟩ := maximalHeightEquation_of_coroot _ _ _ hv
  obtain ⟨d, hd⟩ := hint.radial_bounds hν hf S hw
  exact h.polynomial_modes S hs hb hc (ht S) hX.1 hU hle hw hheight hf hz b (d := d)
    (fun j => (hd j).mono fun _ hy => hy b)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
