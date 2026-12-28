import Langlands.TraceFormula.Ordinary.SplitOrbitDimension
import Langlands.TraceFormula.Ordinary.StrictStepExponents
import Langlands.Global.AdelicSquareIntegrableConstantTermOrbits

/-! From bounds on split orbit dimensions to strict orbit lists. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace Langlands.Global.PositiveRealTorus
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.AdelicSiegelFactors
open Langlands.Global.ArthurTruncation Langlands.Global.ArthurParabolicSpaces

namespace Langlands.TraceFormula.Ordinary

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {K : Subgroup (AdelicGroupPoints F G)} {r d : ℕ} {rho : MatrixRepresentation G (Fin r)}
  {hs : SmoothOfRelativeDimension d G.X.hom}

local notation "H" => AdelicGroupPoints F G

section
variable (fam : StandardParabolicFamily F G) (g : LocalFinitenessGroupDatum fam.i fam.ν)
local notation "Idx" => Langlands.Global.StandardIndex F G fam.i fam.ν
local notation "Δ" => simpleRelativeRoots fam.i fam.ν
local notation "pt" => AdelicGroupPoints.map F fam.T.toGrp G fam.i
local notation "atP" => fun J => AdelicGroupPoints.map F (fam.P J) G (fam.p J)

/-- Common dimension bound for the positive split translates of the individual
proper constant terms of a function. -/
def ConstantTermDimensionBound (b : ℕ) (φ : H → ℂ) : Prop :=
  ∀ J : Idx, J ≠ fam.top → SplitOrbitBound fam J b (fam.constantTerm J φ)

private theorem strict_of_negative (J : Idx) [Fintype (fam.OmittedLeviSimpleRoot fam.top J)]
    {z : ComplexCharacterParameter F (fam.P J)}
    (hz : fam.HasNegativeRelativeExponentCoefficients fam.top J z)
    (α : Δ) (ha : α.val ∉ J.val) (x : AdelicGroupPoints F (fam.P J)) (hx : atP J x = pt (g.t α)) :
    ‖parameterPower F (fam.P J) (z + halfModulusParameter F (fam.P J)) x‖ <
      ‖fam.halfModulus J x‖ := by
  obtain ⟨c, hc, hceq⟩ := fam.exists_pair_chamberEmbedding_eq_sum fam.top J hz
  obtain ⟨v, hv⟩ := exists_cocharacterFunctional_eq fam.maximalSplit.isSplitSubtorus.1
    (characterLog F fam.T.toGrp (g.t α))
  obtain ⟨_, _, _, ht, _⟩ := localFinitenessTorusCoordinates fam.i fam.ν fam.connectedReductive
    fam.maximalSplit fam.generic g.u g.t g.z g.isLocalFinitenessGroupData
  have hp : 0 < eval fam.T α.val v := by
    rw [eval_eq_pair, ← cocharacterFunctional_apply, hv]
    exact (ht α).1
  have hzero (β : characterLattice fam.T) (hβ : β ∈ Δ) (hne : β ≠ α.val) :
      eval fam.T β v = 0 := by
    have hn : (⟨β, hβ⟩ : Δ) ≠ α := fun h => hne (congrArg Subtype.val h)
    have hval := g.isLocalFinitenessGroupData.2.2.1 α ⟨β, hβ⟩ hn
    rw [eval_eq_pair, ← cocharacterFunctional_apply, hv, characterLog_eq_log_characterValue,
      hval, map_one]
    simp
  have hm : v ∈ rootAnnihilator fam.T J.val := (mem_rootAnnihilator _ _).mpr
    fun β hβ => hzero β (J.property hβ) (fun h => ha (h ▸ hβ))
  let S := (fam.finite_simpleRoots.sdiff (t := J.val)).toFinset
  have hS : (S : Set (characterLattice fam.T)) = fam.top.val \ J.val := Set.Finite.coe_toFinset _
  have hmem : α.val ∈ S := by
    change α.val ∈ (S : Set (characterLattice fam.T))
    rw [hS]
    exact ⟨α.property, ha⟩
  have hneg : (∑ β ∈ S, c β * eval fam.T β v) < 0 := by
    rw [Finset.sum_eq_single_of_mem α.val hmem]
    · exact mul_neg_of_neg_of_pos (hc _) hp
    · intro β hβ hn
      have hsub : β ∈ (S : Set (characterLattice fam.T)) := hβ
      rw [hS] at hsub
      rw [hzero β hsub.1 hn, mul_zero]
  rw [StandardParabolicFamily.parameterPower_add, norm_mul,
    fam.norm_parameterPower_eq_exp_pair J z hx hv.symm,
    hceq S hS v hm]
  exact mul_lt_of_lt_one_left (norm_pos_iff.mpr (show fam.halfModulus J x ≠ 0 from
    Complex.exp_ne_zero _)) (Real.exp_lt_one_iff.mpr hneg)

private theorem strict_orbit_of_dimension
    (hmax : IsMaximalCompactSubgroup F G K) (hmin : IsIwasawaCompact (fam.p fam.bot) K)
    (hrho : IsClosedSubgroup rho) {φ : H → ℂ}
    (hφ : IsSquareIntegrableInducedForm K hmin.isCompact rho hs
      (adelicDifferentialCommutator_of_smooth F G hs) (fam.p fam.top) (fam.iU fam.top)
      (fam.l fam.top) φ)
    {b : ℕ} (hb : ConstantTermDimensionBound fam b φ) (J : Idx) (hJ : J ≠ fam.top)
    (pad : ComplexCharacterParameter F (fam.P J))
    (hpad : ∀ (α : Δ), α.val ∉ J.val → ∀ x ∈ fam.positiveSplitComponent J,
      atP J x = pt (g.t α) → ‖parameterPower F (fam.P J) pad x‖ < ‖fam.halfModulus J x‖) :
    StrictOrbitBound fam g J b b φ := by
  have hfin : Finite Δ := fam.finite_simpleRoots.to_subtype
  let _ : Fintype (fam.OmittedLeviSimpleRoot fam.top J) := Fintype.ofFinite _
  have hlt : J < fam.top := lt_of_le_of_ne (fam.le_top J) hJ
  have hct := constantTermAutomorphy F G fam (K.comap (ofInfinite F G).toMonoidHom) rho hs
    hrho fam.top J hlt.le φ hφ.1
  obtain ⟨s, c, hdec⟩ := (adelicNormalizedExponentDecompositionReduction parabolicHarishChandraFiniteness)
    F G fam.connectedReductive K rho hs hmax hrho fam hmin J _ hct
  obtain ⟨hlen, hdeg⟩ := (hb J hJ).components hdec.sum_eq hdec.exponent
  let t := s.filter fun z => c z ≠ 0
  let e : t ↪ Fin b := t.equivFin.toEmbedding.trans (Fin.castLEEmb hlen)
  let lam (z : t) := z.val + halfModulusParameter F (fam.P J)
  let f (z : t) := c z.val
  refine ⟨Function.extend e lam (fun _ => pad), Function.extend e f 0, ?_, ?_, ?_⟩
  · intro k
    by_cases hk : ∃ z, e z = k
    · obtain ⟨z, rfl⟩ := hk
      rw [e.injective.extend_apply, e.injective.extend_apply]
      exact hdeg z.val (Finset.mem_filter.mp z.property).1
    rw [Function.extend_apply' f (0 : Fin b → H → ℂ) k hk]
    intro y
    exact ⟨0, Submodule.zero_mem _, fun x _ => by simp [StandardParabolicFamily.unnormalizedAction]⟩
  · have hsum : fam.constantTerm J φ = ∑ z ∈ t, c z := by
      rw [hdec.sum_eq, show t = s.filter (fun z => c z ≠ 0) from rfl, Finset.sum_filter_ne_zero]
    rw [hsum, ← Finset.sum_coe_sort t (fun z => c z)]
    exact Fintype.sum_of_injective e e.injective f _ (fun k hk => Function.extend_apply' _ _ _ hk)
      (fun z => (e.injective.extend_apply f 0 z).symm)
  · intro α ha x hx he k
    by_cases hk : ∃ z, e z = k
    · obtain ⟨z, rfl⟩ := hk
      rw [e.injective.extend_apply]
      have hz := Finset.mem_filter.mp z.property
      exact strict_of_negative fam g J
        (fam.hasNegativeRelativeExponentCoefficients_of_squareIntegrable hmax hmin rho hs hrho
          fam.top hφ J hlt hdec hz.1 hz.2) α ha x he
    rw [Function.extend_apply' lam (fun _ => pad) k hk]
    exact hpad α ha x hx he

end

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G)
  (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν) (g : LocalFinitenessGroupDatum i ν)
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν

/-- A dimension bound implies both uniform orbit estimates and the strict step
inequalities for any choice of the local finiteness datum. -/
theorem strictOrbitBound_of_dimension (hmax : IsMaximalCompactSubgroup F G K)
    (hmin : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (hrho : IsClosedSubgroup rho) {φ : H → ℂ}
    (hφ : IsSquareIntegrableInducedForm K hmax.1 rho hs
      (adelicDifferentialCommutator_of_smooth F G hs) ((𝓕).p (𝓕).top) ((𝓕).iU (𝓕).top)
      ((𝓕).l (𝓕).top) φ)
    {b : ℕ} (hb : ConstantTermDimensionBound (𝓕) b φ)
    (J : Langlands.Global.StandardIndex F G i ν) (hJ : J ≠ (𝓕).top) :
    StrictOrbitBound (𝓕) g J b b φ := by
  let _ := hi.isSplitSubtorus.mono
  obtain ⟨D, _⟩ := relativeRootReflectionExistence F G hG T i hi
  have hρ := bijective_restrictToTorus_minimal F G T i ν hG hi hν
  obtain ⟨pad, hpad⟩ := exists_strictStepLabel hG hi hν D hmin hρ g J
  exact strict_orbit_of_dimension (𝓕) g hmax hmin hrho hφ hb J hJ pad hpad

end Langlands.TraceFormula.Ordinary
