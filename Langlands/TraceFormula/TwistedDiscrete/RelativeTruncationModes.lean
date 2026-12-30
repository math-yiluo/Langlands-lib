import Langlands.TraceFormula.TwistedDiscrete.RelativeHeightModes
import Langlands.Global.AdelicRelativeTruncationSplitOrbit
import Langlands.Global.AdelicSquareIntegrableConstantTermOrbits
import Langlands.Global.AdelicIrreducibleSubrepresentationFormReduction
import Langlands.Global.AdelicRelativeSplitChamberIntegral

/-! # A common set of decreasing modes for all relative truncations of an eigenrow -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.RestrictionSplitCentre
open Langlands.Global.ArthurTruncation Langlands.Global.ArthurParabolicSpaces

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open ProperLevi

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
local notation "A" => AdelicGroupPoints F G

section Orbit
variable (fam : StandardParabolicFamily F G) (Q : Langlands.Global.StandardIndex F G fam.i fam.ν)
local notation "P" => fam.P Q
local notation "B" => fam.relativeSimpleRoots Q
local notation "X" => (B → ℝ)
local notation "Λ" => ComplexCharacterParameter F P
local notation "ρ" => halfModulusParameter F P
local notation "pairP" => complexParameterPairing F P
local notation "L" => corootHeight fam Q
local notation "z" => fam.relativeSplitAdelicPoint Q
local notation "δ" => fam.relativeSplitCoordinateDensity Q
set_option quotPrecheck false in
local notation "pt" => fun c => fam.relativeParabolicSplitPoint Q
  ((fam.relativeSplitCoordinatesEquiv Q).symm c)

/-- The real part is a strictly negative linear combination of the simple
root coordinates, expressed as a function of the coroot coordinates. -/
def IsDecreasingRelativeMode (r : X →ₗ[ℝ] ℂ) : Prop :=
  ∃ d : B → ℝ, (∀ j, d j < 0) ∧
    ∀ c : X, (r c).re = ∑ j, d j * fam.relativeSplitRootCoordinates Q c j

theorem relativeHeightModes.le_of_splitOrbit {k n : ℕ} {lam : Fin k → Λ} {ψ : A → ℂ}
    (h : ∀ g : A, (fun x : fam.positiveSplitComponent Q =>
      ψ (AdelicGroupPoints.map F P G (fam.p Q) x.val * g)) ∈ fam.splitOrbitSpace Q lam n) :
    relativeHeightModes fam Q ψ ≤
      polyExpSpace (fun j => (pairP (lam j - ρ)).comp L) n := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨p, hp, he⟩ := fam.exists_eq_sum_splitOrbitMap_of_mem Q (h g)
  refine ⟨fun j => ⟨p j ∘ L, polynomialFunctions_comp_linear L (hp j)⟩, ?_⟩
  funext c
  let x : fam.positiveSplitComponent Q := ⟨(pt) c, fam.relativeParabolicSplitPoint_mem Q _⟩
  have hx := congrFun he x
  change ψ (AdelicGroupPoints.map F P G (fam.p Q) ((pt) c) * g) = _ at hx
  rw [fam.map_relativeParabolicSplitPoint, Finset.sum_apply] at hx
  change ∑ j, p j (L c) * Complex.exp (pairP (lam j - ρ) (L c)) =
    Real.sqrt (δ c).toReal • ψ (z c * g)
  rw [hx, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = Real.sqrt (δ c).toReal • (parameterPower F P (lam j) ((pt) c) *
    p j (characterLog F P ((pt) c)))
  have hlog : characterLog F P ((pt) c) = L c := fam.characterLog_relativeParabolicSplitPoint Q c
  rw [Complex.real_smul, sqrt_relativeSplitCoordinateDensity, hlog, parameterPower,
    parameterPower, hlog, map_sub, LinearMap.sub_apply, map_neg, LinearMap.neg_apply,
    sub_eq_add_neg, Complex.exp_add]
  ring

private theorem decreasing_of_norm {lam : Λ} (d : characterLattice fam.T → ℝ)
    (hd : ∀ j, d j < 0)
    (he : ∀ c : X, ‖parameterPower F P lam ((pt) c)‖ = ‖fam.halfModulus Q ((pt) c)‖ *
      Real.exp (∑ j ∈ B, d j * eval fam.T j (fam.relativeSplitVector Q c))) :
    IsDecreasingRelativeMode fam Q ((pairP (lam - ρ)).comp L) := by
  refine ⟨fun j => d j, fun j => hd j, fun c => ?_⟩
  have hlog : characterLog F P ((pt) c) = L c := fam.characterLog_relativeParabolicSplitPoint Q c
  have h := he c
  simp only [StandardParabolicFamily.halfModulus, parameterPower, hlog, Complex.norm_exp,
    ← Real.exp_add] at h
  have heq := Real.exp_injective h
  rw [LinearMap.comp_apply, map_sub, LinearMap.sub_apply, Complex.sub_re, heq, add_sub_cancel_left]
  exact (Finset.sum_coe_sort (B) (fun j => d j * eval fam.T j (fam.relativeSplitVector Q c))).symm

omit [NumberField F] in
theorem IsDecreasingRelativeMode.neg {r : X →ₗ[ℝ] ℂ} (hr : IsDecreasingRelativeMode fam Q r)
    {w : X} (hw : w ≠ 0) (hp : ∀ j, 0 ≤ fam.relativeSplitRootCoordinates Q w j) :
    (r w).re < 0 := by
  obtain ⟨d, hd, he⟩ := hr
  have hex : ∃ j, 0 < fam.relativeSplitRootCoordinates Q w j := by
    by_contra! hn
    obtain ⟨C, -, hC⟩ := fam.exists_sum_abs_le_relativeSplitRootCoordinates Q
    have hz (j) := le_antisymm (hn j) (hp j)
    have h₀ := hC w
    simp only [hz, abs_zero, Finset.sum_const_zero, mul_zero] at h₀
    apply hw
    funext j
    exact abs_nonpos_iff.mp ((Finset.single_le_sum (fun i _ => abs_nonneg (w i))
      (Finset.mem_univ j)).trans h₀)
  obtain ⟨j, hj⟩ := hex
  rw [he]
  exact Finset.sum_neg' (fun k _ => mul_nonpos_of_nonpos_of_nonneg (hd k).le (hp k))
    ⟨j, Finset.mem_univ _, mul_neg_of_neg_of_pos (hd j) hj⟩

end Orbit

variable {𝓓 : InductionData F G} {n : ℕ} {Y : Fin n → smoothModel F 𝓓.d}
  {U : OpenSubgroup (FiniteAdelicGroupPoints F G)} {x : Lp ℂ 2 (canonicalMeasure F G)}
  {s : ℝ} {f : FinitePlotSmoothRationalFunctions F G}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) 𝓓.K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))
  {S : Finset (characterLattice T)}

local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus 𝓓.hG i hi ν hν
local notation "Δf" => simpleFinset ν 𝓓.hG hi
set_option quotPrecheck false in
local notation "J" => (𝓕).finsetIndex S
set_option quotPrecheck false in
local notation "X" => ((𝓕).relativeSimpleRoots J → ℝ)
local notation "tr" => relativeTruncation 𝓓.hG hi D hK hρ S

/-- All truncation parameters use the same finite set of decreasing modes,
including when smaller standard constant terms are nonzero. -/
theorem RepresentsEigenrow.truncated_height_modes (hf : RepresentsEigenrow 𝓓 Y U x s f)
    (hS : S ⊂ Δf) :
    ∃ (k d : ℕ) (r : Fin k → X →ₗ[ℝ] ℂ), (∀ j, IsDecreasingRelativeMode (𝓕) J (r j)) ∧
      ∀ Tp : V T, relativeHeightModes (𝓕) J (tr Tp (evaluate F G f.val)) ≤ polyExpSpace r d := by
  let Q := (𝓕).finsetIndex Δf
  have htop : Q = (𝓕).top := by
    have he : (Δf : Set (characterLattice T)) = simpleRelativeRoots i ν := by
      ext j
      exact mem_simpleFinset 𝓓.hG hi
    apply Subtype.ext
    change (Δf : Set (characterLattice T)) ∩ simpleRelativeRoots i ν = simpleRelativeRoots i ν
    rw [he, Set.inter_self]
  have hlt : J < (𝓕).top := by
    refine lt_of_le_of_ne ((𝓕).le_top _) fun he => hS.2 ?_
    intro j hj
    have hmem : j ∈ ((𝓕).top).val := (mem_simpleFinset 𝓓.hG hi).mp hj
    rw [← he] at hmem
    exact hmem.1
  let φ := evaluate F G f.val
  have hφ : IsSquareIntegrableInducedForm 𝓓.K hK.isCompact 𝓓.rho 𝓓.hsmooth 𝓓.hcalc
      ((𝓕).p (𝓕).top) ((𝓕).iU (𝓕).top) ((𝓕).l (𝓕).top) φ := by
    let _ : IsIso ((𝓕).p (𝓕).top) := (𝓕).isIso_topParabolic
    refine isSquareIntegrableInducedForm_of_isIso ((𝓕).isCompatible (𝓕).top).levi 𝓓.hG
      ((𝓕).isUnipotentRadical (𝓕).top) hK.isCompact hf.1 ?_ ((Lp.memLp x).ae_eq hf.2.2.1)
    have hle : canonicalSubgroup F G ≤ canonicalRationalSubgroup F G := le_sup_left
    exact fun b hb => hf.2.1 b (hle hb)
  have hmin : IsIwasawaCompact ((𝓕).p (𝓕).bot) 𝓓.K := hK
  obtain ⟨k, d, lam, b, dc, hb, hdec, hdc, hnorm⟩ :=
    (𝓕).exists_polynomialOrbits_constantTerm_of_squareIntegrable 𝓓.hmax hmin 𝓓.rho
      𝓓.hsmooth 𝓓.hrho (𝓕).top J hlt hφ
  let P := (𝓕).P J
  refine ⟨k, d, fun j => (complexParameterPairing F P
    (lam j - halfModulusParameter F P)).comp (corootHeight (𝓕) J), ?_, ?_⟩
  · intro j
    apply decreasing_of_norm (𝓕) J (dc j) (hdc j)
    intro c
    obtain ⟨t, ht, ht'⟩ := (𝓕).exists_torusPoint_relativeSplitAdelicPoint J c
    have he : ((𝓕).relativeSimpleRoots J : Set (characterLattice (𝓕).T)) =
        (𝓕).top.val \ (J).val := by
      ext α
      change α ∈ (𝓕).relativeSimpleRoots J ↔
        α ∈ simpleRelativeRoots (𝓕).i (𝓕).ν ∧ α ∉ (J).val
      rw [StandardParabolicFamily.relativeSimpleRoots, Finset.mem_filter, mem_simpleFinset]
    exact hnorm j _ he _ t.val _ ((𝓕).relativeSplitVector_mem J c).1
      (((𝓕).map_relativeParabolicSplitPoint J c).trans ht) ht'
  · intro Tp
    apply relativeHeightModes.le_of_splitOrbit (𝓕) J (lam := lam)
    have hQ : IsSquareIntegrableInducedForm 𝓓.K hK.isCompact 𝓓.rho 𝓓.hsmooth 𝓓.hcalc
        ((𝓕).p Q) ((𝓕).iU Q) ((𝓕).l Q) φ := htop.symm ▸ hφ
    exact relativeTruncation_mem_splitOrbitSpace 𝓓.hG hi hν D hK hρ hS.1 (Finset.Subset.refl _)
      Tp hQ.1.2.1.1 hQ.1.1 hb hdec

/-- One box, rate and factor suffice for the entire family as the truncation
parameter and adelic base point vary. The initial bound can vary with the profile. -/
theorem RepresentsEigenrow.truncated_height_decay (hf : RepresentsEigenrow 𝓓 Y U x s f)
    (hS : S ⊂ Δf) {m : ℕ} (w : Fin m → X) (hw : ∀ j, w j ≠ 0)
    (hp : ∀ j β, 0 ≤ (𝓕).relativeSplitRootCoordinates J (w j) β) :
    ∃ (l : ℕ) (rate C : ℝ), 0 < rate ∧ 0 ≤ C ∧
      ∀ Tp : V T, ∀ u ∈ relativeHeightModes (𝓕) J (tr Tp (evaluate F G f.val)),
      ∀ (b : X) (M : ℝ),
        (∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j ∧ t j ≤ l) → ‖u (b + ∑ j, t j • w j)‖ ≤ M) →
        ∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j) →
          ‖u (b + ∑ j, t j • w j)‖ ≤ C * M * Real.exp (-rate * ∑ j, t j) := by
  obtain ⟨k, d, r, hr, hle⟩ := hf.truncated_height_modes hi hν D hK hρ hS
  let gap (p : Fin k × Fin m) := -(r p.1 (w p.2)).re
  let R := insert (1 : ℝ) (Finset.univ.image gap)
  have hR : R.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let ε := R.min' hR
  have hε : 0 < ε := by
    have hm : ε ∈ R := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hm with h1 | h2
    · exact h1.symm ▸ zero_lt_one
    obtain ⟨p, -, hgap⟩ := Finset.mem_image.mp h2
    rw [← hgap]
    exact neg_pos.mpr ((hr p.1).neg (𝓕) J (hw p.2) (hp p.2))
  have hneg (q) (hq : q ∈ Set.range r) (j) : (q (w j)).re ≤ -ε := by
    obtain ⟨i₀, rfl⟩ := hq
    have hmin : ε ≤ -(r i₀ (w j)).re :=
      Finset.min'_le R (gap (i₀, j)) (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem gap (Finset.mem_univ (i₀, j))))
    simpa only [neg_neg] using neg_le_neg hmin
  let l := Fintype.card (Fin k) * (d + 1)
  obtain ⟨C, hC, h⟩ := exists_polyExp_cone_bound (Set.range r) w hε hneg l zero_lt_one
  refine ⟨l, ε / 2, C, half_pos hε, hC, fun Tp u hu b M hb =>
    h u (isPolyExpWithin_of_mem_polyExpSpace (hle Tp hu)) b M ?_⟩
  simpa only [mul_one] using hb

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
