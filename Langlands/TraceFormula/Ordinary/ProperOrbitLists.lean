import Langlands.TraceFormula.Ordinary.ResidualConstantTerms
import Langlands.TraceFormula.TwistedDiscrete.ResidualAutomorphicRows
import Langlands.Global.AdelicIrreducibleSubrepresentationFormReduction
import Langlands.Global.AdelicTopEisensteinContinuation
import Langlands.Global.AdelicTruncatedEisensteinFamilyMainTermEquivariance
import Langlands.Global.AdelicLocalFinitenessProductBridge
import Langlands.Global.AdelicEisensteinFamilyLinearity
import Langlands.GroupScheme.AffineLinearEmbeddingProof

/-! # Proper constant terms of square-integrable elliptic eigenforms -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace Classical
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.Global.PositiveRealTorus
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.NormalizedDiscrete TwistedDiscrete.ProperLevi

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) {n : ℕ}

local notation "H" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "Idx" => Langlands.Global.StandardIndex F G fam.i fam.ν

/-- A single list at one parabolic, with coefficients allowed to vary over `A`. -/
def OrbitListAt (J : Idx) (A : Set (H → ℂ)) (b p : ℕ) : Prop :=
  ∃ lam : Fin b → ComplexCharacterParameter F (fam.P J),
    ∀ φ ∈ A, ∃ f : Fin b → H → ℂ, (∀ j, fam.HasPolynomialOrbit J (lam j) p (f j)) ∧
      fam.constantTerm J φ = ∑ j, f j

variable {fam}

theorem OrbitListAt.mono {J : Idx} {A : Set (H → ℂ)} {b p b' p' : ℕ}
    (h : OrbitListAt fam J A b p) (hb : b ≤ b') (hp : p ≤ p') : OrbitListAt fam J A b' p' := by
  obtain ⟨lam, h⟩ := h
  have he := Fin.castLE_injective hb
  refine ⟨Function.extend (Fin.castLE hb) lam 0, fun φ hφ => ?_⟩
  obtain ⟨f, hf, hsum⟩ := h φ hφ
  refine ⟨Function.extend (Fin.castLE hb) f 0, fun j => ?_, hsum.trans ?_⟩
  · by_cases hj : ∃ i, Fin.castLE hb i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [he.extend_apply, he.extend_apply]
      exact fam.hasPolynomialOrbit_of_degree_le J hp (hf i)
    · rw [Function.extend_apply' f (0 : Fin b' → H → ℂ) j hj]
      intro g
      exact ⟨0, Submodule.zero_mem _, fun x _ => by simp [StandardParabolicFamily.unnormalizedAction]⟩
  · exact Fintype.sum_of_injective _ he _ _ (fun j hj => Function.extend_apply' _ _ _ hj)
      (fun i => (he.extend_apply f 0 i).symm)

/-- The finite standard index set allows unrelated list lengths and degrees. -/
theorem uniform_orbitLists {A : Set (H → ℂ)}
    (h : ∀ J : Idx, ∃ b p, OrbitListAt fam J A b p) :
    ∃ b p, ∀ J : Idx, OrbitListAt fam J A b p := by
  have : Finite Idx := (Set.Finite.finite_subsets fam.finite_simpleRoots).to_subtype
  let _ := Fintype.ofFinite Idx
  choose b p hb using h
  exact ⟨Finset.univ.sup b, Finset.univ.sup p, fun J => (hb J).mono
    (Finset.le_sup (f := b) (Finset.mem_univ J)) (Finset.le_sup (f := p) (Finset.mem_univ J))⟩

variable (fam) (D : InductionData F G)

local notation "X∞" => D.K.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G))
local notation "Z" => normOneTangent D.hsmooth D.hG

/-- The actual level-fixed square-integrable automorphic eigenforms in a bounded window. -/
def ellipticForms (X : Fin n → smoothModel F D.d) (U : OpenSubgroup Hf) (L : ℝ) : Set (H → ℂ) :=
  {φ | IsSquareIntegrableInducedForm D.K D.hmax.1 D.rho D.hsmooth D.hcalc (fam.p fam.top)
      (fam.iU fam.top) (fam.l fam.top) φ ∧
    (∀ u ∈ U, ∀ g, φ (g * ofFinite F G u) = φ g) ∧
    ∃ (s : ℝ) (f : FinitePlotSmoothRationalFunctions F G), 1 ≤ s ∧ s ≤ L ∧
      φ = evaluate F G f.val ∧ actualAdelicEnvelopingAction F G D.hsmooth
        (ellipticElement D.hsmooth (Z ∘ X)) f = (s : ℂ) • f}

variable {D} {X : Fin n → smoothModel F D.d} {U : OpenSubgroup (FiniteAdelicGroupPoints F G)} {L : ℝ}

theorem mem_ellipticForms_of_representative {x : E} {s : ℝ} {f : FinitePlotSmoothRationalFunctions F G}
    (h : RepresentsEigenrow D X U x s f) (hs : 1 ≤ s) (hL : s ≤ L) :
    evaluate F G f.val ∈ ellipticForms fam D X U L := by
  let : IsIso (fam.p fam.top) := fam.isIso_topParabolic
  refine ⟨isSquareIntegrableInducedForm_of_isIso (fam.isCompatible fam.top).levi D.hG
    (fam.isUnipotentRadical fam.top) D.hmax.1 h.1 ?_ ((Lp.memLp x).ae_eq h.2.2.1),
    h.2.2.2.1, s, f, hs, hL, rfl, h.2.2.2.2⟩
  have hincl : canonicalSubgroup F G ≤ canonicalRationalSubgroup F G := le_sup_left
  exact fun a ha => h.2.1 a (hincl ha)

/-- At the full group the single term of parameter zero and degree zero suffices. -/
theorem orbitListAt_top (D : InductionData F G) (X : Fin n → smoothModel F D.d)
    (U : OpenSubgroup Hf) (L : ℝ) : OrbitListAt fam fam.top (ellipticForms fam D X U L) 1 0 := by
  refine ⟨0, fun φ hφ => ⟨fun _ => φ, fun _ => ?_, by simp [fam.constantTerm_top]⟩⟩
  apply fam.hasPolynomialOrbit_zero_of_positive_mul
  apply fam.positive_mul_of_splitCentre_mul
  intro a ha g
  have heq := hφ.1.2.1 a ha g
  rw [fam.halfModulusParameter_top_eq_zero] at heq
  exact heq

variable (D)

/-- Uniformity is asked only at proper standard parabolics, separately at
any given compact open level and eigenvalue bound. -/
def ProperOrbitLists (X : Fin n → smoothModel F D.d) : Prop :=
  ∀ (U : OpenSubgroup Hf), IsCompact (U : Set Hf) → ∀ L : ℝ, 1 ≤ L →
    ∀ J : Idx, J < fam.top → ∃ b p, OrbitListAt fam J (ellipticForms fam D X U L) b p

variable {D fam}

theorem ProperOrbitLists.all {X : Fin n → smoothModel F D.d} (h : ProperOrbitLists fam D X)
    (hU : IsCompact (U : Set Hf)) (hL : 1 ≤ L) :
    ∃ b p, ∀ J : Idx, OrbitListAt fam J (ellipticForms fam D X U L) b p := by
  apply uniform_orbitLists
  intro J
  rcases (fam.le_top J).eq_or_lt with rfl | hj
  · exact ⟨1, 0, orbitListAt_top fam D X U L⟩
  · exact h U hU L hL J hj

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)

local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus D.hG i hi ν hν

theorem residualBasisConstantTerms_of_properOrbitLists {J : Finset (Fin n)}
    (hX : AdaptedFrame D.hsmooth X∞ X J) (h : ProperOrbitLists 𝓕 D X) :
    ResidualBasisConstantTerms D.hG hi hν D.K := by
  obtain ⟨B, hB, ho, hd⟩ := exists_residualSummands D.hG
  refine ⟨D.d, D.N, D.hsmooth, D.rho, X∞, n, X, J, D.hrho,
    D.hmax.isMaximalCompact_comap_ofInfinite.1, hX, fun U hU => ?_⟩
  obtain ⟨I, e, s, p, he, hspan, hj⟩ := exists_jointFiniteBasis D.hG D.hmax hX hU B
    (fun W hW => (hB W hW).1) ho hd
  have hW (j : I) := hB (p j).val (p j).property
  choose f hf using fun j : I => exists_representative_of_joint (𝓓 := D) (X := X) (U := U)
    (s := s j) (x := e j) (W := (p j).val) (hW j).1 (hj j).2
  refine ⟨I, e, s, he, hspan, fun j => ⟨(hj j).1, (hj j).2.2, ((hW j).2 (hj j).2.1.1).2⟩,
    fun L hL => ?_⟩
  obtain ⟨b, m, hall⟩ := h.all hU hL
  unfold OrbitListAt at hall
  choose lam hlam using hall
  refine ⟨b, m, lam, fun j => ?_⟩
  let φ := evaluate F G (f j.val).val
  have hs := (hj j.val).1
  have hsL : s j.val ≤ L := by
    simpa only [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hs)] using j.property
  have hφ : φ ∈ ellipticForms 𝓕 D X U L :=
    mem_ellipticForms_of_representative 𝓕 (hf j.val) hs hsL
  choose g hg hg' using fun Q => hlam Q φ hφ
  exact ⟨φ, g, hφ.1.1, (hf j.val).restrict.2, hg, hg'⟩

variable (hG : IsConnectedReductive G)

/-- Construct the matrix realization, smooth structure and frame, and apply
the condition for proper standard parabolics to each maximal Iwasawa compact. -/
theorem residualConstantTerms_of_properOrbitLists
    (h : ∀ D : InductionData F G, IsParabolicIwasawaCompact F G
      (Standard.parabolicScheme i ν ∅) (Standard.parabolicHom i ν ∅) D.K →
      ∀ {m : ℕ} (Y : Fin m → smoothModel F D.d) (J : Finset (Fin m)),
        AdaptedFrame D.hsmooth (D.K.comap (ofInfinite F G).toMonoidHom) Y J →
        ProperOrbitLists (StandardParabolicFamily.ofMaximalSplitTorus D.hG i hi ν hν) D Y) :
    ResidualConstantTerms hG := by
  obtain ⟨N, rho, hrho⟩ := affineLinearEmbeddingStatement F G hG.isAffineHom inferInstance
  obtain ⟨d, hs⟩ := hG.exists_smoothOfRelativeDimension
  refine ⟨T, i, hi, ν, hν, fun K hK => ?_⟩
  let A : InductionData F G := ⟨hG, K, hK.1, N, rho, hrho, d, hs,
    adelicDifferentialCommutator_of_smooth F G hs⟩
  obtain ⟨m, Y, J, hY⟩ := exists_adaptedFrame hs hG hK.1.isMaximalCompact_comap_ofInfinite
  exact residualBasisConstantTerms_of_properOrbitLists (D := A) hi hν hY (h A hK Y J hY)

end Langlands.TraceFormula.Ordinary
