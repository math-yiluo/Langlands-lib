import Langlands.TraceFormula.CyclicInductionSplitSphericalExpansion
import Langlands.TraceFormula.LocalCyclicProductCoordinates
import Langlands.BaseChange.CyclicInductionCompositeCoordinates

/-!
# Spherical constant terms in finite-place product coordinates

Choosing a field for the cyclic coordinates of a finite-place tensor algebra
labels the actual upper completions. Their spherical tests expand the block
constant term of a test on the general linear group over that field.
-/

noncomputable section

universe u

open IsDedekindDomain MeasureTheory
open Langlands.Automorphic.Unramified Langlands.BaseChange Langlands.Correspondence
open Langlands.GeneralLinear Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Unramified
open Langlands.Global.AdelicFunctoriality.FiniteExtension
open Langlands.HarmonicAnalysis Langlands.RankinSelberg Langlands.BaseChange.TwistedVanDijk
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  unipotentSubgroup_secondCountable unipotentSubgroup_locallyCompact
  integralGL_compactSpace integralGL_secondCountable

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (v : FinitePlace K)

set_option hygiene false in local notation "Fᵥ" => v.adicCompletion K
set_option hygiene false in local notation "Eᵥ" => LocalBaseChangeAlgebra K L (.inr v)
set_option hygiene false in local notation "W" => FinitePlacesAbove L v
set_option hygiene false in local notation "D" q => (q : W).1.adicCompletion L
set_option hygiene false in local notation "Pᵤ" q => CompletionPadic.padicField (q : W).1
set_option hygiene false in local notation "Q" q => towerPadicField v (q : W).1

private local instance : Algebra Fᵥ Eᵥ := LocalBaseChangeAlgebra.algebra K L (.inr v)

/-- A product chart with one reference completion labels the upper places by
its factors. The canonical completion maps are its coordinate projections
followed by field equivalences. -/
theorem productUpperPlaceCoordinates (q₀ : W) {k : ℕ} (a : Eᵥ ≃ₐ[Fᵥ] (Fin k → D q₀)) :
    ∃ (label : W ≃ Fin k) (chart : ∀ q : W, (D q₀) ≃ₐ[Fᵥ] (D q)),
      ∀ (x : Eᵥ) (q : W), finiteTensorMap (L := L) v x q = chart q (a x (label q)) := by
  classical
  let actual : Eᵥ ≃ₐ[Fᵥ] ∀ q : W, D q :=
    AlgEquiv.ofBijective (finiteTensorMap (L := L) v) ((completedTensorComparison K L).1 v)
  let prodEquiv := a.symm.trans actual
  have hFactor (q : W) : ∃ (i : Fin k) (chart : (D q₀) ≃ₐ[Fᵥ] (D q)),
      ∀ y, prodEquiv y q = chart (y i) := by
    let pr := Pi.evalAlgHom Fᵥ (fun q : W => D q) q
    have hpr : Function.Surjective pr := by
      intro y
      exact ⟨Pi.single q y, Pi.single_eq_same (M := fun q : W => D q) q y⟩
    exact exists_algEquiv_factor_of_surjective (pr.comp prodEquiv.toAlgHom)
      (hpr.comp prodEquiv.surjective)
  choose label chart hchart using hFactor
  have hinj : Function.Injective label := by
    intro q r hqr
    by_contra hne
    obtain ⟨y, hy⟩ := prodEquiv.surjective (Pi.single q (1 : D q))
    have hq := congrFun hy q
    rw [hchart, Pi.single_eq_same, ← map_one (chart q)] at hq
    have hq' := (chart q).injective hq
    have hr := congrFun hy r
    rw [hchart, Pi.single_eq_of_ne (Ne.symm hne), ← hqr, hq', map_one] at hr
    exact one_ne_zero hr
  have hsurj : Function.Surjective label := by
    intro i
    by_contra! hi
    let y : Fin k → D q₀ := Pi.single i 1
    have heq : prodEquiv y = prodEquiv 0 := by
      funext q
      rw [hchart, map_zero]
      simp [y, Pi.single_eq_of_ne (hi q)]
    have hz := congrFun (prodEquiv.injective heq) i
    simp [y] at hz
  refine ⟨Equiv.ofBijective label ⟨hinj, hsurj⟩, chart, fun x q => ?_⟩
  exact (congrArg (fun z : Eᵥ => actual z q) (a.symm_apply_apply x).symm).trans (hchart q (a x))

private theorem productCompletionSphericalTransport (q₀ q : W) (m : ℕ)
    (a : (D q₀) ≃ₐ[Fᵥ] (D q)) :
    ∃ T : SphericalHeckeAlgebra (Q q₀) m →ₐ[ℂ] SphericalHeckeAlgebra (Pᵤ q) m,
      (∀ h g, T h (Matrix.GeneralLinearGroup.map a.toRingHom g) = h g) ∧
      ∀ (t : Eigenvalues (m + 1)) (χ : SphericalHeckeAlgebra (Pᵤ q) m →ₐ[ℂ] ℂ),
        IsSatakeCharacter (Pᵤ q) m t χ → IsSatakeCharacter (Q q₀) m t (χ.comp T) := by
  let : Algebra (Padic (CompletionPadic.residuePrime v)) Fᵥ := (CompletionPadic.padicField v).algebra
  let : Algebra (Padic (CompletionPadic.residuePrime v)) (D q₀) := (Q q₀).algebra
  let : Algebra (Padic (CompletionPadic.residuePrime v)) (D q) := (Q q).algebra
  let : IsScalarTower (Padic (CompletionPadic.residuePrime v)) Fᵥ (D q₀) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower (Padic (CompletionPadic.residuePrime v)) Fᵥ (D q) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let aPadic : (Q q₀).Carrier ≃ₐ[Padic (CompletionPadic.residuePrime v)] (Q q).Carrier :=
    a.restrictScalars _
  let pull := sphericalHeckeFieldPullback (Q q) (Q q₀) aPadic.symm m
  obtain ⟨e, he, heSatake⟩ := exists_sphericalHeckeTowerTransport v q.1 m
  refine ⟨e.toAlgHom.comp pull, ?_, ?_⟩
  · intro h g
    refine (he (pull h) _).trans ?_
    change h (padicMatrixFieldEquiv (Q q) (Q q₀) aPadic.symm (m + 1)
      (Matrix.GeneralLinearGroup.map a.toRingHom g)) = h g
    apply congrArg (fun z : GeneralLinear (m + 1) (D q₀) => h z)
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact a.symm_apply_apply (g i j)
  · intro t χ hχ i
    rw [← AlgHom.comp_assoc, AlgHom.comp_apply, sphericalHeckeFieldPullback_standard,
      (heSatake t χ).2 hχ i]
    simp only [standardHeckeScalar, PadicField.CanonicalTransport.residueCardinality_eq (Q q) (Q q₀) aPadic.symm]

variable (q₀ : W) (k m : ℕ)

local notation "r" => ((m + 1) * k + m)
local notation "Block" => cyclicInductionSplitBlockShape (m + 1) (k + 1) (Nat.succ_pos m)

/-- The normalized constant term over the reference completion expands into
products of spherical tests on the actual upper completions. At every
concatenated spectrum the same products give the Satake evaluation. -/
def CyclicInductionProductSphericalExpansionStatement : Prop :=
  ∀ (a : Eᵥ ≃ₐ[Fᵥ] (Fin (k + 1) → D q₀)) (φ : SphericalHeckeAlgebra (Q q₀) r),
    ∃ (N : ℕ) (α : Fin N → ∀ q : W, SphericalHeckeAlgebra (Pᵤ q) m),
      (∀ x : GeneralLinear (m + 1) Eᵥ,
        sphericalBlockConstantTermTest (Q q₀) (Block) φ (compositeBlockEquiv (Nat.succ_pos m) a x) =
          ∑ j, ∏ q, α j q (finiteTensorGLCoordinates K L v (m + 1) x q)) ∧
      ∀ (s : Eigenvalues (r + 1)) (t : W → Eigenvalues (m + 1))
        (ω : SphericalHeckeAlgebra (Q q₀) r →ₐ[ℂ] ℂ)
        (χ : ∀ q : W, SphericalHeckeAlgebra (Pᵤ q) m →ₐ[ℂ] ℂ),
        IsSatakeCharacter (Q q₀) r s ω → (∀ q, IsSatakeCharacter (Pᵤ q) m (t q) (χ q)) →
        s.eulerPolynomial = ∏ q, (t q).eulerPolynomial →
        ω φ = ∑ j, ∏ q, χ q (α j q)

set_option maxHeartbeats 1300000 in
theorem cyclicInductionProductSphericalExpansion :
    CyclicInductionProductSphericalExpansionStatement v q₀ k m := by
  classical
  intro a φ
  obtain ⟨label, chart, hChart⟩ := productUpperPlaceCoordinates v q₀ a
  choose T hEval hSatake using fun q => productCompletionSphericalTransport v q₀ q m (chart q)
  have hRank : (∑ i : Fin (k + 1), ((fun _ : Fin (k + 1) => m) i + 1)) = r + 1 := by
    simp [Nat.mul_comm (k + 1), Nat.mul_succ (m + 1) k, Nat.add_assoc]
  obtain ⟨N, α, hα, hαsat⟩ := blockSatakeConcatenation (Q q₀) hRank φ
  let β (j : Fin N) (q : W) := T q (α j (label q))
  refine ⟨N, β, ?_, ?_⟩
  · intro x
    let y : (Block).Levi (D q₀) := compositeBlockEquiv (Nat.succ_pos m) a x
    have hCoord (q : W) : finiteTensorGLCoordinates K L v (m + 1) x q =
        Matrix.GeneralLinearGroup.map (chart q).toRingHom (y (label q)) := by
      rw [finiteWeilMatrixCoordinates_apply]
      apply Units.ext
      apply Matrix.ext
      intro i j
      exact hChart (x i j) q
    refine (hα y).trans (Finset.sum_congr rfl fun j _ => ?_)
    symm
    apply Fintype.prod_equiv label
    intro q
    exact (congrArg (fun z => β j q z) (hCoord q)).trans (hEval q (α j (label q)) (y (label q)))
  · intro s t ω χ hω hχ hs
    let χM (i : Fin (k + 1)) := (χ (label.symm i)).comp (T (label.symm i))
    have heuler : (∏ q, (t q).eulerPolynomial) = ∏ i : Fin (k + 1), (t (label.symm i)).eulerPolynomial :=
      Fintype.prod_equiv label _ _ fun q => congrArg (fun a => (t a).eulerPolynomial)
        (label.symm_apply_apply q).symm
    refine (hαsat s (t ∘ label.symm) ω χM hω (fun i => hSatake (label.symm i) _ _ (hχ _))
      (hs.trans heuler)).trans (Finset.sum_congr rfl fun j _ => ?_)
    apply Fintype.prod_equiv label.symm
    intro i
    change χ (label.symm i) (T (label.symm i) (α j i)) =
      χ (label.symm i) (T (label.symm i) (α j (label (label.symm i))))
    rw [label.apply_symm_apply]

end Langlands.TraceFormula
