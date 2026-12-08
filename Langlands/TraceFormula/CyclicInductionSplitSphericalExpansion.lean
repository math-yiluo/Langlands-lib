import Langlands.BaseChange.BlockSatakeConcatenation
import Langlands.BaseChange.CyclicInductionSplitLevi
import Langlands.BaseChange.SphericalHeckeFieldPullback
import Langlands.TraceFormula.BaseChangeLocalTensorTest
import Langlands.TraceFormula.CyclicInductionInertSphericalInsertion
import Langlands.TraceFormula.SplitUpperPlaceCoordinates

/-! # Spherical constant term expansion in the completions at a split place -/

noncomputable section

open IsDedekindDomain MeasureTheory
open Langlands.Automorphic.Unramified Langlands.BaseChange Langlands.Correspondence
open Langlands.GeneralLinear Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Unramified
open Langlands.Global.AdelicFunctoriality.FiniteExtension
open Langlands.HarmonicAnalysis Langlands.RankinSelberg Langlands.BaseChange.TwistedVanDijk
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  unipotentSubgroup_secondCountable unipotentSubgroup_locallyCompact
  integralGL_compactSpace integralGL_secondCountable

private theorem isSatakeCharacter_fieldPullback {p : ℕ} [Fact p.Prime]
    (P Q : PadicField.{u} p) (a : Q.Carrier ≃ₐ[Padic p] P.Carrier) (m : ℕ)
    {t : Eigenvalues (m + 1)} {χ : SphericalHeckeAlgebra Q m →ₐ[ℂ] ℂ}
    (hχ : IsSatakeCharacter Q m t χ) :
    IsSatakeCharacter P m t (χ.comp (sphericalHeckeFieldPullback Q P a m)) := by
  intro i
  rw [AlgHom.comp_apply, sphericalHeckeFieldPullback_standard, hχ i]
  simp only [standardHeckeScalar, PadicField.CanonicalTransport.residueCardinality_eq Q P a]

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (v : FinitePlace K)

set_option hygiene false in local notation "Fᵥ" => v.adicCompletion K
set_option hygiene false in local notation "Eᵥ" => LocalBaseChangeAlgebra K L (.inr v)
set_option hygiene false in local notation "W" => FinitePlacesAbove L v
set_option hygiene false in local notation "P" => CompletionPadic.padicField v
set_option hygiene false in local notation "Pᵤ" q => CompletionPadic.padicField (q : W).1

private local instance : Algebra Fᵥ Eᵥ := LocalBaseChangeAlgebra.algebra K L (.inr v)

private theorem exists_splitCompletionSphericalTransport (q : W) (m : ℕ)
    (a : Fᵥ ≃ₐ[Fᵥ] q.1.adicCompletion L) :
    ∃ T : SphericalHeckeAlgebra P m →ₐ[ℂ] SphericalHeckeAlgebra (Pᵤ q) m,
      (∀ h g, T h (Matrix.GeneralLinearGroup.map a.toRingHom g) = h g) ∧
      ∀ (t : Eigenvalues (m + 1)) (χ : SphericalHeckeAlgebra (Pᵤ q) m →ₐ[ℂ] ℂ),
        IsSatakeCharacter (Pᵤ q) m t χ → IsSatakeCharacter P m t (χ.comp T) := by
  let Q := towerPadicField v q.1
  let : Algebra (Padic (CompletionPadic.residuePrime v)) Fᵥ := (P).algebra
  let : Algebra (Padic (CompletionPadic.residuePrime v)) (q.1.adicCompletion L) := Q.algebra
  let : IsScalarTower (Padic (CompletionPadic.residuePrime v)) Fᵥ (q.1.adicCompletion L) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let aPadic : (P).Carrier ≃ₐ[Padic (CompletionPadic.residuePrime v)] Q.Carrier :=
    a.restrictScalars _
  let pull := sphericalHeckeFieldPullback Q P aPadic.symm m
  have he := exists_sphericalHeckeTowerTransport v q.1 m
  obtain ⟨e, he, heSatake⟩ := he
  refine ⟨e.toAlgHom.comp pull, ?_, ?_⟩
  · intro h g
    refine (he (pull h) _).trans ?_
    change h (padicMatrixFieldEquiv Q P aPadic.symm (m + 1)
      (Matrix.GeneralLinearGroup.map a.toRingHom g)) = h g
    apply congrArg (fun z : GeneralLinear (m + 1) Fᵥ => h z)
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact a.symm_apply_apply (g i j)
  · intro t χ hχ
    have h := isSatakeCharacter_fieldPullback P Q aPadic.symm m ((heSatake t χ).2 hχ)
    exact (AlgHom.comp_assoc χ e.toAlgHom pull) ▸ h

variable [FiniteDimensional K L] {l r m : ℕ} (hr : r + 1 = (m + 1) * l)

include hr in
private theorem splitBlockRank : (∑ i : Fin l, ((fun _ : Fin l => m) i + 1)) = r + 1 := by
  simp [hr, Nat.mul_comm]

set_option hygiene false in local notation "S" => succBlockShape (fun _ : Fin l => m) (splitBlockRank hr)

/-- Evaluate the normalized constant term of a spherical test on a block Levi. -/
def sphericalBlockConstantTermTest {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    {t : ℕ} (B : BlockShape (t + 1)) (φ : SphericalHeckeAlgebra F t)
    (y : B.Levi F.Carrier) : ℂ :=
  normalizedParabolicConstantTerm F.Carrier B
    (Hecke.HeckeAlgebra.Corner.toBiInvariant (sphericalHaar F t) (sphericalOpenSubgroup F t)
      (sphericalOpenSubgroup_isCompact F t) φ).val y

/-- Evaluate the block constant term at the Levi point given by the split coordinates. -/
def splitSphericalConstantTerm (c : Eᵥ ≃ₐ[Fᵥ] (Fin l → Fᵥ))
    (φ : SphericalHeckeAlgebra P r) (x : GeneralLinear (m + 1) Eᵥ) : ℂ :=
  sphericalBlockConstantTermTest P (S) φ (cyclicInductionSplitLeviEquiv (Nat.succ_pos m) c x)

/-- The block constant term of a lower spherical test at a split place expands into
actual upper spherical tests. The same expansion evaluates the Satake character at
any lower spectrum with the product Euler denominator of the upper spectra. -/
def CyclicInductionSplitSphericalExpansionStatement : Prop :=
  ∀ (c : Eᵥ ≃ₐ[Fᵥ] (Fin l → Fᵥ)) (φ : SphericalHeckeAlgebra P r),
    ∃ (N : ℕ) (α : Fin N → ∀ q : W, SphericalHeckeAlgebra (Pᵤ q) m),
      (∀ x : GeneralLinear (m + 1) Eᵥ,
        splitSphericalConstantTerm v hr c φ x =
          ∑ j, ∏ q, α j q (finiteTensorGLCoordinates K L v (m + 1) x q)) ∧
      ∀ (s : Eigenvalues (r + 1)) (t : W → Eigenvalues (m + 1))
        (ω : SphericalHeckeAlgebra P r →ₐ[ℂ] ℂ)
        (χ : ∀ q : W, SphericalHeckeAlgebra (Pᵤ q) m →ₐ[ℂ] ℂ),
        IsSatakeCharacter P r s ω → (∀ q, IsSatakeCharacter (Pᵤ q) m (t q) (χ q)) →
        s.eulerPolynomial = ∏ q, (t q).eulerPolynomial →
        ω φ = ∑ j, ∏ q, χ q (α j q)

set_option maxHeartbeats 1300000 in
theorem cyclicInductionSplitSphericalExpansion :
    CyclicInductionSplitSphericalExpansionStatement (L := L) v hr := by
  classical
  intro c φ
  have hc := splitUpperPlaceCoordinates K L v l c
  obtain ⟨index, completion, _, _, hProjection⟩ := hc
  choose T hEval hSatake using fun q => exists_splitCompletionSphericalTransport v q m (completion q)
  have hBlock := blockSatakeConcatenation P (splitBlockRank hr) φ
  obtain ⟨N, α, hα, hαsat⟩ := hBlock
  let β (j : Fin N) (q : W) := T q (α j (index q))
  refine ⟨N, β, ?_, ?_⟩
  · intro x
    let y : (S).Levi Fᵥ := cyclicInductionSplitLeviEquiv (Nat.succ_pos m) c x
    have hCoord (q : W) : finiteTensorGLCoordinates K L v (m + 1) x q =
        Matrix.GeneralLinearGroup.map (completion q).toRingHom (y (index q)) := by
      rw [finiteWeilMatrixCoordinates_apply]
      apply Units.ext
      apply Matrix.ext
      intro i j
      exact hProjection (x i j) q
    refine (hα y).trans (Finset.sum_congr rfl fun j _ => ?_)
    symm
    apply Fintype.prod_equiv index
    intro q
    exact (congrArg (fun z => β j q z) (hCoord q)).trans (hEval q (α j (index q)) (y (index q)))
  · intro s t ω χ hω hχ hs
    let χM (i : Fin l) := (χ (index.symm i)).comp (T (index.symm i))
    have heuler : (∏ q, (t q).eulerPolynomial) = ∏ i : Fin l, (t (index.symm i)).eulerPolynomial :=
      Fintype.prod_equiv index _ _ fun q => congrArg (fun a => (t a).eulerPolynomial)
        (index.symm_apply_apply q).symm
    refine (hαsat s (t ∘ index.symm) ω χM hω (fun i => hSatake (index.symm i) _ _ (hχ _))
      (hs.trans heuler)).trans (Finset.sum_congr rfl fun j _ => ?_)
    apply Fintype.prod_equiv index.symm
    intro i
    change χ (index.symm i) (T (index.symm i) (α j i)) =
      χ (index.symm i) (T (index.symm i) (α j (index (index.symm i))))
    rw [index.apply_symm_apply]

end Langlands.TraceFormula
