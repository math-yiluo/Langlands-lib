import Langlands.TraceFormula.CyclicInductionAuxiliaryGlobalTest
import Langlands.TraceFormula.CyclicInductionLocalCentralizer
import Langlands.TraceFormula.CyclicFinitePlaceSelection
import Langlands.TraceFormula.GeneralLinearBaseChangeRationalData
import Langlands.BaseChange.CyclicInductionEllipticity

/-! # A regular rational point in three cyclic induction orbital windows -/

noncomputable section

namespace Langlands.TraceFormula

open NumberField IsDedekindDomain MeasureTheory
open Langlands.BaseChange Langlands.HarmonicAnalysis Langlands.JacquetLanglands
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.QuotientIntegration
open Langlands.Global.AdelicFunctoriality.FiniteExtension
open scoped NumberField TensorProduct FiniteExtension PlaceCompletion

universe u

private local instance glMeasurable {R : Type*} [CommRing R] [TopologicalSpace R]
    (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _

private local instance glBorel {R : Type*} [CommRing R] [TopologicalSpace R]
    (n : ℕ) : BorelSpace (GeneralLinear n R) := ⟨rfl⟩

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] {m d : ℕ}

set_option hygiene false in local notation "A[" p "]" => LocalBaseChangeAlgebra K L (Sum.inr p)

private local instance (p : Langlands.Global.FinitePlace K) :
    Algebra (p.adicCompletion K) (LocalBaseChangeAlgebra K L (.inr p)) :=
  LocalBaseChangeAlgebra.algebra K L (.inr p)

/-- Orbital nonvanishing at a finite completion for every compatible
choice of ambient, centralizer and quotient measure. -/
abbrev HasOrdinaryOrbitalNonvanishingAtCompletion {w : Langlands.Global.FinitePlace L}
    (f : SchwartzBruhat (FiniteLocalGL L m w)) (γ : FiniteLocalGL L m w) : Prop :=
  ∀ (μ : Measure (FiniteLocalGL L m w)) [μ.IsHaarMeasure]
    (μT : Measure (glCentralizer γ)) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (glCentralizer γ))),
    IsCompatible (glCentralizer γ) μ μT ν → orbitalIntegral γ ν ⇑f ≠ 0

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- At a unique upper completion with regular semisimple restriction,
ellipticity in the completion group and in the restriction are equivalent. -/
theorem isRegularElliptic_uniqueCompletion_iff_of_restriction_regular
    (p : Langlands.Global.FinitePlace K) (w : FinitePlacesAbove L p) (hw : ∀ q, q = w)
    {σ : L ≃ₐ[K] L} (hσ : IsCyclicAlgebra σ d) (b : Module.Basis (Fin d) K L)
    (g : GeneralLinear m A[p])
    (hg : IsRegularSemisimple (algebraRestrictionEmbedding (localBasis K L b (.inr p)) m g)) :
    IsRegularElliptic (algebraRestrictionEmbedding (localBasis K L b (.inr p)) m g) ↔
      IsRegularElliptic (uniquePlaceTensorGeneralLinearEquiv p w hw m g) := by
  let F := p.adicCompletion K
  let E := w.1.adicCompletion L
  let : w.1.asIdeal.LiesOver p.asIdeal := w.2
  let e : A[p] ≃ₐ[F] E := tensorUniqueCompletion p w hw
  let bₚ : Module.Basis (Fin d) F A[p] := b.baseChange F
  let c := bₚ.map e.toLinearEquiv
  let τ := tensorFactorAut F σ
  let σ₁ := e.autCongr τ
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  have hτ : IsCyclicAlgebra τ d := hσ.scalarExtension F
  have hσ₁ : IsCyclicAlgebra σ₁ d := by
    refine ⟨inferInstance, e.toLinearEquiv.finrank_eq.symm.trans hτ.2.1, inferInstance,
      (orderOf_injective e.autCongr.toMonoidHom e.autCongr.injective τ).trans hτ.2.2.2.1, ?_⟩
    intro x hx
    have hx' : e (τ (e.symm x)) = x := hx
    obtain ⟨a, ha⟩ := hτ.2.2.2.2 (e.symm x)
      (e.injective (hx'.trans (e.apply_symm_apply x).symm))
    change algebraMap F A[p] a = e.symm x at ha
    exact ⟨a, (e.commutes a).symm.trans ((congrArg e ha).trans (e.apply_symm_apply x))⟩
  have hcoord (x : A[p]) (j : Fin d) : c.repr (e.toRingHom x) j = (RingHom.id F) (bₚ.repr x j) := by
    change bₚ.repr (e.symm (e x)) j = _
    rw [e.symm_apply_apply, RingHom.id_apply]
  have h := restrictionOver_map bₚ c (RingHom.id F) e.toRingHom (fun _ => rfl) hcoord g
  change restrictionOver c m (uniquePlaceTensorGeneralLinearEquiv p w hw m g) = _ at h
  have hι : restrictionEmbedding c m (uniquePlaceTensorGeneralLinearEquiv p w hw m g) =
      algebraRestrictionEmbedding (localBasis K L b (.inr p)) m g := by
    change restrictionOver c m (uniquePlaceTensorGeneralLinearEquiv p w hw m g) =
      restrictionOver bₚ m g
    simpa only [Matrix.GeneralLinearGroup.map_id, MonoidHom.id_apply] using h
  rw [← hι]
  exact isRegularElliptic_restrictionEmbedding_iff hσ₁ c (hι.symm ▸ hg)

/-- At a unique upper completion, ellipticity of the restriction implies
ellipticity in the completion group. -/
theorem isRegularElliptic_uniqueCompletion_of_restriction
    (p : Langlands.Global.FinitePlace K) (w : FinitePlacesAbove L p) (hw : ∀ q, q = w)
    {σ : L ≃ₐ[K] L} (hσ : IsCyclicAlgebra σ d) (b : Module.Basis (Fin d) K L)
    (g : GeneralLinear m A[p])
    (hg : IsRegularElliptic (algebraRestrictionEmbedding (localBasis K L b (.inr p)) m g)) :
    IsRegularElliptic (uniquePlaceTensorGeneralLinearEquiv p w hw m g) :=
  (isRegularElliptic_uniqueCompletion_iff_of_restriction_regular p w hw hσ b g hg.1).mp hg

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- At the two unramified inert places use the auxiliary matching pairs. A
rational point simultaneously meets their elliptic windows and the
distinguished window, where the test is arbitrary. -/
def CyclicInductionRationalAuxiliaryPointStatement : Prop :=
  ∀ (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (m d : ℕ), 0 < m →
    ∀ (b : Module.Basis (Fin d) K L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary),
    χ.HasNormKernel L → ∀ (σ : L ≃ₐ[K] L), IsCyclicAlgebra σ d →
    ∀ (e₀ : L), e₀ ≠ 0 → σ e₀ = (-1) ^ (m * (d - 1)) * e₀ →
    ∀ (p₀ p₁ p₂ : Langlands.Global.FinitePlace K), p₀ ≠ p₁ → p₀ ≠ p₂ → p₁ ≠ p₂ →
    ∀ (w₀ : FinitePlacesAbove L p₀) (w₁ : FinitePlacesAbove L p₁) (w₂ : FinitePlacesAbove L p₂)
      (_hw₀ : ∀ w, w = w₀) (hw₁ : ∀ w, w = w₁) (hw₂ : ∀ w, w = w₂),
    w₁.1.asIdeal.ramificationIdx (𝓞 K) = 1 → w₂.1.asIdeal.ramificationIdx (𝓞 K) = 1 →
    ∀ (μG : ∀ p : Langlands.Global.FinitePlace K, Measure (FiniteLocalGL K (m * d) p))
      [∀ p, (μG p).IsHaarMeasure]
      (μW : ∀ w : Langlands.Global.FinitePlace L, Measure (FiniteLocalGL L m w))
      [∀ w, (μW w).IsHaarMeasure]
      (f₀ : SchwartzBruhat (FiniteLocalGL L m w₀.1)), HasOrdinaryOrbitalNonvanishingWindow f₀ →
    ∃ (x : GeneralLinear m L) (f₁ : SchwartzBruhat (FiniteLocalGL L m w₁.1))
      (f₂ : SchwartzBruhat (FiniteLocalGL L m w₂.1)),
      let x₀ := Matrix.GeneralLinearGroup.map (algebraMap L (w₀.1.adicCompletion L)) x
      let x₁ := Matrix.GeneralLinearGroup.map (algebraMap L (w₁.1.adicCompletion L)) x
      let x₂ := Matrix.GeneralLinearGroup.map (algebraMap L (w₂.1.adicCompletion L)) x
      IsRegularElliptic (restrictionEmbedding b m x) ∧ IsRegularElliptic x₂ ∧
      (∀ g, f₂ g ≠ 0 → IsRegularElliptic g) ∧
      IsCyclicInductionAuxiliaryFactor p₁ w₁ hw₁ b χ hχ σ e₀ (μG p₁) (μW w₁.1) f₁ ∧
      IsCyclicInductionAuxiliaryFactor p₂ w₂ hw₂ b χ hχ σ e₀ (μG p₂) (μW w₂.1) f₂ ∧
      HasOrdinaryOrbitalNonvanishingAtCompletion f₀ x₀ ∧
      HasOrdinaryOrbitalNonvanishingAtCompletion f₁ x₁ ∧
      HasOrdinaryOrbitalNonvanishingAtCompletion f₂ x₂

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pull the three open windows back to the completed tensor groups and
apply weak approximation on the upper rational general linear group. -/
theorem cyclicInductionRationalAuxiliaryPoint :
    CyclicInductionRationalAuxiliaryPointStatement.{u} := by
  intro K L _ _ _ _ _ _ m d hm b χ hχ hnorm σ hσ e₀ he₀ hEig
    p₀ p₁ p₂ h01 h02 h12 w₀ w₁ w₂ hw₀ hw₁ hw₂ he₁ he₂ μG _ μW _ f₀ hU₀
  classical
  let P₀ := uniquePlaceTensorGeneralLinearEquiv p₀ w₀ hw₀ m
  let P₁ := uniquePlaceTensorGeneralLinearEquiv p₁ w₁ hw₁ m
  let P₂ := uniquePlaceTensorGeneralLinearEquiv p₂ w₂ hw₂ m
  obtain ⟨φ₁, f₁, hφ₁CT, hf₁CT, hW₁CT, hφ₁ell, hf₁ell, hmatch₁, U₁, hU₁o, hU₁ne, hU₁⟩ :=
    cyclicInductionInertAuxiliaryCompletionTest p₁ w₁ hw₁ he₁ hm b χ hχ hnorm σ hσ
      e₀ he₀ hEig (μG p₁) (μW w₁.1)
  obtain ⟨φ₂, f₂, hφ₂CT, hf₂CT, hW₂CT, hφ₂ell, hf₂ell, hmatch₂, U₂, hU₂o, hU₂ne, hU₂⟩ :=
    cyclicInductionInertAuxiliaryCompletionTest p₂ w₂ hw₂ he₂ hm b χ hχ hnorm σ hσ
      e₀ he₀ hEig (μG p₂) (μW w₂.1)
  obtain ⟨U₀, hU₀o, hU₀ne, hU₀⟩ := hU₀
  have preimage_nonempty {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
      (P : X ≃ₜ Y) {U : Set Y} (hU : U.Nonempty) : (P ⁻¹' U).Nonempty := by
    obtain ⟨y, hy⟩ := hU
    obtain ⟨x, rfl⟩ := P.surjective y
    exact ⟨x, hy⟩
  obtain ⟨x, hx₀, hx₁, hx₂⟩ := exists_rationalGL_mem_three_finite_places K L m p₀ p₁ p₂
    h01 h02 h12 (hU₀o.preimage P₀.continuous) (hU₁o.preimage P₁.continuous)
    (hU₂o.preimage P₂.continuous) (preimage_nonempty P₀.toHomeomorph hU₀ne)
    (preimage_nonempty P₁.toHomeomorph hU₁ne) (preimage_nonempty P₂.toHomeomorph hU₂ne)
  let fW₁ := Hecke.TestFunction.pullback P₁.symm.toHomeomorph f₁
  let fW₂ := Hecke.TestFunction.pullback P₂.symm.toHomeomorph f₂
  have hloc (p : Langlands.Global.FinitePlace K) (w : FinitePlacesAbove L p)
      (hw : ∀ q, q = w) :
      uniquePlaceTensorGeneralLinearEquiv p w hw m (upperRationalLocalGL K L m p x) =
        Matrix.GeneralLinearGroup.map (algebraMap L (w.1.adicCompletion L)) x := by
    apply Units.ext
    apply Matrix.ext
    intro j k
    change tensorUniqueCompletion p w hw ((1 : p.adicCompletion K) ⊗ₜ[K] x.val j k) = _
    rw [tensorUniqueCompletion_tmul]
    simp
  have h₂ := (hU₂ (P₂ (localRational K L m (.inr p₂) x)) hx₂).1
  have h₂' : IsRegularElliptic
      (algebraRestrictionEmbedding (localBasis K L b (.inr p₂)) m
        (localRational K L m (.inr p₂) x)) := by
    change IsRegularElliptic (algebraRestrictionEmbedding (localBasis K L b (.inr p₂)) m
      (P₂.symm (P₂ (localRational K L m (.inr p₂) x)))) at h₂
    rwa [P₂.symm_apply_apply] at h₂
  have hxell := h₂'
  rw [algebraRestrictionEmbedding_localRational] at hxell
  refine ⟨x, fW₁, fW₂, isRegularElliptic_of_map _ _ _ hxell, ?_, ?_,
    ⟨φ₁, f₁, rfl, hφ₁CT, hf₁CT, hW₁CT, hφ₁ell, hf₁ell, hmatch₁⟩,
    ⟨φ₂, f₂, rfl, hφ₂CT, hf₂CT, hW₂CT, hφ₂ell, hf₂ell, hmatch₂⟩, ?_, ?_, ?_⟩
  · rw [← hloc p₂ w₂ hw₂]
    exact isRegularElliptic_uniqueCompletion_of_restriction p₂ w₂ hw₂ hσ b _ h₂'
  · intro g hg
    have h := isRegularElliptic_uniqueCompletion_of_restriction p₂ w₂ hw₂ hσ b
      (P₂.symm g) (hf₂ell _ hg)
    change IsRegularElliptic (P₂ (P₂.symm g)) at h
    rwa [P₂.apply_symm_apply] at h
  · rw [← hloc p₀ w₀ hw₀]
    exact hU₀ _ hx₀
  · rw [← hloc p₁ w₁ hw₁]
    exact (hU₁ _ hx₁).2
  · rw [← hloc p₂ w₂ hw₂]
    exact (hU₂ _ hx₂).2

end Langlands.TraceFormula
