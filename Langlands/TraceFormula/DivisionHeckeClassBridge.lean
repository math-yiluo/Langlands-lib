import Langlands.TraceFormula.DivisionArchimedeanChart
import Langlands.TraceFormula.DivisionSphericalHeckeBridge
import Langlands.TraceFormula.SummandArchimedeanClass

/-!
# Summands of `L²([G'])` in the Hecke class of a summand

Let `E` be a number field, `A` a finite-dimensional `E`-algebra with unit group scheme `G'`,
`T₀` a finite set of finite places of `E`, and fix matrix charts of `A` at the finite places
outside `T₀` and at the archimedean places. Let `P` and `P₀` be irreducible summands of the
canonical `L²([G'])` with factorization data (`SummandFactorization`), unramified with lines of
fixed vectors outside `T₀`. If they have the same Hecke characters outside `T₀` and unitarily
equivalent archimedean components, then `P` is in the Hecke class of `P₀` off `T₀`
(`DivisionHeckeClass.IsInDivisionHeckeClass`). For a central division algebra and an infinite
dimensional `P₀`, the finiteness of Hecke classes
(`DivisionAlgebraRelativeHeckeClassFinitenessStatement`) then shows that a Hilbert sum
decomposition has only finitely many such members. See the paired Markdown.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme

namespace Langlands.TraceFormula

open Langlands.Automorphic.DivisionHeckeClass Langlands.Automorphic.DiscreteHeckeIsolation

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]
  [FiniteDimensional E A] {r : ℕ}

set_option hygiene false in
/-- The unit group scheme `G'` of `A`, for the bound variables `E` and `A`. -/
local notation "Gₐ" => FiniteAlgebraUnits.groupScheme (Module.finBasis E A)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12800000

/-- The action `divisionL2InfiniteAction hG' sInf` of `GL_{r+1}(E_∞)` on `L²([G'])` is the
action through the chart `divisionInfiniteChart E A (r + 1) sInf`. -/
theorem divisionL2InfiniteAction_eq_summandInfiniteAction
    (hG' : IsConnectedReductive Gₐ)
    (sInf : InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (InfiniteAdeleRing E)) :
    divisionL2InfiniteAction hG' sInf =
      summandInfiniteAction hG' (divisionInfiniteChart E A (r + 1) sInf) := by
  rfl

variable {hG' : IsConnectedReductive Gₐ}
  [∀ v : Langlands.Global.FinitePlace E,
    TotallyDisconnectedSpace (PlaceGroupPoints E Gₐ (.inr v))]
  {U : ∀ v : Langlands.Global.FinitePlace E, OpenSubgroup (PlaceGroupPoints E Gₐ (.inr v))}
  {hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints E Gₐ (.inr v)))}
  {μp : ∀ v : Langlands.Global.FinitePlace E, Measure (PlaceGroupPoints E Gₐ (.inr v))}
  [∀ v, (μp v).IsHaarMeasure]
  {μinf : Measure (InfiniteAdelicGroupPoints E Gₐ)} [μinf.IsHaarMeasure]

omit [μinf.IsHaarMeasure] in
/-- **Summands in the same Hecke class.** Let `P` and `P₀` be summands of `L²([G'])` with
factorization data `D` and `D₀`. Suppose that at every finite place `p ∉ T₀` the subgroup `U p`
is the preimage of `GL_{r+1}(O_p)` under the chart `s p`, has volume one for the regular Haar
measure `μp p`, and has lines of fixed vectors in the local components of `P` and `P₀`, with the
same Hecke character. If the archimedean components, transported to `GL_{r+1}(E_∞)` through
the chart `sInf`, are unitarily equivalent, then `P` is in the Hecke class of `P₀` off `T₀`. -/
theorem isInDivisionHeckeClass_of_summandFactorization
    (T₀ : Finset (Langlands.Global.FinitePlace E))
    (s : ∀ p : Langlands.Global.FinitePlace E, p ∉ T₀ →
      (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
        Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p)))
    (sInf : InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (InfiniteAdeleRing E))
    (hreg : ∀ p ∉ T₀, (μp p).Regular)
    (hUv : ∀ (p : Langlands.Global.FinitePlace E) (hp : p ∉ T₀),
      (U p).toSubgroup = (Langlands.GeneralLinearGroup.integralSubgroup (Fin (r + 1))
          (p.adicCompletionIntegers E).toSubring).comap
        ((finiteAlgebraPlaceUnitEquiv E A p).trans
          (Units.mapEquiv (s p hp).toRingEquiv.toMulEquiv)).toMonoidHom)
    (hvol : ∀ p ∉ T₀, μp p (U p : Set (PlaceGroupPoints E Gₐ (.inr p))) = 1)
    {P P₀ : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E Gₐ))}
    [CompleteSpace P] [CompleteSpace P₀]
    (D : SummandFactorization hG' U hU μp μinf P)
    (D₀ : SummandFactorization hG' U hU μp μinf P₀)
    (hl : ∀ p ∉ T₀, Module.finrank ℂ (fixedVectors (D.ρ p) (U p).toSubgroup) = 1)
    (hl₀ : ∀ p ∉ T₀, Module.finrank ℂ (fixedVectors (D₀.ρ p) (U p).toSubgroup) = 1)
    (hχ : ∀ (p : Langlands.Global.FinitePlace E) (hp : p ∉ T₀),
      D.heckeCharacter p (hl p hp) = D₀.heckeCharacter p (hl₀ p hp))
    (heq : ArchimedeanUnitary.UnitarilyEquivalent
      (D.archimedeanTransport (divisionInfiniteChart E A (r + 1) sInf))
      (D₀.archimedeanTransport (divisionInfiniteChart E A (r + 1) sInf))) :
    IsInDivisionHeckeClass hG' P₀ T₀ s sInf P := by
  unfold IsInDivisionHeckeClass
  refine ⟨fun p hp => ?_, ?_⟩
  · have h := hasSphericalHeckeCharacterOn_divisionL2LocalAction p hG' (s p hp) (μp p)
      (hreg p hp) (U p) (hU p) (hUv p hp) (hvol p hp) P (D.heckeCharacter p (hl p hp))
      (D.exists_fixed_smooth_vector p (hl p hp))
      (fun h x hx => D.cornerAction_smooth p (hl p hp) h x hx)
    have h₀ := hasSphericalHeckeCharacterOn_divisionL2LocalAction p hG' (s p hp) (μp p)
      (hreg p hp) (U p) (hU p) (hUv p hp) (hvol p hp) P₀ (D₀.heckeCharacter p (hl₀ p hp))
      (D₀.exists_fixed_smooth_vector p (hl₀ p hp))
      (fun h x hx => D₀.cornerAction_smooth p (hl₀ p hp) h x hx)
    have hc := congrArg (divisionSphericalCharacter p (s p hp) (μp p) (hreg p hp) (U p) (hU p)
      (hUv p hp) (hvol p hp)) (hχ p hp)
    exact ⟨_, h, hc ▸ h₀⟩
  · exact (divisionL2InfiniteAction_eq_summandInfiniteAction hG' sInf).symm ▸
      D.exists_archimedean_isometry (divisionInfiniteChart E A (r + 1) sInf) D₀ heq

omit [μinf.IsHaarMeasure] in
/-- **Finiteness of the summands in the Hecke class of a summand.** Let `A` be a central
division algebra of dimension `(r + 1)²` over `E` which is a division algebra or a matrix
algebra at every place of `T₀`, and let `P` be a family of irreducible summands of `L²([G'])`
forming a Hilbert sum, with factorization data `D`. Let `i₀` be an index with `P i₀` infinite
dimensional and with lines of fixed vectors outside `T₀`. Assuming the finiteness of Hecke
classes, only finitely many `i` have lines of fixed vectors outside `T₀` with the Hecke
characters of `i₀` and an archimedean component unitarily equivalent to that of `i₀`. -/
theorem finite_divisionHeckeFibre
    (hfin : DivisionAlgebraRelativeHeckeClassFinitenessStatement)
    (hcentral : Algebra.IsCentral E A) (hrank : Module.finrank E A = (r + 1) ^ 2)
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (T₀ : Finset (Langlands.Global.FinitePlace E))
    (hT₀ : ∀ v ∈ T₀, (∀ a : FiniteCompletion E v ⊗[E] A, a ≠ 0 → IsUnit a) ∨
      Nonempty (FiniteCompletion E v ⊗[E] A ≃ₐ[FiniteCompletion E v]
        Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E v)))
    (s : ∀ p : Langlands.Global.FinitePlace E, p ∉ T₀ →
      (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
        Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p)))
    (sInf : InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (InfiniteAdeleRing E))
    (hreg : ∀ p ∉ T₀, (μp p).Regular)
    (hUv : ∀ (p : Langlands.Global.FinitePlace E) (hp : p ∉ T₀),
      (U p).toSubgroup = (Langlands.GeneralLinearGroup.integralSubgroup (Fin (r + 1))
          (p.adicCompletionIntegers E).toSubring).comap
        ((finiteAlgebraPlaceUnitEquiv E A p).trans
          (Units.mapEquiv (s p hp).toRingEquiv.toMulEquiv)).toMonoidHom)
    (hvol : ∀ p ∉ T₀, μp p (U p : Set (PlaceGroupPoints E Gₐ (.inr p))) = 1)
    {I : Type} (P : I → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E Gₐ)))
    [∀ i, CompleteSpace (P i)]
    (hirr : ∀ i, Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction E Gₐ centralSplitTorusCharacter hG') (P i))
    (hsum : IsHilbertSum ℂ (fun i => P i) (fun i => (P i).subtypeₗᵢ))
    (D : ∀ i, SummandFactorization hG' U hU μp μinf (P i))
    (i₀ : I) (hinf : ¬ FiniteDimensional ℂ (P i₀))
    (hl₀ : ∀ p ∉ T₀, Module.finrank ℂ (fixedVectors ((D i₀).ρ p) (U p).toSubgroup) = 1) :
    {i : I | ∃ hl : ∀ p ∉ T₀,
        Module.finrank ℂ (fixedVectors ((D i).ρ p) (U p).toSubgroup) = 1,
      (∀ (p : Langlands.Global.FinitePlace E) (hp : p ∉ T₀),
        (D i).heckeCharacter p (hl p hp) = (D i₀).heckeCharacter p (hl₀ p hp)) ∧
      ArchimedeanUnitary.UnitarilyEquivalent
        ((D i).archimedeanTransport (divisionInfiniteChart E A (r + 1) sInf))
        ((D i₀).archimedeanTransport (divisionInfiniteChart E A (r + 1) sInf))}.Finite := by
  have hfin' := hfin E r A hcentral hrank hdiv hG' T₀ hT₀ s sInf (P i₀) (hirr i₀) hinf I P hirr
  have hfin'' := hfin' hsum
  refine hfin''.subset ?_
  rintro i ⟨hl, hχ, heq⟩
  exact isInDivisionHeckeClass_of_summandFactorization T₀ s sInf hreg hUv hvol (D i) (D i₀) hl
    hl₀ hχ heq

end Langlands.TraceFormula
