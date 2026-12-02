import Langlands.TraceFormula.HeckeTestComparison
import Langlands.TraceFormula.DivisionHeckeClassBridge

/-!
# Finiteness of the division fibres of a comparison at Hecke tests

Let `E` be a number field and `A` a central division algebra of dimension `(r + 1)²` over `E`,
with unit group scheme `G'`. Let `P` be a Hilbert sum family of irreducible summands of the
canonical `L²([G'])` with factorization data, and let `T₀` be a finite set of finite places off
which the local groups of `G'` are identified with the local groups of a second group `G₂` by
isomorphisms `e x` preserving the Haar measures and the subgroups `U`. The fibre of a summand
`P i₀` in the comparison of `exists_hasSum_heckeArchimedeanFibre` consists of the summands whose
Hecke characters, composed with the pullbacks along `e x`, and whose archimedean components
agree with those of `P i₀`. If `P i₀` is infinite dimensional, the finiteness of Hecke classes
(`DivisionAlgebraRelativeHeckeClassFinitenessStatement`) shows that this fibre is finite. See
the paired Markdown.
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

variable {hG' : IsConnectedReductive Gₐ}
  [∀ v : Langlands.Global.FinitePlace E,
    TotallyDisconnectedSpace (PlaceGroupPoints E Gₐ (.inr v))]
  {U : ∀ v : Langlands.Global.FinitePlace E, OpenSubgroup (PlaceGroupPoints E Gₐ (.inr v))}
  {hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints E Gₐ (.inr v)))}
  {μp : ∀ v : Langlands.Global.FinitePlace E, Measure (PlaceGroupPoints E Gₐ (.inr v))}
  [∀ v, (μp v).IsHaarMeasure]
  {μinf : Measure (InfiniteAdelicGroupPoints E Gₐ)} [μinf.IsHaarMeasure]
  {G₂ : GroupScheme (Spec (CommRingCat.of E))} [IsAffine G₂.X.left]
  {U₂ : ∀ v : Langlands.Global.FinitePlace E, OpenSubgroup (PlaceGroupPoints E G₂ (.inr v))}
  {hU₂ : ∀ v, IsCompact (U₂ v : Set (PlaceGroupPoints E G₂ (.inr v)))}
  {μp₂ : ∀ v : Langlands.Global.FinitePlace E, Measure (PlaceGroupPoints E G₂ (.inr v))}
  [∀ v, (μp₂ v).IsHaarMeasure]

omit [μinf.IsHaarMeasure] in
/-- **The division fibre of a comparison is finite.** In the situation of
`finite_divisionHeckeFibre`, let `e x` identify the local groups of `G'` at the places
`x ∉ T₀` with those of a second group `G₂`, preserving the Haar measures and carrying `U x`
onto `U₂ x`. For an infinite dimensional summand `P i₀` with lines of fixed vectors off `T₀`,
the summands with lines of fixed vectors off `T₀` whose Hecke characters, composed with the
pullbacks along `e x`, and whose archimedean components agree with those of `P i₀` form a
finite type. -/
theorem finite_divisionComparisonFibre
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
    (e : ∀ x : {p : Langlands.Global.FinitePlace E // p ∉ T₀},
      PlaceGroupPoints E Gₐ (.inr x.1) ≃ₜ* PlaceGroupPoints E G₂ (.inr x.1))
    (he : ∀ x, MeasurePreserving (e x) (μp x) (μp₂ x))
    (hKL : ∀ (x : {p : Langlands.Global.FinitePlace E // p ∉ T₀})
      (y : PlaceGroupPoints E Gₐ (.inr x.1)), y ∈ U x ↔ e x y ∈ U₂ x)
    (i₀ : {i : I // ∀ p ∉ T₀,
      Module.finrank ℂ (fixedVectors ((D i).ρ p) (U p).toSubgroup) = 1})
    (hinf : ¬ FiniteDimensional ℂ (P i₀.1)) :
    Finite {i : {i : I // ∀ p ∉ T₀,
        Module.finrank ℂ (fixedVectors ((D i).ρ p) (U p).toSubgroup) = 1} //
      (∀ x : {p : Langlands.Global.FinitePlace E // p ∉ T₀},
        ((D i.1).heckeCharacter x (i.2 x x.2)).comp
            (Hecke.HeckeAlgebra.Corner.pullback (e x) (μp x) (μp₂ x) (U x) (hU x)
              (U₂ x) (hU₂ x) (he x) (hKL x)) =
          ((D i₀.1).heckeCharacter x (i₀.2 x x.2)).comp
            (Hecke.HeckeAlgebra.Corner.pullback (e x) (μp x) (μp₂ x) (U x) (hU x)
              (U₂ x) (hU₂ x) (he x) (hKL x))) ∧
      ArchimedeanUnitary.UnitarilyEquivalent
        ((D i.1).archimedeanTransport (divisionInfiniteChart E A (r + 1) sInf))
        ((D i₀.1).archimedeanTransport (divisionInfiniteChart E A (r + 1) sInf))} := by
  have hS := finite_divisionHeckeFibre hfin hcentral hrank hdiv T₀ hT₀ s sInf hreg hUv hvol P
    hirr hsum D i₀.1 hinf i₀.2
  have hS' := hS.to_subtype
  refine Finite.of_injective
    (fun i => (⟨i.1.1, i.1.2, fun p hp => ?_, i.2.2⟩ :
      {i : I | ∃ hl : ∀ p ∉ T₀,
          Module.finrank ℂ (fixedVectors ((D i).ρ p) (U p).toSubgroup) = 1,
        (∀ (p : Langlands.Global.FinitePlace E) (hp : p ∉ T₀),
          (D i).heckeCharacter p (hl p hp) = (D i₀.1).heckeCharacter p (i₀.2 p hp)) ∧
        ArchimedeanUnitary.UnitarilyEquivalent
          ((D i).archimedeanTransport (divisionInfiniteChart E A (r + 1) sInf))
          ((D i₀.1).archimedeanTransport (divisionInfiniteChart E A (r + 1) sInf))}))
    ?_
  · exact (AlgHom.cancel_right (Hecke.HeckeAlgebra.Corner.pullback_surjective
      (e ⟨p, hp⟩) (μp p) (μp₂ p) (U p) (hU p) (U₂ p) (hU₂ p) (he ⟨p, hp⟩)
      (hKL ⟨p, hp⟩))).mp (i.2.1 ⟨p, hp⟩)
  · intro i j hij
    have h := congrArg Subtype.val hij
    exact Subtype.ext (Subtype.ext h)

end Langlands.TraceFormula
