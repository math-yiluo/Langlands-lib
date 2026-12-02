import Langlands.TraceFormula.SummandFactorization
import Langlands.TraceFormula.GeneralLinearCuspidalTestSpectralExpansionStatement

/-!
# Summands of `L²([GL_n])` with given Hecke characters

Let `P j` be a family of closed subspaces of `L²([GL_n])` over a number field `E` satisfying
the strong multiplicity one clause of `GeneralLinearCuspidalTestSpectralExpansionStatement`,
each with the factorization data of an irreducible summand. This module shows that two members
whose local components have lines of `GL_n(O_p)`-fixed vectors with the same Hecke characters
at all finite places off a finite set coincide. See the paired Markdown.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis

namespace Langlands.TraceFormula

local instance splitFibreIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance splitFibreSmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

set_option hygiene false in
/-- The `GL_n` group scheme over `E`, for the bound variables `E` and `n`. -/
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of E)

variable {E : Type} [Field E] [NumberField E] {n : ℕ} {hG : IsConnectedReductive GLₙ}
  [∀ v : Langlands.Global.FinitePlace E,
    TotallyDisconnectedSpace (PlaceGroupPoints E GLₙ (.inr v))]
  {U : ∀ v : Langlands.Global.FinitePlace E, OpenSubgroup (PlaceGroupPoints E GLₙ (.inr v))}
  {hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints E GLₙ (.inr v)))}
  {μp : ∀ v : Langlands.Global.FinitePlace E, Measure (PlaceGroupPoints E GLₙ (.inr v))}
  [∀ v, (μp v).IsHaarMeasure]
  {μinf : Measure (InfiniteAdelicGroupPoints E GLₙ)} [μinf.IsHaarMeasure]

omit [μinf.IsHaarMeasure] in
set_option maxHeartbeats 1600000 in
/-- **Summands with the same Hecke characters off a finite set coincide.** Let `P j` be a
family of closed subspaces of `L²([GL_n])` satisfying the strong multiplicity one clause
`hsmo`, with factorization data `D j`. If the local components of `P j` and `P k` have lines of
`GL_n(O_p)`-fixed vectors at every finite place `p ∉ T₀`, with the same Hecke characters, then
`j = k`. -/
theorem eq_of_heckeCharacter_eq
    {J : Type} (P : J → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E GLₙ)))
    [∀ j, CompleteSpace (P j)]
    (hsmo : ∀ (U : ∀ v : Langlands.Global.FinitePlace E,
          OpenSubgroup (PlaceGroupPoints E GLₙ (.inr v)))
        (hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints E GLₙ (.inr v)))),
        (∀ v, (U v).toSubgroup = glIntegralSubgroup E n v) →
        ∀ (μp : ∀ v : Langlands.Global.FinitePlace E,
            Measure (PlaceGroupPoints E GLₙ (.inr v))) [∀ v, (μp v).IsHaarMeasure]
          (j k : J) (T : Finset (Langlands.Global.FinitePlace E)),
          (∀ p ∉ T, ∃ χ : Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p) →ₐ[ℂ] ℂ,
            (∃ x : fixedVectors (smoothPart (summandLocalAction hG p)) (U p).toSubgroup,
              ((x : smoothVectors (summandLocalAction hG p)) :
                Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E GLₙ)) ∈ P j ∧ x ≠ 0) ∧
            (∃ x : fixedVectors (smoothPart (summandLocalAction hG p)) (U p).toSubgroup,
              ((x : smoothVectors (summandLocalAction hG p)) :
                Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E GLₙ)) ∈ P k ∧ x ≠ 0) ∧
            ∀ (h : Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p))
              (x : fixedVectors (smoothPart (summandLocalAction hG p)) (U p).toSubgroup),
              (((x : smoothVectors (summandLocalAction hG p)) :
                  Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E GLₙ)) ∈ P j ∨
                ((x : smoothVectors (summandLocalAction hG p)) :
                  Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E GLₙ)) ∈ P k) →
              Hecke.cornerAction (μp p) (smoothPart (summandLocalAction hG p))
                (isSmooth_smoothPart (summandLocalAction hG p)) (U p) (hU p) h x = χ h • x) →
          j = k)
    (hUv : ∀ v, (U v).toSubgroup = glIntegralSubgroup E n v)
    (D : ∀ j, SummandFactorization hG U hU μp μinf (P j))
    (T₀ : Finset (Langlands.Global.FinitePlace E)) (j k : J)
    (hj : ∀ p ∉ T₀, Module.finrank ℂ (fixedVectors ((D j).ρ p) (U p).toSubgroup) = 1)
    (hk : ∀ p ∉ T₀, Module.finrank ℂ (fixedVectors ((D k).ρ p) (U p).toSubgroup) = 1)
    (hχ : ∀ (p : Langlands.Global.FinitePlace E) (hp : p ∉ T₀),
      (D j).heckeCharacter p (hj p hp) = (D k).heckeCharacter p (hk p hp)) :
    j = k := by
  refine hsmo U hU hUv μp j k T₀ fun p hp =>
    ⟨(D j).heckeCharacter p (hj p hp), (D j).exists_fixed_smooth_vector p (hj p hp),
      (D k).exists_fixed_smooth_vector p (hk p hp), fun h x hx => ?_⟩
  rcases hx with hx | hx
  · exact (D j).cornerAction_smooth p (hj p hp) h x hx
  · exact ((D k).cornerAction_smooth p (hk p hp) h x hx).trans
      (congrArg (fun c : ℂ => c • x) (DFunLike.congr_fun (hχ p hp) h).symm)

omit [μinf.IsHaarMeasure] in
/-- The members of the family with lines of fixed vectors off `T₀` and prescribed Hecke
characters `χ x` at the places `x ∉ T₀` form a type with at most one element. -/
theorem subsingleton_heckeFibre
    {J : Type} (P : J → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E GLₙ)))
    [∀ j, CompleteSpace (P j)]
    (hsmo : ∀ (U : ∀ v : Langlands.Global.FinitePlace E,
          OpenSubgroup (PlaceGroupPoints E GLₙ (.inr v)))
        (hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints E GLₙ (.inr v)))),
        (∀ v, (U v).toSubgroup = glIntegralSubgroup E n v) →
        ∀ (μp : ∀ v : Langlands.Global.FinitePlace E,
            Measure (PlaceGroupPoints E GLₙ (.inr v))) [∀ v, (μp v).IsHaarMeasure]
          (j k : J) (T : Finset (Langlands.Global.FinitePlace E)),
          (∀ p ∉ T, ∃ χ : Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p) →ₐ[ℂ] ℂ,
            (∃ x : fixedVectors (smoothPart (summandLocalAction hG p)) (U p).toSubgroup,
              ((x : smoothVectors (summandLocalAction hG p)) :
                Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E GLₙ)) ∈ P j ∧ x ≠ 0) ∧
            (∃ x : fixedVectors (smoothPart (summandLocalAction hG p)) (U p).toSubgroup,
              ((x : smoothVectors (summandLocalAction hG p)) :
                Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E GLₙ)) ∈ P k ∧ x ≠ 0) ∧
            ∀ (h : Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p))
              (x : fixedVectors (smoothPart (summandLocalAction hG p)) (U p).toSubgroup),
              (((x : smoothVectors (summandLocalAction hG p)) :
                  Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E GLₙ)) ∈ P j ∨
                ((x : smoothVectors (summandLocalAction hG p)) :
                  Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E GLₙ)) ∈ P k) →
              Hecke.cornerAction (μp p) (smoothPart (summandLocalAction hG p))
                (isSmooth_smoothPart (summandLocalAction hG p)) (U p) (hU p) h x = χ h • x) →
          j = k)
    (hUv : ∀ v, (U v).toSubgroup = glIntegralSubgroup E n v)
    (D : ∀ j, SummandFactorization hG U hU μp μinf (P j))
    (T₀ : Finset (Langlands.Global.FinitePlace E))
    (χ : ∀ x : {p : Langlands.Global.FinitePlace E // p ∉ T₀},
      Hecke.HeckeAlgebra.Corner (μp x) (U x) (hU x) →ₐ[ℂ] ℂ)
    (Q : {j : J // ∀ p ∉ T₀,
      Module.finrank ℂ (fixedVectors ((D j).ρ p) (U p).toSubgroup) = 1} → Prop) :
    Subsingleton {j : {j : J // ∀ p ∉ T₀,
        Module.finrank ℂ (fixedVectors ((D j).ρ p) (U p).toSubgroup) = 1} //
      (∀ x : {p : Langlands.Global.FinitePlace E // p ∉ T₀},
        (D j.1).heckeCharacter x (j.2 x x.2) = χ x) ∧ Q j} := by
  refine ⟨fun a b => Subtype.ext (Subtype.ext ?_)⟩
  exact eq_of_heckeCharacter_eq P hsmo hUv D T₀ a.1.1 b.1.1 a.1.2 b.1.2 fun p hp =>
    (a.2.1 ⟨p, hp⟩).trans (b.2.1 ⟨p, hp⟩).symm

end Langlands.TraceFormula
