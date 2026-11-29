import Langlands.TraceFormula.GroupSchemeL2RestrictedTraceFactorizationStatement
import Langlands.TraceFormula.DivisionAlgebraProductTraceComparisonStatement
import Langlands.BaseChange.CuspForm
import Langlands.Automorphic.GroupSchemeRestrictionCanonicalCuspidalL2
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof

/-!
# Spectral expansion of the trace of a test function on `GL_n` that is cuspidal at one place

Let `E` be a number field, `G = GL_n` over `E` and `L²([G])` the canonical space of
square-integrable functions on `[G] = A_G G(E) \ G(𝔸_E)`. The statement
`GeneralLinearCuspidalTestSpectralExpansionStatement` asserts that there is a family `P j` of
irreducible closed invariant subspaces of the cuspidal subspace of `L²([G])` with two
properties.

* (*Expansion.*) Let `f` be a test function on `G(𝔸_E)` all of whose two-sided translates have
  vanishing constant terms as functions of the component at one finite place `u`. If `R(f)` is
  trace class on `L²([G])`, then its compression to every `P j` is trace class and the traces
  of the compressions sum to `tr R(f)`.
* (*Strong multiplicity one.*) If, outside a finite set of finite places, `P j` and `P k` both
  contain nonzero vectors fixed by `GL_n(O_p)` and the Hecke algebra of `GL_n(O_p)` acts on the
  fixed vectors of both by the same character, then `j = k`.

The statement combines the cuspidal image of `R(f)` (Getz–Hahn 2024, Lemma 16.4.2), the
discrete decomposition of the cuspidal spectrum (Gelfand–Piatetski-Shapiro), and the
multiplicity one and strong multiplicity one theorems for `GL_n` (Shalika, Piatetski-Shapiro,
Jacquet–Shalika). The module contains no proof. See
`GeneralLinearCuspidalTestSpectralExpansionStatement.md`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis
open Langlands.BaseChange (HasVanishingConstantTerms)

namespace Langlands.TraceFormula

local instance cuspidalTestExpansionIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance cuspidalTestExpansionSmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

set_option hygiene false in
/-- The `GL_n` group scheme over `E`, for the bound variables `E` and `n`. -/
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of E)

/-- **Spectral expansion of `tr R(f)` on `L²([GL_n])` for a test function cuspidal at one finite
place, with strong multiplicity one for the summands.**

Let `E` be a number field, `n : ℕ`, `G = GL_n` over `E`, `R` the right regular representation of
`G(𝔸_E)` on the canonical `L²([G])` (`canonicalL2RightAction`) and `Rloc p` its restriction to
`G(E_p)` at a finite place `p`. There are a type `J` and closed subspaces `P j` (`j : J`) of
`L²([G])` such that:

1. every `P j` is an irreducible closed invariant subspace (`IsIrreducibleSubrepresentation`);
2. every `P j` lies in the cuspidal subspace `canonicalFullAEL2CuspidalSubmodule`;
3. let `f` be a test function on `G(𝔸_E)` (`IsAdelicTestFunction`) and `u` a finite place such
   that, for all `x y : G(𝔸_E)`, the function `g ↦ f (x · ι_u(g) · y)` on `GL_n(E_u)` has
   vanishing constant terms (`HasVanishingConstantTerms`); here `ι_u` inserts a matrix at the
   place `u`. If `f` is integrable and `R(f) = canonicalIntegratedAction` is trace class, then
   the compression of `R(f)` to every `P j` is trace class and the family of the traces of the
   compressions has sum `tr R(f)`;
4. let `U p` be `GL_n(O_p)` as a compact open subgroup of `G(E_p)`, `μp p` Haar measures on the
   `G(E_p)`, `j k : J` and `T` a finite set of finite places. Suppose that for every `p ∉ T`
   there is a character `χ` of the Hecke algebra `Corner (μp p) (U p)` such that `P j` and `P k`
   each contain a nonzero `U p`-fixed smooth vector of `Rloc p`, and every element `h` of the
   Hecke algebra acts on every `U p`-fixed smooth vector of `Rloc p` lying in `P j` or in `P k`
   as multiplication by `χ h`. Then `j = k`. -/
def GeneralLinearCuspidalTestSpectralExpansionStatement : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (hG : IsConnectedReductive GLₙ)
    [∀ v : Langlands.Global.FinitePlace E,
      TotallyDisconnectedSpace (PlaceGroupPoints E GLₙ (.inr v))],
    let R := RestrictionSplitCentre.canonicalL2RightAction E GLₙ centralSplitTorusCharacter hG
    let Rloc : ∀ v : Langlands.Global.FinitePlace E,
        Representation ℂ (PlaceGroupPoints E GLₙ (.inr v))
          (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E GLₙ)) :=
      fun v => R.comp (ofPlace E GLₙ (.inr v))
    ∃ (J : Type) (P : J → Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E GLₙ)))
      (_ : ∀ j, CompleteSpace (P j)),
      (∀ j, Langlands.Analysis.IsIrreducibleSubrepresentation R (P j)) ∧
      (∀ j, P j ≤ RestrictionSplitCentre.canonicalFullAEL2CuspidalSubmodule E GLₙ
        centralSplitTorusCharacter parabolicDynamic hG) ∧
      (∀ (f : AdelicGroupPoints E GLₙ → ℂ), IsAdelicTestFunction E GLₙ f →
        ∀ u : Langlands.Global.FinitePlace E,
          (∀ x y : AdelicGroupPoints E GLₙ,
            HasVanishingConstantTerms (fun g : GeneralLinear n (FiniteCompletion E u) =>
              f (x * ofPlace E GLₙ (.inr u) ((localGLEquiv E n (.inr u)).symm g) * y))) →
        ∀ hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints E GLₙ)),
          IsTraceClass (canonicalIntegratedAction E GLₙ hG f hf) →
          let RPf : ∀ j, P j →L[ℂ] P j := fun j =>
            (P j).orthogonalProjectionOnto ∘L
              canonicalIntegratedAction E GLₙ hG f hf ∘L (P j).subtypeL
          (∀ j, IsTraceClass (E := (P j : Submodule ℂ _)) (RPf j)) ∧
          HasSum (fun j => operatorTrace (E := (P j : Submodule ℂ _)) (RPf j))
            (operatorTrace (canonicalIntegratedAction E GLₙ hG f hf))) ∧
      ∀ (U : ∀ v : Langlands.Global.FinitePlace E,
          OpenSubgroup (PlaceGroupPoints E GLₙ (.inr v)))
        (hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints E GLₙ (.inr v)))),
        (∀ v, (U v).toSubgroup = glIntegralSubgroup E n v) →
        ∀ (μp : ∀ v : Langlands.Global.FinitePlace E,
            Measure (PlaceGroupPoints E GLₙ (.inr v))) [∀ v, (μp v).IsHaarMeasure]
          (j k : J) (T : Finset (Langlands.Global.FinitePlace E)),
          (∀ p ∉ T, ∃ χ : Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p) →ₐ[ℂ] ℂ,
            (∃ x : fixedVectors (smoothPart (Rloc p)) (U p).toSubgroup,
              ((x : smoothVectors (Rloc p)) :
                Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E GLₙ)) ∈ P j ∧ x ≠ 0) ∧
            (∃ x : fixedVectors (smoothPart (Rloc p)) (U p).toSubgroup,
              ((x : smoothVectors (Rloc p)) :
                Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E GLₙ)) ∈ P k ∧ x ≠ 0) ∧
            ∀ (h : Hecke.HeckeAlgebra.Corner (μp p) (U p) (hU p))
              (x : fixedVectors (smoothPart (Rloc p)) (U p).toSubgroup),
              (((x : smoothVectors (Rloc p)) :
                  Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E GLₙ)) ∈ P j ∨
                ((x : smoothVectors (Rloc p)) :
                  Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E GLₙ)) ∈ P k) →
              Hecke.cornerAction (μp p) (smoothPart (Rloc p)) (isSmooth_smoothPart (Rloc p))
                (U p) (hU p) h x = χ h • x) →
          j = k

end Langlands.TraceFormula
