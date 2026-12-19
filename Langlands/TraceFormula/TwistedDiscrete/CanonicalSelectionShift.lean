import Langlands.TraceFormula.TwistedDiscrete.CanonicalSelection
import Langlands.TraceFormula.TwistedDiscrete.SelectionCharacterShift
import Langlands.Global.AdelicCharacterLog

/-! # The shift by a unitary character `λ ∈ i𝔞*_G` on the canonical `L²`

The unitary characters of `G(𝔸)` trivial on `G(𝔸)¹` are `g ↦ exp(i p(H_G(g)))` for real linear
forms `p` on `𝔞_G`, where `H_G = characterLog` is the logarithmic character map. This module
defines them (`heightTwist`) and specializes the twist results of
`Langlands.TraceFormula.TwistedDiscrete.SelectionCharacterShift` to the right regular
representation on the canonical `L²`: twisting by `λ` shifts the infinitesimal character by `dλ`
and the spherical character by `λ`, and leaves the selected subspace unchanged. The smoothness
of `λ` on `G(F_∞)` is an explicit hypothesis.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Analysis Langlands.Archimedean
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open scoped Manifold ContDiff TensorProduct CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedDiscrete

section Height

variable (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))

/-- **The unitary character attached to `λ ∈ i𝔞*_G`.** For a real linear form `p` on
`𝔞_G = RealCharacterDual F G`, the character `g ↦ exp(i p(H_G(g)))` of `G(𝔸)`, where
`H_G = characterLog F G`. -/
def heightTwist (p : RealCharacterDual F G →ₗ[ℝ] ℝ) : AdelicGroupPoints F G →* Circle where
  toFun g := Circle.exp (p (characterLog F G g))
  map_one' := by rw [characterLog_one, map_zero, Circle.exp_zero]
  map_mul' x y := by rw [characterLog_mul, map_add, Circle.exp_add]

theorem heightTwist_apply (p : RealCharacterDual F G →ₗ[ℝ] ℝ) (g : AdelicGroupPoints F G) :
    heightTwist F G p g = Circle.exp (p (characterLog F G g)) := rfl

/-- `λ` is trivial on the norm-one subgroup `G(𝔸)¹`. -/
theorem heightTwist_eq_one_of_mem_normOneSubgroup (p : RealCharacterDual F G →ₗ[ℝ] ℝ)
    {g : AdelicGroupPoints F G} (hg : g ∈ normOneSubgroup F G) : heightTwist F G p g = 1 := by
  rw [heightTwist_apply, (characterLog_eq_zero_iff F G g).mpr hg, map_zero, Circle.exp_zero]

/-- `λ` is trivial on the rational points `G(F)`. -/
theorem heightTwist_rational (p : RealCharacterDual F G →ₗ[ℝ] ℝ) (x : RationalGroupPoints F G) :
    heightTwist F G p (rational F G x) = 1 := by
  rw [heightTwist_apply, characterLog_rational, map_zero, Circle.exp_zero]

/-- `λ` is trivial on every compact subgroup of `G(𝔸)`. -/
theorem heightTwist_eq_one_of_isCompact (p : RealCharacterDual F G →ₗ[ℝ] ℝ)
    (K : Subgroup (AdelicGroupPoints F G)) (hK : IsCompact (K : Set (AdelicGroupPoints F G)))
    {g : AdelicGroupPoints F G} (hg : g ∈ K) : heightTwist F G p g = 1 := by
  rw [heightTwist_apply, characterLog_eq_zero_on_compactSubgroup F G K hK hg, map_zero,
    Circle.exp_zero]

end Height

section Canonical

variable (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G) {d : ℕ}
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)

/-- **Selection after the shift by `λ` on the canonical `L²`** (Mœglin–Waldspurger X.5.1,
p. 1206, `π_disc,ν,λ(c^V) = π_disc,ν(c^V) ⊗ λ`). Let `λ = heightTwist F G p`, assume
`y ↦ λ(y)` smooth on `G(F_∞)` and `K ≤ G(𝔸)¹`. The selected subspace of
`R ⊗ λ`, for the infinitesimal character `ν ∘ (X ↦ X + dλ(X))` and the spherical character
`λ c`, is the selected subspace of the canonical `L²` for `ν` and `c`. -/
theorem selectedSubspace_heightTwist (p : RealCharacterDual F G →ₗ[ℝ] ℝ) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
    letI := InfiniteAdelicGroupPoints.smoothLieGroup F G hsmooth
    letI : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    ∀ (hp : ContMDiff 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) 𝓘(ℝ, ℂ) ∞
        (fun y => (heightTwist F G p ((ofInfinite F G).toMonoidHom y) : ℂ)))
      (ν : CanonicalInfinitesimalCharacter F G hsmooth)
      (K GV : Subgroup (AdelicGroupPoints F G)) (c : AdelicGroupPoints F G → ℂ),
      K ≤ normOneSubgroup F G →
      selectedSubspace 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d)
          (characterTwist (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
            (heightTwist F G p))
          (norm_characterTwist (norm_canonicalL2RightAction hG) (heightTwist F G p))
          (ofInfinite F G).toMonoidHom
          (ν.comp (centerShift
            (twistDifferential 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d)
              (heightTwist F G p) (ofInfinite F G).toMonoidHom)
            (twistDifferential_lie _ hp))) K GV
          (fun g => (heightTwist F G p g : ℂ) * c g) =
        canonicalSelectedSubspace F G hG hsmooth ν K GV c := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
  let := InfiniteAdelicGroupPoints.smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  intro hp ν K GV c hK
  exact selectedSubspace_characterTwist_of_contMDiff _ (norm_canonicalL2RightAction hG) hp ν GV c
    (fun k hk => heightTwist_eq_one_of_mem_normOneSubgroup F G p (hK hk))

/-- The irreducible form of `selectedSubspace_heightTwist`: an irreducible closed subspace of
the canonical `L²` is selected for `R ⊗ λ`, `ν ∘ (X ↦ X + dλ(X))` and `λ c` exactly when it is
selected for `R`, `ν` and `c`. -/
theorem isSelectedIrreducible_heightTwist_iff (p : RealCharacterDual F G →ₗ[ℝ] ℝ) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
    letI := InfiniteAdelicGroupPoints.smoothLieGroup F G hsmooth
    letI : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    ∀ (hp : ContMDiff 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) 𝓘(ℝ, ℂ) ∞
        (fun y => (heightTwist F G p ((ofInfinite F G).toMonoidHom y) : ℂ)))
      (ν : CanonicalInfinitesimalCharacter F G hsmooth)
      (K GV : Subgroup (AdelicGroupPoints F G)) (c : AdelicGroupPoints F G → ℂ),
      K ≤ normOneSubgroup F G → ∀ V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G)),
      IsSelectedIrreducible 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d)
          (characterTwist (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
            (heightTwist F G p))
          (norm_characterTwist (norm_canonicalL2RightAction hG) (heightTwist F G p))
          (ofInfinite F G).toMonoidHom
          (ν.comp (centerShift
            (twistDifferential 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d)
              (heightTwist F G p) (ofInfinite F G).toMonoidHom)
            (twistDifferential_lie _ hp))) K GV
          (fun g => (heightTwist F G p g : ℂ) * c g) V ↔
        IsSelectedIrreducible 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d)
          (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
          (norm_canonicalL2RightAction hG) (ofInfinite F G).toMonoidHom ν K GV c V := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
  let := InfiniteAdelicGroupPoints.smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  intro hp ν K GV c hK V
  exact isSelectedIrreducible_characterTwist_iff_of_contMDiff _ (norm_canonicalL2RightAction hG) hp
    ν GV c (fun k hk => heightTwist_eq_one_of_mem_normOneSubgroup F G p (hK hk)) V

end Canonical

end Langlands.TraceFormula.TwistedDiscrete
