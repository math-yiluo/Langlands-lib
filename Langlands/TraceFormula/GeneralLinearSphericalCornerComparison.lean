import Langlands.TraceFormula.GeneralLinearCuspidalTestSpectralExpansionStatement
import Langlands.Automorphic.GeneralLinearDiscreteCuspidalHeckeIsolationStatement
import Langlands.Representation.Hecke.CornerActionPullback
import Langlands.Global.FiniteAdelicGL.PadicComparison
import Langlands.Global.AdelesSecondCountable

/-!
# Spherical Hecke operators on `L²([GL_n])` in two coordinate systems

At a finite place `p` of a number field `F`, the Library writes the local group `GL_{r+1}(F_p)`
in two ways: as the local points `PlaceGroupPoints` of the group scheme `GL_{r+1}`, and as the
matrix group `FiniteLocalGL` with the canonical `p`-adic topology. The spherical Hecke algebra
`SphericalHeckeAlgebra` lives on the matrix group, with the Haar measure of mass one on
`GL_{r+1}(O_p)`. This module compares the two.

* `canonicalLocalGLHomeomorph` is the topological group isomorphism from the matrix group to the
  local points.
* `sphericalCornerTransfer` carries a spherical Hecke function to the compact-open Hecke algebra
  of an open subgroup `U` of the local points equal to `GL_{r+1}(O_p)`, for any Haar measure.
* `exists_sphericalHecke_eigen_of_cornerCharacter`: if the Hecke algebra of `U` acts by a
  character on the `U`-fixed smooth vectors of `L²([GL_{r+1}])` lying in a set `X`, then every
  spherical Hecke function acts by a scalar on the spherical smooth vectors of the matrix-model
  restriction `canonicalL2LocalAction` lying in `X`.

See `GeneralLinearSphericalCornerComparison.md`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme

namespace Langlands.TraceFormula

local instance sphericalCornerIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance sphericalCornerSmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

local instance sphericalCornerLocallyOfFiniteType (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

variable (F : Type) [Field F] [NumberField F] (p : Langlands.Global.FinitePlace F)

local instance sphericalCornerLocalTopology (n : ℕ) : TopologicalSpace (FiniteLocalGL F n p) :=
  (CompletionPadic.padicField p).canonicalGeneralLinearTopology n
local instance sphericalCornerLocalTopologicalGroup (n : ℕ) :
    IsTopologicalGroup (FiniteLocalGL F n p) :=
  (CompletionPadic.padicField p).canonicalGeneralLinearTopologicalGroup n
local instance sphericalCornerLocalMeasurable (n : ℕ) : MeasurableSpace (FiniteLocalGL F n p) :=
  borel _
local instance sphericalCornerLocalBorel (n : ℕ) : BorelSpace (FiniteLocalGL F n p) := ⟨rfl⟩
local instance sphericalCornerLocalHaar (r : ℕ) :
    (Unramified.sphericalHaar (CompletionPadic.padicField p) r).IsHaarMeasure :=
  Unramified.sphericalHaar_isHaar (CompletionPadic.padicField p) r

local instance sphericalCornerPlaceSecondCountable (n : ℕ) :
    SecondCountableTopology (PlaceGroupPoints F
      (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)) (.inr p)) :=
  let : SecondCountableTopology (placeCompletion F (.inr p)) :=
    finiteCompletion_secondCountableTopology F p
  (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).affinePointsSecondCountableTopology
    (placeCompletion F (.inr p))

/-- The matrix group `GL_n(F_p)` with the canonical `p`-adic topology is isomorphic, as a
topological group, to the local points of the group scheme `GL_n` at `p`; the map is the inverse
of `localGLEquiv`. -/
def canonicalLocalGLHomeomorph (n : ℕ) :
    FiniteLocalGL F n p ≃ₜ*
      PlaceGroupPoints F (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F))
        (.inr p) where
  toMulEquiv := (localGLEquiv F n (.inr p)).symm
  continuous_toFun := by
    change @Continuous _ _ ((CompletionPadic.padicField p).canonicalGeneralLinearTopology n) _ _
    rw [← FiniteAdelicGL.localGL_topology_eq F p n]
    exact (localGLHomeomorph F n (.inr p)).symm.continuous
  continuous_invFun := by
    change @Continuous _ _ _ ((CompletionPadic.padicField p).canonicalGeneralLinearTopology n) _
    rw [← FiniteAdelicGL.localGL_topology_eq F p n]
    exact (localGLHomeomorph F n (.inr p)).continuous

@[simp]
theorem canonicalLocalGLHomeomorph_apply (n : ℕ) (g : FiniteLocalGL F n p) :
    canonicalLocalGLHomeomorph F p n g = (localGLEquiv F n (.inr p)).symm g := rfl

/-- A local point `x` of `GL_{r+1}` at `p` lies in `GL_{r+1}(O_p)` (`glIntegralSubgroup`) exactly
when its matrix `localGLEquiv x` lies in the spherical subgroup of the matrix group. -/
theorem mem_glIntegralSubgroup_iff_sphericalOpenSubgroup (r : ℕ)
    (x : PlaceGroupPoints F (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1))
      (CommRingCat.of F)) (.inr p)) :
    x ∈ glIntegralSubgroup F (r + 1) p ↔
      (localGLEquiv F (r + 1) (.inr p) x : FiniteLocalGL F (r + 1) p) ∈
        Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r := by
  have h : (localGLEquiv F (r + 1) (.inr p) x : FiniteLocalGL F (r + 1) p) ∈
      (Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r).toSubgroup ↔
        x ∈ glIntegralSubgroup F (r + 1) p := by
    rw [Unramified.sphericalOpenSubgroup_toSubgroup,
      ← FiniteAdelicGL.localIntegral_eq_sphericalSubgroup F p r]
    exact Iff.rfl
  exact h.symm

/-- The isomorphism `canonicalLocalGLHomeomorph` carries `GL_{r+1}(O_p)` of the matrix group
(`sphericalOpenSubgroup`) onto `GL_{r+1}(O_p)` of the local points (`glIntegralSubgroup`). -/
theorem canonicalLocalGLHomeomorph_mem_glIntegralSubgroup_iff (r : ℕ)
    (g : FiniteLocalGL F (r + 1) p) :
    canonicalLocalGLHomeomorph F p (r + 1) g ∈ glIntegralSubgroup F (r + 1) p ↔
      g ∈ Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r := by
  rw [mem_glIntegralSubgroup_iff_sphericalOpenSubgroup, canonicalLocalGLHomeomorph_apply]
  have h2 : (localGLEquiv F (r + 1) (.inr p) ((localGLEquiv F (r + 1) (.inr p)).symm g) :
      FiniteLocalGL F (r + 1) p) = g := MulEquiv.apply_symm_apply _ _
  rw [h2]
  exact Iff.rfl

variable (r : ℕ)
  (U : OpenSubgroup (PlaceGroupPoints F
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)) (.inr p)))
  (hU : IsCompact (U : Set (PlaceGroupPoints F
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)) (.inr p))))
  (hUeq : U.toSubgroup = glIntegralSubgroup F (r + 1) p)
  (ν : Measure (PlaceGroupPoints F
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)) (.inr p)))
  [ν.IsHaarMeasure]

include hUeq in
theorem canonicalLocalGLHomeomorph_mem_iff (g : FiniteLocalGL F (r + 1) p) :
    canonicalLocalGLHomeomorph F p (r + 1) g ∈ U ↔
      g ∈ Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r := by
  rw [← canonicalLocalGLHomeomorph_mem_glIntegralSubgroup_iff F p r g, ← hUeq]
  exact Iff.rfl

/-- A spherical Hecke function `a` on the matrix group, carried to the compact-open Hecke algebra
of an open subgroup `U` of the local points equal to `GL_{r+1}(O_p)`: the function
`g ↦ a (d⁻¹ g)` for `d = canonicalLocalGLHomeomorph`. -/
def sphericalCornerTransfer
    (a : Unramified.SphericalHeckeAlgebra (CompletionPadic.padicField p) r) :
    Hecke.HeckeAlgebra.Corner ν U hU :=
  ⟨Hecke.TestFunction.pullback (canonicalLocalGLHomeomorph F p (r + 1)).symm.toHomeomorph a.val,
    by
      have hmem (k : U) : (canonicalLocalGLHomeomorph F p (r + 1)).symm (k : _) ∈
          Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r := by
        rw [← canonicalLocalGLHomeomorph_mem_iff F p r U hUeq, ContinuousMulEquiv.apply_symm_apply]
        exact k.2
      constructor
      · intro k x
        change a ((canonicalLocalGLHomeomorph F p (r + 1)).symm (k.val * x)) =
          a ((canonicalLocalGLHomeomorph F p (r + 1)).symm x)
        rw [map_mul]
        exact Hecke.HeckeAlgebra.Corner.leftInvariant _ _ _ a ⟨_, hmem k⟩ _
      · intro k x
        change a ((canonicalLocalGLHomeomorph F p (r + 1)).symm (x * k.val)) =
          a ((canonicalLocalGLHomeomorph F p (r + 1)).symm x)
        rw [map_mul]
        exact Hecke.HeckeAlgebra.Corner.rightInvariant _ _ _ a ⟨_, hmem k⟩ _⟩

theorem sphericalCornerTransfer_apply
    (a : Unramified.SphericalHeckeAlgebra (CompletionPadic.padicField p) r)
    (g : FiniteLocalGL F (r + 1) p) :
    sphericalCornerTransfer F p r U hU hUeq ν a (canonicalLocalGLHomeomorph F p (r + 1) g) =
      a g := by
  change a ((canonicalLocalGLHomeomorph F p (r + 1)).symm
    (canonicalLocalGLHomeomorph F p (r + 1) g)) = a g
  rw [ContinuousMulEquiv.symm_apply_apply]

include hUeq in
/-- **Spherical eigenvalues from a character of the Hecke algebra of `GL_{r+1}(O_p)`.** Let `U`
be an open subgroup of the local points of `GL_{r+1}` at `p` equal to `GL_{r+1}(O_p)`, `ν` a Haar
measure, and `χ` a character of the Hecke algebra of `U` for `ν`. Suppose every element `h` acts
by `χ h` on the `U`-fixed smooth vectors of the restriction of `L²([GL_{r+1}])` to the local
points that lie in a set `X`. Then every spherical Hecke function `a` acts by one scalar on the
spherical smooth vectors of the matrix-model restriction `canonicalL2LocalAction` that lie in
`X`. -/
theorem exists_sphericalHecke_eigen_of_cornerCharacter
    (X : Set (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)))))
    (χ : Hecke.HeckeAlgebra.Corner ν U hU →ₐ[ℂ] ℂ)
    (hχ : ∀ (h : Hecke.HeckeAlgebra.Corner ν U hU)
      (x : fixedVectors (smoothPart ((RestrictionSplitCentre.canonicalL2RightAction F
        (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))
        centralSplitTorusCharacter (isConnectedReductive_generalLinear F (Fin (r + 1)))).comp
          (ofPlace F (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))
            (.inr p)))) U.toSubgroup),
      x.1.1 ∈ X →
        Hecke.cornerAction ν _ (isSmooth_smoothPart _) U hU h x = χ h • x)
    (a : Unramified.SphericalHeckeAlgebra (CompletionPadic.padicField p) r) :
    ∃ c : ℂ, ∀ y : fixedVectors (smoothPart (Automorphic.DiscreteHeckeIsolation.canonicalL2LocalAction F r p))
        (Correspondence.sphericalSubgroup (CompletionPadic.padicField p) r),
      y.1.1 ∈ X →
        Automorphic.DiscreteHeckeIsolation.smoothSphericalHeckeAction
          (Automorphic.DiscreteHeckeIsolation.canonicalL2LocalAction F r p) a y = c • y := by
  let d := canonicalLocalGLHomeomorph F p (r + 1)
  let ρ := (RestrictionSplitCentre.canonicalL2RightAction F
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))
    centralSplitTorusCharacter (isConnectedReductive_generalLinear F (Fin (r + 1)))).comp
      (ofPlace F (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))
        (.inr p))
  let σ := Automorphic.DiscreteHeckeIsolation.canonicalL2LocalAction F r p
  have hσ : ∀ g, σ g = ρ (d g) := fun g => rfl
  have hKK := canonicalLocalGLHomeomorph_mem_iff F p r U hUeq
  let h := sphericalCornerTransfer F p r U hU hUeq ν a
  refine ⟨((haarScalarFactor ((Unramified.sphericalHaar (CompletionPadic.padicField p) r).map d)
    ν : ℝ) : ℂ) * χ h, fun y hy => ?_⟩
  have key := Hecke.cornerAction_pullback d ρ σ hσ U
    (Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r) hKK
    (Unramified.sphericalHaar (CompletionPadic.padicField p) r) ν hU
    (Unramified.sphericalOpenSubgroup_isCompact (CompletionPadic.padicField p) r) a h
    (fun g => (sphericalCornerTransfer_apply F p r U hU hUeq ν a g).symm) y
  have hx := hχ h (Hecke.fixedVectorsPullbackTransfer d ρ σ hσ U
    (Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r) hKK y) hy
  apply Subtype.ext
  apply Subtype.ext
  change (Hecke.cornerAction (Unramified.sphericalHaar (CompletionPadic.padicField p) r)
    (smoothPart σ) (isSmooth_smoothPart σ)
    (Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r)
    (Unramified.sphericalOpenSubgroup_isCompact (CompletionPadic.padicField p) r) a y).1.1 = _
  rw [key, hx]
  change _ • (χ h • y.1.1) = _
  rw [smul_smul]
  rfl

end Langlands.TraceFormula
