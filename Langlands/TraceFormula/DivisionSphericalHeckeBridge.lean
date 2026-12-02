import Langlands.Automorphic.DivisionAlgebraRelativeHeckeClassFinitenessStatement
import Langlands.Global.FiniteAdelicGL.PadicComparison
import Langlands.Representation.Hecke.CornerActionTransport
import Langlands.Representation.RankinSelberg.Measures
import Langlands.TraceFormula.DivisionAlgebraProductTraceComparisonStatement
import Langlands.TraceFormula.DivisionLocalChartTopology
import Langlands.TraceFormula.SummandFactorization

/-!
# Spherical Hecke characters of subspaces of `L²([G'])` at a split place

Let `E` be a number field, `A` a finite-dimensional `E`-algebra with unit group scheme `G'`, and
`p` a finite place of `E` with a matrix chart `s : E_p ⊗[E] A ≃ M_{r+1}(E_p)`. The chart
identifies `G'(E_p)` with `GL_{r+1}(E_p)` as topological groups, the preimage `U'` of
`GL_{r+1}(O_p)` with the spherical subgroup, and a regular Haar measure giving `U'` mass one with
the spherical Haar measure. This module transports a Hecke character of a subspace of `L²([G'])`
for the Hecke algebra of `U'` to a spherical Hecke character
(`DiscreteHeckeIsolation.HasSphericalHeckeCharacterOn`) for the action
`DivisionHeckeClass.divisionL2LocalAction`. See the paired Markdown.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme

namespace Langlands.RankinSelberg

open MeasureTheory.Measure

universe uG uG'

variable {G : Type uG} {G' : Type uG'} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  [MeasurableSpace G'] [BorelSpace G']

/-- An isomorphism of topological groups carries a regular Haar measure giving mass one to an
open subgroup `K` to the Haar measure normalized on the image of `K`. -/
theorem map_eq_normalizedCompactOpenHaar (Θ : G ≃ₜ* G') (μG : Measure G) [μG.IsHaarMeasure]
    (hreg : μG.Regular) (K : OpenSubgroup G) (K' : OpenSubgroup G')
    (hK' : IsCompact (K' : Set G')) (hKK' : ∀ g, g ∈ K ↔ Θ g ∈ K')
    (hμ : μG (K : Set G) = 1) :
    μG.map Θ = normalizedCompactOpenHaar K' hK' := by
  have : LocallyCompactSpace G' :=
    hK'.locallyCompactSpace_of_mem_nhds_of_group (K'.isOpen.mem_nhds K'.one_mem)
  have : (μG.map Θ).IsHaarMeasure := Θ.isHaarMeasure_map μG
  have : (μG.map Θ).Regular := Measure.Regular.map Θ.toHomeomorph
  have hpre : Θ ⁻¹' (K' : Set G') = (K : Set G) := Set.ext fun g => (hKK' g).symm
  have hval : μG.map Θ (K' : Set G') = 1 := by
    rw [Measure.map_apply (map_continuous Θ).measurable K'.isOpen.measurableSet, hpre, hμ]
  have h := isMulLeftInvariant_eq_smul_of_regular (μG.map Θ) (normalizedCompactOpenHaar K' hK')
  have hc : haarScalarFactor (μG.map Θ) (normalizedCompactOpenHaar K' hK') = 1 := by
    have h1 := congrArg (fun m : Measure G' => m (K' : Set G')) h
    simp only [Measure.smul_apply, normalizedCompactOpenHaar_self, hval, ENNReal.smul_def,
      smul_eq_mul, mul_one] at h1
    exact_mod_cast h1.symm
  rw [h, hc, one_smul]

end Langlands.RankinSelberg

namespace Langlands.TraceFormula

open Langlands.Automorphic.DivisionHeckeClass Langlands.Automorphic.DiscreteHeckeIsolation

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]
  [FiniteDimensional E A] {r : ℕ} (p : Langlands.Global.FinitePlace E)

set_option hygiene false in
/-- The unit group scheme `G'` of `A`, for the bound variables `E` and `A`. -/
local notation "Gₐ" => FiniteAlgebraUnits.groupScheme (Module.finBasis E A)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The chart `DivisionHeckeClass.localChart p s` is continuous for the canonical `p`-adic
topology of `GL_{r+1}(E_p)`. -/
theorem continuous_localChart_canonical
    (s : FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p)) :
    @Continuous _ _ _ ((CompletionPadic.padicField p).canonicalGeneralLinearTopology (r + 1))
      (localChart p s) := by
  let : IsModuleTopology (FiniteCompletion E p)
      (Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p)) :=
    inferInstanceAs (IsModuleTopology (FiniteCompletion E p)
      (Fin (r + 1) → Fin (r + 1) → FiniteCompletion E p))
  rw [← FiniteAdelicGL.localGL_topology_eq E p (r + 1)]
  exact (finiteAlgebraLocalChartContinuousEquiv E A p s).continuous

/-- The inverse of the chart `DivisionHeckeClass.localChart p s` is continuous for the canonical
`p`-adic topology of `GL_{r+1}(E_p)`. -/
theorem continuous_localChart_symm_canonical
    (s : FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p)) :
    @Continuous _ _ ((CompletionPadic.padicField p).canonicalGeneralLinearTopology (r + 1)) _
      (localChart p s).symm := by
  let : IsModuleTopology (FiniteCompletion E p)
      (Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p)) :=
    inferInstanceAs (IsModuleTopology (FiniteCompletion E p)
      (Fin (r + 1) → Fin (r + 1) → FiniteCompletion E p))
  rw [← FiniteAdelicGL.localGL_topology_eq E p (r + 1)]
  exact (finiteAlgebraLocalChartContinuousEquiv E A p s).symm.continuous

local instance divisionBridgeLocalTopology (n : ℕ) : TopologicalSpace (FiniteLocalGL E n p) :=
  (CompletionPadic.padicField p).canonicalGeneralLinearTopology n
local instance divisionBridgeLocalTopologicalGroup (n : ℕ) :
    IsTopologicalGroup (FiniteLocalGL E n p) :=
  (CompletionPadic.padicField p).canonicalGeneralLinearTopologicalGroup n
local instance divisionBridgeLocalMeasurable (n : ℕ) : MeasurableSpace (FiniteLocalGL E n p) :=
  borel _
local instance divisionBridgeLocalBorel (n : ℕ) : BorelSpace (FiniteLocalGL E n p) := ⟨rfl⟩
local instance divisionBridgeLocalHaar (r : ℕ) :
    (Unramified.sphericalHaar (CompletionPadic.padicField p) r).IsHaarMeasure :=
  Unramified.sphericalHaar_isHaar (CompletionPadic.padicField p) r


/-- The chart `DivisionHeckeClass.localChart p s` as an isomorphism of topological groups from
`G'(E_p)` to `GL_{r+1}(E_p)` with the canonical `p`-adic topology. -/
def divisionSphericalChart
    (s : FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p)) :
    PlaceGroupPoints E Gₐ (.inr p) ≃ₜ* FiniteLocalGL E (r + 1) p where
  toMulEquiv := localChart p s
  continuous_toFun := continuous_localChart_canonical p s
  continuous_invFun := continuous_localChart_symm_canonical p s

@[simp]
theorem divisionSphericalChart_apply
    (s : FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p))
    (x : PlaceGroupPoints E Gₐ (.inr p)) :
    divisionSphericalChart p s x = localChart p s x := rfl

/-- A point of `G'(E_p)` lies in the preimage of `GL_{r+1}(O_p)` under the chart `s` if and only
if its image under `divisionSphericalChart` lies in the spherical subgroup. -/
theorem divisionSphericalChart_mem_iff
    (s : FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p))
    (U' : OpenSubgroup (PlaceGroupPoints E Gₐ (.inr p)))
    (hUv : U'.toSubgroup = (Langlands.GeneralLinearGroup.integralSubgroup (Fin (r + 1))
          (p.adicCompletionIntegers E).toSubring).comap
        ((finiteAlgebraPlaceUnitEquiv E A p).trans
          (Units.mapEquiv s.toRingEquiv.toMulEquiv)).toMonoidHom)
    (x : PlaceGroupPoints E Gₐ (.inr p)) :
    x ∈ U' ↔ divisionSphericalChart p s x ∈
      Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r := by
  change x ∈ U'.toSubgroup ↔ divisionSphericalChart p s x ∈
    Correspondence.sphericalSubgroup (CompletionPadic.padicField p) r
  rw [hUv, ← FiniteAdelicGL.localIntegral_eq_sphericalSubgroup E p r]
  rfl

/-- The chart carries a regular Haar measure of `G'(E_p)` giving mass one to the preimage of
`GL_{r+1}(O_p)` to the spherical Haar measure of `GL_{r+1}(E_p)`. -/
theorem measurePreserving_divisionSphericalChart
    (s : FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p))
    (μp : Measure (PlaceGroupPoints E Gₐ (.inr p))) [μp.IsHaarMeasure] (hreg : μp.Regular)
    (U' : OpenSubgroup (PlaceGroupPoints E Gₐ (.inr p)))
    (hUv : U'.toSubgroup = (Langlands.GeneralLinearGroup.integralSubgroup (Fin (r + 1))
          (p.adicCompletionIntegers E).toSubring).comap
        ((finiteAlgebraPlaceUnitEquiv E A p).trans
          (Units.mapEquiv s.toRingEquiv.toMulEquiv)).toMonoidHom)
    (hvol : μp (U' : Set (PlaceGroupPoints E Gₐ (.inr p))) = 1) :
    MeasurePreserving (divisionSphericalChart p s) μp
      (Unramified.sphericalHaar (CompletionPadic.padicField p) r) :=
  ⟨(divisionSphericalChart p s).continuous.measurable,
    RankinSelberg.map_eq_normalizedCompactOpenHaar (divisionSphericalChart p s) μp hreg U'
      (Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r)
      (Unramified.sphericalOpenSubgroup_isCompact (CompletionPadic.padicField p) r)
      (divisionSphericalChart_mem_iff p s U' hUv) hvol⟩

/-- The character of the spherical Hecke algebra of `GL_{r+1}(E_p)` corresponding under the
chart `s` to a character `χ` of the Hecke algebra of the preimage `U'` of `GL_{r+1}(O_p)`. -/
def divisionSphericalCharacter
    (s : FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p))
    (μp : Measure (PlaceGroupPoints E Gₐ (.inr p))) [μp.IsHaarMeasure] (hreg : μp.Regular)
    (U' : OpenSubgroup (PlaceGroupPoints E Gₐ (.inr p)))
    (hU' : IsCompact (U' : Set (PlaceGroupPoints E Gₐ (.inr p))))
    (hUv : U'.toSubgroup = (Langlands.GeneralLinearGroup.integralSubgroup (Fin (r + 1))
          (p.adicCompletionIntegers E).toSubring).comap
        ((finiteAlgebraPlaceUnitEquiv E A p).trans
          (Units.mapEquiv s.toRingEquiv.toMulEquiv)).toMonoidHom)
    (hvol : μp (U' : Set (PlaceGroupPoints E Gₐ (.inr p))) = 1)
    (χ : Hecke.HeckeAlgebra.Corner μp U' hU' →ₐ[ℂ] ℂ) :
    Unramified.SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ :=
  χ.comp (Hecke.HeckeAlgebra.Corner.pullback (divisionSphericalChart p s) μp
    (Unramified.sphericalHaar (CompletionPadic.padicField p) r) U' hU'
    (Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r)
    (Unramified.sphericalOpenSubgroup_isCompact (CompletionPadic.padicField p) r)
    (measurePreserving_divisionSphericalChart p s μp hreg U' hUv hvol)
    (divisionSphericalChart_mem_iff p s U' hUv))

/-- The action `divisionL2LocalAction hG' p s` of `GL_{r+1}(E_p)` on `L²([G'])` is the action
of `G'(E_p)` composed with the inverse of the chart `divisionSphericalChart p s`. -/
theorem divisionL2LocalAction_eq_comp_symm
    (hG' : IsConnectedReductive Gₐ)
    (s : FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p)) :
    divisionL2LocalAction hG' p s =
      (summandLocalAction hG' p).comp (divisionSphericalChart p s).symm.toMonoidHom := by
  rfl

/-- **Spherical Hecke character of a subspace of `L²([G'])`.** Let `W` be a subspace of
`L²([G'])` containing a nonzero smooth vector fixed by the preimage `U'` of `GL_{r+1}(O_p)`
under the chart `s`, on whose such vectors the Hecke algebra of `U'` acts by the character `χ`.
Then `W` has the spherical Hecke character `divisionSphericalCharacter … χ` for the action
`divisionL2LocalAction hG' p s` of `GL_{r+1}(E_p)`. -/
theorem hasSphericalHeckeCharacterOn_divisionL2LocalAction
    (hG' : IsConnectedReductive Gₐ)
    (s : FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p))
    (μp : Measure (PlaceGroupPoints E Gₐ (.inr p))) [μp.IsHaarMeasure] (hreg : μp.Regular)
    (U' : OpenSubgroup (PlaceGroupPoints E Gₐ (.inr p)))
    (hU' : IsCompact (U' : Set (PlaceGroupPoints E Gₐ (.inr p))))
    (hUv : U'.toSubgroup = (Langlands.GeneralLinearGroup.integralSubgroup (Fin (r + 1))
          (p.adicCompletionIntegers E).toSubring).comap
        ((finiteAlgebraPlaceUnitEquiv E A p).trans
          (Units.mapEquiv s.toRingEquiv.toMulEquiv)).toMonoidHom)
    (hvol : μp (U' : Set (PlaceGroupPoints E Gₐ (.inr p))) = 1)
    (W : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E Gₐ)))
    (χ : Hecke.HeckeAlgebra.Corner μp U' hU' →ₐ[ℂ] ℂ)
    (hex : ∃ x : fixedVectors (smoothPart (summandLocalAction hG' p)) U'.toSubgroup,
      ((x : smoothVectors (summandLocalAction hG' p)) :
        Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E Gₐ)) ∈ W ∧ x ≠ 0)
    (hact : ∀ (h : Hecke.HeckeAlgebra.Corner μp U' hU')
        (x : fixedVectors (smoothPart (summandLocalAction hG' p)) U'.toSubgroup),
      ((x : smoothVectors (summandLocalAction hG' p)) :
        Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E Gₐ)) ∈ W →
      Hecke.cornerAction μp (smoothPart (summandLocalAction hG' p))
        (isSmooth_smoothPart (summandLocalAction hG' p)) U' hU' h x = χ h • x) :
    HasSphericalHeckeCharacterOn (divisionL2LocalAction hG' p s) W
      (divisionSphericalCharacter p s μp hreg U' hU' hUv hvol χ) := by
  rw [divisionL2LocalAction_eq_comp_symm]
  have h := Hecke.cornerCharacterOn_comp_symm (divisionSphericalChart p s) μp
    (Unramified.sphericalHaar (CompletionPadic.padicField p) r)
    (measurePreserving_divisionSphericalChart p s μp hreg U' hUv hvol) U' hU'
    (Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r)
    (Unramified.sphericalOpenSubgroup_isCompact (CompletionPadic.padicField p) r)
    (divisionSphericalChart_mem_iff p s U' hUv) (summandLocalAction hG' p) W χ hex hact
  exact ⟨h.1, h.2⟩

end Langlands.TraceFormula
