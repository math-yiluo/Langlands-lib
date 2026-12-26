import Langlands.Stabilization.TwistedElliptic.CentralizerCharacters
import Langlands.Stabilization.TwistedElliptic.RationalExpansion
import Langlands.Global.EisensteinConstantTerm.Height

/-! # Detection of invariant characters by the elliptic centralizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic AdelicGroupPoints Centralizer

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} (θ : G ≅ G)

/-- Project the split space onto its fixed subspace along the image of
the difference, using its inverse on the moving quotient. -/
def splitProjection (hr : SplitRegular θ) : Module.End ℝ (RealCharacterDual F G) :=
  LinearMap.id - ((fixedSpace θ).liftQ (splitDifference θ) le_rfl).comp
    (hr.unit.inv.comp (fixedSpace θ).mkQ)

theorem splitProjection_mem (hr : SplitRegular θ) (ℓ : RealCharacterDual F G) :
    splitProjection θ hr ℓ ∈ fixedSpace θ := by
  let q := (fixedSpace θ).mkQ
  let a := (fixedSpace θ).liftQ (splitDifference θ) le_rfl
  have hq (x) : q (a x) = quotientDifference θ x := by
    obtain ⟨y, rfl⟩ := (fixedSpace θ).mkQ_surjective x
    rfl
  have hu := LinearMap.congr_fun hr.unit.mul_inv (q ℓ)
  change quotientDifference θ (hr.unit.inv (q ℓ)) = q ℓ at hu
  rw [← Submodule.Quotient.mk_eq_zero]
  change q (ℓ - a (hr.unit.inv (q ℓ))) = 0
  rw [map_sub, hq, hu, sub_self]

theorem splitProjection_fixed (hr : SplitRegular θ) {ℓ : RealCharacterDual F G}
    (hℓ : ℓ ∈ fixedSpace θ) : splitProjection θ hr ℓ = ℓ := by
  have hz : (fixedSpace θ).mkQ ℓ = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hℓ
  rw [splitProjection, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, hz, map_zero, map_zero, sub_zero]

/-- A fixed character annihilates the correction term. -/
theorem splitProjection_eval (hr : SplitRegular θ) (ℓ : RealCharacterDual F G)
    (χ : LinearMap.ker ((twistOnCharacters θ).toLinearMap - 1)) :
    splitProjection θ hr ℓ χ.val = ℓ χ.val := by
  have hχ : characterRestrict θ.hom χ.val = χ.val :=
    sub_eq_zero.mp (show twistOnCharacters θ χ.val - χ.val = 0 from χ.property)
  let a := (fixedSpace θ).liftQ (splitDifference θ) le_rfl
  have hz (x) : a x χ.val = 0 := by
    obtain ⟨y, rfl⟩ := (fixedSpace θ).mkQ_surjective x
    change y (characterRestrict θ.hom χ.val) - y χ.val = 0
    rw [hχ, sub_self]
  change ℓ χ.val - a _ χ.val = ℓ χ.val
  rw [hz, sub_zero]

variable [NumberField F] {θ} {hG : IsConnectedReductive G}

/-- A character trivial on the centralizer vanishes logarithmically on
the twisted split centre, by compatibility of the split Haar measures. -/
theorem CompatibleSplitHaar.log_zero (M : EllipticMeasures hG θ)
    {I : GroupScheme (Spec (CommRingCat.of F))} {ν : SplitMeasure I}
    {j : I ⟶ G} (hc : CompatibleSplitHaar θ j M.dz ν)
    {χ : rationalCharacters G} (hχ : characterRestrict j χ = 0)
    (z : positiveTwistedCentre θ) : characterLog F G z.val χ = 0 := by
  let _ := hG.isAffineHom
  let _ := hG.smooth
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let _ := M.split.1
  let S := {g : AdelicGroupPoints F G | characterLog F G g χ ≠ 0}
  have ho : IsOpen S := isOpen_ne_fun (continuous_characterLog_eval F G χ) continuous_const
  let f := fun z : positiveTwistedCentre θ => z.val
  let g := fun a : positiveCentre I => AdelicGroupPoints.map F I G j a.val
  have hg : Measurable g :=
    ((AdelicGroupPoints.map F I G j).continuous.comp continuous_subtype_val).measurable
  have he : g ⁻¹' S = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    apply hx
    change characterLog F G (AdelicGroupPoints.map F I G j x.val) χ = 0
    rw [characterLog_map]
    change characterLog F I x.val (characterRestrict j χ) = 0
    rw [hχ]
    exact (show rationalCharacters I →+ ℝ from characterLog F I x.val).map_zero
  by_contra hz
  have hp : 0 < M.dz (f ⁻¹' S) := (ho.preimage continuous_subtype_val).measure_pos M.dz ⟨z, hz⟩
  have hm : M.dz.map f = ν.map g := hc.symm
  rw [← Measure.map_apply measurable_subtype_coe ho.measurableSet, hm,
    Measure.map_apply hg ho.measurableSet, he, measure_empty] at hp
  exact lt_irrefl _ hp

/-- Restriction of invariant characters to an elliptic stable centralizer
is injective. This only uses split regularity and the split measure and
logarithm statements. -/
theorem Centralizer.invariant_restriction_injective
    (hs : SplitCentreStatement.{u}) (hm : SplitMeasureStatement.{u})
    (M : EllipticMeasures hG θ) (hr : SplitRegular θ) (p : EllipticPoint hG θ) :
    Function.Injective ((restrictCoinvariants hG θ p.val).comp
      (invariantProjection (twistOnCharacters θ))) := by
  let _ := hG.isAffineHom
  let _ := hG.smooth
  let _ := hG.connectedSpace
  let _ := (rationalCharacters_free_finite G).1
  obtain ⟨ν, hν⟩ := ((hm hG θ).2.1 p.val p.property.1).exists
  have hc := M.split.2 p.val p.property ν hν
  apply (AddMonoidHom.ker_eq_bot_iff _).mp
  apply eq_bot_iff.mpr
  intro χ hχ
  have hx : characterRestrict (stableι hG θ p.val) χ.val = 0 := hχ
  have hall (ℓ : RealCharacterDual F G) : ℓ χ.val = 0 := by
    rw [← splitProjection_eval θ hr ℓ χ]
    have h := splitProjection_mem θ hr ℓ
    obtain ⟨z, hz⟩ := (show splitProjection θ hr ℓ ∈ Set.range
      (fun a : positiveTwistedCentre θ => characterLog F G a.val) by
        rw [(hs hG θ).2.2.1]; exact h)
    rw [← hz]
    exact CompatibleSplitHaar.log_zero M hc hx z
  change χ = 0
  apply Subtype.ext
  apply (Module.Free.chooseBasis ℤ (rationalCharacters G)).eval_injective
  apply LinearMap.ext
  intro ψ
  have he := hall (Int.castAddHom ℝ |>.comp ψ.toAddMonoidHom)
  change (ψ χ.val : ℝ) = 0 at he
  change ψ χ.val = ψ 0
  rw [map_zero]
  exact_mod_cast he

end Langlands.Stabilization.TwistedElliptic
