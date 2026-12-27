import Langlands.TraceFormula.TwistedDiscrete.RadialHeightExponents
import Langlands.Global.AdelicSquareIntegrableHeightExpansion
import Langlands.Global.AdelicStandardPositiveLog

/-! # Inducing sections obtained by fixing the Iwasawa height -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)}
local notation "P" => fam.P J
local notation "A" => AdelicGroupPoints F G
local notation "H" => RealCharacterDual F P
local notation "ρ" => halfModulusParameter F P
local notation "π" => AdelicGroupPoints.map F P G (fam.p J)

private def shift (b : H) : fam.positiveSplitComponent J :=
  (fam.standardPositiveLog J).2.choose.symm (Multiplicative.ofAdd b)

private theorem log_shift (b : H) : characterLog F P (shift fam J b).val = b := by
  rw [← (fam.standardPositiveLog J).2.choose_spec, shift, MulEquiv.apply_symm_apply]
  rfl

private theorem shift_eq {b : H} {x : AdelicGroupPoints F P} (hx : x ∈ fam.positiveSplitComponent J)
    (hl : characterLog F P x = b) : (shift fam J b).val = x := by
  suffices shift fam J b = ⟨x, hx⟩ from congrArg Subtype.val this
  apply (fam.standardPositiveLog J).2.choose.injective
  apply Multiplicative.toAdd.injective
  rw [(fam.standardPositiveLog J).2.choose_spec, (fam.standardPositiveLog J).2.choose_spec, log_shift]
  exact hl.symm

variable [IsClosedImmersion (fam.p J).hom.hom.left] (hK : IsIwasawaCompact (fam.p J) K)

/-- Translate each argument to the prescribed height by the normalized split action. -/
def heightSection (ψ : A → ℂ) (b : H) (g : A) : ℂ :=
  fam.normalizedAction J (shift fam J (b - hK.height g)).val ψ g

omit [IsClosedImmersion (fam.p J).hom.hom.left] in
theorem heightSection_eq (ψ : A → ℂ) (b : H) (g : A) {x : AdelicGroupPoints F P}
    (hx : x ∈ fam.positiveSplitComponent J) (hl : characterLog F P x + hK.height g = b) :
    heightSection fam J hK ψ b g = fam.normalizedAction J x ψ g := by
  rw [heightSection, shift_eq fam J hx (eq_sub_iff_add_eq.mpr hl)]

omit [IsClosedImmersion (fam.p J).hom.hom.left] in
@[simp] theorem heightSection_height (ψ : A → ℂ) (g : A) :
    heightSection fam J hK ψ (hK.height g) g = ψ g := by
  rw [heightSection_eq fam J hK ψ _ _ (Subgroup.one_mem _) (by simp),
    StandardParabolicFamily.normalizedAction, parameterPower]
  simp

/-- A right period in the Iwasawa compact is a period of every height section. -/
theorem heightSection_right {ψ : A → ℂ} {k : A} (hk : k ∈ K) (hp : ∀ g, ψ (g * k) = ψ g)
    (b : H) (g : A) : heightSection fam J hK ψ b (g * k) = heightSection fam J hK ψ b g := by
  simp only [heightSection, hK.height_mul_right g hk, StandardParabolicFamily.normalizedAction,
    ← mul_assoc, hp]

omit [IsClosedImmersion (fam.p J).hom.hom.left] in
/-- The sections form a split height line in any submodule containing their values. -/
theorem heightSection_line {V : Submodule ℂ (A → ℂ)} {ψ : A → ℂ} (b v : H)
    (h : ∀ t : ℝ, heightSection fam J hK ψ (b + t • v) ∈ V) :
    IsSplitHeightLine fam J ψ v (fun t => ⟨_, h t⟩) := by
  intro g
  refine ⟨b - hK.height g, fun t => ⟨_, (shift fam J (b + t • v - hK.height g)).property,
    ?_, rfl⟩⟩
  rw [log_shift]
  abel

omit [IsClosedImmersion (fam.p J).hom.hom.left] in
private theorem fixed_of_equivariant {φ : A → ℂ}
    (h : IsSplitComponentEquivariant (fam.p J) (fam.l J) φ) (x : fam.positiveSplitComponent J)
    (g : A) : fam.normalizedAction J x.val φ g = φ g := by
  obtain ⟨a, ha, hax⟩ := x.property
  let m := AdelicGroupPoints.map F (fam.A J).toGrp (fam.M J) (fam.a J) a
  have hm : m ∈ RestrictionSplitCentre.canonicalSubgroup F (fam.M J) := by
    rw [← RestrictionSplitCentre.imageSubgroup_eq_canonicalSubgroup (fam.isCompatible J).splitComponent]
    exact ⟨a, ha, rfl⟩
  have he : AdelicGroupPoints.map F (fam.M J) P (fam.l J) m = x.val := by
    unfold m
    rw [← map_comp_apply_of_hom]
    exact hax
  have hh := h m hm g
  rw [he] at hh
  rw [StandardParabolicFamily.normalizedAction, hh, ← mul_assoc,
    ← InducedInnerProductIntegrable.parameterPower_add, neg_add_cancel,
    InducedInnerProductIntegrable.parameterPower_zero, one_mul]

/-- Fixing the height in a finite height expansion gives an actual square-integrable
inducing form. No regularity assumption on the scalar coefficients is required. -/
theorem heightSection_mem {N d : ℕ} {rho : MatrixRepresentation G (Fin N)}
    {hs : SmoothOfRelativeDimension d G.X.hom} {hc : AdelicDifferentialCommutator F G hs}
    {ψ : A → ℂ} (hψ : fam.HasSquareIntegrableHeightExpansion rho hs hc J hK ψ) (b : H) :
    heightSection fam J hK ψ b ∈
      squareIntegrableInducedForms (fam.p J) (fam.l J) hK.isCompact rho hs hc (fam.iU J) := by
  obtain ⟨n, w, c, hw, he⟩ := hψ
  let W := squareIntegrableInducedForms (fam.p J) (fam.l J) hK.isCompact rho hs hc (fam.iU J)
  have h : heightSection fam J hK ψ b = ∑ j, c j b • w j := by
    funext g
    let x := shift fam J (b - hK.height g)
    have hx : hK.height (π x.val * g) = b := by
      rw [hK.height_map_mul, show x = shift fam J _ from rfl, log_shift, sub_add_cancel]
    change parameterPower F P (-ρ) x.val * ψ (π x.val * g) = _
    rw [he, hx, Finset.mul_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
    exact congrArg (c j b * ·) (fixed_of_equivariant fam J (hw j).2.1 x g)
  rw [h]
  exact W.sum_mem fun j _ => W.smul_mem _ (hw j)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
