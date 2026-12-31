import Langlands.TraceFormula.GeometricKernel.FlagLinear
import Langlands.TraceFormula.GeometricKernel.FixedDiagonal

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic TwistedParabolic.OrbitCones GeometricKernel GeometricKernel.Adelic
  RestrictionSplitCentre Endoscopy.SimultaneousTransfer QuotientIntegration BaseChange
  ArthurParabolicSpaces

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)
  (hθ : FixesPair D.i D.ν θ) (hb : b.Transports) (s : Regular θ)
  (m : RegularModel θ s.val) (S : TorusSection (identityComponent m.Z))

attribute [local instance] Data.mono

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "C" => twistedCentralizer (normOneTwist θ) (normOnePoint (regularPoint s))
local notation "j₀" => regularCentralizerInclusion s
local notation "λ₀" => flagHeight D.reductive D.maximal D.generic D.reflections b D.iwasawa
  D.restriction hb hθ s
local notation "L₀" => project D.reductive D.maximal D.reflections b.perm
local notation "t₀" => fun I q => Subtype.val (flagLift D.reductive D.maximal D.generic b hb I hθ s q)
variable (I : Index b.perm) (q : incidentFlags b I s)
local notation "fam₀" => StandardParabolicFamily.ofMaximalSplitTorus D.reductive D.i D.maximal
  D.ν D.generic
local notation "j₁" => connectedIndex b
local notation "a₀" => fixedShift D b I
local notation "Y" => Relative b.perm I
local notation "τ" => adelicPointsIso F θ
local notation "d₀" => Subtype.val (regularPoint s)

theorem fixedShift_mem_normOne (y : Y) : a₀ y ∈ H :=
  (((fam₀).relativeSplitCoordinatesEquiv (j₁ I)).symm (D.splitSection b I y)).property

private theorem mem_twisted_of_commute {U : Type*} [Group U] (f : U ≃* U) {t d z : U}
    (hc : Commute (t * d * (f t)⁻¹) z) (hf : f z = z) :
    (t⁻¹ * z * t)⁻¹ * d * f (t⁻¹ * z * t) = d := by
  rw [map_mul,map_mul,map_inv,hf]
  calc
    _ = t⁻¹ * z⁻¹ * ((t * d * (f t)⁻¹) * z) * f t := by group
    _ = _ := by rw [hc.eq]; group

set_option maxHeartbeats 1100000 in
/-- Transport of the positive relative translation to the norm-one twisted
centralizer along a rational flag with Levi representative. -/
def flagShift (y : Y) : C := by
  let t := flagLift D.reductive D.maximal D.generic b hb I hθ s q
  have ht := rationalSubgroup_le_normOneSubgroup F G t.property
  let x : H := ⟨t.val⁻¹ * a₀ y * t.val,
    mul_mem (mul_mem (inv_mem ht) (D.fixedShift_mem_normOne b I y)) ht⟩
  refine ⟨x,(mem_normOneCentralizer θ (regularPoint s) x).mpr ?_⟩
  have hm : t.val * (d₀) * ((τ) t.val)⁻¹ ∈ levi D.i D.ν (roots b.perm I) :=
    (flagLift_spec D.reductive D.maximal D.generic b hb I hθ s q).2
  have hc := D.commute_levi_splitPoint b I (D.fixedShiftPoint b I y) ⟨_,hm⟩
  rw [D.map_fixedShiftPoint] at hc
  exact mem_twisted_of_commute (τ).toMulEquiv (t := t.val) (d := d₀) (z := a₀ y) hc (D.fixedShift_fixed b I y)

local notation "c₀" => flagShift D b hθ hb s I q

theorem flagShift_val (y : Y) :
    (c₀ y).val.val = (t₀ I q)⁻¹ * a₀ y * t₀ I q := rfl

theorem flagShift_add (y z : Y) : c₀ (y + z) = c₀ y * c₀ z := by
  apply Subtype.ext
  apply Subtype.ext
  simp only [Subgroup.coe_mul,flagShift_val,D.fixedShift_add]
  group

set_option maxHeartbeats 1100000 in
theorem flagHeight_shift (y : Y) : λ₀ I q (j₀ (c₀ y)) = y := by
  have hf := flagHeight_translate D.reductive D.maximal D.generic D.reflections b
    D.iwasawa D.restriction hb hθ s I q (j₀ (c₀ y)) 1 0
  have he : t₀ I q * ((j₀ (c₀ y)).val * 1) = a₀ y * (t₀ I q * 1) := by
    change t₀ I q * ((c₀ y).val.val * 1) = _
    rw [D.flagShift_val]
    group
  have hy : L₀ I (D.fixedLift b I y).val = y := (D.fixedLift b I).symm_apply_apply y
  rw [he,D.height_fixedShift_mul,sub_zero,sub_zero,map_add,hy] at hf
  exact (add_right_cancel hf).symm

set_option maxHeartbeats 900000 in
theorem flagLinear_log_shift (y : Y) :
    D.flagLinear b hθ hb s m S I q (centralizerLog s m (c₀ y)) = y := by
  rw [D.flagLinear_log,D.flagHeight_shift]

/-- Every incident flag gives a surjection onto the orbit weights outside
its Levi type. -/
theorem flagLinear_surjective : Function.Surjective (D.flagLinear b hθ hb s m S I q) :=
  fun y => ⟨_,D.flagLinear_log_shift b hθ hb s m S I q y⟩

end Langlands.TraceFormula.Ordinary.Truncation.Data
