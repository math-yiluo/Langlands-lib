import Langlands.TraceFormula.GeometricKernel.CocharacterAtTwo
import Langlands.TraceFormula.GeometricKernel.FlagLevi
import Langlands.TraceFormula.GeometricKernel.FlagOrbital

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme Global AdelicGroupPoints TwistedParabolic Endoscopy.SimultaneousTransfer

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice T}
  (hν : IsGenericCocharacter i ν) {θ : G ≅ G} (b : BasedAction i ν θ)
  (hb : b.Transports) (I : Index b.perm)
local notation "A" => AdelicGroupPoints F G
local notation "J" => roots b.perm I
local notation "P" => parabolic i ν J
local notation "M" => standardLeviPoints i ν J
local notation "N" => standardUnipotentPoints i ν J
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "τ" => adelicPointsIso F θ
local notation "π₀" => principal F G
local notation "L" => levi i ν J

variable (hθ : FixesPair i ν θ) (s : Regular θ)
local notation "φ" => rationalPoints.mapEquiv θ
local notation "C" => twistedCentralizer (τ) (Subtype.val (regularPoint s))

/-- Rational group element underlying the Levi lift of an incident flag. -/
def rationalFlagLift (q : incidentFlags b I s) : rationalPoints G :=
  (mem_rationalSubgroup_iff_principal.mp (flagLift hG hi hν b hb I hθ s q).property).choose

local notation "g" => rationalFlagLift hG hi hν b hb I hθ s

theorem principal_rationalFlagLift (q : incidentFlags b I s) :
    π₀ (g q) = (flagLift hG hi hν b hb I hθ s q).val :=
  (mem_rationalSubgroup_iff_principal.mp (flagLift hG hi hν b hb I hθ s q).property).choose_spec

set_option maxHeartbeats 600000 in
theorem rationalFlagLift_mem (q : incidentFlags b I s) :
    g q * s.val * ((φ) (g q))⁻¹ ∈ M := by
  obtain ⟨m,hm⟩ := (leviEquiv i ν J).surjective
    ⟨_,(flagLift_spec hG hi hν b hb I hθ s q).2⟩
  have he : g q * s.val * ((φ) (g q))⁻¹ = m.val := by
    apply GeometricKernel.principal_injective (F := F) (G := G)
    rw [map_mul,map_mul,map_inv,← adelicPointsIso_principal,principal_rationalFlagLift]
    exact congrArg Subtype.val hm.symm
  rw [he]
  exact m.property

private theorem conjugate_centralizes {H : Type*} [Group H] (f : H →* H) {d t y : H}
    (h : Commute (t * d * (f t)⁻¹) y) (hy : f y = y) :
    (t⁻¹ * y * t)⁻¹ * d * f (t⁻¹ * y * t) = d := by
  rw [map_mul,map_mul,map_inv,hy]
  calc
    _ = t⁻¹ * y⁻¹ * ((t * d * (f t)⁻¹) * y) * f t := by group
    _ = _ := by rw [h.eq]; group

private theorem commute_of_conjugates_eq {H : Type*} [Group H] {t u y : H}
    (h : t⁻¹ * y * t = u⁻¹ * y * u) : Commute (u * t⁻¹) y := by
  change u * t⁻¹ * y = y * (u * t⁻¹)
  calc
    _ = u * (t⁻¹ * y * t) * t⁻¹ := by group
    _ = _ := by rw [h]; group

variable {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
  (hM : standardLevi i ν (TwistedParabolic.roots b.perm I) = Dynamic.centralizer χ)
  (hχ : χ ≫ θ.hom = χ)

include hM hχ in
set_option maxHeartbeats 700000 in
theorem rationalFlagLift_conjugate_mem (q : incidentFlags b I s) :
    π₀ ((g q)⁻¹ * cocharacterAtTwo χ * g q) ∈ C := by
  have h := rationalFlagLift_mem hG hi hν b hb I hθ s q
  rw [standardLeviPoints,hM,mem_dynamicCentralizer_iff_commute_two] at h
  have hy : (φ) (cocharacterAtTwo χ) = cocharacterAtTwo χ := by
    rw [rationalPoints.mapEquiv_apply,rationalPoints.map_apply,cocharacterAtTwo,
      Category.assoc,← Grp.comp_hom_hom,hχ]
  have he := conjugate_centralizes (φ).toMonoidHom h hy
  let v := (g q)⁻¹ * cocharacterAtTwo χ * g q
  change (π₀ v)⁻¹ * π₀ s.val * (τ) (π₀ v) = π₀ s.val
  rw [adelicPointsIso_principal,← map_inv,← map_mul,← map_mul]
  exact congrArg (π₀) he

include hM in
set_option maxHeartbeats 700000 in
theorem rationalFlagLift_conjugate_injective :
    Function.Injective (fun q => (g q)⁻¹ * cocharacterAtTwo χ * g q) := by
  intro q r h
  have hm : g r * (g q)⁻¹ ∈ M := by
    rw [standardLeviPoints,hM,mem_dynamicCentralizer_iff_commute_two]
    exact commute_of_conjugates_eq h
  have hp : π₀ (g r * (g q)⁻¹) ∈ P :=
    levi_le_parabolic i ν J (leviEquiv i ν J ⟨_,hm⟩).property
  rw [map_mul,map_inv,principal_rationalFlagLift,principal_rationalFlagLift] at hp
  apply Subtype.ext
  rw [← (flagLift_spec hG hi hν b hb I hθ s q).1,
    ← (flagLift_spec hG hi hν b hb I hθ s r).1]
  exact (LeftCosetSpace.mk_eq_mk_iff ((P).subgroupOf Γ) _ _).mpr hp

include hG hi hν hb hθ in
set_option maxHeartbeats 700000 in
/-- Only finitely many rational flags of a fixed type are incident to a regular point. -/
theorem finite_incidentFlags : (incidentFlags b I s).Finite := by
  obtain ⟨χ,-,hM,-,hχ⟩ := b.exists_fixed_dynamic_of_index hG hi hν I
  apply Set.finite_coe_iff.mp
  apply (Set.finite_range_iff (rationalFlagLift_conjugate_injective hG hi hν b hb I hθ s hM)).mp
  apply finite_range_conjugate_cocharacterAtTwo χ (g)
  intro q r
  have h := rationalFlagLift_conjugate_mem hG hi hν b hb I hθ s hM hχ
  apply GeometricKernel.principal_injective (F := F) (G := G)
  rw [map_mul,map_mul (π₀) (_⁻¹ * _ * g r) (_⁻¹ * _ * g q)]
  exact congrArg Subtype.val (regularCentralizer_comm s ⟨_,h q⟩ ⟨_,h r⟩)

end Langlands.TraceFormula.GeometricKernel.Adelic
