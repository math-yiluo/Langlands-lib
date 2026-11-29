import Langlands.TraceFormula.DivisionRationalSeparation
import Langlands.TraceFormula.DivisionScalarCharacter

/-! # Periodization over rational division units modulo scalars -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Set Filter Topology
open scoped CategoryTheory.MonObj Pointwise BigOperators
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre

namespace Langlands.TraceFormula

variable (K A : Type) [Field K] [NumberField K] [DivisionRing A] [Algebra K A]
  [FiniteDimensional K A] [Algebra.IsCentral K A]

local notation "Gₐ" => FiniteAlgebraUnits.groupScheme (Module.finBasis K A)
local notation "G𝔸" => AdelicGroupPoints K Gₐ
local notation "Gᴋ" => RationalGroupPoints K Gₐ
local notation "R𝔸" => CommAlgCat.of K (Adeles K)
local notation "Z" => algebraUnitsScalar K A R𝔸
local notation "Zᴋ" => MonoidHom.range (algebraUnitsScalar K A (CommAlgCat.of K K))
local notation "Index" => LeftCosetSpace Zᴋ

set_option maxHeartbeats 2400000

/-- Sum a scalar-equivariant adelic function over the rational classes modulo scalars. -/
def divisionScalarPeriodization (f : G𝔸 → ℂ) (g : G𝔸) : ℂ :=
  ∑' q : Index, f (rational K Gₐ q.out * g)

private theorem finite_periodization_terms {f : G𝔸 → ℂ} {C N : Set G𝔸}
    (hC : IsCompact C) (hN : IsCompact N) (hf : Function.support f ⊆ C * (Z).range) :
    ∃ E : Finset Index, ∀ q ∉ E, ∀ g ∈ N, f (rational K Gₐ q.out * g) = 0 := by
  classical
  let E : Set Index := {q | rational K Gₐ q.out ∈ (C * N⁻¹) * (Z).range}
  have hE : E.Finite := finite_rationalScalarCosets_of_compact_mul K A (hC.mul hN.inv)
  refine ⟨hE.toFinset, fun q hq g hg => ?_⟩
  by_contra hfne
  apply hq
  apply hE.mem_toFinset.mpr
  obtain ⟨c, hc, _, ⟨t, rfl⟩, he⟩ := Set.mem_mul.mp (hf hfne)
  refine ⟨c * g⁻¹, Set.mul_mem_mul hc (by simpa using hg), Z t, ⟨t, rfl⟩, ?_⟩
  calc
    (c * g⁻¹) * Z t = (c * Z t) * g⁻¹ := by
      rw [mul_assoc, ← (algebraUnitsScalar_commute K A R𝔸 t g⁻¹).eq, ← mul_assoc]
    _ = _ := by rw [he, mul_assoc, mul_inv_cancel, mul_one]

theorem summable_divisionScalarPeriodization {f : G𝔸 → ℂ} {C : Set G𝔸}
    (hC : IsCompact C) (hf : Function.support f ⊆ C * (Z).range) (g : G𝔸) :
    Summable (fun q : Index => f (rational K Gₐ q.out * g)) := by
  obtain ⟨E, hE⟩ := finite_periodization_terms K A hC (isCompact_singleton (x := g)) hf
  exact summable_of_ne_finset_zero (fun q hq => hE q hq _ (mem_singleton g))

theorem continuous_divisionScalarPeriodization {f : G𝔸 → ℂ} (hf : Continuous f)
    {C : Set G𝔸} (hC : IsCompact C) (hfc : Function.support f ⊆ C * (Z).range) :
    Continuous (divisionScalarPeriodization K A f) := by
  classical
  rw [continuous_iff_continuousAt]
  intro g
  obtain ⟨N, hNc, hNg⟩ := exists_compact_mem_nhds g
  obtain ⟨E, hE⟩ := finite_periodization_terms K A hC hNc hfc
  have hcont : Continuous (fun x => ∑ q ∈ E, f (rational K Gₐ q.out * x)) :=
    continuous_finsetSum _ (fun q _ => hf.comp (continuous_const.mul continuous_id))
  refine hcont.continuousAt.congr ?_
  filter_upwards [hNg] with x hx
  exact (tsum_eq_sum (fun q hq => hE q hq x hx)).symm

omit [Algebra.IsCentral K A] in
theorem divisionScalarPeriodization_mul_scalar (ω : HeckeCharacter K) (f : G𝔸 → ℂ)
    (hf : ∀ g t, f (g * Z t) = (ω.onIdeles t : ℂ) * f g) (g : G𝔸) (t : Ideles K) :
    divisionScalarPeriodization K A f (g * Z t) =
      (ω.onIdeles t : ℂ) * divisionScalarPeriodization K A f g := by
  simp only [divisionScalarPeriodization, ← mul_assoc, hf, tsum_mul_left]

omit [Algebra.IsCentral K A] in
private theorem divisionScalarPeriodization_rational (ω : HeckeCharacter K) (f : G𝔸 → ℂ)
    (hf : ∀ g t, f (g * Z t) = (ω.onIdeles t : ℂ) * f g) (r : Gᴋ) (g : G𝔸) :
    divisionScalarPeriodization K A f (rational K Gₐ r * g) =
      divisionScalarPeriodization K A f g := by
  let e : Index ≃ Index :=
    ⟨LeftCosetSpace.rightTranslate Zᴋ r, LeftCosetSpace.rightTranslate Zᴋ r⁻¹,
      fun q => by rw [LeftCosetSpace.rightTranslate_mul, mul_inv_cancel,
        LeftCosetSpace.rightTranslate_one],
      fun q => by rw [LeftCosetSpace.rightTranslate_mul, inv_mul_cancel,
        LeftCosetSpace.rightTranslate_one]⟩
  have he (q : Index) : LeftCosetSpace.mk Zᴋ (q.out * r) = LeftCosetSpace.mk Zᴋ (e q).out :=
    (show LeftCosetSpace.mk Zᴋ (q.out * r) = e (LeftCosetSpace.mk Zᴋ q.out) from rfl).trans
      ((congrArg e (Quotient.out_eq q)).trans (Quotient.out_eq (e q)).symm)
  have hs (q : Index) : f (rational K Gₐ q.out * (rational K Gₐ r * g)) =
      f (rational K Gₐ (e q).out * g) := by
    obtain ⟨t, ht⟩ := (LeftCosetSpace.mk_eq_mk_iff Zᴋ (q.out * r) (e q).out).mp (he q)
    have h := congrArg (rational K Gₐ) ht
    rw [rational_algebraUnitsScalar, map_mul, map_inv, map_mul] at h
    have h' := eq_mul_inv_iff_mul_eq.mp h
    have harg : rational K Gₐ (e q).out * g =
        (rational K Gₐ q.out * (rational K Gₐ r * g)) * Z (diagonalUnits K t) := by
      rw [← h']
      calc
        _ = Z (diagonalUnits K t) * (rational K Gₐ q.out * (rational K Gₐ r * g)) := by
          simp only [mul_assoc]
        _ = _ := (algebraUnitsScalar_commute K A R𝔸 _ _).eq
    rw [harg, hf, HeckeCharacter.onIdeles_diagonalUnits, Units.val_one, one_mul]
  unfold divisionScalarPeriodization
  calc
    _ = ∑' q : Index, f (rational K Gₐ (e q).out * g) := tsum_congr hs
    _ = _ := e.tsum_eq (fun q : Index => f (rational K Gₐ q.out * g))

omit [Algebra.IsCentral K A] in
theorem divisionScalarPeriodization_one (ω : HeckeCharacter K) (f : G𝔸 → ℂ)
    (hf : ∀ g t, f (g * Z t) = (ω.onIdeles t : ℂ) * f g)
    (hcut : ∀ q : Gᴋ, f (rational K Gₐ q) ≠ 0 →
      ∃ t : Kˣ, q = algebraUnitsScalar K A (CommAlgCat.of K K) t) :
    divisionScalarPeriodization K A f 1 = f 1 := by
  let e : Index := LeftCosetSpace.mk Zᴋ 1
  have hs (q : Index) (hq : q ≠ e) : f (rational K Gₐ q.out * 1) = 0 := by
    by_contra h
    obtain ⟨t, ht⟩ := hcut q.out (by simpa only [mul_one] using h)
    have hm : q.out * 1⁻¹ ∈ Zᴋ := by rw [inv_one, mul_one, ht]; exact ⟨t, rfl⟩
    exact hq ((Quotient.out_eq q).symm.trans
      ((LeftCosetSpace.mk_eq_mk_iff Zᴋ 1 q.out).mpr hm).symm)
  have he : e.out * 1⁻¹ ∈ Zᴋ :=
    (LeftCosetSpace.mk_eq_mk_iff Zᴋ 1 e.out).mp (Quotient.out_eq e).symm
  rw [inv_one, mul_one] at he
  obtain ⟨t, ht⟩ := he
  unfold divisionScalarPeriodization
  rw [tsum_eq_single e hs, mul_one, ← ht, rational_algebraUnitsScalar, ← one_mul (Z _), hf,
    HeckeCharacter.onIdeles_diagonalUnits, Units.val_one, one_mul]

local notation "Γ" => canonicalRationalSubgroup K Gₐ
local notation "X" => CanonicalQuotient K Gₐ

private theorem divisionScalarPeriodization_leftInvariant (ω : HeckeCharacter K)
    (hω : ω.HasFiniteOrder) (f : G𝔸 → ℂ)
    (hf : ∀ g t, f (g * Z t) = (ω.onIdeles t : ℂ) * f g) (a : Γ) (g : G𝔸) :
    divisionScalarPeriodization K A f (a.val * g) = divisionScalarPeriodization K A f g := by
  have hn : (canonicalSubgroup K Gₐ).Normal :=
    Subgroup.normal_of_le_center ((canonicalSubgroup_le_scalar K A).trans
      (le_of_eq (algebraUnitsScalar_range K A R𝔸)))
  have ha := a.property
  change a.val ∈ canonicalSubgroup K Gₐ ⊔ AdelicGroupPoints.rationalSubgroup K Gₐ at ha
  rw [Subgroup.mem_sup_of_normal_left] at ha
  obtain ⟨z, hz, _, ⟨q, rfl⟩, hza⟩ := ha
  obtain ⟨t, ht⟩ := canonicalSubgroup_le_scalar K A hz
  have ht' : Z t ∈ canonicalSubgroup K Gₐ := ht ▸ hz
  rw [← hza, ← ht, mul_assoc, (algebraUnitsScalar_commute K A R𝔸 t _).eq,
    divisionScalarPeriodization_mul_scalar K A ω f hf,
    onIdeles_eq_one_of_mem_canonicalSubgroup K A ω hω ht', Units.val_one, one_mul]
  exact divisionScalarPeriodization_rational K A ω f hf q g

/-- Descend the periodization to the quotient by the principal points and
the positive real split centre. -/
def divisionQuotientPeriodization (ω : HeckeCharacter K) (hω : ω.HasFiniteOrder)
    (f : G𝔸 → ℂ) (hf : ∀ g t, f (g * Z t) = (ω.onIdeles t : ℂ) * f g) : X → ℂ :=
  Langlands.QuotientIntegration.descend Γ (divisionScalarPeriodization K A f)
    (divisionScalarPeriodization_leftInvariant K A ω hω f hf)

@[simp] theorem divisionQuotientPeriodization_mk (ω : HeckeCharacter K) (hω : ω.HasFiniteOrder)
    (f : G𝔸 → ℂ) (hf : ∀ g t, f (g * Z t) = (ω.onIdeles t : ℂ) * f g) (g : G𝔸) :
    divisionQuotientPeriodization K A ω hω f hf (LeftCosetSpace.mk Γ g) =
      divisionScalarPeriodization K A f g := rfl

theorem continuous_divisionQuotientPeriodization (ω : HeckeCharacter K) (hω : ω.HasFiniteOrder)
    {f : G𝔸 → ℂ} (hf : ∀ g t, f (g * Z t) = (ω.onIdeles t : ℂ) * f g)
    (hcont : Continuous f) {C : Set G𝔸} (hC : IsCompact C)
    (hfc : Function.support f ⊆ C * (Z).range) :
    Continuous (divisionQuotientPeriodization K A ω hω f hf) :=
  (continuous_divisionScalarPeriodization K A hcont hC hfc).quotient_lift _

end Langlands.TraceFormula
