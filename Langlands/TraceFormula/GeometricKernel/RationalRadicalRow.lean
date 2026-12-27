import Langlands.TraceFormula.GeometricKernel.RadicalPeriodization
import Langlands.TraceFormula.GeometricKernel.RegularClass

/-! # Rational rows of the twisted diagonal averaged over the radical -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme Global AdelicGroupPoints TwistedParabolic Endoscopy.SimultaneousTransfer

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} {θ : G ≅ G} (b : BasedAction i ν θ) (I : Index b.perm)

section Lattice

variable (i ν) (J : Set (characterLattice T))

private def toLattice (n : standardUnipotentPoints i ν J) : lattice i ν J :=
  let q : AdelicSubgroupPoints.rationalPoints F G (radical i ν J) :=
    ⟨basePointEquiv n.val, by
      unfold AdelicSubgroupPoints.rationalPoints
      rw [radical_eq]
      exact (standardUnipotent i ν J).comp_mem _ n.property⟩
  ⟨AdelicSubgroupPoints.rational F G (radical i ν J) q, q, rfl⟩

/-- Rational radical sections identified with the actual lattice. -/
def latticeEquiv : standardUnipotentPoints i ν J ≃ lattice i ν J :=
  Equiv.ofBijective (toLattice i ν J) (by
    constructor
    · intro n n' h
      apply Subtype.ext
      apply GeometricKernel.principal_injective (F := F) (G := G)
      exact congrArg (fun x : lattice i ν J => x.val.val) h
    · intro r
      obtain ⟨q,hq,hr⟩ := (mem_lattice_iff i ν J _).mp r.property
      rw [radical_eq] at hq
      have h : basePointEquiv.symm q ∈ standardUnipotentPoints i ν J :=
        (standardUnipotent i ν J).comp_mem _ hq
      refine ⟨⟨_, h⟩, Subtype.ext (Subtype.ext ?_)⟩
      change rational F G (basePointEquiv (basePointEquiv.symm q)) = r.val.val
      rwa [MulEquiv.apply_symm_apply])

theorem latticeEquiv_val (n : standardUnipotentPoints i ν J) :
    (latticeEquiv i ν J n).val.val = principal F G n.val := rfl

end Lattice

local notation "J" => roots b.perm I
local notation "N" => standardUnipotentPoints i ν J
local notation "U" => unipotent i ν J
local notation "Λ" => lattice i ν J
local notation "τ" => adelicPointsIso F θ

/-- A summand at the rational point `n * m` in the row of the twisted diagonal. -/
def radicalSummand (m : rationalPoints G) (f : AdelicGroupPoints F G → ℂ)
    (x : U) (n : N) : ℂ :=
  f (x.val⁻¹ * principal F G (n.val * m) * τ x.val)

/-- The rational sum over the left radical translate of the Levi element. -/
def rationalRadicalRow (m : rationalPoints G) (f : AdelicGroupPoints F G → ℂ)
    (q : LeftCosetSpace Λ) : ℂ :=
  ∑' n, radicalSummand b I m f q.out n

variable [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  {m s : rationalPoints G} (hm : m ∈ standardLeviPoints i ν (roots b.perm I))
  (hs : IsSemisimplePart θ m s) (hC : radicalCentralizer b I s = ⊥)

omit [IsAffine G.X.left] in
include hG hi hν hm hs in
/-- Strong regularity of the quasi-semisimple part forces the radical
centralizer to be trivial. -/
theorem radicalCentralizer_eq_bot (hreg : RegularModel θ s) : radicalCentralizer b I s = ⊥ := by
  apply le_antisymm _ bot_le
  intro n hn
  have hn' := (isSemisimplePart_mul_iff b I hG hi hν hm hs n).mpr hn
  have he := (eq_of_regular_semisimplePart hG hreg hn').trans
    (eq_of_regular_semisimplePart hG hreg hs).symm
  exact Subgroup.mem_bot.mpr (Subtype.ext (mul_right_cancel (he.trans (one_mul m).symm)))

omit [IsAffine G.X.left] in
include hG hi hν hm hs hC in
theorem bijective_radicalAction :
    Function.Bijective (fun x : N => radicalAction b I hG hi hν hm x 1) := by
  refine ⟨?_, surjective_radicalAction b I hG hi hν hm hs hC⟩
  intro x y h
  have hx := radicalAction_fibre b I hG hi hν hm hs x 1
  have hy := radicalAction_fibre b I hG hi hν hm hs y 1
  change IsSemisimplePart θ ((radicalAction b I hG hi hν hm x 1).val * m) _ at hx
  change radicalAction b I hG hi hν hm x 1 = radicalAction b I hG hi hν hm y 1 at h
  rw [h] at hx
  have he := ((jordan F G hG θ).1 _).unique hx hy
  have hc : y * x⁻¹ ∈ radicalCentralizer b I s := by
    change y.val * x.val⁻¹ ∈ twistedCentralizer (rationalPoints.mapEquiv θ) s
    rw [mem_twistedCentralizer, map_mul, map_inv, mul_inv_rev, inv_inv]
    simp only [mul_assoc] at he ⊢
    rw [← mul_assoc s,
      ← mul_assoc y.val⁻¹, ← he]
    group
  rw [hC, Subgroup.mem_bot, mul_inv_eq_one] at hc
  exact hc.symm

local notation "a" => principal F G m

omit [LocallyOfFiniteType G.X.hom] in
include hG hi hν hm in
theorem radicalSummand_action (f : AdelicGroupPoints F G → ℂ) (x : U) (n : N) :
    radicalSummand b I m f x (radicalAction b I hG hi hν hm n 1) =
      f (((latticeEquiv i ν J n).val * x).val⁻¹ * a * τ ((latticeEquiv i ν J n).val * x).val) := by
  unfold radicalSummand
  rw [radicalAction_mul, Subgroup.coe_one, one_mul, Subgroup.coe_mul, latticeEquiv_val,
    map_mul, map_mul, map_inv, map_mul, adelicPointsIso_principal]
  simp only [mul_inv_rev, mul_assoc]

include hG hi hν hm hs hC in
theorem conjugationRow_mk (f : AdelicGroupPoints F G → ℂ) (x : U) :
    conjugationRow U Λ (τ).toMulEquiv a f (LeftCosetSpace.mk Λ x) =
      ∑' n, radicalSummand b I m f x n := by
  let e := Equiv.ofBijective _ (bijective_radicalAction b I hG hi hν hm hs hC)
  unfold conjugationRow
  rw [LeftCosetSpace.automorphize_mk, ← (latticeEquiv i ν J).tsum_eq,
    ← e.tsum_eq (radicalSummand b I m f x)]
  exact tsum_congr fun n => (radicalSummand_action b I hG hi hν hm f x n).symm

attribute [local instance] RadicalDecayProof.isClosed_radical

local notation "dn" => AdelicSubgroupPoints.normalizedHaarMeasure F G (radical i ν J)
local notation "dq" => AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G (radical i ν J)

include hG hi hν hm hs hC in
set_option maxHeartbeats 1000000 in
/-- Unfolding of the rational twisted diagonal in a regular Levi row. -/
theorem integral_rationalRadicalRow (f : AdelicGroupPoints F G → ℂ)
    (hf : Integrable (fun n : U => f (n.val * a)) dn) :
    (∀ᵐ q ∂dq, ∀ x : U, LeftCosetSpace.mk Λ x = q → Summable (radicalSummand b I m f x)) ∧
    Integrable (rationalRadicalRow b I m f) dq ∧
    (∫ q, rationalRadicalRow b I m f q ∂dq) = ∫ n : U, f (n.val * a) ∂dn := by
  obtain ⟨hsum,hi',he⟩ := integral_regular_conjugationRow b I hG hi hν hm hs hC f hf
  have hr : rationalRadicalRow b I m f = conjugationRow U Λ (τ).toMulEquiv a f := by
    funext q
    have h := conjugationRow_mk b I hG hi hν hm hs hC f q.out
    rw [show LeftCosetSpace.mk Λ q.out = q from Quotient.out_eq q] at h
    exact h.symm
  rw [hr]
  refine ⟨?_,hi',he⟩
  filter_upwards [hsum] with q hq x hx
  let e := Equiv.ofBijective _ (bijective_radicalAction b I hG hi hν hm hs hC)
  apply e.summable_iff.mp
  exact ((latticeEquiv i ν J).summable_iff.mpr (hq x hx)).congr
    (fun n => (radicalSummand_action b I hG hi hν hm f x n).symm)

end Langlands.TraceFormula.GeometricKernel.Adelic
