import Langlands.TraceFormula.GeometricKernel.RationalRadicalRow
import Langlands.TraceFormula.GeometricKernel.ClassStabilityProof

/-! # Rational parabolic sums in left radical coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme Global AdelicGroupPoints TwistedParabolic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} {θ : G ≅ G}

section Levi

variable (i ν) (J : Set (characterLattice T))

private def toLevi (m : standardLeviPoints i ν J) : levi i ν J :=
  ⟨principal F G m.val, (mem_levi_iff i ν J _).mpr
    ⟨basePointEquiv m.val, (standardLevi i ν J).comp_mem _ m.property, rfl⟩⟩

/-- Identification of the Levi sections with their principal images. -/
def leviEquiv : standardLeviPoints i ν J ≃ levi i ν J :=
  Equiv.ofBijective (toLevi i ν J) (by
    constructor
    · intro m m' h
      apply Subtype.ext
      apply GeometricKernel.principal_injective (F := F) (G := G)
      exact congrArg (fun t : levi i ν J => t.val) h
    · intro m
      obtain ⟨q,hq,hr⟩ := (mem_levi_iff i ν J _).mp m.property
      have h : basePointEquiv.symm q ∈ standardLeviPoints i ν J :=
        (standardLevi i ν J).comp_mem _ hq
      refine ⟨⟨_,h⟩,Subtype.ext ?_⟩
      change rational F G (basePointEquiv (basePointEquiv.symm q)) = m.val
      rwa [MulEquiv.apply_symm_apply])

theorem leviEquiv_val (m : standardLeviPoints i ν J) :
    (leviEquiv i ν J m).val = principal F G m.val := rfl

end Levi

variable [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (b : BasedAction i ν θ) (hb : b.Transports) (I : Index b.perm)

local notation "J" => roots b.perm I
local notation "P" => parabolic i ν J
local notation "M" => standardLeviPoints i ν J
local notation "N" => standardUnipotentPoints i ν J
local notation "Λ" => lattice i ν J
local notation "τ" => adelicPointsIso F θ

include hG hi hν hb

/-- The rational parabolic in the coordinates `(m,n) ↦ n m`. -/
theorem exists_parabolicRows :
    ∃ e : M × N ≃ P, ∀ m n, (e (m,n)).val = principal F G (n.val * m.val) := by
  obtain ⟨-,-,-,-,-,-,-,-,-,⟨d,hd⟩,-⟩ := kernelStructure F G hG T i hi ν hν θ b hb I
  let a := (leviEquiv i ν J).trans (Equiv.inv (levi i ν J))
  let c := (latticeEquiv i ν J).trans (Equiv.inv Λ)
  refine ⟨((a.prodCongr c).trans d).trans (Equiv.inv P), fun m n => ?_⟩
  change (d ((leviEquiv i ν J m)⁻¹, (latticeEquiv i ν J n)⁻¹)).val⁻¹ = _
  rw [hd, Subgroup.coe_inv, Subgroup.coe_inv, Subgroup.coe_inv, leviEquiv_val,
    latticeEquiv_val, mul_inv_rev, inv_inv, inv_inv, map_mul]

omit [IsAffine G.X.left] in
/-- A class selection is constant along the left rational radical translate. -/
theorem mem_class_radical_mul (hθ : FixesPair i ν θ) (o : Classes θ) (m : M) (n : N) :
    principal F G (n.val * m.val) ∈ o.val ↔ principal F G m.val ∈ o.val := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let a := leviEquiv i ν J m
  let r := latticeEquiv i ν J n
  obtain ⟨-,-,-,-,-,-,-,-,-,-,ha⟩ := kernelStructure F G hG T i hi ν hν θ b hb I
  obtain ⟨e,he,hΛ⟩ := ha a
  have hr : e.symm r.val ∈ Λ := (hΛ _).mpr (by rw [e.apply_symm_apply]; exact r.property)
  have h := classStability jordan F G hG T i hi ν hν θ hθ b hb I o a.val
    (levi_le_parabolic i ν J a.property) ⟨_,hr⟩
  have heq : a.val * τ (e.symm r.val).val = principal F G (n.val * m.val) := by
    have he' := he (e.symm r.val)
    rw [e.apply_symm_apply] at he'
    rw [map_mul, ← latticeEquiv_val i ν J, ← leviEquiv_val i ν J]
    change _ = r.val.val * a.val
    rw [he', inv_mul_cancel_right]
  change a.val * τ (e.symm r.val).val ∈ o.val ↔ a.val ∈ o.val at h
  rwa [heq] at h

/-- Absolute convergence is required only for the selected parabolic sum. -/
theorem tsum_parabolicRows (hθ : FixesPair i ν θ) (o : Classes θ)
    (f : AdelicGroupPoints F G → ℂ) (hf : Summable fun p : P => o.val.indicator f p.val) :
    (∑' p : P, o.val.indicator f p.val) =
      ∑' m : M, {m : M | principal F G m.val ∈ o.val}.indicator
        (fun m => ∑' n : N, f (principal F G (n.val * m.val))) m := by
  obtain ⟨e,he⟩ := exists_parabolicRows hG hi hν b hb I
  have hs : Summable (fun z : M × N => o.val.indicator f (e z).val) := e.summable_iff.mpr hf
  rw [← e.tsum_eq (fun p : P => o.val.indicator f p.val), hs.tsum_prod]
  refine tsum_congr fun m => ?_
  by_cases hm : principal F G m.val ∈ o.val
  · rw [Set.indicator_of_mem (show m ∈ {m : M | principal F G m.val ∈ o.val} from hm)]
    refine tsum_congr fun n => ?_
    rw [he, Set.indicator_of_mem ((mem_class_radical_mul hG hi hν b hb I hθ o m n).mpr hm)]
  · rw [Set.indicator_of_notMem (show m ∉ {m : M | principal F G m.val ∈ o.val} from hm)]
    refine Eq.trans ?_ (show (∑' _ : N, (0 : ℂ)) = 0 from tsum_zero)
    refine tsum_congr fun n => ?_
    rw [he, Set.indicator_of_notMem (mt (mem_class_radical_mul hG hi hν b hb I hθ o m n).mp hm)]

end Langlands.TraceFormula.GeometricKernel.Adelic
