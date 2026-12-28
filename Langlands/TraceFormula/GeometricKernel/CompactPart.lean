import Langlands.TraceFormula.GeometricKernel.FlagRegion
import Langlands.Global.AdelicTorusCompactCover

/-! # Intrinsic description of the common kernel of regular flag heights -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre
  Endoscopy.SimultaneousTransfer QuotientIntegration BaseChange

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)
  (hθ : FixesPair D.i D.ν θ) (hb : b.Transports) (s : Regular θ)

attribute [local instance] Data.mono

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "H" => normOneSubgroup F G
local notation "C" => twistedCentralizer (normOneTwist θ) (normOnePoint (regularPoint s))
local notation "Δ" => Subgroup.subgroupOf (rationalNormOneSubgroup F G) (C)
local notation "W" => flagWeight D.reductive D.maximal D.reflections b D.iwasawa D.restriction
local notation "λ₀" => flagHeight D.reductive D.maximal D.generic D.reflections b D.iwasawa
  D.restriction hb hθ s

local notation "N" => D.flagHeightKernel b hθ hb s
local notation "j₀" => regularCentralizerInclusion s

/-- Common kernel of the continuous real additive characters of the norm-one
centralizer which vanish on its rational subgroup. -/
def regularCompactPart : Subgroup (C) where
  carrier := {a | ∀ f : (C) → ℝ, Continuous f → (∀ x y, f (x * y) = f x + f y) →
    (∀ d ∈ Δ, f d = 0) → f a = 0}
  one_mem' f _ _ hr := hr 1 (one_mem _)
  mul_mem' {a c} ha hc f hf hm hr := by rw [hm,ha f hf hm hr,hc f hf hm hr,add_zero]
  inv_mem' {a} ha f hf hm hr := by
    have h := hm a a⁻¹
    rw [mul_inv_cancel,hr 1 (one_mem _),ha f hf hm hr,zero_add] at h
    exact h.symm

local notation "K₀" => regularCompactPart s

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- Bounded powers modulo rational points are invisible to real characters. -/
theorem mem_regularCompactPart_of_powers {a : C} {S : Set (C)} (hS : IsCompact S)
    (h : ∀ n : ℕ, ∃ d ∈ Δ, d * a ^ n ∈ S) : a ∈ K₀ := by
  intro f hf hm hr
  have hp (n : ℕ) : f (a ^ n) = n * f a := by
    induction n with
    | zero => simp [hr 1 (one_mem _)]
    | succ n ih => rw [pow_succ,hm,ih,Nat.cast_succ,add_mul,one_mul]
  obtain ⟨B,hB⟩ := (hS.image hf.abs).bddAbove
  by_contra hne
  obtain ⟨n,hn⟩ := exists_nat_gt (B / |f a|)
  obtain ⟨d,hd,ha⟩ := h n
  have hb : |f (d * a ^ n)| ≤ B := hB (Set.mem_image_of_mem _ ha)
  rw [hm,hr d hd,zero_add,hp,abs_mul,Nat.abs_cast] at hb
  exact (not_lt_of_ge hb) ((div_lt_iff₀ (abs_pos.mpr hne)).mp hn)

theorem regularCompactPart_le_flagHeightKernel : (K₀) ≤ N := by
  intro a ha I q
  ext o
  have hj : Continuous (j₀) := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val
  refine ha (fun c => λ₀ I q (j₀ c) o) ?_ ?_ ?_
  · exact (continuous_apply o).comp ((continuous_flagHeight D.reductive D.maximal D.generic
      D.reflections b D.iwasawa D.restriction hb hθ s I q).comp hj)
  · intro x y
    rw [map_mul,flagHeight_mul,Pi.add_apply]
  · intro d hd
    rw [D.rational_le_flagHeightKernel b hθ hb s hd I q]
    rfl

/-- A nonpositive shift in every cone direction forces all shifts to vanish. -/
theorem flagHeightRegion_zero : D.flagHeightRegion b hθ hb s 0 = (K₀ : Set (C)) := by
  obtain ⟨S,hS,-,hcover⟩ := D.exists_compact_flagHeightRegion_representatives b hθ hb s 0
  ext a
  constructor
  · intro ha
    apply mem_regularCompactPart_of_powers s hS
    intro n
    apply hcover
    induction n with
    | zero =>
      intro I q o
      rw [pow_zero,show λ₀ I q (j₀ 1) = 0 from (one_mem (N)) I q]
      exact le_rfl
    | succ n ih =>
      intro I q o
      rw [pow_succ,map_mul,flagHeight_mul,Pi.add_apply]
      exact add_nonpos (ih I q o) (ha I q o)
  · intro ha I q o
    rw [D.regularCompactPart_le_flagHeightKernel b hθ hb s ha I q]
    exact le_rfl

/-- The kernel is independent of the torus, positive system and Iwasawa data. -/
theorem flagHeightKernel_eq : D.flagHeightKernel b hθ hb s = K₀ := by
  refine le_antisymm ?_ (D.regularCompactPart_le_flagHeightKernel b hθ hb s)
  intro a ha
  change a ∈ (K₀ : Set (C))
  rw [← D.flagHeightRegion_zero b hθ hb s]
  intro I q o
  rw [ha I q]
  exact le_rfl

include hθ hb in
/-- Compactness modulo the rational centralizer characterizes the powers
of elements in the common kernel. -/
theorem mem_flagHeightKernel_iff_powers (a : C) : a ∈ N ↔
    ∃ S : Set (C), IsCompact S ∧ ∀ n : ℕ, ∃ d ∈ Δ, d * a ^ n ∈ S := by
  constructor
  · intro ha
    obtain ⟨S,hS,-,hcov⟩ := D.exists_compact_flagHeightRegion_representatives b hθ hb s 0
    refine ⟨S,hS,fun n => hcov _ ?_⟩
    rw [D.flagHeightRegion_zero b hθ hb s,← D.flagHeightKernel_eq b hθ hb s]
    exact pow_mem ha n
  · rintro ⟨S,hS,h⟩
    rw [D.flagHeightKernel_eq b hθ hb s]
    exact mem_regularCompactPart_of_powers s hS h

section Torus

variable {T : GroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom]
  (j : T ⟶ G)

set_option maxHeartbeats 800000 in
/-- A torus mapping into the centralizer, restricted to its own norm-one part. -/
def torusToRegular (hj : ∀ x : normOneSubgroup F T, mapNormOne F T G j x ∈ (C)) :
    normOneSubgroup F T →ₜ* (C) where
  toFun x := ⟨mapNormOne F T G j x,by exact hj x⟩
  map_one' := Subtype.ext (map_one (mapNormOne F T G j))
  map_mul' x y := Subtype.ext (map_mul (mapNormOne F T G j) x y)
  continuous_toFun := by apply Continuous.subtype_mk; exact (mapNormOne F T G j).continuous

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
set_option maxHeartbeats 800000 in
/-- The norm-one points of every such torus belong to the intrinsic kernel. -/
theorem torusToRegular_mem (hj : ∀ x : normOneSubgroup F T, mapNormOne F T G j x ∈ (C))
    (hT : IsTorus T) (x : normOneSubgroup F T) :
    torusToRegular s j hj x ∈ K₀ := by
  let g := torusToRegular s j hj
  apply mem_regularCompactPart_of_powers s ((isCompact_torusCompactSet F T hT).image g.continuous)
  intro n
  obtain ⟨r,hr⟩ := exists_rational_mul_mem_torusCompactSet F T hT (x ^ n)
  refine ⟨g (rationalNormOne F T r),?_,_,hr,?_⟩
  · change mapNormOne F T G j (rationalNormOne F T r) ∈ rationalNormOneSubgroup F G
    rw [mapNormOne_rationalNormOne]
    exact ⟨_,rfl⟩
  · change g (rationalNormOne F T r * x ^ n) = g (rationalNormOne F T r) * g x ^ n
    rw [map_mul,map_pow]

end Torus

variable (m : RegularModel θ s.val)

/-- The inclusion of the connected centralizer torus into the ambient group. -/
def centralizerTorusHom : identityComponent m.Z ⟶ G := identityComponentι m.Z ≫ m.i

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
set_option maxHeartbeats 1000000 in
theorem centralizerTorusHom_mem (x : normOneSubgroup F (identityComponent m.Z)) :
    mapNormOne F _ G (centralizerTorusHom s m) x ∈ C := by
  let j := centralizerTorusHom s m
  let z := mapNormOne F _ G j x
  have hj : j ≫ (adjointAt θ s.val).hom = j := by
    have hi := (range_le_endomorphismFixedSubgroup_iff (adjointAt θ s.val).hom m.i).mp
      m.represents.2.le
    change (identityComponentι m.Z ≫ m.i) ≫ _ = _
    rw [Category.assoc,hi]
    rfl
  have he := (range_le_endomorphismFixedSubgroup_iff _ j).mpr hj _
    (SubgroupFunctor.mem_range.mpr ⟨x.val,rfl⟩)
  rw [mem_endomorphismFixedSubgroup] at he
  change z.val ≫ θ.hom.hom.hom ≫ (G.innerIso s.val).hom.hom.hom = z.val at he
  rw [← Category.assoc,comp_innerIso_hom,← rational_basePointEquiv] at he
  change (regularPoint s).val * adelicPointsIso F θ z.val * (regularPoint s).val⁻¹ = z.val at he
  apply (mem_normOneCentralizer θ (regularPoint s) z).mpr
  change z.val⁻¹ * (regularPoint s).val * adelicPointsIso F θ z.val = (regularPoint s).val
  rw [mul_assoc,inv_mul_eq_iff_eq_mul]
  exact mul_inv_eq_iff_eq_mul.mp he

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- In particular the intrinsic kernel contains the adelic norm-one points
of the connected centralizer torus. -/
theorem centralizerTorus_mem_regularCompactPart (x : normOneSubgroup F (identityComponent m.Z)) :
    torusToRegular s (centralizerTorusHom s m) (centralizerTorusHom_mem s m) x ∈ K₀ := by
  let : IsAffine (identityComponent m.Z).X.left :=
    @isAffine_of_isAffineHom _ _ (identityComponent m.Z).X.hom _ _
  exact torusToRegular_mem s _ _ m.torus x

end Langlands.TraceFormula.Ordinary.Truncation.Data
