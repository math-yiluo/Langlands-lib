import Langlands.TraceFormula.TwistedParabolic.CutoffStatement
import Langlands.Global.ArthurTruncationCutoffCovariance
import Mathlib.Data.Set.Card

/-! # Descent of twisted heights and the identity permutation -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.TwistedParabolic

open GroupScheme GroupScheme.RealTorusSpace Global Global.AdelicGroupPoints
  Global.ArthurParabolicSpaces Global.ArthurTruncation Global.ArthurTruncation.Idempotence

section Orbits

variable {A : Type*} {Δ : Set A}

private theorem orbit_one_injective : Function.Injective (orbit (1 : Equiv.Perm Δ)) := by
  intro a b hab
  exact Equiv.Perm.sameCycle_one.mp (Quotient.exact hab)

private theorem out_orbit_one (a : Δ) : (orbit 1 a).out = a :=
  orbit_one_injective (Quotient.out_eq (orbit 1 a))

/-- For the identity permutation, pulling back along the orbit map identifies orbit
subsets with finite subsets of the simple system. -/
theorem exists_indexEquiv_one (hΔ : Δ.Finite) :
    ∃ e : Index (1 : Equiv.Perm Δ) ≃ ↥(hΔ.toFinset.powerset),
      ∀ I, (↑(e I).val : Set A) = roots 1 I := by
  let f : Index (1 : Equiv.Perm Δ) → ↥(hΔ.toFinset.powerset) := fun I =>
    ⟨(hΔ.subset (roots_subset 1 I)).toFinset, Finset.mem_powerset.mpr (by
      intro a ha
      exact hΔ.mem_toFinset.mpr (roots_subset 1 I ((Set.Finite.mem_toFinset _).mp ha)))⟩
  have hf (I) : (↑(f I).val : Set A) = roots 1 I := Set.Finite.coe_toFinset _
  have hmem (I) (a : Δ) : a.val ∈ (f I).val ↔ orbit 1 a ∈ I := by
    rw [← Finset.mem_coe, hf, mem_roots]
  let g : ↥(hΔ.toFinset.powerset) → Index (1 : Equiv.Perm Δ) := fun S =>
    {o | o.out.val ∈ S.val}
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · intro I
    ext o
    change o.out.val ∈ (f I).val ↔ o ∈ I
    rw [hmem, show orbit 1 o.out = o from Quotient.out_eq o]
  · intro S
    apply Subtype.ext
    apply Finset.ext
    intro a
    by_cases ha : a ∈ Δ
    · let b : Δ := ⟨a, ha⟩
      change b.val ∈ (f (g S)).val ↔ b.val ∈ S.val
      rw [hmem]
      change (orbit 1 b).out.val ∈ S.val ↔ _
      rw [out_orbit_one]
    · have hn (U : ↥(hΔ.toFinset.powerset)) : a ∉ U.val := fun hu =>
        ha (hΔ.mem_toFinset.mp (Finset.mem_powerset.mp U.property hu))
      exact iff_of_false (hn _) (hn _)

/-- The complementary singleton orbits count the omitted simple roots. -/
theorem exponent_one (hΔ : Δ.Finite) (I : Index (1 : Equiv.Perm Δ)) :
    exponent 1 I = hΔ.toFinset.card - (roots 1 I).ncard := by
  rw [exponent, Nat.card_coe_set_eq, ← Set.ncard_eq_toFinset_card Δ hΔ,
    ← Set.ncard_sdiff (roots_subset 1 I) (hΔ.subset (roots_subset 1 I))]
  symm
  refine Set.ncard_congr (fun a ha => orbit 1 (⟨a, ha.1⟩ : Δ)) ?_ ?_ ?_
  · intro a ha
    exact fun h => ha.2 ⟨ha.1, h⟩
  · intro a b ha hb hab
    exact congrArg Subtype.val (orbit_one_injective hab)
  · intro o ho
    refine ⟨o.out.val, ⟨o.out.property, ?_⟩, Quotient.out_eq o⟩
    rw [mem_roots, show orbit 1 o.out = o from Quotient.out_eq o]
    exact ho

end Orbits

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (D : RelativeRootReflectionData i)

/-- Every coordinate of the twisted projection kills the Levi coroot span. -/
theorem project_eq_zero_of_mem_corootSpan (hν : IsGenericCocharacter i ν)
    (σ : Equiv.Perm (simpleRelativeRoots i ν)) (I : Index σ) {v : V T}
    (hv : v ∈ Submodule.span ℝ (D.realCorootsOf (roots σ I))) :
    project hG hi D σ I v = 0 := by
  funext o
  change orbitWeight hG hi D σ o.val v = 0
  rw [orbitWeight, LinearMap.smul_apply, LinearMap.sum_apply]
  suffices ∀ a ∈ members hG hi σ o.val,
      ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) a v = 0 by
    rw [Finset.sum_eq_zero this, smul_zero]
  intro a ha
  have ha' : a ∈ roots σ {o.val} := (Set.Finite.mem_toFinset _).mp ha
  obtain ⟨h, he⟩ := ha'
  apply fullWeight_eq_zero_of_mem_corootSpan hG hi hν D (roots_subset σ I) _ hv
  refine ⟨h, fun hI => o.property ?_⟩
  have he' : orbit σ ⟨a, h⟩ = o.val := he
  exact he' ▸ (mem_roots σ I ⟨a, h⟩).mp hI

/-- The chosen rational representative gives the same projected height as the input. -/
theorem projectedHeight_mk [NumberField F] (hν : IsGenericCocharacter i ν)
    (σ : Equiv.Perm (simpleRelativeRoots i ν)) {K : Subgroup (AdelicGroupPoints F G)}
    (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (hρ : Function.Bijective (restrictToTorus F i ν ∅)) (I : Index σ)
    (p : V T) (x : AdelicGroupPoints F G) (r : rationalSubgroup F G) :
    projectedHeight hG hi D σ hK hρ I p x (Quotient.mk _ r) =
      project hG hi D σ I (height hi hK hρ (r.val * x) - p) := by
  let c : Cosets σ I := Quotient.mk _ r
  have hr : c.out * r⁻¹ ∈ parabolicRationalSubgroup F (Standard.parabolicHom i ν (roots σ I)) :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq c).symm)
  have hr' : c.out.val * r.val⁻¹ ∈ parabolicRationalImage (Standard.parabolicHom i ν (roots σ I)) :=
    ⟨_, hr, rfl⟩
  have hd := height_sub_mem_span hG hi hν D hK hρ (roots_subset σ I) hr' (r.val * x)
  rw [mul_assoc, inv_mul_cancel_left] at hd
  have he := project_eq_zero_of_mem_corootSpan hG hi D hν σ I hd
  rw [map_sub, sub_eq_zero] at he
  change project hG hi D σ I (height hi hK hρ (c.out.val * x) - p) = _
  rw [map_sub, map_sub, he]

/-- The orbit average for the identity permutation is one full fundamental weight. -/
theorem orbitWeight_one (a : simpleRelativeRoots i ν) :
    orbitWeight hG hi D 1 (orbit 1 a) =
      ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) a.val := by
  have hm : members hG hi 1 (orbit 1 a) = {a.val} := by
    ext b
    rw [members, Set.Finite.mem_toFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨hb, he⟩
      exact congrArg Subtype.val (orbit_one_injective (show orbit 1 ⟨b, hb⟩ = orbit 1 a from he))
    · rintro rfl
      exact ⟨a.property, rfl⟩
  simp [orbitWeight, hm]

/-- Strict positivity on omitted singleton orbits is Arthur's full weight test. -/
theorem tauHat_one (I : Index (1 : Equiv.Perm (simpleRelativeRoots i ν))) (v : V T) :
    tauHat hG hi D 1 I v =
      ArthurRelative.tauHat hG hi ν D (roots 1 I) (simpleRelativeRoots i ν) v := by
  rw [tauHat, strict, ArthurRelative.tauHat_eq hG hi D _ Set.Subset.rfl]
  refine if_congr ?_ rfl rfl
  constructor
  · intro h a ha
    let b : simpleRelativeRoots i ν := ⟨a, ha.1⟩
    have hb : orbit 1 b ∉ I := fun hI => ha.2 ⟨ha.1, hI⟩
    have hp : 0 < orbitWeight hG hi D 1 (orbit 1 b) v := h ⟨orbit 1 b, hb⟩
    rw [orbitWeight_one] at hp
    exact hp
  · intro h o
    have ho : orbit 1 o.val.out = o.val := Quotient.out_eq o.val
    have ha : o.val.out.val ∉ roots 1 I := by
      rw [mem_roots, ho]
      exact o.property
    change 0 < orbitWeight hG hi D 1 o.val v
    rw [← ho, orbitWeight_one]
    exact h _ ⟨o.val.out.property, ha⟩

/-- Descent for every permutation and agreement with ordinary truncation at the identity. -/
theorem cutoffStatement : CutoffStatement.{u} := by
  intro F _ _ G _ hG T i _ hi ν hν D
  constructor
  · intro σ I K hK
    have hρ := bijective_restrictToTorus_empty parabolicSpacesComparison F G hG T i hi ν hν
    refine ⟨hρ, fun p x r => ?_⟩
    have he := projectedHeight_mk hG hi D hν σ hK hρ I p x r
    exact ⟨he, congrArg (strict σ I) he⟩
  · have hΔ := (ArthurRelative.finite_relativeRoots hG hi).subset
      (simpleRelativeRoots_subset_relativeRoots i ν)
    obtain ⟨e, he⟩ := exists_indexEquiv_one hΔ
    refine ⟨e, fun I => ⟨he I, ?_, tauHat_one hG hi D I⟩⟩
    rw [exponent_one hΔ I, ← he I, Set.ncard_coe_finset]
    rfl

end Langlands.TraceFormula.TwistedParabolic
