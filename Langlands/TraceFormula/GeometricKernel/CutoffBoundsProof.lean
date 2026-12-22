import Langlands.TraceFormula.GeometricKernel.CutoffBounds
import Langlands.Global.ArthurTruncationLocalBoundedness
import Langlands.Global.ArthurTruncationWeylPositivity
import Langlands.Global.ArthurTruncationCentralTranslation
import Langlands.Global.AdelicRelativeTruncationSplitOrbit
import Langlands.GroupScheme.Rational.SplitCentralEmbedding

/-! # Compact finiteness and central invariance of the twisted strict cutoff -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme GroupScheme.RealTorusSpace Global Global.AdelicGroupPoints
  Global.ArthurParabolicSpaces Global.ArthurTruncation TwistedParabolic
  Global.ArthurTruncation.Idempotence

namespace CutoffBoundsProof

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

omit [NumberField F] [LocallyOfFiniteType G.X.hom] in
/-- Membership in the simple roots of one orbit. -/
theorem mem_members_iff (σ : Equiv.Perm (simpleRelativeRoots i ν)) (o : Orbit σ)
    (a : characterLattice T) :
    a ∈ members hG hi σ o ↔ ∃ h : a ∈ simpleRelativeRoots i ν, orbit σ ⟨a, h⟩ = o := by
  rw [members, Set.Finite.mem_toFinset]
  rfl

omit [NumberField F] [LocallyOfFiniteType G.X.hom] in
/-- The orbit average written as a mean of full fundamental weights. -/
theorem orbitWeight_apply (σ : Equiv.Perm (simpleRelativeRoots i ν)) (o : Orbit σ) (v : V T) :
    orbitWeight hG hi D σ o v = ((members hG hi σ o).card : ℝ)⁻¹ *
      ∑ a ∈ members hG hi σ o, ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) a v := by
  rw [orbitWeight, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]

omit [NumberField F] [LocallyOfFiniteType G.X.hom] in
/-- The twisted strict cutoff is nonzero exactly when every orbit average outside `I` is
positive. -/
theorem tauHat_ne_zero_iff (σ : Equiv.Perm (simpleRelativeRoots i ν)) (I : Index σ) (v : V T) :
    tauHat hG hi D σ I v ≠ 0 ↔
      ∀ o : ↥(Iᶜ : Set (Orbit σ)), 0 < orbitWeight hG hi D σ o.val v := by
  unfold tauHat strict
  split_ifs with h
  · exact iff_of_true one_ne_zero h
  · exact iff_of_false (not_not.mpr rfl) h

omit [NumberField F] [LocallyOfFiniteType G.X.hom] in
/-- The twisted strict cutoff takes only the values `0` and `1`. -/
theorem tauHat_eq_zero_or_one (σ : Equiv.Perm (simpleRelativeRoots i ν)) (I : Index σ)
    (v : V T) : tauHat hG hi D σ I v = 0 ∨ tauHat hG hi D σ I v = 1 := by
  unfold tauHat strict
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

include hν in
omit [LocallyOfFiniteType G.X.hom] in
/-- Every orbit average of the shifted height is continuous on the adelic group. -/
theorem continuous_orbitWeight_height (σ : Equiv.Perm (simpleRelativeRoots i ν)) (o : Orbit σ)
    (p : V T) :
    Continuous fun x => orbitWeight hG hi D σ o (height hi hK hρ x - p) := by
  simp only [orbitWeight_apply]
  refine continuous_const.mul (continuous_finsetSum _ fun a ha => ?_)
  obtain ⟨h, -⟩ := (mem_members_iff hG hi σ o a).mp ha
  simp only [map_sub]
  exact (continuous_fullWeight_height hG hi hν D hK hρ ⟨a, h⟩).sub continuous_const

include hν in
/-- The complex twisted strict cutoff of the shifted height is the indicator of an open set. -/
theorem measurable_cut (σ : Equiv.Perm (simpleRelativeRoots i ν)) (I : Index σ) (p : V T) :
    Measurable fun x : AdelicGroupPoints F G =>
      (tauHat hG hi D σ I (height hi hK hρ x - p) : ℂ) := by
  classical
  have : Finite (simpleRelativeRoots i ν) :=
    (hi.isSplitSubtorus.1.finite_simpleRelativeRoots i ν).to_subtype
  let s : Set (AdelicGroupPoints F G) := {x | ∀ o : ↥(Iᶜ : Set (Orbit σ)),
      0 < orbitWeight hG hi D σ o.val (height hi hK hρ x - p)}
  have hs : IsOpen s := by
    simp only [s, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun o =>
      isOpen_lt continuous_const (continuous_orbitWeight_height hG hi hν D hK hρ σ o.val p)
  have heq : (fun x : AdelicGroupPoints F G => (tauHat hG hi D σ I (height hi hK hρ x - p) : ℂ)) =
      s.indicator (fun _ => 1) := by
    funext x
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      rcases tauHat_eq_zero_or_one hG hi D σ I (height hi hK hρ x - p) with h | h
      · exact absurd h ((tauHat_ne_zero_iff hG hi D σ I _).mpr hx)
      · rw [h, Int.cast_one]
    · rw [Set.indicator_of_notMem hx]
      have h : tauHat hG hi D σ I (height hi hK hρ x - p) = 0 := by
        by_contra hne
        exact hx ((tauHat_ne_zero_iff hG hi D σ I _).mp hne)
      rw [h, Int.cast_zero]
  rw [heq]
  exact measurable_const.indicator hs.measurableSet

omit [Mono i.hom.hom.left] in
/-- A point of the positive split centre shifts the minimal height by a vector annihilated by
all simple roots. -/
theorem exists_height_mul_of_mem_canonicalSubgroup {z : AdelicGroupPoints F G}
    (hz : z ∈ RestrictionSplitCentre.canonicalSubgroup F G) :
    ∃ v ∈ rootAnnihilator T (simpleRelativeRoots i ν),
      ∀ x, height hi hK hρ (z * x) = v + height hi hK hρ x := by
  rw [RestrictionSplitCentre.canonicalSubgroup_eq_imageSubgroup] at hz
  obtain ⟨a, -, rfl⟩ := hz
  have hs := RestrictionSplitCentre.isSplitComponent_canonicalComponent F G
  obtain ⟨f, hf, -, -⟩ := hs.exists_commFactor_of_isMaximalSplitTorus hi
  have hc : IsCentral (CommGroupScheme.groupHom f ≫ i) := hf ▸ hs.1.2
  have hz : PositiveRealTorus.pointMap F _ G (Adeles F)
        (RestrictionSplitCentre.canonicalComponent F G) a =
      map F T.toGrp G i (map F _ T.toGrp (CommGroupScheme.groupHom f) a) := by
    rw [← map_comp_apply_of_hom, hf]
    rfl
  refine ⟨height hi hK hρ (map F _ G (CommGroupScheme.groupHom f ≫ i) a),
    height_splitCentral_mem_rootAnnihilator hi hK hρ f hs.1.1.1 hc a, fun x => ?_⟩
  rw [map_comp_apply_of_hom]
  change height hi hK hρ (PositiveRealTorus.pointMap F _ G (Adeles F)
    (RestrictionSplitCentre.canonicalComponent F G) a * x) = _
  rw [hz, height_torus_mul hi hK hρ]

/-- The twisted strict cutoff of the shifted height is invariant under left translation by the
positive split centre. -/
theorem cut_central (σ : Equiv.Perm (simpleRelativeRoots i ν)) (I : Index σ) (p : V T)
    {z : AdelicGroupPoints F G} (hz : z ∈ RestrictionSplitCentre.canonicalSubgroup F G)
    (x : AdelicGroupPoints F G) :
    tauHat hG hi D σ I (height hi hK hρ (z * x) - p) =
      tauHat hG hi D σ I (height hi hK hρ x - p) := by
  obtain ⟨v, hv, hx⟩ := exists_height_mul_of_mem_canonicalSubgroup hi hK hρ hz
  have hproj : project hG hi D σ I v = 0 := by
    funext o
    change orbitWeight hG hi D σ o.val v = 0
    rw [orbitWeight_apply, Finset.sum_eq_zero fun a _ =>
      ArthurRelative.weight_eq_zero_of_mem_rootAnnihilator hG hi ν D _ a hv, mul_zero]
  rw [hx, add_sub_assoc]
  unfold tauHat
  rw [map_add, hproj, zero_add]

include hν in
/-- Compact finiteness of the ordinary strict cutoff for an arbitrary set of simple roots. -/
theorem finite_ordinary_support (J : Set (characterLattice T))
    (hJ : J ⊆ simpleRelativeRoots i ν) (Tp : V T) (C : Set (AdelicGroupPoints F G))
    (hC : IsCompact C) :
    {c : ParabolicRationalCosets F (Standard.parabolicHom i ν J) |
      ∃ x ∈ C, ArthurRelative.tauHat hG hi ν D J (simpleRelativeRoots i ν)
        (height hi hK hρ (((c.out : rationalSubgroup F G) : AdelicGroupPoints F G) * x) - Tp) ≠
          0}.Finite := by
  obtain ⟨S, rfl⟩ : ∃ S : Finset (characterLattice T), (S : Set (characterLattice T)) = J :=
    ⟨((hi.isSplitSubtorus.1.finite_simpleRelativeRoots i ν).subset hJ).toFinset,
      Set.Finite.coe_toFinset _⟩
  exact finite_cutoff_support_on_compact hG hi hν D hK hρ S
    (Finset.mem_powerset.mpr fun a ha => (mem_simpleFinset hG hi).mpr (hJ ha)) Tp C hC

include hν in
/-- On all rational translates of a compact set, each full fundamental weight of the minimal
height is bounded above. -/
theorem exists_fullWeight_height_rational_mul_le (C : Set (AdelicGroupPoints F G))
    (hC : IsCompact C) (β : simpleRelativeRoots i ν) :
    ∃ B : ℝ, ∀ r ∈ rationalSubgroup F G, ∀ x ∈ C,
      ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) β.1
        (height hi hK hρ (r * x)) ≤ B := by
  classical
  let S : Finset (characterLattice T) := (simpleFinset ν hG hi).erase β.1
  have hS : S ∈ (simpleFinset ν hG hi).powerset :=
    Finset.mem_powerset.mpr (Finset.erase_subset _ _)
  have hSsub : (S : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν := fun a ha =>
    (mem_simpleFinset hG hi).mp (Finset.mem_of_mem_erase ha)
  have hβS : β.1 ∉ (S : Set (characterLattice T)) := Finset.notMem_erase _ _
  have hfin := finite_cutoff_support_on_compact hG hi hν D hK hρ S hS 0 C hC
  have hb
      (c : ParabolicRationalCosets F (Standard.parabolicHom i ν (S : Set (characterLattice T)))) :
      ∃ b : ℝ, ∀ x ∈ C, ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) β.1
        (height hi hK hρ (((c.out : rationalSubgroup F G) : AdelicGroupPoints F G) * x)) ≤ b := by
    obtain ⟨b, hb⟩ := (hC.image ((continuous_fullWeight_height hG hi hν D hK hρ β).comp
      (continuous_const.mul continuous_id))).bddAbove
    exact ⟨b, fun x hx => hb ⟨x, hx, rfl⟩⟩
  choose b hb using hb
  refine ⟨∑ c ∈ hfin.toFinset, max (b c) 0, fun r hr x hx => ?_⟩
  let c : ParabolicRationalCosets F (Standard.parabolicHom i ν (S : Set (characterLattice T))) :=
    Quotient.mk _ ⟨r, hr⟩
  have hq : (c.out : rationalSubgroup F G) * (⟨r, hr⟩ : rationalSubgroup F G)⁻¹ ∈
      parabolicRationalSubgroup F (Standard.parabolicHom i ν (S : Set (characterLattice T))) :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq c).symm)
  have hq' : ((c.out : rationalSubgroup F G) : AdelicGroupPoints F G) * r⁻¹ ∈
      rationalImage F (Standard.parabolicHom i ν (S : Set (characterLattice T))) :=
    (Idempotence.mem_parabolicRationalImage_iff (i := i) (ν := ν) _ _).mp ⟨_, hq, rfl⟩
  have hinv := pair_fundamentalWeight_parabolicRational_mul hG hi hν D hK hρ hSsub β hβS
    ((rationalImage F _).inv_mem hq') (((c.out : rationalSubgroup F G) : AdelicGroupPoints F G) * x)
  rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, pair_fundamentalWeight,
    pair_fundamentalWeight] at hinv
  rw [hinv]
  by_cases hc : c ∈ hfin.toFinset
  · exact (hb c x hx).trans ((le_max_left _ _).trans
      (Finset.single_le_sum (f := fun c => max (b c) 0) (fun c _ => le_max_right (b c) 0) hc))
  · have h0 : ArthurRelative.tauHat hG hi ν D (S : Set (characterLattice T))
        (simpleRelativeRoots i ν)
        (height hi hK hρ (((c.out : rationalSubgroup F G) : AdelicGroupPoints F G) * x) - 0) =
          0 := by
      by_contra hne
      exact hc (hfin.mem_toFinset.mpr ⟨x, hx, hne⟩)
    rw [ArthurRelative.tauHat_eq hG hi D (ν := ν) _ Set.Subset.rfl, ite_eq_right_iff] at h0
    have hle : ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) β.1
        (height hi hK hρ (((c.out : rationalSubgroup F G) : AdelicGroupPoints F G) * x)) ≤ 0 := by
      by_contra hpos
      replace hpos := not_le.mp hpos
      refine one_ne_zero (h0 fun a ha => ?_)
      have hab : a = β.1 := by
        by_contra hne
        exact ha.2 (Finset.mem_erase.mpr ⟨hne, (mem_simpleFinset hG hi).mpr ha.1⟩)
      subst hab
      rwa [sub_zero]
    exact hle.trans (Finset.sum_nonneg fun c _ => le_max_right _ _)

include hν in
/-- Only finitely many rational cosets carry a nonzero twisted cutoff on a compact set. -/
theorem finite_active (σ : Equiv.Perm (simpleRelativeRoots i ν)) (I : Index σ) (p : V T)
    (C : Set (AdelicGroupPoints F G)) (hC : IsCompact C) :
    {c : Cosets σ I | ∃ x ∈ C,
      (tauHat hG hi D σ I (height hi hK hρ ((c.out : rationalSubgroup F G).val * x) - p) : ℂ) ≠
        0}.Finite := by
  classical
  let : Fintype (simpleRelativeRoots i ν) :=
    (hi.isSplitSubtorus.1.finite_simpleRelativeRoots i ν).fintype
  choose B hB using exists_fullWeight_height_rational_mul_le hG hi hν D hK hρ C hC
  let U : ℝ := ∑ β : simpleRelativeRoots i ν,
    max (B β - ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) β.1 p) 0
  have hU (β : simpleRelativeRoots i ν) :
      B β - ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) β.1 p ≤ U :=
    (le_max_left _ _).trans (Finset.single_le_sum
      (f := fun β : simpleRelativeRoots i ν =>
        max (B β - ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) β.1 p) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ β))
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun _ _ => le_max_right _ _
  let N : ℝ := ((simpleFinset ν hG hi).card : ℝ)
  let v : V T := (1 : ℝ) ⊗ₜ[ℤ] ν
  have hv (β : simpleRelativeRoots i ν) :
      0 < ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) β.1 v :=
    fullWeight_pos_of_simple_pos hG hi hν D (fun _ hb => cocharacter_simple_pos hb) β.2
  let R : ℝ := ∑ β : simpleRelativeRoots i ν,
    max (N * U / ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) β.1 v) 0
  have hR (β : simpleRelativeRoots i ν) :
      N * U ≤ R * ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) β.1 v := by
    apply (div_le_iff₀ (hv β)).mp
    exact (le_max_left _ _).trans (Finset.single_le_sum
      (f := fun b : simpleRelativeRoots i ν =>
        max (N * U / ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) b.1 v) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ β))
  refine (finite_ordinary_support hG hi hν D hK hρ (roots σ I) (roots_subset σ I) (p - R • v)
    C hC).subset ?_
  rintro c ⟨x, hx, hcut⟩
  refine ⟨x, hx, ?_⟩
  have hcut' : tauHat hG hi D σ I
      (height hi hK hρ ((c.out : rationalSubgroup F G).val * x) - p) ≠ 0 := by
    intro h
    exact hcut (by rw [h, Int.cast_zero])
  have hpos := (tauHat_ne_zero_iff hG hi D σ I _).mp hcut'
  have hup (b : characterLattice T) (hb : b ∈ simpleRelativeRoots i ν) :
      ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) b
        (height hi hK hρ ((c.out : rationalSubgroup F G).val * x) - p) ≤ U := by
    have h₁ := hB ⟨b, hb⟩ _ (c.out : rationalSubgroup F G).property x hx
    have h₂ := hU ⟨b, hb⟩
    rw [map_sub]
    linarith
  rw [ArthurRelative.tauHat_eq hG hi D (ν := ν) _ Set.Subset.rfl, ite_eq_left]
  · exact one_ne_zero
  intro a ha
  let β : simpleRelativeRoots i ν := ⟨a, ha.1⟩
  have ho : orbit σ β ∉ I := fun h => ha.2 ((mem_roots σ I β).mpr h)
  have hsum := hpos ⟨orbit σ β, ho⟩
  rw [orbitWeight_apply] at hsum
  have hsum' := pos_of_mul_pos_right hsum (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hmem : a ∈ members hG hi σ (orbit σ β) := (mem_members_iff hG hi σ _ a).mpr ⟨ha.1, rfl⟩
  rw [← Finset.add_sum_erase _ _ hmem] at hsum'
  have hsub : members hG hi σ (orbit σ β) ⊆ simpleFinset ν hG hi := fun b hb =>
    (mem_simpleFinset hG hi).mpr ((mem_members_iff hG hi σ _ b).mp hb).1
  have hrest : ∑ b ∈ (members hG hi σ (orbit σ β)).erase a,
      ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) b
        (height hi hK hρ ((c.out : rationalSubgroup F G).val * x) - p) ≤ N * U := by
    refine (Finset.sum_le_sum (g := fun _ => U) fun b hb => hup b
      ((mem_members_iff hG hi σ _ b).mp (Finset.mem_of_mem_erase hb)).1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Finset.card_erase_le).trans
      (Finset.card_le_card hsub))) hU0
  have hRa := hR β
  change N * U ≤ R * ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) a v at hRa
  simp only [map_sub, map_smul, smul_eq_mul] at hsum' hrest ⊢
  linarith

end CutoffBoundsProof

open CutoffBoundsProof in
/-- The twisted strict cutoff is measurable, bounded by one, invariant under the positive split
centre and supported on finitely many rational cosets over each compact set. -/
theorem cutoffBounds : CutoffBoundsStatement := by
  intro F _ _ G _ _ hG T i _ hi ν hν D σ I K hK hρ p A Z cut
  refine ⟨measurable_cut hG hi hν D hK hρ σ I p, fun x => ?_, fun z hz x => ?_,
    fun C hC => finite_active hG hi hν D hK hρ σ I p C hC⟩
  · rcases tauHat_eq_zero_or_one hG hi D σ I (height hi hK hρ x - p) with h | h <;>
      simp [cut, h]
  · exact congrArg (fun n : ℤ => (n : ℂ)) (cut_central hG hi D hK hρ σ I p hz x)

end Langlands.TraceFormula.GeometricKernel
