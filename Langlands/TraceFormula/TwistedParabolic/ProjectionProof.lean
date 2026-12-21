import Langlands.TraceFormula.TwistedParabolic.ProjectionStatement
import Langlands.GroupScheme.Rational.FixedSubtorusReflections
import Langlands.Geometry.Building.FiniteRealTorusSpace

/-! # Orbit means and fixed relative directions -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.TwistedParabolic

open GroupScheme GroupScheme.RealTorusSpace GroupScheme.ArthurRelative

namespace ProjectionProof

/-- On the stable summand `U`, injectivity on fixed vectors forces the fixed vectors
and the image of `1 - f` to be complementary by rank-nullity. The action on `N`
need not have finite order. -/
theorem fixed_decomposition {E Y : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup Y] [Module ℝ Y]
    (f : E →ₗ[ℝ] E) (L : E →ₗ[ℝ] Y) (U N : Submodule ℝ E)
    (stable : ∀ x ∈ U, f x ∈ U) (split : ∀ x, ∃ z ∈ U, x - z ∈ N)
    (hsurj : Function.Surjective L) (hinv : ∀ x, L (f x) = L x)
    (hN : N ≤ L.ker) (hzero : ∀ x ∈ U, f x = x → L x = 0 → x = 0) :
    Function.Bijective (L.domRestrict (U ⊓ LinearMap.ker (f - LinearMap.id))) ∧
      L.ker = N ⊔ LinearMap.range (LinearMap.id - f) := by
  let g : U →ₗ[ℝ] U := LinearMap.id - f.restrict stable
  have hg (x : U) : (g x : E) = x.val - f x := rfl
  have hfix {x : U} (hx : x ∈ g.ker) : f x = x.val :=
    (sub_eq_zero.mp ((hg x).symm.trans (congrArg Subtype.val (LinearMap.mem_ker.mp hx)))).symm
  have hle : N ⊔ LinearMap.range (LinearMap.id - f) ≤ L.ker := by
    refine sup_le hN ?_
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_sub, hinv, sub_self]
  have hd : Disjoint g.range g.ker := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨x, rfl⟩ hx
    apply Subtype.ext
    apply hzero _ (g x).property (hfix hx)
    rw [hg, map_sub, hinv, sub_self]
  have htop := Submodule.eq_top_of_disjoint _ _ g.finrank_range_add_finrank_ker.ge hd
  have hex (x : E) : ∃ w ∈ U, f w = w ∧ x - w ∈ N ⊔ LinearMap.range (LinearMap.id - f) := by
    obtain ⟨z, hz, hN'⟩ := split x
    have hmem : (⟨z,hz⟩ : U) ∈ g.range ⊔ g.ker := htop.symm ▸ Submodule.mem_top
    obtain ⟨_, ⟨y,rfl⟩, w, hw, he⟩ := Submodule.mem_sup.mp hmem
    refine ⟨w, w.property, hfix hw, Submodule.mem_sup.mpr ⟨_, hN', _, ⟨y.val, rfl⟩, ?_⟩⟩
    have he' : (g y : E) + w.val = z := congrArg Subtype.val he
    change x - z + (g y : E) = x - w.val
    rw [← he']
    abel
  refine ⟨⟨?_, ?_⟩, le_antisymm ?_ hle⟩
  · intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply hzero _ (U.sub_mem x.property.1 y.property.1)
    · rw [map_sub, sub_eq_zero.mp (LinearMap.mem_ker.mp x.property.2),
        sub_eq_zero.mp (LinearMap.mem_ker.mp y.property.2)]
      rfl
    · exact (map_sub L x.val y.val).trans (sub_eq_zero.mpr hxy)
  · intro y
    obtain ⟨x,rfl⟩ := hsurj y
    obtain ⟨w, hw, hfw, hs⟩ := hex x
    refine ⟨⟨w, hw, LinearMap.mem_ker.mpr (sub_eq_zero.mpr hfw)⟩, ?_⟩
    exact (sub_eq_zero.mp ((map_sub L x w).symm.trans (LinearMap.mem_ker.mp (hle hs)))).symm
  · intro x hx
    obtain ⟨w, hw, hfw, hs⟩ := hex x
    have hw0 := LinearMap.mem_ker.mp (hle hs)
    rw [map_sub, LinearMap.mem_ker.mp hx, zero_sub, neg_eq_zero] at hw0
    rwa [hzero w hw hfw hw0, sub_zero] at hs

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T} {θ : G ≅ G}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i) (b : BasedAction i ν θ)

local notation "Δ" => simpleRelativeRoots i ν
local notation "φ" => cocharacterMapReal b.torus.hom
local notation "c" => fun a : Δ => D.realCoroot (simpleToRelativeRoot i ν a)
local notation "ω" => weight hG hi ν D Δ

theorem identity (b : BasedAction i ν (Iso.refl G)) : b.perm = 1 ∧ b.fixedTorus = ⊤ := by
  have h : CommGroupScheme.groupHom b.torus.hom ≫ i = 𝟙 T.toGrp ≫ i := by
    rw [← b.square, Iso.refl_hom, Category.comp_id, Category.id_comp]
  have he : b.torus.hom = 𝟙 T := by
    apply congrArg Additive.ofMul
    apply Grp.hom_ext
    apply Over.OverMorphism.ext
    exact (cancel_mono i.hom.hom.left).mp (congrArg (fun q : T.toGrp ⟶ G => q.hom.hom.left) h)
  have he' : b.torus.inv = 𝟙 T := by simpa only [he, Category.comp_id] using b.torus.inv_hom_id
  constructor
  · ext a
    change b.torus.inv ≫ a.val = a.val
    rw [he', Category.id_comp]
  · have hid : cocharacterMapInt (𝟙 T) = LinearMap.id := by
      ext z
      exact Category.comp_id z
    rw [BasedAction.fixedTorus, he, cocharacterMapReal, hid, LinearMap.baseChange_id,
      sub_self, LinearMap.ker_zero]

omit [Mono i.hom.hom.left] in
theorem orbit_perm (a : Δ) : orbit b.perm (b.perm a) = orbit b.perm a :=
  Quotient.sound (Equiv.Perm.SameCycle.refl b.perm a).apply_left

omit [Mono i.hom.hom.left] in
theorem image_roots (I : Index b.perm) : b.image (roots b.perm I) = roots b.perm I := by
  ext x
  constructor
  · rintro ⟨a, ⟨ha,h⟩, rfl⟩
    exact (mem_roots b.perm I (b.perm ⟨a,ha⟩)).mpr (by rw [orbit_perm]; exact h)
  · rintro ⟨hx,h⟩
    let a := b.perm.symm ⟨x,hx⟩
    have ha : b.perm a = ⟨x,hx⟩ := b.perm.apply_symm_apply _
    refine ⟨a.val, (mem_roots b.perm I a).mpr ?_, congrArg Subtype.val ha⟩
    rw [← orbit_perm b a, ha]
    exact h

omit [Mono i.hom.hom.left] in
theorem image_simple : b.image Δ = Δ := by
  refine Set.Subset.antisymm (b.image_subset Set.Subset.rfl) ?_
  intro a ha
  exact ⟨_, (b.perm.symm ⟨a, ha⟩).property, congrArg Subtype.val (b.perm.apply_symm_apply ⟨a,ha⟩)⟩

include hG hi in
theorem map_coroot (a : Δ) : φ (c a) = c (b.perm a) := by
  let α := simpleToRelativeRoot i ν (b.perm a)
  have h := FixedSubtorusReflection.coroot_transport θ b.torus b.square D
    (relativeRealCoroot F G hG T i hi D).2.2.1 α
  have he : (⟨b.torus.hom ≫ α.val, FixedSubtorusReflection.hom_comp_mem_relativeRoots
      θ b.torus b.square α.property⟩ : relativeRoots i) = simpleToRelativeRoot i ν a :=
    Subtype.ext (Iso.hom_inv_id_assoc _ _)
  rw [he] at h
  simp only [RelativeRootReflectionData.realCoroot, cocharacterMapReal_tmul, h, α]

omit [Mono i.hom.hom.left] in
theorem map_aSpace {K : Set (characterLattice T)} (hs : b.image K = K)
    (v : V T) (hv : v ∈ aSpace T K) : φ v ∈ aSpace T K := by
  rw [aSpace, mem_rootAnnihilator, ← hs]
  rintro _ ⟨a,ha,rfl⟩
  rw [eval_eq_pair]
  have h := (mem_rootAnnihilator K v).mp hv a ha
  rw [eval_eq_pair] at h
  exact (pair_congr b.torus _ v).trans h

include hG hi in
theorem map_span {K : Set (characterLattice T)} (hK : K ⊆ Δ) (hs : b.image K = K)
    (v : V T) (hv : v ∈ corootSubspace D K) : φ v ∈ corootSubspace D K := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α,hα,rfl⟩ := hx
    let a : Δ := ⟨α.val, hK hα⟩
    change φ (c a) ∈ _
    rw [map_coroot hG hi D b]
    refine Submodule.subset_span ⟨simpleToRelativeRoot i ν (b.perm a), ?_, rfl⟩
    change (b.perm a).val ∈ K
    rw [← hs]
    exact ⟨_, hα, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

local notation "πₐ" => levelProjection hG hi ν D
local notation "J₀" => roots b.perm
local notation "L₀" => project hG hi D b.perm

omit [Mono i.hom.hom.left] in
theorem mem_fixed (x : V T) : x ∈ b.fixedTorus ↔ φ x = x := by
  rw [BasedAction.fixedTorus, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero]

include hν in
theorem fixed_level {K : Set (characterLattice T)} (hK : K ⊆ Δ) (hs : b.image K = K)
    {x : V T} (hx : x ∈ b.fixedTorus) : πₐ K x ∈ b.fixedTorus := by
  have hy := levelProjection_mem_rootAnnihilator hG hi D hν hK x
  have hz := sub_levelProjection_mem_span hG hi (ν := ν) D K x
  have hz' := map_span hG hi D b hK hs _ hz
  rw [map_sub, (mem_fixed b x).mp hx] at hz'
  rw [mem_fixed, ← sub_eq_zero]
  refine Submodule.disjoint_def.mp (isCompl_corootSubspace_aSpace hG hi hν D hK).disjoint _
    ?_ (Submodule.sub_mem _ (map_aSpace b hs _ hy) hy)
  simpa only [sub_sub_sub_cancel_left] using (corootSubspace D K).sub_mem hz hz'

include hG hi hν in
theorem fixed_sum {J K : Set (characterLattice T)} (hJK : J ⊆ K) (hK : K ⊆ Δ)
    (hs : b.image K = K) : Disjoint (b.fixedA K) (b.fixedRelative D J K) ∧
    b.fixedA K ⊔ b.fixedRelative D J K = b.fixedA J := by
  have hle : aSpace T K ≤ aSpace T J := fun x hx => (mem_rootAnnihilator J x).mpr
    fun a ha => (mem_rootAnnihilator K x).mp hx a (hJK ha)
  refine ⟨(disjoint_aSpace_relativeSpace hG hi hν D hJK hK).mono inf_le_left inf_le_left,
    le_antisymm (sup_le (fun _ hx => ⟨hle hx.1, hx.2⟩) (fun _ hx => ⟨hx.1.1, hx.2⟩)) ?_⟩
  intro x hx
  have hy := levelProjection_mem_rootAnnihilator hG hi D hν hK x
  have hf := fixed_level hG hi hν D b hK hs hx.2
  exact Submodule.mem_sup.mpr ⟨πₐ K x, ⟨hy,hf⟩, x - πₐ K x,
    ⟨⟨Submodule.sub_mem _ hx.1 (hle hy), sub_levelProjection_mem_span hG hi D K x⟩,
      b.fixedTorus.sub_mem hx.2 hf⟩, add_sub_cancel _ _⟩

include hν in
theorem level_diff {J : Set (characterLattice T)} (hJ : J ⊆ Δ) (x : V T) :
    πₐ J x - πₐ Δ x ∈ relativeSpace D J Δ ∧
    x - (πₐ J x - πₐ Δ x) ∈ corootSubspace D J ⊔ aSpace T Δ := by
  have hj := levelProjection_mem_rootAnnihilator hG hi D hν hJ x
  have hd := levelProjection_mem_rootAnnihilator hG hi D hν (Set.Subset.rfl : Δ ⊆ Δ) x
  have hy := sub_levelProjection_mem_span hG hi (ν := ν) D J x
  have hz := sub_levelProjection_mem_span hG hi (ν := ν) D Δ x
  have hle : corootSubspace D J ≤ corootSubspace D Δ :=
    Submodule.span_mono (Set.image_mono (fun _ ha => hJ ha))
  refine ⟨⟨Submodule.sub_mem _ hj ((mem_rootAnnihilator J _).mpr fun a ha =>
    (mem_rootAnnihilator Δ _).mp hd a (hJ ha)), ?_⟩, Submodule.mem_sup.mpr
      ⟨_, hy, _, hd, by abel⟩⟩
  change πₐ J x - πₐ Δ x ∈ corootSubspace D Δ
  simpa only [sub_sub_sub_cancel_left] using (corootSubspace D Δ).sub_mem hz (hle hy)

omit [Mono i.hom.hom.left] in
theorem orbit_out (o : Orbit b.perm) : orbit b.perm o.out = o := Quotient.out_eq o

theorem mem_members (o : Orbit b.perm) (a : Δ) :
    a.val ∈ members hG hi b.perm o ↔ orbit b.perm a = o := by
  rw [members, Set.Finite.mem_toFinset, mem_roots, Set.mem_singleton_iff]

theorem card_ne (o : Orbit b.perm) : ((members hG hi b.perm o).card : ℝ) ≠ 0 := by
  exact_mod_cast Finset.card_ne_zero.mpr
    ⟨_, (mem_members hG hi b o o.out).mpr (orbit_out b o)⟩

include hν in
theorem mean_coroot (o : Orbit b.perm) (a : Δ) :
    orbitWeight hG hi D b.perm o (c a) =
      if orbit b.perm a = o then ((members hG hi b.perm o).card : ℝ)⁻¹ else 0 := by
  rw [orbitWeight, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  have hsum : ∑ y ∈ members hG hi b.perm o, ω y (c a) =
      ∑ y ∈ members hG hi b.perm o, (if y = a.val then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [members, Set.Finite.mem_toFinset] at hy
    exact weight_coroot hG hi D hν Set.Subset.rfl (roots_subset _ _ hy)
      (simpleToRelativeRoot i ν a) a.property
  rw [hsum, Finset.sum_ite_eq']
  by_cases he : orbit b.perm a = o <;> simp [mem_members, he]

include hν in
theorem project_surjective (I : Index b.perm) : Function.Surjective (L₀ I) := by
  have : Finite Δ := ((finite_relativeRoots hG hi).subset
    (simpleRelativeRoots_subset_relativeRoots i ν)).to_subtype
  let := Fintype.ofFinite (↥(Iᶜ : Set (Orbit b.perm)))
  intro y
  refine ⟨∑ o : ↥(Iᶜ : Set (Orbit b.perm)),
    (y o * (members hG hi b.perm o.val).card) • c o.val.out, ?_⟩
  funext o
  change orbitWeight hG hi D b.perm o.val _ = _
  rw [map_sum, Finset.sum_eq_single o]
  · rw [map_smul, mean_coroot hG hi hν, orbit_out, ite_eq_left rfl, smul_eq_mul, mul_assoc,
      mul_inv_cancel₀ (card_ne hG hi b o.val), mul_one]
  · intro p _ hp
    rw [map_smul, mean_coroot hG hi hν, orbit_out, ite_eq_right (mt Subtype.ext hp), smul_zero]
  · simp

include hν in
theorem project_zero (I : Index b.perm) :
    corootSubspace D (J₀ I) ⊔ aSpace T Δ ≤ LinearMap.ker (L₀ I) := by
  refine sup_le (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨α,hα,rfl⟩
    let a : Δ := ⟨α.val, roots_subset _ _ hα⟩
    have ha := (mem_roots b.perm I a).mp hα
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    funext o
    change orbitWeight hG hi D b.perm o.val (c a) = 0
    have hne : orbit b.perm a ≠ o.val := fun e => o.property (e ▸ ha)
    rw [mean_coroot hG hi hν, ite_eq_right hne]
  · intro x hx
    rw [LinearMap.mem_ker]
    funext o
    change orbitWeight hG hi D b.perm o.val x = 0
    simp only [orbitWeight, LinearMap.smul_apply, LinearMap.sum_apply,
      weight_eq_zero_of_mem_rootAnnihilator hG hi ν D Δ _ hx, Finset.sum_const_zero, smul_zero]

include hν in
theorem project_invariant (I : Index b.perm) (x : V T) : L₀ I (φ x) = L₀ I x := by
  have htop := (isCompl_corootSubspace_aSpace hG hi hν D (Set.Subset.rfl : Δ ⊆ Δ)).sup_eq_top
  have hx : x ∈ corootSubspace D Δ ⊔ aSpace T Δ := htop.symm ▸ Submodule.mem_top
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  clear hx
  have hc : aSpace T Δ ≤ LinearMap.ker (L₀ I) := le_sup_right.trans (project_zero hG hi hν D b I)
  rw [map_add, map_add, map_add, LinearMap.mem_ker.mp (hc hz),
    LinearMap.mem_ker.mp (hc (map_aSpace b (image_simple b) z hz)), add_zero, add_zero]
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α,hα,rfl⟩ := hx
    let a : Δ := ⟨α.val,hα⟩
    funext o
    change orbitWeight hG hi D b.perm o.val (φ (c a)) = orbitWeight hG hi D b.perm o.val (c a)
    rw [map_coroot hG hi D b, mean_coroot hG hi hν, mean_coroot hG hi hν, orbit_perm]
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, map_add]
  | smul r x _ hx => rw [map_smul, map_smul, hx, map_smul]

include hν in
theorem weight_perm (a : Δ) {x : V T} (hx : x ∈ corootSubspace D Δ) :
    ω (b.perm a).val (φ x) = ω a.val x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α,hα,rfl⟩ := hx
    let d : Δ := ⟨α.val,hα⟩
    change ω (b.perm a).val (φ (c d)) = ω a.val (c d)
    rw [map_coroot hG hi D b, weight_coroot hG hi D hν Set.Subset.rfl (b.perm a).property _
        (b.perm d).property, weight_coroot hG hi D hν Set.Subset.rfl a.property _ d.property]
    have he : (b.perm a).val = (b.perm d).val ↔ a.val = d.val :=
      ⟨fun h => congrArg Subtype.val (b.perm.injective (Subtype.ext h)),
       fun h => congrArg (fun t => (b.perm t).val) (Subtype.ext h)⟩
    exact if_congr he rfl rfl
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, map_add]
  | smul r x _ hx => rw [map_smul, map_smul, hx, map_smul]

include hν in
theorem weight_fixed {x : V T} (hx : x ∈ corootSubspace D Δ) (hf : x ∈ b.fixedTorus)
    (a : Δ) : ω a.val x = orbitWeight hG hi D b.perm (orbit b.perm a) x := by
  have : Finite Δ := ((finite_relativeRoots hG hi).subset
    (simpleRelativeRoots_subset_relativeRoots i ν)).to_subtype
  have hstep (d : Δ) : ω (b.perm d).val x = ω d.val x := by
    simpa only [(mem_fixed b x).mp hf] using weight_perm hG hi hν D b d hx
  have he (n : ℕ) : ω ((b.perm ^ n) a).val x = ω a.val x := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
  let s := members hG hi b.perm (orbit b.perm a)
  have hsum : ∑ y ∈ s, ω y x = ∑ _y ∈ s, ω a.val x := by
    refine Finset.sum_congr rfl fun y hy => ?_
    have hy' : y ∈ Δ := roots_subset b.perm {orbit b.perm a}
      (by simpa only [s, members, Set.Finite.mem_toFinset] using hy)
    have ho := (mem_members hG hi b _ ⟨y,hy'⟩).mp hy
    have hcy : b.perm.SameCycle a ⟨y,hy'⟩ := Quotient.exact ho.symm
    obtain ⟨n,hn⟩ := hcy.exists_nat_pow_eq
    exact (congrArg (fun t : Δ => ω t.val x) hn.symm).trans (he n)
  rw [orbitWeight, LinearMap.smul_apply, LinearMap.sum_apply, hsum, Finset.sum_const,
    nsmul_eq_mul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (card_ne hG hi b _), one_mul]

include hν in
theorem expansion [Fintype Δ] {x : V T} (hx : x ∈ corootSubspace D Δ) :
    x = ∑ a : Δ, (ω a.val x) • c a := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α,hα,rfl⟩ := hx
    let a : Δ := ⟨α.val,hα⟩
    rw [Finset.sum_eq_single a]
    · rw [weight_coroot hG hi D hν Set.Subset.rfl a.property α hα, ite_eq_left rfl, one_smul]
    · intro d _ hd
      have hne : d.val ≠ α.val := fun h => hd (Subtype.ext h)
      rw [weight_coroot hG hi D hν Set.Subset.rfl d.property α hα, ite_eq_right hne, zero_smul]
    · simp
  | zero => simp only [map_zero, zero_smul, Finset.sum_const_zero]
  | add x y _ _ hx hy =>
    simp only [map_add, add_smul, Finset.sum_add_distrib, ← hx, ← hy]
  | smul r x _ hx =>
    simp only [map_smul, smul_assoc, ← Finset.smul_sum, ← hx]

include hν in
theorem fixed_zero (I : Index b.perm) (x : V T) (hx : x ∈ relativeSpace D (J₀ I) Δ)
    (hf : φ x = x) (hL : L₀ I x = 0) : x = 0 := by
  have : Finite Δ := ((finite_relativeRoots hG hi).subset
    (simpleRelativeRoots_subset_relativeRoots i ν)).to_subtype
  let := Fintype.ofFinite Δ
  apply Submodule.disjoint_def.mp (isCompl_corootSubspace_aSpace hG hi hν D
    (roots_subset _ I)).disjoint x _ hx.1
  rw [expansion hG hi hν D hx.2]
  refine Submodule.sum_mem _ fun a _ => ?_
  by_cases ha : a.val ∈ J₀ I
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨simpleToRelativeRoot i ν a, ha, rfl⟩)
  · have ho := mt (mem_roots b.perm I a).mpr ha
    have hm : orbitWeight hG hi D b.perm (orbit b.perm a) x = 0 :=
      congrFun hL ⟨orbit b.perm a, ho⟩
    rw [weight_fixed hG hi hν D b hx.2 ((mem_fixed b x).mpr hf), hm, zero_smul]
    exact Submodule.zero_mem _

include hν in
theorem bijective_ker (I : Index b.perm) :
    Function.Bijective ((L₀ I).domRestrict (b.fixedRelative D (J₀ I) Δ)) ∧
      LinearMap.ker (L₀ I) = corootSubspace D (J₀ I) ⊔ aSpace T Δ ⊔
        LinearMap.range (LinearMap.id - φ) := by
  have : Module.Finite ℝ (V T) := hi.isSplitSubtorus.1.finite_realCocharacterSpace
  refine fixed_decomposition φ (L₀ I) (relativeSpace D (J₀ I) Δ)
    (corootSubspace D (J₀ I) ⊔ aSpace T Δ) ?_ ?_ (project_surjective hG hi hν D b I)
    (project_invariant hG hi hν D b I) (project_zero hG hi hν D b I)
    (fixed_zero hG hi hν D b I)
  · intro x hx
    exact ⟨map_aSpace b (image_roots b I) _ hx.1,
      map_span hG hi D b Set.Subset.rfl (image_simple b) _ hx.2⟩
  · intro x
    exact ⟨_, level_diff hG hi hν D (roots_subset b.perm I) x⟩

include hν in
theorem strict_eq (I : Index b.perm) {v w : V T} (hw : w ∈ b.fixedRelative D (J₀ I) Δ)
    (he : L₀ I w = L₀ I v) : TwistedParabolic.tauHat hG hi D b.perm I v =
      ArthurRelative.tauHat hG hi ν D (J₀ I) Δ w := by
  unfold TwistedParabolic.tauHat strict
  rw [ArthurRelative.tauHat_eq hG hi D _ Set.Subset.rfl, ← he]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · intro h a ha
    let d : Δ := ⟨a,ha.1⟩
    rw [weight_fixed hG hi hν D b hw.1.2 hw.2 d]
    exact h ⟨orbit b.perm d, mt (mem_roots b.perm I d).mpr ha.2⟩
  · intro h o
    have hn : o.val.out.val ∉ J₀ I := by
      rw [mem_roots, orbit_out]
      exact o.property
    have hp := h o.val.out.val ⟨o.val.out.property, hn⟩
    rw [weight_fixed hG hi hν D b hw.1.2 hw.2, orbit_out] at hp
    exact hp

include hν in
theorem ordinary (I : Index b.perm) {v w : V T} (hw : w ∈ b.fixedRelative D (J₀ I) Δ)
    (he : L₀ I w = L₀ I v) (hv : v ∈ b.fixedTorus) : w = πₐ (J₀ I) v - πₐ Δ v := by
  obtain ⟨hu, hn⟩ := level_diff hG hi hν D (roots_subset b.perm I) v
  have hf := b.fixedTorus.sub_mem
    (fixed_level hG hi hν D b (roots_subset b.perm I) (image_roots b I) hv)
    (fixed_level hG hi hν D b Set.Subset.rfl (image_simple b) hv)
  have hL := LinearMap.mem_ker.mp (project_zero hG hi hν D b I hn)
  rw [map_sub, sub_eq_zero] at hL
  have eq : (⟨w,hw⟩ : b.fixedRelative D (J₀ I) Δ) = ⟨_,hu,hf⟩ :=
    (bijective_ker hG hi hν D b I).1.1 (he.trans hL)
  exact congrArg Subtype.val eq

end ProjectionProof

open ProjectionProof

/-- The orbit coordinates give the fixed relative projection, with its kernel,
dimension and strict dual cone. -/
theorem projection : ProjectionStatement.{u} := by
  intro F _ _ G _ hG T i _ hi ν hν
  obtain ⟨D₀,-⟩ := relativeRootReflectionExistence F G hG T i hi
  refine ⟨⟨D₀⟩, ?_⟩
  intro D θ b
  constructor
  · rintro rfl
    exact ProjectionProof.identity b
  intro I
  have : Finite (simpleRelativeRoots i ν) := ((finite_relativeRoots hG hi).subset
    (simpleRelativeRoots_subset_relativeRoots i ν)).to_subtype
  obtain ⟨hb, hk⟩ := bijective_ker hG hi hν D b I
  refine ⟨fun _ hJK hK hs => fixed_sum hG hi hν D b hJK hK hs,
    (LinearEquiv.ofBijective _ hb).finrank_eq.trans (finrank_relative b.perm I), hb, hk, ?_⟩
  intro v w hw he
  refine ⟨?_, strict_eq hG hi hν D b I hw he, ordinary hG hi hν D b I hw he⟩
  intro a ha
  exact (weight_fixed hG hi hν D b hw.1.2 hw.2 a).trans
    (congrFun he ⟨orbit b.perm a, mt (mem_roots b.perm I a).mpr ha⟩)

end Langlands.TraceFormula.TwistedParabolic
