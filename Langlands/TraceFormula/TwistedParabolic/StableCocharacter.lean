import Langlands.TraceFormula.TwistedParabolic.ProjectionProof
import Langlands.GroupScheme.Rational.StandardCocharacterProof
import Langlands.GroupScheme.Rational.TorusCentralizer
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.Dynamic.UnipotentRationalFiltration
import Langlands.GroupScheme.Rational.SemigroupProductIsoTransport
import Langlands.GroupScheme.Rational.SplitTorusRationalDetection
import Langlands.GroupScheme.HomConjugacy

/-! # Standard cocharacters whose conjugation action is stable under a based automorphism -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedParabolic

open GroupScheme

section Central

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

/-- A cocharacter that pairs trivially with every simple root has central image. -/
theorem commute_of_isStandardCocharacter_simple (hG : IsConnectedReductive G)
    [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    {δ : cocharacterLattice T}
    (hδ : IsStandardCocharacter i ν (simpleRelativeRoots i ν) δ)
    {U : Over (Spec (CommRingCat.of F))} (g : U ⟶ G.X)
    (t : U ⟶ (Gm (Spec (CommRingCat.of F))).X) :
    Commute g (t ≫ (CommGroupScheme.groupHom δ ≫ i).hom.hom) := by
  have h0 : IsStandardCocharacter i ν (simpleRelativeRoots i ν) 0 :=
    ⟨subset_rfl, fun α _ => map_zero _, fun α hα h => (h hα).elim⟩
  have hc := (standardCocharacter F G hG T i hi ν hν _ subset_rfl).2
  have hEq : Dynamic.centralizer (CommGroupScheme.groupHom δ ≫ i) =
      Dynamic.centralizer (CommGroupScheme.groupHom (0 : cocharacterLattice T) ≫ i) :=
    (hc δ hδ).2.1.symm.trans (hc 0 h0).2.1
  have hg : g ∈ (Dynamic.centralizer (CommGroupScheme.groupHom δ ≫ i)).carrier U := by
    rw [hEq, Dynamic.mem_centralizer]
    have h1 : snd U (Gm (Spec (CommRingCat.of F))).X ≫
        (CommGroupScheme.groupHom (0 : cocharacterLattice T) ≫ i).hom.hom = 1 := by
      rw [Grp.comp_hom_hom, ← Category.assoc, comp_groupHom_zero, MonObj.one_comp]
    rw [Dynamic.orbit, h1, one_mul, inv_one, mul_one]
  rw [← torusCentralizer_gm_eq_dynamicCentralizer, mem_torusCentralizer] at hg
  simpa using hg U (𝟙 U) t

end Central

namespace BasedAction

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}
  {θ : G ≅ G} (b : BasedAction i ν θ)

/-- The automorphism of the cocharacter lattice induced by the torus automorphism. -/
def cocharAction : cocharacterLattice T ≃+ cocharacterLattice T :=
  cocharacterLattice.congr b.torus

theorem cocharAction_apply (ζ : cocharacterLattice T) :
    b.cocharAction ζ = ζ ≫ b.torus.hom := rfl

theorem pairing_perm (a : simpleRelativeRoots i ν) (ζ : cocharacterLattice T) :
    latticePairing T (b.perm a).val (b.cocharAction ζ) = latticePairing T a.val ζ := by
  rw [perm_val]
  exact latticePairing_congr b.torus a.val ζ

theorem pairing_pow_iterate (a : simpleRelativeRoots i ν) (ζ : cocharacterLattice T) (k : ℕ) :
    latticePairing T ((b.perm ^ k) a).val ((⇑b.cocharAction)^[k] ζ) =
      latticePairing T a.val ζ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', pairing_perm, ih]

theorem pairing_iterate (a : simpleRelativeRoots i ν) (ζ : cocharacterLattice T) (k : ℕ) :
    latticePairing T a.val ((⇑b.cocharAction)^[k] ζ) =
      latticePairing T ((b.perm ^ k).symm a).val ζ := by
  conv_lhs => rw [← Equiv.apply_symm_apply (b.perm ^ k) a]
  exact b.pairing_pow_iterate _ ζ k

theorem mem_pow_iff {J : Set (characterLattice T)}
    (hJ : ∀ a : simpleRelativeRoots i ν, (b.perm a).val ∈ J ↔ a.val ∈ J) (k : ℕ)
    (a : simpleRelativeRoots i ν) : ((b.perm ^ k) a).val ∈ J ↔ a.val ∈ J := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hJ, ih]

/-- The sum of the first `K` iterates of the action on cocharacters. -/
def average (K : ℕ) (ζ : cocharacterLattice T) : cocharacterLattice T :=
  ∑ k ∈ Finset.range K, (⇑b.cocharAction)^[k] ζ

theorem isStandardCocharacter_average {J : Set (characterLattice T)}
    (hJ : ∀ a : simpleRelativeRoots i ν, (b.perm a).val ∈ J ↔ a.val ∈ J) {K : ℕ} (hK : 0 < K)
    {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν J ζ) :
    IsStandardCocharacter i ν J (b.average K ζ) := by
  refine ⟨hζ.1, fun α hα => ?_, fun α hα hαJ => ?_⟩
  · rw [average, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [show α = (⟨α, hζ.1 hα⟩ : simpleRelativeRoots i ν).val from rfl, b.pairing_iterate]
    refine hζ.2.1 _ ((b.mem_pow_iff hJ k _).mp ?_)
    rwa [Equiv.apply_symm_apply]
  · rw [average, map_sum]
    refine Finset.sum_pos (fun k _ => ?_) (Finset.nonempty_range_iff.mpr hK.ne')
    rw [show α = (⟨α, hα⟩ : simpleRelativeRoots i ν).val from rfl, b.pairing_iterate]
    refine hζ.2.2 _ (Subtype.property _) fun h => hαJ ?_
    have := (b.mem_pow_iff hJ k ((b.perm ^ k).symm ⟨α, hα⟩)).mpr h
    rwa [Equiv.apply_symm_apply] at this

theorem cocharAction_average (K : ℕ) (ζ : cocharacterLattice T) :
    b.cocharAction (b.average K ζ) = b.average K ζ + ((⇑b.cocharAction)^[K] ζ - ζ) := by
  have h : ∀ n, b.cocharAction (b.average n ζ) + ζ =
      b.average n ζ + (⇑b.cocharAction)^[n] ζ := by
    intro n
    induction n with
    | zero => simp [average]
    | succ n ih =>
      rw [average, Finset.sum_range_succ, map_add, ← average, Function.iterate_succ_apply',
        add_right_comm, ih]
  rw [← add_sub_assoc]
  exact eq_sub_of_add_eq (h K)

/-- A standard cocharacter of a stable set of simple roots can be averaged along the
permutation of simple roots: its image under the action differs from it by a cocharacter
that pairs trivially with every simple root. -/
theorem exists_stable_standardCocharacter (hG : IsConnectedReductive G)
    [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    {J : Set (characterLattice T)} (hJΔ : J ⊆ simpleRelativeRoots i ν)
    (hJ : ∀ a : simpleRelativeRoots i ν, (b.perm a).val ∈ J ↔ a.val ∈ J) :
    ∃ ζ δ : cocharacterLattice T, IsStandardCocharacter i ν J ζ ∧
      IsStandardCocharacter i ν (simpleRelativeRoots i ν) δ ∧
      b.cocharAction ζ = ζ + δ := by
  obtain ⟨ζ, hζ⟩ := (standardCocharacter F G hG T i hi ν hν J hJΔ).1
  have : Finite (simpleRelativeRoots i ν) := ((ArthurRelative.finite_relativeRoots hG hi).subset
    (simpleRelativeRoots_subset_relativeRoots i ν)).to_subtype
  refine ⟨b.average (orderOf b.perm) ζ, _, b.isStandardCocharacter_average hJ
    (orderOf_pos b.perm) hζ, ⟨subset_rfl, fun α hα => ?_, fun α hα h => (h hα).elim⟩,
    b.cocharAction_average _ ζ⟩
  rw [map_sub, show α = (⟨α, hα⟩ : simpleRelativeRoots i ν).val from rfl, b.pairing_iterate,
    pow_orderOf_eq_one]
  exact sub_self _

theorem groupHom_comp_hom (ζ : cocharacterLattice T) :
    (CommGroupScheme.groupHom ζ ≫ i) ≫ θ.hom =
      CommGroupScheme.groupHom (b.cocharAction ζ) ≫ i := by
  rw [Category.assoc, b.square, ← Category.assoc]
  rfl

/-- On points, the automorphism carries the value of a cocharacter to the value of its image. -/
theorem comp_groupHom_comp_hom (ζ δ : cocharacterLattice T) (h : b.cocharAction ζ = ζ + δ)
    {U : Over (Spec (CommRingCat.of F))} (t : U ⟶ (Gm (Spec (CommRingCat.of F))).X) :
    (t ≫ (CommGroupScheme.groupHom ζ ≫ i).hom.hom) ≫ θ.hom.hom.hom =
      (t ≫ (CommGroupScheme.groupHom ζ ≫ i).hom.hom) *
        (t ≫ (CommGroupScheme.groupHom δ ≫ i).hom.hom) := by
  rw [Category.assoc, ← Grp.comp_hom_hom, b.groupHom_comp_hom, h, Grp.comp_hom_hom,
    ← Category.assoc, comp_groupHom_add, MonObj.mul_comp, Grp.comp_hom_hom, Grp.comp_hom_hom,
    Category.assoc, Category.assoc]

end BasedAction

section Points

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- An automorphism that moves a rational point by a central factor commutes with the
inner automorphism of that point. -/
theorem innerIso_hom_comm_of_central (θ : G ≅ G)
    {c z : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} (hθ : c ≫ θ.hom.hom.hom = c * z)
    (hz : ∀ (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ G.X),
      Commute (G.constantPoint z U) x) :
    (G.innerIso c).hom ≫ θ.hom = θ.hom ≫ (G.innerIso c).hom := by
  refine hom_ext_points fun U x => ?_
  have hc : G.constantPoint c U ≫ θ.hom.hom.hom =
      G.constantPoint c U * G.constantPoint z U := by
    rw [← constantPoint_mul, ← hθ]
    exact Category.assoc _ _ _
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc, comp_innerIso_hom,
    comp_innerIso_hom, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, hc, mul_inv_rev,
    mul_assoc (G.constantPoint c U), (hz U _).eq]
  group

variable (θ : G ≅ G) (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)

/-- If the automorphism moves every value of a cocharacter by a central factor, then it
commutes with the inner automorphism of every rational value of the cocharacter. -/
theorem innerIso_comp_hom_comm
    (hχ : ∀ (U : Over (Spec (CommRingCat.of F)))
      (t : U ⟶ (Gm (Spec (CommRingCat.of F))).X) (x : U ⟶ G.X),
      Commute x ((t ≫ χ.hom.hom)⁻¹ * ((t ≫ χ.hom.hom) ≫ θ.hom.hom.hom)))
    (t : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ (Gm (Spec (CommRingCat.of F))).X) :
    (G.innerIso (t ≫ χ.hom.hom)).hom ≫ θ.hom = θ.hom ≫ (G.innerIso (t ≫ χ.hom.hom)).hom := by
  refine innerIso_hom_comm_of_central θ (mul_inv_cancel_left _ _).symm fun U x => ?_
  unfold GroupScheme.constantPoint
  rw [MonObj.comp_mul, GrpObj.comp_inv]
  simp only [← Category.assoc]
  exact (hχ U _ x).symm

/-- An automorphism that moves every value of a cocharacter by a central factor is
equivariant for the conjugation action of the cocharacter. -/
theorem isEquivariant_conjugation
    (hχ : ∀ (U : Over (Spec (CommRingCat.of F)))
      (t : U ⟶ (Gm (Spec (CommRingCat.of F))).X) (x : U ⟶ G.X),
      Commute x ((t ≫ χ.hom.hom)⁻¹ * ((t ≫ χ.hom.hom) ≫ θ.hom.hom.hom))) :
    CoordinateWeights.IsEquivariant (AutomorphicAction.conjugation χ)
      (AutomorphicAction.conjugation χ) θ.hom.hom.hom := by
  intro U s g
  have hz : (s ≫ χ.hom.hom) ≫ θ.hom.hom.hom = (s ≫ χ.hom.hom) *
      ((s ≫ χ.hom.hom)⁻¹ * ((s ≫ χ.hom.hom) ≫ θ.hom.hom.hom)) :=
    (mul_inv_cancel_left _ _).symm
  rw [AutomorphicAction.conjugation_act, AutomorphicAction.conjugation_act, MonObj.mul_comp,
    MonObj.mul_comp, GrpObj.inv_comp, hz, mul_inv_rev, mul_assoc (s ≫ χ.hom.hom),
    (hχ U s (g ≫ θ.hom.hom.hom)).symm.eq]
  group

/-- An automorphism equivariant for the conjugation action of a cocharacter preserves every
step of the rational filtration of its unipotent subgroup. -/
theorem comp_mem_rationalFiltration [IsAffineHom G.X.hom]
    (he : CoordinateWeights.IsEquivariant (AutomorphicAction.conjugation χ)
      (AutomorphicAction.conjugation χ) θ.hom.hom.hom) {r : ℕ}
    {p : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X}
    (hp : p ∈ Dynamic.GradedCoordinates.rationalFiltration G χ r) :
    p ≫ θ.hom.hom.hom ∈ Dynamic.GradedCoordinates.rationalFiltration G χ r := by
  unfold Dynamic.GradedCoordinates.rationalFiltration RelativeRoot.weightFiltration at hp ⊢
  rw [← RelativeRoot.semigroupSubgroup_map_equivariant_iso _ _ θ he]
  exact ⟨p, hp, rfl⟩

/-- Over an infinite field, a rational point commuting with every rational value of a
cocharacter lies in its dynamic centralizer. -/
theorem mem_dynamicCentralizer_of_forall_commute [Infinite F] [IsAffine G.X.left]
    {g : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X}
    (hg : ∀ t : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ (Gm (Spec (CommRingCat.of F))).X,
      Commute g (t ≫ χ.hom.hom)) :
    g ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) := by
  rw [← torusCentralizer_gm_eq_dynamicCentralizer, mem_torusCentralizer_base_iff]
  apply Grp.hom_ext
  apply isSplitTorus_gm.hom_ext_kpoints
  intro t
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self, (hg t).eq,
    mul_inv_cancel_right]

end Points

namespace BasedAction

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {θ : G ≅ G} (b : BasedAction i ν θ)

/-- For the Levi roots of a twisted standard parabolic, the three standard subgroups are the
dynamic subgroups of one cocharacter of `G` whose values the automorphism moves only by
central factors. -/
theorem exists_dynamic_of_index (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) (I : Index b.perm) :
    ∃ χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G,
      standardParabolic i ν (roots b.perm I) = Dynamic.parabolic χ ∧
      standardLevi i ν (roots b.perm I) = Dynamic.centralizer χ ∧
      standardUnipotent i ν (roots b.perm I) = Dynamic.unipotent χ ∧
      ∀ (U : Over (Spec (CommRingCat.of F))) (t : U ⟶ (Gm (Spec (CommRingCat.of F))).X)
        (x : U ⟶ G.X), Commute x ((t ≫ χ.hom.hom)⁻¹ * ((t ≫ χ.hom.hom) ≫ θ.hom.hom.hom)) := by
  have hJΔ : roots b.perm I ⊆ simpleRelativeRoots i ν := roots_subset b.perm I
  have hJ : ∀ a : simpleRelativeRoots i ν,
      (b.perm a).val ∈ roots b.perm I ↔ a.val ∈ roots b.perm I := by
    intro a
    rw [mem_roots, mem_roots, ProjectionProof.orbit_perm b a]
  obtain ⟨ζ, δ, hζ, hδ, h⟩ := b.exists_stable_standardCocharacter hG hi hν hJΔ hJ
  obtain ⟨h1, h2, h3⟩ := (standardCocharacter F G hG T i hi ν hν _ hJΔ).2 ζ hζ
  refine ⟨_, h1, h2, h3, fun U t x => ?_⟩
  rw [b.comp_groupHom_comp_hom ζ δ h t, inv_mul_cancel_left]
  exact commute_of_isStandardCocharacter_simple hG hi hν hδ x t

end BasedAction

end Langlands.TraceFormula.TwistedParabolic
