import Langlands.TraceFormula.TwistedParabolic.StableCocharacter

/-! # Exactly fixed defining cocharacters for twisted standard parabolics -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.TraceFormula.TwistedParabolic.BasedAction

open GroupScheme RelativeRootSystem FixedSubtorusReflection

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {θ : G ≅ G} (b : BasedAction i ν θ)
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)

/-- Clear denominators on the rational root span while keeping the lift
in the fixed lattice of any endomorphism fixing the coroots. -/
private theorem lift_pairings (D : RelativeRootReflectionData i)
    (φ : Module.End ℤ (cocharacterLattice T)) (hφ : ∀ a, φ (D.coroot a) = D.coroot a)
    (f : Module.Dual ℚ (relativeRootSpan i))
    (hf : f ∈ Submodule.span ℚ (Set.range fun a => corootFunctional i (D.coroot a))) :
    ∃ (x : cocharacterLattice T) (n : ℕ), 0 < n ∧ φ x = x ∧
      ∀ a : relativeRoots i, (latticePairing T a.val x : ℚ) = n * f (rootVector i a) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a,rfl⟩ := hf
    exact ⟨_,1,one_pos,hφ a,fun d => by rw [corootFunctional_rootVector, Nat.cast_one, one_mul]⟩
  | zero => exact ⟨0,1,one_pos,map_zero _,fun a => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨x,n,hn,hx,hf⟩ := hf
    obtain ⟨y,m,hm,hy,hg⟩ := hg
    refine ⟨m • x + n • y,n*m,mul_pos hn hm,?_,fun a => ?_⟩
    · rw [map_add,map_nsmul,map_nsmul,hx,hy]
    · simp only [map_add,map_nsmul,nsmul_eq_mul,Int.cast_add,Int.cast_mul,Int.cast_natCast,
        hf a,hg a,Nat.cast_mul,LinearMap.add_apply]
      ring
  | smul q f _ hf =>
    obtain ⟨x,n,hn,hx,hf⟩ := hf
    refine ⟨q.num • x,n*q.den,mul_pos hn q.den_pos,?_,fun a => ?_⟩
    · rw [map_zsmul,hx]
    · rw [map_zsmul,zsmul_eq_mul,Int.cast_mul,hf,Nat.cast_mul,LinearMap.smul_apply,
        smul_eq_mul,Int.cast_id,← Rat.den_mul_eq_num]
      ring

include hG hi in
/-- Every cocharacter has the same relative root pairings, up to a common
positive integer, as a cocharacter with finite orbit under the based action. -/
theorem exists_periodic_lift (z : cocharacterLattice T) :
    ∃ (x : cocharacterLattice T) (K n : ℕ), 0 < K ∧ 0 < n ∧ (⇑b.cocharAction)^[K] x = x ∧
      ∀ a : relativeRoots i, latticePairing T a.val x = n * latticePairing T a.val z := by
  obtain ⟨D,-⟩ := relativeRootReflectionExistence F G hG T i hi
  have hf := ArthurRelative.finite_relativeRoots hG hi
  have : Finite (relativeRoots i) := hf.to_subtype
  let e : Equiv.Perm (relativeRoots i) :=
    { toFun := fun a => ⟨b.torus.hom ≫ a.val,hom_comp_mem_relativeRoots θ b.torus b.square a.property⟩
      invFun := fun a => ⟨b.torus.inv ≫ a.val,inv_comp_mem_relativeRoots θ b.torus b.square a.property⟩
      left_inv := fun _ => Subtype.ext (Iso.inv_hom_id_assoc _ _)
      right_inv := fun _ => Subtype.ext (Iso.hom_inv_id_assoc _ _) }
  let φ : Module.End ℤ (cocharacterLattice T) := b.cocharAction.toAddMonoidHom.toIntLinearMap
  have he (a) : φ (D.coroot (e a)) = D.coroot a :=
    coroot_transport θ b.torus b.square D (relativeRealCoroot F G hG T i hi D).2.2.1 a
  have hp (k : ℕ) (a) : (φ ^ k) (D.coroot ((e ^ k) a)) = D.coroot a := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ' e, Equiv.Perm.mul_apply, Module.End.mul_apply, he, ih]
  have hfix (a) : (φ ^ orderOf e) (D.coroot a) = D.coroot a := by
    simpa only [pow_orderOf_eq_one,Equiv.Perm.one_apply] using hp (orderOf e) a
  have htop : Submodule.span ℚ (Set.range fun a => corootFunctional i (D.coroot a)) = ⊤ :=
    (D.rootPairing_isRootSystem hi.isSplitSubtorus.1 hf).span_coroot_eq_top
  obtain ⟨x,n,hn,hx,h⟩ := lift_pairings D _ hfix (corootFunctional i z) (by rw [htop]; trivial)
  refine ⟨x,orderOf e,n,orderOf_pos e,hn,?_,fun a => ?_⟩
  · rw [Module.End.pow_apply] at hx
    exact hx
  · specialize h a
    rw [corootFunctional_rootVector] at h
    exact_mod_cast h

variable (hν : IsGenericCocharacter i ν) (I : Index b.perm)

include hG hi hν in
/-- A defining cocharacter fixed on the nose, without any order assumption
on the action on the central subtorus. -/
theorem exists_fixed_standardCocharacter :
    ∃ y : cocharacterLattice T, IsStandardCocharacter i ν (roots b.perm I) y ∧ b.cocharAction y = y := by
  have hJ := roots_subset b.perm I
  have hs (a : simpleRelativeRoots i ν) : (b.perm a).val ∈ roots b.perm I ↔ a.val ∈ roots b.perm I := by
    rw [mem_roots,mem_roots,ProjectionProof.orbit_perm b a]
  obtain ⟨z,hz⟩ := (standardCocharacter F G hG T i hi ν hν _ hJ).1
  obtain ⟨x,K,n,hK,hn,hx,h⟩ := b.exists_periodic_lift hG hi z
  refine ⟨b.average K x,b.isStandardCocharacter_average hs hK ⟨hJ,?_,?_⟩,?_⟩
  · intro a ha
    rw [h ⟨a,simpleRelativeRoots_subset_relativeRoots i ν (hJ ha)⟩,hz.2.1 a ha,mul_zero]
  · intro a ha hna
    rw [h ⟨a,simpleRelativeRoots_subset_relativeRoots i ν ha⟩]
    exact mul_pos (by exact_mod_cast hn) (hz.2.2 a ha hna)
  · rw [cocharAction_average,hx,sub_self,add_zero]

/-- A choice of fixed cocharacter for this standard twisted parabolic. -/
def fixedStandardCocharacter : cocharacterLattice T :=
  (b.exists_fixed_standardCocharacter hG hi hν I).choose

theorem fixedStandardCocharacter_spec :
    IsStandardCocharacter i ν (roots b.perm I) (b.fixedStandardCocharacter hG hi hν I) ∧
    b.cocharAction (b.fixedStandardCocharacter hG hi hν I) = b.fixedStandardCocharacter hG hi hν I :=
  (b.exists_fixed_standardCocharacter hG hi hν I).choose_spec

include hG hi hν in
theorem exists_fixed_dynamic_of_index :
    ∃ χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G,
      standardParabolic i ν (roots b.perm I) = Dynamic.parabolic χ ∧
      standardLevi i ν (roots b.perm I) = Dynamic.centralizer χ ∧
      standardUnipotent i ν (roots b.perm I) = Dynamic.unipotent χ ∧ χ ≫ θ.hom = χ := by
  obtain ⟨z,hz,hfix⟩ := b.exists_fixed_standardCocharacter hG hi hν I
  obtain ⟨hp,hl,hu⟩ := (standardCocharacter F G hG T i hi ν hν _ (roots_subset b.perm I)).2 z hz
  exact ⟨_,hp,hl,hu,by rw [b.groupHom_comp_hom,hfix]⟩

end Langlands.TraceFormula.TwistedParabolic.BasedAction
