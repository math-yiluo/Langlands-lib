import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylTwist
import Langlands.GroupScheme.Reductive.RootDatumTorusTransport
import Langlands.GroupScheme.Reductive.RootDatumSubgroupCoroots

/-! # Products of orthogonal reflections along an orbit of a torus automorphism -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u v

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WeylFolding

variable {k : Type u} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}

/-- The endomorphisms `χ ≫ ν` of a torus multiply like matrix units. -/
theorem comp_comp_eq_zero (χ χ' : characterLattice T) (ν ν' : cocharacterLattice T)
    (h : latticePairing T χ' ν = 0) : (χ ≫ ν) ≫ (χ' ≫ ν') = 0 := by
  have e : ν ≫ χ' = 0 := by
    rw [eq_gmEndEquiv_zsmul k (ν ≫ χ')]
    change latticePairing T χ' ν • 𝟙 _ = 0
    rw [h, zero_smul]
  rw [Category.assoc, ← Category.assoc ν, e, Limits.zero_comp, Limits.comp_zero]

/-- Iterating `χ ↦ g ≫ χ` is additive. -/
theorem iterate_comp_add {X Y : CommGroupScheme (Spec (CommRingCat.of k))} (g : X ⟶ X)
    (n : ℕ) (χ χ' : X ⟶ Y) :
    (fun x : X ⟶ Y => g ≫ x)^[n] (χ + χ') =
      (fun x : X ⟶ Y => g ≫ x)^[n] χ + (fun x : X ⟶ Y => g ≫ x)^[n] χ' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, Preadditive.comp_add]

theorem iterate_comp_sub {X Y : CommGroupScheme (Spec (CommRingCat.of k))} (g : X ⟶ X)
    (n : ℕ) (χ χ' : X ⟶ Y) :
    (fun x : X ⟶ Y => g ≫ x)^[n] (χ - χ') =
      (fun x : X ⟶ Y => g ≫ x)^[n] χ - (fun x : X ⟶ Y => g ≫ x)^[n] χ' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, Preadditive.comp_sub]

theorem iterate_add_comp {X Y : CommGroupScheme (Spec (CommRingCat.of k))} (g : Y ⟶ Y)
    (n : ℕ) (ν ν' : X ⟶ Y) :
    (fun x : X ⟶ Y => x ≫ g)^[n] (ν + ν') =
      (fun x : X ⟶ Y => x ≫ g)^[n] ν + (fun x : X ⟶ Y => x ≫ g)^[n] ν' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, Preadditive.add_comp]

/-- Iterates of the action on characters and cocharacters preserve the pairing. -/
theorem latticePairing_iterate (Θ : T ≅ T) (n : ℕ) (χ : characterLattice T)
    (ν : cocharacterLattice T) :
    latticePairing T ((fun x : characterLattice T => Θ.inv ≫ x)^[n] χ)
      ((fun x : cocharacterLattice T => x ≫ Θ.hom)^[n] ν) = latticePairing T χ ν := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    exact latticePairing_congr Θ _ _

/-- The cocharacter iterates are invariant after composing with a map killed by the twist. -/
theorem iterate_comp_of_comp_eq {Y : CommGroupScheme (Spec (CommRingCat.of k))} (Θ : T ≅ T)
    (N : T ⟶ Y) (hN : Θ.hom ≫ N = N) (n : ℕ) (ν : cocharacterLattice T) :
    (fun x : cocharacterLattice T => x ≫ Θ.hom)^[n] ν ≫ N = ν ≫ N := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Category.assoc, hN, ih]

/-- A periodic sum over a full period is invariant under shifting. -/
theorem sum_range_shift {M : Type*} [AddCommGroup M] (h : ℕ → M) (ℓ : ℕ)
    (hh : ∀ i, h (i + ℓ) = h i) (s : ℕ) :
    ∑ i ∈ Finset.range ℓ, h (i + s) = ∑ i ∈ Finset.range ℓ, h i := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have e1 := Finset.sum_range_succ' (fun i => h (i + s)) ℓ
    have e2 := Finset.sum_range_succ (fun i => h (i + s)) ℓ
    have e3 : h (ℓ + s) = h s := by rw [add_comm]; exact hh s
    have e4 : ∑ i ∈ Finset.range ℓ, h (i + (s + 1)) = ∑ i ∈ Finset.range ℓ, h (i + 1 + s) :=
      Finset.sum_congr rfl fun i _ => by rw [add_assoc, add_comm 1 s]
    rw [e4, ← ih]
    have := e1.symm.trans e2
    rw [e3, zero_add] at this
    exact add_right_cancel this

/-- A sum over several periods is a multiple of the sum over one period. -/
theorem sum_range_mul {M : Type*} [AddCommGroup M] (h : ℕ → M) (p : ℕ)
    (hh : ∀ i, h (i + p) = h i) (q : ℕ) :
    ∑ i ∈ Finset.range (p * q), h i = q • ∑ i ∈ Finset.range p, h i := by
  have hq : ∀ r i, h (p * r + i) = h i := by
    intro r
    induction r with
    | zero => simp
    | succ r ihr =>
      intro i
      rw [show p * (r + 1) + i = p * r + i + p by ring, hh, ihr]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show p * (q + 1) = p * q + p by ring, Finset.sum_range_add, ih, succ_nsmul]
    simp only [hq]

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {i : T.toGrp ⟶ G} {J : Type v} {P : RootDatum J (characterLattice T) (cocharacterLattice T)}

/-- A product of reflections in roots that are orthogonal in one direction is realized by a
normalizing point, and acts as `1` minus the sum of the corresponding matrix units. -/
theorem exists_isNormalizingPoint_one_sub_sum (hP : IsRootDatumOf i P)
    (hT : IsSplitTorus T.toGrp) (K : ℕ) (e : ℕ → characterLattice T × cocharacterLattice T)
    (he : ∀ n < K, ∃ j, P.root j = (e n).1 ∧ P.coroot j = (e n).2)
    (horth : ∀ a b, a < b → b < K → latticePairing T (e b).1 (e a).2 = 0) :
    ∃ (n : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X) (σ : T ≅ T),
      IsNormalizingPoint i n σ ∧ σ.hom = 𝟙 T - ∑ m ∈ Finset.range K, (e m).1 ≫ (e m).2 := by
  induction K with
  | zero => exact ⟨1, Iso.refl T, IsNormalizingPoint.one, by simp⟩
  | succ K ih =>
    obtain ⟨n, σ, hn, hσ⟩ := ih (fun m hm => he m (by omega))
      (fun a b hab hb => horth a b hab (by omega))
    obtain ⟨j, hj1, hj2⟩ := he K (by omega)
    obtain ⟨m, hm⟩ := hP.exists_normalizing_latticeReflectionIso i hT j
    refine ⟨m * n, σ ≪≫ _, hm.mul hn, ?_⟩
    rw [Iso.trans_hom, hσ, latticeReflectionIso_hom, hj1, hj2, Finset.sum_range_succ]
    have hz : (∑ m ∈ Finset.range K, (e m).1 ≫ (e m).2) ≫ ((e K).1 ≫ (e K).2) = 0 := by
      rw [Preadditive.sum_comp]
      exact Finset.sum_eq_zero fun a ha =>
        comp_comp_eq_zero _ _ _ _ (horth a K (Finset.mem_range.mp ha) (by omega))
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, Category.id_comp,
      Category.comp_id, Category.id_comp, hz]
    abel

/-- A sum of matrix units over a cyclic orbit commutes with the automorphism. -/
theorem comp_sum_orbit (Θ : T ≅ T) (K : ℕ) (χ : characterLattice T) (ν : cocharacterLattice T)
    (hχ : (fun x : characterLattice T => Θ.inv ≫ x)^[K] χ = χ)
    (hν : (fun x : cocharacterLattice T => x ≫ Θ.hom)^[K] ν = ν) :
    Θ.hom ≫ (∑ m ∈ Finset.range K, (fun x : characterLattice T => Θ.inv ≫ x)^[m] χ ≫
        (fun x : cocharacterLattice T => x ≫ Θ.hom)^[m] ν) =
      (∑ m ∈ Finset.range K, (fun x : characterLattice T => Θ.inv ≫ x)^[m] χ ≫
        (fun x : cocharacterLattice T => x ≫ Θ.hom)^[m] ν) ≫ Θ.hom := by
  set E : ℕ → (T ⟶ T) := fun m => (fun x : characterLattice T => Θ.inv ≫ x)^[m] χ ≫
    (fun x : cocharacterLattice T => x ≫ Θ.hom)^[m] ν with hE
  have hs : ∀ m, Θ.inv ≫ E m ≫ Θ.hom = E (m + 1) := by
    intro m
    simp only [hE, Function.iterate_succ_apply', Category.assoc]
  have hK : E K = E 0 := by simp only [hE, hχ, hν, Function.iterate_zero, id]
  have hsum : Θ.inv ≫ (∑ m ∈ Finset.range K, E m) ≫ Θ.hom = ∑ m ∈ Finset.range K, E m := by
    rw [Preadditive.sum_comp, Preadditive.comp_sum]
    simp only [hs]
    have e1 := Finset.sum_range_succ' E K
    have e2 := Finset.sum_range_succ E K
    rw [hK] at e2
    exact add_right_cancel (e1.symm.trans e2)
  conv_lhs => rw [← hsum]
  rw [Iso.hom_inv_id_assoc]

section Transport

variable [Mono i.hom.hom.left] [Finite (weylImage i)]

/-- Transport of a root and its coroot by a torus automorphism compatible with an ambient
automorphism. -/
theorem exists_index_transport (hP : IsRootDatumOf i P) (hT : IsSplitTorus T.toGrp)
    (Θ : T ≅ T) (ΘG : G ≅ G) (hsq : i ≫ ΘG.hom = CommGroupScheme.groupHom Θ.hom ≫ i) (j : J) :
    ∃ j', P.root j' = Θ.inv ≫ P.root j ∧ P.coroot j' = P.coroot j ≫ Θ.hom := by
  have hQ := hP.torusTransport Θ ΘG hsq
  have hr : (torusTransportRootDatum Θ P).root j ∈ Set.range P.root := by
    rw [hP.2.1, ← hQ.2.1]
    exact Set.mem_range_self j
  obtain ⟨j', hj'⟩ := hr
  refine ⟨j', hj', ?_⟩
  obtain ⟨n, hn⟩ := hQ.exists_normalizing_latticeReflectionIso i hT j
  exact (hP.coroot_eq_of_normalizing_latticeReflectionIso i j' hj' _ _ hn).symm

theorem exists_index_iterate (hP : IsRootDatumOf i P) (hT : IsSplitTorus T.toGrp)
    (Θ : T ≅ T) (ΘG : G ≅ G) (hsq : i ≫ ΘG.hom = CommGroupScheme.groupHom Θ.hom ≫ i) (j : J)
    (n : ℕ) :
    ∃ j', P.root j' = (fun x : characterLattice T => Θ.inv ≫ x)^[n] (P.root j) ∧
      P.coroot j' = (fun x : cocharacterLattice T => x ≫ Θ.hom)^[n] (P.coroot j) := by
  induction n with
  | zero => exact ⟨j, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨j₁, h₁, h₂⟩ := ih
    obtain ⟨j₂, h₃, h₄⟩ := exists_index_transport hP hT Θ ΘG hsq j₁
    refine ⟨j₂, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', h₃, h₁]
    · rw [Function.iterate_succ_apply', h₄, h₂]

end Transport

end WeylFolding

end Langlands.Stabilization.TwistedElliptic
