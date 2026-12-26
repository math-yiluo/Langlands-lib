import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylFolding
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas

/-! # Twisted orbits of roots and their folded reflections -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u v

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WeylFolding

/-- If the values at positive indices are nonpositive, the value at `0` is `2` and the total is
`2`, then all values at positive indices vanish. -/
theorem eq_zero_of_sum_eq_two (g : ℕ → ℤ) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (hneg : ∀ n, 0 < n → n < ℓ → g n ≤ 0) (h0 : g 0 = 2)
    (hsum : ∑ n ∈ Finset.range ℓ, g n = 2) : ∀ n, 0 < n → n < ℓ → g n = 0 := by
  obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
  rw [Finset.sum_range_succ', h0, add_eq_right] at hsum
  have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun i hi => hneg (i + 1) (by omega)
    (by have := Finset.mem_range.mp hi; omega))).mp hsum
  intro n hn hnl
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  exact hz i (Finset.mem_range.mpr (by omega))

/-- If the values at positive indices are nonpositive, the value at `0` is `2` and the total is
`1`, then exactly one value at a positive index is nonzero, and it equals `-1`. -/
theorem exists_eq_neg_one_of_sum_eq_one (g : ℕ → ℤ) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (hneg : ∀ n, 0 < n → n < ℓ → g n ≤ 0) (h0 : g 0 = 2)
    (hsum : ∑ n ∈ Finset.range ℓ, g n = 1) :
    ∃ m, 0 < m ∧ m < ℓ ∧ g m = -1 ∧ ∀ n, 0 < n → n < ℓ → n ≠ m → g n = 0 := by
  obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
  rw [Finset.sum_range_succ', h0] at hsum
  have hs : ∑ i ∈ Finset.range ℓ', g (i + 1) = -1 := by omega
  have hneg' : ∀ i ∈ Finset.range ℓ', g (i + 1) ≤ 0 := fun i hi =>
    hneg (i + 1) (by omega) (by have := Finset.mem_range.mp hi; omega)
  obtain ⟨i, hi, hgi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.range ℓ')
    (f := fun i => g (i + 1)) (by rw [hs]; decide)
  have hsplit := Finset.add_sum_erase (Finset.range ℓ') (fun i => g (i + 1)) hi
  have hrest : ∑ j ∈ (Finset.range ℓ').erase i, g (j + 1) ≤ 0 :=
    Finset.sum_nonpos fun j hj => hneg' j (Finset.mem_of_mem_erase hj)
  have hgi' : g (i + 1) ≤ 0 := hneg' i hi
  have hval : g (i + 1) = -1 := by omega
  have hrest0 : ∑ j ∈ (Finset.range ℓ').erase i, g (j + 1) = 0 := by omega
  have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun j hj =>
    hneg' j (Finset.mem_of_mem_erase hj))).mp hrest0
  refine ⟨i + 1, by omega, by have := Finset.mem_range.mp hi; omega, hval, ?_⟩
  intro n hn hnl hni
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  exact hz j (Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩)

variable {k : Type u} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}

/-- Shifting both iterates by the same amount does not change the pairing. -/
theorem latticePairing_iterate_add (Θ : T ≅ T) (a d : ℕ) (χ : characterLattice T)
    (ν : cocharacterLattice T) :
    latticePairing T ((fun x : characterLattice T => Θ.inv ≫ x)^[a + d] χ)
      ((fun x : cocharacterLattice T => x ≫ Θ.hom)^[a] ν) =
    latticePairing T ((fun x : characterLattice T => Θ.inv ≫ x)^[d] χ) ν := by
  rw [Function.iterate_add_apply]
  exact latticePairing_iterate Θ a _ ν

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {i : T.toGrp ⟶ G} {J : Type v} {P : RootDatum J (characterLattice T) (cocharacterLattice T)}

theorem pairing_eq_latticePairing (hP : IsRootDatumOf i P) (a b : J) :
    P.pairing a b = latticePairing T (P.root a) (P.coroot b) := by
  rw [← P.root_coroot_eq_pairing, hP.1]

variable [Mono i.hom.hom.left] [Finite (weylImage i)]

/-- If the orbit sum of every root pairs nontrivially with some cocharacter, then every proper
iterate of a root under the automorphism pairs nonpositively with its coroot. -/
theorem latticePairing_iterate_nonpos [Finite J] (hP : IsRootDatumOf i P)
    (hT : IsSplitTorus T.toGrp) (Θ : T ≅ T) (ΘG : G ≅ G)
    (hsq : i ≫ ΘG.hom = CommGroupScheme.groupHom Θ.hom ≫ i)
    (hnz : ∀ c, ∃ v, latticePairing T (∑ m ∈ Finset.range (Function.minimalPeriod
      (fun x : characterLattice T => Θ.inv ≫ x) (P.root c)),
        (fun x : characterLattice T => Θ.inv ≫ x)^[m] (P.root c)) v ≠ 0)
    (a0 : J) {n : ℕ} (hn : 0 < n)
    (hnl : n < Function.minimalPeriod (fun x : characterLattice T => Θ.inv ≫ x) (P.root a0)) :
    latticePairing T ((fun x : characterLattice T => Θ.inv ≫ x)^[n] (P.root a0))
      (P.coroot a0) ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  obtain ⟨j, hj1, -⟩ := exists_index_iterate hP hT Θ ΘG hsq a0 n
  have hne : j ≠ a0 := by
    rintro rfl
    exact Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod hn.ne' hnl hj1.symm
  have hpair : 0 < P.pairingIn ℤ j a0 := by
    have e : P.pairingIn ℤ j a0 = P.pairing j a0 := P.algebraMap_pairingIn ℤ j a0
    rw [e, pairing_eq_latticePairing hP, hj1]
    exact hpos
  obtain ⟨c, hc⟩ := P.root_sub_root_mem_of_pairingIn_pos hpair hne
  rw [hj1] at hc
  generalize hℓ : Function.minimalPeriod (fun x : characterLattice T => Θ.inv ≫ x)
    (P.root a0) = ℓ at hnl
  have hfix : (fun x : characterLattice T => Θ.inv ≫ x)^[ℓ] (P.root a0) = P.root a0 := by
    rw [← hℓ]
    exact Function.isPeriodicPt_minimalPeriod _ _
  have hper : ∀ m, (fun x : characterLattice T => Θ.inv ≫ x)^[m + ℓ] (P.root a0) =
      (fun x : characterLattice T => Θ.inv ≫ x)^[m] (P.root a0) := fun m => by
    rw [Function.iterate_add_apply, hfix]
  have hγ : Function.IsPeriodicPt (fun x : characterLattice T => Θ.inv ≫ x) ℓ (P.root c) := by
    change _ = _
    rw [hc, iterate_comp_sub, ← Function.iterate_add_apply, Nat.add_comm, hper, hfix]
  obtain ⟨q, hq⟩ := hγ.minimalPeriod_dvd
  obtain ⟨v, hv⟩ := hnz c
  apply hv
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    omega
  have hsum0 : ∑ m ∈ Finset.range ℓ,
      (fun x : characterLattice T => Θ.inv ≫ x)^[m] (P.root c) = 0 := by
    rw [hc]
    simp only [iterate_comp_sub, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    have hs := sum_range_shift (fun m => (fun x : characterLattice T => Θ.inv ≫ x)^[m]
      (P.root a0)) ℓ hper n
    rw [← hs]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Function.iterate_add_apply]
  have hmul := sum_range_mul (fun m => (fun x : characterLattice T => Θ.inv ≫ x)^[m]
    (P.root c)) (Function.minimalPeriod (fun x : characterLattice T => Θ.inv ≫ x) (P.root c))
    (fun m => by
      rw [Function.iterate_add_apply]
      congr 1
      exact Function.isPeriodicPt_minimalPeriod _ _) q
  rw [← hq, hsum0] at hmul
  have h0 : latticePairing T (q • ∑ m ∈ Finset.range (Function.minimalPeriod
      (fun x : characterLattice T => Θ.inv ≫ x) (P.root c)),
        (fun x : characterLattice T => Θ.inv ≫ x)^[m] (P.root c)) v = 0 := by
    rw [← hmul, map_zero, LinearMap.zero_apply]
  rw [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left (by exact_mod_cast hq0)

/-- An orbit of mutually orthogonal roots: the product of their reflections commutes with the
automorphism. -/
theorem exists_fold_one (hP : IsRootDatumOf i P) (hT : IsSplitTorus T.toGrp)
    (Θ : T ≅ T) (ΘG : G ≅ G) (hsq : i ≫ ΘG.hom = CommGroupScheme.groupHom Θ.hom ≫ i)
    (a0 : J) (ℓ : ℕ)
    (hfix : (fun x : characterLattice T => Θ.inv ≫ x)^[ℓ] (P.root a0) = P.root a0)
    (hcofix : (fun x : cocharacterLattice T => x ≫ Θ.hom)^[ℓ] (P.coroot a0) = P.coroot a0)
    (hz : ∀ d, 0 < d → d < ℓ → latticePairing T
      ((fun x : characterLattice T => Θ.inv ≫ x)^[d] (P.root a0)) (P.coroot a0) = 0) :
    ∃ (n : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X) (σ : T ≅ T),
      IsNormalizingPoint i n σ ∧ σ.hom ≫ Θ.hom = Θ.hom ≫ σ.hom ∧
      σ.hom = 𝟙 T - ∑ m ∈ Finset.range ℓ,
        (fun x : characterLattice T => Θ.inv ≫ x)^[m] (P.root a0) ≫
          (fun x : cocharacterLattice T => x ≫ Θ.hom)^[m] (P.coroot a0) := by
  obtain ⟨n, σ, hn, hσ⟩ := exists_isNormalizingPoint_one_sub_sum hP hT ℓ
    (fun m => ((fun x : characterLattice T => Θ.inv ≫ x)^[m] (P.root a0),
      (fun x : cocharacterLattice T => x ≫ Θ.hom)^[m] (P.coroot a0)))
    (fun m _ => exists_index_iterate hP hT Θ ΘG hsq a0 m)
    (fun a b hab hb => by
      obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
      exact (latticePairing_iterate_add Θ a d _ _).trans (hz d (by omega) (by omega)))
  refine ⟨n, σ, hn, ?_, hσ⟩
  have hc := comp_sum_orbit Θ ℓ _ _ hfix hcofix
  rw [hσ, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id]
  exact congrArg (fun f => Θ.hom - f) hc.symm

/-- An orbit of length `2m` in which `α` and its `m`-th iterate span a root system of type
`A₂`: the product of the reflections in the sums `θᵏα + θᵏ⁺ᵐα`, `k < m`, commutes with the
automorphism. -/
theorem exists_fold_two (hP : IsRootDatumOf i P) (hT : IsSplitTorus T.toGrp)
    (Θ : T ≅ T) (ΘG : G ≅ G) (hsq : i ≫ ΘG.hom = CommGroupScheme.groupHom Θ.hom ≫ i)
    (a0 : J) (m : ℕ)
    (hfix : (fun x : characterLattice T => Θ.inv ≫ x)^[m + m] (P.root a0) = P.root a0)
    (hcofix : (fun x : cocharacterLattice T => x ≫ Θ.hom)^[m + m] (P.coroot a0) =
      P.coroot a0)
    (hm : latticePairing T ((fun x : characterLattice T => Θ.inv ≫ x)^[m] (P.root a0))
      (P.coroot a0) = -1)
    (hz : ∀ d, 0 < d → d < m + m → d ≠ m → latticePairing T
      ((fun x : characterLattice T => Θ.inv ≫ x)^[d] (P.root a0)) (P.coroot a0) = 0) :
    ∃ (n : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X) (σ : T ≅ T),
      IsNormalizingPoint i n σ ∧ σ.hom ≫ Θ.hom = Θ.hom ≫ σ.hom ∧
      σ.hom = 𝟙 T - ∑ k ∈ Finset.range m,
        (fun x : characterLattice T => Θ.inv ≫ x)^[k]
            (P.root a0 + (fun x : characterLattice T => Θ.inv ≫ x)^[m] (P.root a0)) ≫
          (fun x : cocharacterLattice T => x ≫ Θ.hom)^[k]
            (P.coroot a0 + (fun x : cocharacterLattice T => x ≫ Θ.hom)^[m] (P.coroot a0)) := by
  obtain ⟨jm, hjm1, hjm2⟩ := exists_index_iterate hP hT Θ ΘG hsq a0 m
  have hp1 : P.pairing jm a0 = -1 := by rw [pairing_eq_latticePairing hP, hjm1, hm]
  have hp2 : P.pairing a0 jm = -1 := by
    rw [pairing_eq_latticePairing hP, hjm2, ← hm]
    conv_lhs => rw [← hfix]
    exact latticePairing_iterate_add Θ m m _ _
  have hr : P.root (P.reflectionPerm a0 jm) =
      P.root a0 + (fun x : characterLattice T => Θ.inv ≫ x)^[m] (P.root a0) := by
    rw [P.root_reflectionPerm, P.reflection_apply_root, hp1, hjm1, neg_smul, one_smul,
      sub_neg_eq_add]
    exact add_comm _ _
  have hcr : P.coroot (P.reflectionPerm a0 jm) =
      P.coroot a0 + (fun x : cocharacterLattice T => x ≫ Θ.hom)^[m] (P.coroot a0) := by
    rw [P.coroot_reflectionPerm, P.coreflection_apply_coroot, hp2, hjm2, neg_smul, one_smul,
      sub_neg_eq_add]
    exact add_comm _ _
  have hβ : (fun x : characterLattice T => Θ.inv ≫ x)^[m]
      (P.root a0 + (fun x : characterLattice T => Θ.inv ≫ x)^[m] (P.root a0)) =
      P.root a0 + (fun x : characterLattice T => Θ.inv ≫ x)^[m] (P.root a0) := by
    rw [iterate_comp_add, ← Function.iterate_add_apply, hfix]
    exact add_comm _ _
  have hβv : (fun x : cocharacterLattice T => x ≫ Θ.hom)^[m]
      (P.coroot a0 + (fun x : cocharacterLattice T => x ≫ Θ.hom)^[m] (P.coroot a0)) =
      P.coroot a0 + (fun x : cocharacterLattice T => x ≫ Θ.hom)^[m] (P.coroot a0) := by
    rw [iterate_add_comp, ← Function.iterate_add_apply, hcofix]
    exact add_comm _ _
  have hshift : ∀ x, (fun x : characterLattice T => Θ.inv ≫ x)^[x + (m + m)] (P.root a0) =
      (fun x : characterLattice T => Θ.inv ≫ x)^[x] (P.root a0) := fun x => by
    rw [Function.iterate_add_apply, hfix]
  obtain ⟨n, σ, hn, hσ⟩ := exists_isNormalizingPoint_one_sub_sum hP hT m
    (fun k => ((fun x : characterLattice T => Θ.inv ≫ x)^[k]
        (P.root a0 + (fun x : characterLattice T => Θ.inv ≫ x)^[m] (P.root a0)),
      (fun x : cocharacterLattice T => x ≫ Θ.hom)^[k]
        (P.coroot a0 + (fun x : cocharacterLattice T => x ≫ Θ.hom)^[m] (P.coroot a0))))
    (fun k _ => by
      obtain ⟨j, h1, h2⟩ := exists_index_iterate hP hT Θ ΘG hsq (P.reflectionPerm a0 jm) k
      rw [hr] at h1
      rw [hcr] at h2
      exact ⟨j, h1, h2⟩)
    (fun a b hab hb => by
      obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
      have hd0 : 0 < d := by omega
      show latticePairing T ((fun x : characterLattice T => Θ.inv ≫ x)^[a + d]
          (P.root a0 + (fun x : characterLattice T => Θ.inv ≫ x)^[m] (P.root a0)))
        ((fun x : cocharacterLattice T => x ≫ Θ.hom)^[a]
          (P.coroot a0 + (fun x : cocharacterLattice T => x ≫ Θ.hom)^[m] (P.coroot a0))) = 0
      rw [iterate_comp_add, iterate_add_comp,
        ← Function.iterate_add_apply (fun x : characterLattice T => Θ.inv ≫ x),
        ← Function.iterate_add_apply (fun x : cocharacterLattice T => x ≫ Θ.hom)]
      have e1 : latticePairing T ((fun x : characterLattice T => Θ.inv ≫ x)^[a + d] (P.root a0))
          ((fun x : cocharacterLattice T => x ≫ Θ.hom)^[a] (P.coroot a0)) = 0 := by
        rw [latticePairing_iterate_add]
        exact hz d hd0 (by omega) (by omega)
      have e2 : latticePairing T ((fun x : characterLattice T => Θ.inv ≫ x)^[a + d] (P.root a0))
          ((fun x : cocharacterLattice T => x ≫ Θ.hom)^[a + m] (P.coroot a0)) = 0 := by
        rw [← hshift (a + d), show a + d + (m + m) = (a + m) + (d + m) by omega,
          latticePairing_iterate_add]
        exact hz (d + m) (by omega) (by omega) (by omega)
      have e3 : latticePairing T
          ((fun x : characterLattice T => Θ.inv ≫ x)^[a + d + m] (P.root a0))
          ((fun x : cocharacterLattice T => x ≫ Θ.hom)^[a] (P.coroot a0)) = 0 := by
        rw [show a + d + m = a + (d + m) by omega, latticePairing_iterate_add]
        exact hz (d + m) (by omega) (by omega) (by omega)
      have e4 : latticePairing T
          ((fun x : characterLattice T => Θ.inv ≫ x)^[a + d + m] (P.root a0))
          ((fun x : cocharacterLattice T => x ≫ Θ.hom)^[a + m] (P.coroot a0)) = 0 := by
        rw [show a + d + m = (a + m) + d by omega, latticePairing_iterate_add]
        exact hz d hd0 (by omega) (by omega)
      simp only [map_add, LinearMap.add_apply, e1, e2, e3, e4, add_zero])
  refine ⟨n, σ, hn, ?_, hσ⟩
  have hc := comp_sum_orbit Θ m _ _ hβ hβv
  rw [hσ, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id]
  exact congrArg (fun f => Θ.hom - f) hc.symm

/-- The folded reflection of a twisted orbit of roots, under the hypotheses of
`latticePairing_iterate_nonpos`: if `s ∈ {1, 2}` and `s` times the pairing of the orbit sum with
the coroot is `2`, then some normalizing point acts through an automorphism `σ` commuting with
`Θ` such that `σ ≫ N = N - (s • orbit sum) ≫ coroot ≫ N` for every `N` killed by the twist. -/
theorem exists_fold [Finite J] (hP : IsRootDatumOf i P) (hT : IsSplitTorus T.toGrp)
    (Θ : T ≅ T) (ΘG : G ≅ G) (hsq : i ≫ ΘG.hom = CommGroupScheme.groupHom Θ.hom ≫ i)
    (hnz : ∀ c, ∃ v, latticePairing T (∑ m ∈ Finset.range (Function.minimalPeriod
      (fun x : characterLattice T => Θ.inv ≫ x) (P.root c)),
        (fun x : characterLattice T => Θ.inv ≫ x)^[m] (P.root c)) v ≠ 0)
    (a0 : J) {Y : CommGroupScheme (Spec (CommRingCat.of k))} (N : T ⟶ Y)
    (hN : Θ.hom ≫ N = N) (s : ℕ) (hs : s = 1 ∨ s = 2)
    (h2 : (s : ℤ) * latticePairing T (∑ m ∈ Finset.range (Function.minimalPeriod
      (fun x : characterLattice T => Θ.inv ≫ x) (P.root a0)),
        (fun x : characterLattice T => Θ.inv ≫ x)^[m] (P.root a0)) (P.coroot a0) = 2) :
    ∃ (n : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X) (σ : T ≅ T),
      IsNormalizingPoint i n σ ∧ σ.hom ≫ Θ.hom = Θ.hom ≫ σ.hom ∧
      σ.hom ≫ N = N - (s • ∑ m ∈ Finset.range (Function.minimalPeriod
        (fun x : characterLattice T => Θ.inv ≫ x) (P.root a0)),
          (fun x : characterLattice T => Θ.inv ≫ x)^[m] (P.root a0)) ≫ P.coroot a0 ≫ N := by
  have hneg : ∀ n, 0 < n → n < Function.minimalPeriod
      (fun x : characterLattice T => Θ.inv ≫ x) (P.root a0) → latticePairing T
        ((fun x : characterLattice T => Θ.inv ≫ x)^[n] (P.root a0)) (P.coroot a0) ≤ 0 :=
    fun n hn hnl => latticePairing_iterate_nonpos hP hT Θ ΘG hsq hnz a0 hn hnl
  generalize hℓ : Function.minimalPeriod (fun x : characterLattice T => Θ.inv ≫ x)
    (P.root a0) = ℓ at hneg h2 ⊢
  have hfix : (fun x : characterLattice T => Θ.inv ≫ x)^[ℓ] (P.root a0) = P.root a0 := by
    rw [← hℓ]
    exact Function.isPeriodicPt_minimalPeriod _ _
  have hcofix : (fun x : cocharacterLattice T => x ≫ Θ.hom)^[ℓ] (P.coroot a0) =
      P.coroot a0 := by
    obtain ⟨j, h1, h2'⟩ := exists_index_iterate hP hT Θ ΘG hsq a0 ℓ
    rw [hfix] at h1
    obtain rfl := P.root.injective h1
    exact h2'.symm
  have hS : latticePairing T (∑ m ∈ Finset.range ℓ,
      (fun x : characterLattice T => Θ.inv ≫ x)^[m] (P.root a0)) (P.coroot a0) =
      ∑ m ∈ Finset.range ℓ, latticePairing T
        ((fun x : characterLattice T => Θ.inv ≫ x)^[m] (P.root a0)) (P.coroot a0) := by
    rw [map_sum, LinearMap.sum_apply]
  have h0 : latticePairing T ((fun x : characterLattice T => Θ.inv ≫ x)^[0] (P.root a0))
      (P.coroot a0) = 2 := by
    rw [Function.iterate_zero_apply, ← pairing_eq_latticePairing hP]
    exact P.pairing_same a0
  rw [hS] at h2
  have hℓ0 : 0 < ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with h | h
    · subst h
      simp at h2
    · exact h
  rcases hs with rfl | rfl
  · have hz := eq_zero_of_sum_eq_two (fun n => latticePairing T
      ((fun x : characterLattice T => Θ.inv ≫ x)^[n] (P.root a0)) (P.coroot a0)) ℓ hℓ0 hneg
      h0 (by simpa using h2)
    obtain ⟨n, σ, hn, hθ, hσ⟩ := exists_fold_one hP hT Θ ΘG hsq a0 ℓ hfix hcofix hz
    refine ⟨n, σ, hn, hθ, ?_⟩
    rw [hσ, Preadditive.sub_comp, Category.id_comp, one_smul, Preadditive.sum_comp,
      Preadditive.sum_comp]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Category.assoc, iterate_comp_of_comp_eq Θ N hN]
  · obtain ⟨m, hm0, hml, hm, hz⟩ := exists_eq_neg_one_of_sum_eq_one (fun n => latticePairing T
      ((fun x : characterLattice T => Θ.inv ≫ x)^[n] (P.root a0)) (P.coroot a0)) ℓ hℓ0 hneg
      h0 (by push_cast at h2; omega)
    have hℓm : ℓ = m + m := by
      by_contra hne
      have hpm : latticePairing T
          ((fun x : characterLattice T => Θ.inv ≫ x)^[ℓ - m] (P.root a0)) (P.coroot a0) = 0 :=
        hz (ℓ - m) (by omega) (by omega) (by omega)
      obtain ⟨jm, hjm1, hjm2⟩ := exists_index_iterate hP hT Θ ΘG hsq a0 m
      have e1 : P.pairing jm a0 = -1 := by rw [pairing_eq_latticePairing hP, hjm1]; exact hm
      have e3 := latticePairing_iterate_add Θ m (ℓ - m) (P.root a0) (P.coroot a0)
      rw [show m + (ℓ - m) = ℓ by omega, hfix] at e3
      have e2 : P.pairing a0 jm = 0 := by rw [pairing_eq_latticePairing hP, hjm2, e3, hpm]
      have e4 := (P.pairing_eq_zero_iff' (i := a0) (j := jm)).mp e2
      rw [e1] at e4
      exact absurd e4 (by decide)
    subst hℓm
    obtain ⟨n, σ, hn, hθ, hσ⟩ := exists_fold_two hP hT Θ ΘG hsq a0 m hfix hcofix hm
      (fun d h1 h2 h3 => hz d h1 h2 h3)
    refine ⟨n, σ, hn, hθ, ?_⟩
    have hv : ∀ k, (fun x : cocharacterLattice T => x ≫ Θ.hom)^[k]
        (P.coroot a0 + (fun x : cocharacterLattice T => x ≫ Θ.hom)^[m] (P.coroot a0)) ≫ N =
        2 • (P.coroot a0 ≫ N) := fun k => by
      rw [iterate_comp_of_comp_eq Θ N hN, Preadditive.add_comp, iterate_comp_of_comp_eq Θ N hN,
        two_nsmul]
    have hb : ∀ k, (fun x : characterLattice T => Θ.inv ≫ x)^[k]
        (P.root a0 + (fun x : characterLattice T => Θ.inv ≫ x)^[m] (P.root a0)) =
        (fun x : characterLattice T => Θ.inv ≫ x)^[k] (P.root a0) +
          (fun x : characterLattice T => Θ.inv ≫ x)^[m + k] (P.root a0) := fun k => by
      rw [iterate_comp_add, ← Function.iterate_add_apply, Nat.add_comm]
    rw [hσ, Preadditive.sub_comp, Category.id_comp, Preadditive.sum_comp]
    congr 1
    simp_rw [Category.assoc, hv, hb]
    rw [← Preadditive.sum_comp, Finset.sum_add_distrib, Finset.sum_range_add,
      Preadditive.nsmul_comp, Preadditive.comp_nsmul]

end WeylFolding

end Langlands.Stabilization.TwistedElliptic
