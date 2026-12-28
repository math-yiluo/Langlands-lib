import Langlands.Stabilization.StandardModel.TorusChamber
import Langlands.Stabilization.StandardModel.TorusLattice

/-! # Enumerating the Weyl group from a finite normalizer quotient -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.NormalizerEnumeration

open Endoscopy.Parameter Coefficient WeylCoordinates

variable {n : ℕ} {G T U : Subgroup (ComplexGL n)}

def coset (T : Subgroup (ComplexGL n)) (g : ComplexGL n) : Set (ComplexGL n) :=
  {x | g⁻¹ * x ∈ T}

def classes (G T : Subgroup (ComplexGL n)) : Set (Set (ComplexGL n)) :=
  {C | ∃ x ∈ G, x ∈ Subgroup.normalizer (T : Set _) ∧ coset T x = C}

theorem same {x y : ComplexGL n} : coset T x = coset T y ↔ x⁻¹ * y ∈ T := by
  constructor
  · intro h
    change y ∈ coset T x
    rw [h]
    simp [coset]
  · intro h
    ext z
    change x⁻¹ * z ∈ T ↔ y⁻¹ * z ∈ T
    exact ⟨fun hz => by simpa [mul_assoc] using T.mul_mem (T.inv_mem h) hz,
      fun hz => by simpa [mul_assoc] using T.mul_mem h hz⟩

theorem power_mem [Finite (classes G T)] (x : ComplexGL n) (hx : x ∈ G)
    (hn : x ∈ Subgroup.normalizer (T : Set _)) :
    x ^ (Nat.card (classes G T)).factorial ∈ T := by
  let _ := Fintype.ofFinite (classes G T)
  let k := Fintype.card (classes G T)
  rw [Nat.card_eq_fintype_card]
  let f (i : Fin (k+1)) : classes G T :=
    ⟨_,x ^ (i : ℕ),G.pow_mem hx _,Subgroup.pow_mem _ hn _,rfl⟩
  have h (i j : Fin (k+1)) (hij : i < j) (he : f i = f j) : x ^ k.factorial ∈ T := by
    have hi : i.val < j.val := hij
    have hm : (x ^ i.val)⁻¹ * x ^ j.val ∈ T :=
      same.mp (congrArg Subtype.val he)
    have hz : x ^ (j.val - i.val) ∈ T := by
      have he : (x ^ i.val)⁻¹ * x ^ j.val = x ^ (j.val - i.val) := by
        rw [inv_mul_eq_iff_eq_mul,← pow_add,Nat.add_sub_of_le hi.le]
      rwa [he] at hm
    obtain ⟨r,hr⟩ := Nat.dvd_factorial (show 0 < j.val - i.val by omega)
      (show j.val - i.val ≤ k by omega)
    rw [hr,pow_mul]
    exact T.pow_mem hz _
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [k])
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · exact h i j hlt he
  · exact h j i hgt he.symm

theorem maximal [Finite (classes G T)] (ht : T ≤ U) (hu : U ≤ neutral G)
    (c : TorusChart U) : U = T := by
  refine le_antisymm ?_ ht
  intro x hx
  let k := (Nat.card (classes G T)).factorial
  obtain ⟨z,hz⟩ := c.coord.surjective ⟨x,hx⟩
  choose y hy using fun i => TorusLattice.zpow_surjective
    (show (k : ℤ) ≠ 0 by exact_mod_cast (Nat.factorial_pos _).ne') (z i)
  let u := c.coord y
  have hn : u.val ∈ Subgroup.normalizer (T : Set _) := by
    apply Subgroup.mem_normalizer_iff.mpr
    intro a
    constructor
    · intro ha
      rwa [commutes c u.property (ht ha),mul_inv_cancel_right]
    · intro ha
      have ha' : a ∈ U := by
        simpa [mul_assoc] using U.mul_mem (U.mul_mem (U.inv_mem u.property) (ht ha)) u.property
      rwa [commutes c u.property ha',mul_inv_cancel_right] at ha
  have hle : neutral G ≤ G := by rintro _ ⟨a,_,rfl⟩; exact a.property
  have h := power_mem (T := T) u.val (hle (hu u.property)) hn
  have he : u.val ^ k = x := by
    unfold u
    rw [← Subgroup.coe_pow,← map_pow,show y ^ k = z by ext i : 1; simpa using hy i,hz]
  rwa [← he]

private theorem action (c : TorusChart T) {g : ComplexGL n}
    (hg : g ∈ Subgroup.normalizer (T : Set _)) :
    ∃ M : Matrix (Fin c.rank) (Fin c.rank) ℤ,
      ∀ a z z', g * (c.coord z').val = (c.coord z).val * g →
        torusCharacter (M.mulVec a) z = torusCharacter a z' := by
  obtain ⟨F⟩ := change_exists c c (Subgroup.mem_normalizer_iff.mp hg)
  refine ⟨LinearMap.toMatrix' F.lattice.toLinearMap,fun a z z' he => ?_⟩
  have hz : F.points z' = z := c.coord.injective (Subtype.ext
    ((F.conjugate z').trans (by rw [he,mul_inv_cancel_right])))
  rw [LinearMap.toMatrix'_mulVec,← hz]
  exact F.pairing _ _

theorem exists_fibre (c : TorusChart T) (ht : T ≤ neutral G) [Finite (classes G T)] :
    ∃ D : WeylFibre G G, D.base.T = T := by
  obtain ⟨P,hp⟩ := TorusChamber.based c ht (fun _ h h' ⟨u⟩ => maximal h h' u)
  subst T
  let W := classes G P.T
  choose r hr hn he using fun i : W => i.property
  choose M hm using fun i => action P.chart (hn i)
  let D : WeylFibre G G :=
    { base := P
      W := W
      finite := Fintype.ofFinite _
      rep := r
      mem := fun i => ⟨hr i,hn i⟩
      complete := by
        intro x hx hx'
        let i : W := ⟨_,x,hx,hx',rfl⟩
        exact ⟨i,same.mp (he i),fun j hj => Subtype.ext ((he j).symm.trans (same.mpr hj))⟩
      action := M
      induced := hm }
  exact ⟨D,rfl⟩

end Langlands.Stabilization.StandardModel.NormalizerEnumeration
