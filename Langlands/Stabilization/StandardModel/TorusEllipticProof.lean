import Langlands.Stabilization.StandardModel.TorusElliptic
import Mathlib.Analysis.Complex.Convex
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable

/-! # Counting the elliptic classes of a torus with sign action -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel
open Endoscopy.Parameter Coefficient
universe i

namespace PlaneAction

variable {I : Type i}

private theorem card_preimage {A B : Type*} [Group A] [Group B] (d : A →* B)
    (H : Subgroup B) (h : H ≤ d.range) :
    Nat.card (H.comap d) = Nat.card d.ker * Nat.card H := by
  have hsurj : Function.Surjective (d.subgroupComap H) := by
    intro y
    obtain ⟨a, ha⟩ := h y.property
    exact ⟨⟨a, show d a ∈ H from ha.symm ▸ y.property⟩, Subtype.ext ha⟩
  have he : (d.subgroupComap H).ker = d.ker.subgroupOf (H.comap d) := by
    ext a
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    rfl
  rw [← Subgroup.card_ker_mul_card_of_surjective hsurj, he,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (d.ker_le_comap H)).toEquiv]

private theorem square_onto : Function.Surjective (powMonoidHom (α := I → ℂˣ) 2) := by
  intro z
  have h : ∀ i, ∃ u : ℂˣ, u ^ 2 = z i := by
    intro i
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (z i).val zero_lt_two
    have hn : t ≠ 0 := by
      intro e
      apply (z i).ne_zero
      rw [← ht, e, zero_pow (by decide : 2 ≠ 0)]
    exact ⟨Units.mk0 t hn, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact ht)⟩
  choose u hu using h
  exact ⟨u, funext hu⟩

private theorem card_square_ker [Finite I] :
    Nat.card (powMonoidHom (α := I → ℂˣ) 2).ker = 2 ^ Nat.card I := by
  let e : (powMonoidHom (α := I → ℂˣ) 2).ker ≃ (I → rootsOfUnity 2 ℂ) :=
    { toFun := fun z i => ⟨z.val i, (mem_rootsOfUnity ..).mpr
        (congrFun (show z.val ^ 2 = 1 from z.property) i)⟩
      invFun := fun z => ⟨fun i => (z i).val, show (fun i => (z i).val) ^ 2 = 1 from
        funext fun i => (mem_rootsOfUnity ..).mp (z i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_fun, Complex.card_rootsOfUnity]

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {s t : ComplexGL n} {x : I → ℤˣ}
    (A : PlaneAction G s x)

private theorem torus_mem (z) : A.torus z ∈ neutral G := by
  rw [← A.image]
  exact ⟨z, rfl⟩

include A in
private theorem commute_neutral {a b : ComplexGL n} (ha : a ∈ neutral G) (hb : b ∈ neutral G) :
    a * b = b * a := by
  rw [← A.image] at ha hb
  obtain ⟨z, rfl⟩ := ha
  obtain ⟨w, rfl⟩ := hb
  rw [← map_mul, ← map_mul, mul_comm z]

include A in
private theorem shift (ht : t ∈ Component G s) : ∃ z, t = A.torus z * s := by
  change t * s⁻¹ ∈ neutral G at ht
  rw [← A.image] at ht
  obtain ⟨z, hz⟩ := ht
  exact ⟨z, by rw [hz, inv_mul_cancel_right]⟩

private theorem sign_action (ht : t ∈ Component G s) (z) :
    t * A.torus z = A.torus (fun i => if x i = -1 then (z i)⁻¹ else z i) * t := by
  obtain ⟨w, rfl⟩ := A.shift ht
  rw [mul_assoc, A.action, ← mul_assoc,
    A.commute_neutral (A.torus_mem w) (A.torus_mem _), mul_assoc]

include A in
private theorem inversion (hx : ∀ i, x i = -1) (ht : t ∈ Component G s)
    {a : ComplexGL n} (ha : a ∈ neutral G) : t * a = a⁻¹ * t := by
  rw [← A.image] at ha
  obtain ⟨z, rfl⟩ := ha
  rw [A.sign_action ht, ← map_inv]
  simp only [hx, ↓reduceIte, Pi.inv_def]

private theorem self_mem (G : Subgroup (ComplexGL n)) (s : ComplexGL n) : s ∈ Component G s := by
  change s * s⁻¹ ∈ neutral G
  rw [mul_inv_cancel]
  exact (neutral G).one_mem

include A in
private theorem conjugate (hx : ∀ i, x i = -1) (ht : t ∈ Component G s) :
    ∃ g ∈ neutral G, g * s * g⁻¹ = t := by
  obtain ⟨z, rfl⟩ := A.shift ht
  obtain ⟨w, hw⟩ := square_onto z
  change w ^ 2 = z at hw
  refine ⟨A.torus w, A.torus_mem _, ?_⟩
  rw [mul_assoc, A.inversion hx (self_mem G s) ((neutral G).inv_mem (A.torus_mem _)),
    inv_inv, ← mul_assoc, ← sq, ← map_pow, hw]

include A in
private theorem commutes_iff (hx : ∀ i, x i = -1) (ht : t ∈ Component G s)
    {a : ComplexGL n} (ha : a ∈ neutral G) : a ∈ cent G t ↔ a ^ 2 = 1 := by
  rw [cent, Subgroup.mem_inf, and_iff_right ha, Subgroup.mem_centralizer_singleton_iff,
    A.inversion hx ht ha, mul_left_inj, eq_inv_iff_mul_eq_one, sq]

include A in
private theorem centralizer_card [Finite I] (hx : ∀ i, x i = -1) (ht : t ∈ Component G s) :
    Nat.card (cent G t) = 2 ^ Nat.card I := by
  let p := powMonoidHom (α := I → ℂˣ) 2
  have he : (cent G t).comap A.torus = A.torus.ker.comap p := by
    ext z
    change A.torus z ∈ cent G t ↔ A.torus (z ^ 2) = 1
    rw [A.commutes_iff hx ht (A.torus_mem z), map_pow]
  have h₁ : cent G t ≤ A.torus.range := by rw [A.image]; exact inf_le_left
  have h₂ : A.torus.ker ≤ p.range := fun {z} _ => square_onto z
  let _ := A.finite
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := A.torus.ker))
  rw [← card_preimage _ _ h₁, he, card_preimage _ _ h₂, mul_comm, card_square_ker]

private theorem finite_neutral (H : Subgroup (ComplexGL n)) [Finite H] :
    componentOrder H = Nat.card H ∧ neutral H = ⊥ := by
  have h : Subgroup.connectedComponentOfOne H = ⊥ := by
    ext a
    change a ∈ connectedComponent (1 : H) ↔ a ∈ (⊥ : Subgroup H)
    simp
  simp [componentOrder, neutral, h]

include A in
private theorem semisimple (hx : ∀ i, x i = -1) (ht : t ∈ Component G s) :
    Module.End.IsSemisimple (Matrix.toLin' t.val) := by
  have hs : s ^ 2 ∈ cent G s :=
    ⟨A.square, Subgroup.mem_centralizer_singleton_iff.mpr ((Commute.refl s).pow_left 2).eq⟩
  have h4 : s ^ 4 = 1 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul]
    exact (A.commutes_iff hx (self_mem G s) A.square).mp hs
  obtain ⟨g, _, rfl⟩ := A.conjugate hx ht
  have hp : (g * s * g⁻¹) ^ 4 = 1 := by rw [conj_pow, h4, mul_one, mul_inv_cancel]
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C (n := 4) (1 : ℂ) (by norm_num) one_ne_zero).squarefree
  simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, ← Matrix.toLin'_pow,
    ← Units.val_pow_eq_pow_val, hp, Units.val_one, Matrix.toLin'_one]
  exact sub_self _

private theorem neutral_le (H : Subgroup (ComplexGL n)) : neutral H ≤ H := by
  rintro _ ⟨y, _, rfl⟩
  exact y.property

include A in
private theorem torus_constant (he : Elliptic G t) (f : ℂˣ → I → ℂˣ) (hf : Continuous f)
    (h1 : f 1 = 1) (hc : ∀ u, A.torus (f u) ∈ cent G t) : ∀ u, f u = 1 := by
  let a : ℂˣ → cent G t := fun u => ⟨A.torus (f u), hc u⟩
  have ha : Continuous a := (A.continuous.comp hf).subtype_mk _
  have ha1 : a 1 = 1 := Subtype.ext (by change A.torus (f 1) = 1; rw [h1, map_one])
  have hn (u) : A.torus (f u) ∈ neutral (cent G t) := by
    refine ⟨a u, ?_, rfl⟩
    exact (isPreconnected_range ha).subset_connectedComponent ⟨1, ha1⟩ ⟨u, rfl⟩
  let b : ℂˣ → neutral (cent G t) := fun u => ⟨A.torus (f u), hn u⟩
  have hb : Continuous b := (A.continuous.comp hf).subtype_mk _
  have hz (u) : b u ∈ Subgroup.center (neutral (cent G t)) := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    exact Subtype.ext (A.commute_neutral (neutral_le _ g.property).1 (A.torus_mem _))
  let c : ℂˣ → Subgroup.center (neutral (cent G t)) := fun u => ⟨b u, hz u⟩
  have hcc : Continuous c := hb.subtype_mk _
  have hker (u) : f u ∈ A.torus.ker := by
    have := he.2
    have e := TotallyDisconnectedSpace.eq_of_continuous c hcc u 1
    change A.torus (f u) = 1
    rw [show A.torus (f u) = A.torus (f 1) from
      congrArg (fun z => z.val.val) e, h1, map_one]
  let d : ℂˣ → A.torus.ker := fun u => ⟨f u, hker u⟩
  have hd : Continuous d := hf.subtype_mk _
  have := A.finite
  intro u
  exact (congrArg Subtype.val (TotallyDisconnectedSpace.eq_of_continuous d hd u 1)).trans h1

include A in
private theorem all_negative (ht : t ∈ Component G s) (he : Elliptic G t) : ∀ i, x i = -1 := by
  intro i
  by_contra h
  let f : ℂˣ → I → ℂˣ := fun u j => if j = i then u else 1
  have hf : Continuous f := by
    apply continuous_pi
    intro j
    by_cases hj : j = i
    · simp only [f, hj, ↓reduceIte]
      exact continuous_id
    · simpa [f, hj] using (continuous_const : Continuous (fun _ : ℂˣ => (1 : ℂˣ)))
  have h1 : f 1 = 1 := by ext; simp [f]
  have hc (u) : A.torus (f u) ∈ cent G t := by
    refine ⟨A.torus_mem _, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
    rw [A.sign_action ht]
    have hfix : (fun j => if x j = -1 then (f u j)⁻¹ else f u j) = f u := by
      funext j
      by_cases hj : j = i <;> simp [f, hj, h]
    rw [hfix]
  have hn := congrFun (A.torus_constant he f hf h1 hc (-1)) i
  simp [f] at hn

include A in
theorem elliptic_iff [Finite I] (ht : t ∈ Component G s) : Elliptic G t ↔ ∀ i, x i = -1 := by
  refine ⟨A.all_negative ht, fun hx => ⟨A.semisimple hx ht, ?_⟩⟩
  have : Finite (cent G t) := Nat.finite_of_card_ne_zero (by
    rw [A.centralizer_card hx ht]; positivity)
  rw [(finite_neutral (cent G t)).2]
  infer_instance

include A in
theorem centralizer [Finite I] (hx : ∀ i, x i = -1) (ht : t ∈ Component G s) :
    componentOrder (cent G t) = 2 ^ Nat.card I ∧ neutral (cent G t) = ⊥ ∧
    ∃ g ∈ neutral G, g * s * g⁻¹ = t := by
  have h := A.centralizer_card hx ht
  have : Finite (cent G t) := Nat.finite_of_card_ne_zero (by rw [h]; positivity)
  obtain ⟨e, hn⟩ := finite_neutral (cent G t)
  exact ⟨e.trans h, hn, A.conjugate hx ht⟩

include A in
private theorem representatives [Finite I] (hx : ∀ i, x i = -1) {R : Finset (ComplexGL n)}
    (hR : EllReps G (Component G s) R) : ∃ t ∈ Component G s, R = {t} := by
  have hs := self_mem G s
  obtain ⟨t, ht, hu⟩ := hR.2 s hs ((A.elliptic_iff hs).mpr hx)
  refine ⟨t, (hR.1 t ht.1).1, ?_⟩
  ext r
  rw [Finset.mem_singleton]
  exact ⟨fun hr => hu r ⟨hr, A.conjugate hx (hR.1 r hr).1⟩, fun e => e.symm ▸ ht.1⟩

end PlaneAction

theorem torusElliptic : TorusEllipticStatement.{i} := by
  intro n G s I _ x A
  refine ⟨fun _ ht => A.elliptic_iff ht, fun hx _ ht => A.centralizer hx ht, ?_⟩
  intro R hR
  by_cases hx : ∀ i, x i = -1
  · obtain ⟨t, ht, rfl⟩ := A.representatives hx hR
    obtain ⟨hcard, hn, _⟩ := A.centralizer hx ht
    simp [hx, eWeight, hcard, hn]
  · have hr : R = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r h
      obtain ⟨ht, he⟩ := hR.1 r h
      exact hx ((A.elliptic_iff ht).mp he)
    simp [hx, hr, eWeight]

end Langlands.Stabilization.StandardModel
