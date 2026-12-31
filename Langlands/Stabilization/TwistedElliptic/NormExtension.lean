import Langlands.Stabilization.TwistedElliptic.MarkedContinuity
import Langlands.Stabilization.Local.CompactExtensionProof

/-! # Character extension from a fixed group with a norm map -/

noncomputable section

open Set Filter
open scoped Topology

namespace Langlands.Stabilization.TwistedElliptic.TorusClass

open private MatrixPairing.continuousAt_of_closed_lifts from
  Langlands.Stabilization.TwistedElliptic.MarkedContinuity

set_option autoImplicit false

universe u

variable (B : Type u) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]

/-- A compact direct factor with torsion-free quotient and continuous division
modulo that factor. The factor contains every compact subgroup. -/
structure CompactFactor where
  K : Subgroup B
  compact : IsCompact (K : Set B)
  contains : ∀ J : Subgroup B, IsCompact (J : Set B) → J ≤ K
  retract : B →ₜ* K
  retract_mem : ∀ x : K, retract x.val = x
  saturated : ∀ {n : ℕ}, n ≠ 0 → ∀ x : B, x ^ n ∈ K → x ∈ K
  divide : ∀ n : ℕ, n ≠ 0 → B →ₜ* B
  divide_mem : ∀ (n : ℕ) (hn : n ≠ 0) (x : B), x / divide n hn x ^ n ∈ K

namespace CompactFactor

variable {B} (D : CompactFactor B)

omit [IsTopologicalGroup B] in
theorem stable (f : B →* B) (hf : Continuous f) {x : B} (hx : x ∈ D.K) : f x ∈ D.K :=
  D.contains (D.K.map f) (D.compact.image hf) (Subgroup.mem_map_of_mem _ hx)

/-- The coordinatewise factor for a power of the group. -/
def pi (ι : Type*) : CompactFactor (ι → B) where
  K := Subgroup.pi univ fun _ => D.K
  compact := isCompact_univ_pi fun _ => D.compact
  contains := by
    intro J hJ x hx i _
    exact D.contains (J.map (Pi.evalMonoidHom (fun _ => B) i))
      (hJ.image (continuous_apply i)) (Subgroup.mem_map_of_mem _ hx)
  retract :=
    { toFun := fun x => ⟨fun i => (D.retract (x i)).val, fun i _ => (D.retract (x i)).property⟩
      map_one' := by apply Subtype.ext; funext i; exact congrArg Subtype.val (map_one D.retract)
      map_mul' := fun x y => Subtype.ext (funext fun i =>
        congrArg Subtype.val (map_mul D.retract (x i) (y i)))
      continuous_toFun := (continuous_pi fun i => continuous_subtype_val.comp
        (D.retract.continuous.comp (continuous_apply i))).subtype_mk _ }
  retract_mem := fun x => Subtype.ext (funext fun i =>
    congrArg Subtype.val (D.retract_mem ⟨x.val i,x.property i (mem_univ _)⟩))
  saturated := fun hn x hx i hi => D.saturated hn (x i) (hx i hi)
  divide n hn :=
    { toFun := fun x i => D.divide n hn (x i)
      map_one' := funext fun _ => map_one (D.divide n hn)
      map_mul' := fun x y => funext fun i => map_mul (D.divide n hn) (x i) (y i)
      continuous_toFun := continuous_pi fun i => (D.divide n hn).continuous.comp (continuous_apply i) }
  divide_mem n hn x i _ := D.divide_mem n hn (x i)

variable [T2Space B] [SigmaCompactSpace B]
  (H : Subgroup B) (hH : IsClosed (H : Set B))
  (N : B →* B) (hN : Continuous N) (χ : B →* ℂˣ) (hc : Continuous (χ.comp N))
  {ι : Type*} [Countable ι] (c : ι → B) (hcover : ∀ x ∈ H, ∃ i y, x = c i * N y)

include hH hN hc hcover in
private theorem continuous_intersection :
    Continuous (χ.comp (D.K ⊓ H).subtype) := by
  let A := D.K ⊓ H
  have hA : IsCompact (A : Set B) := D.compact.inter_right hH
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let : TopologicalSpace ι := ⊥
  let : DiscreteTopology ι := ⟨rfl⟩
  have : SigmaCompactSpace ι := by
    apply isSigmaCompact_univ_iff.mp
    have hu : (⋃ i : ι, ({i} : Set ι)) = univ := iUnion_eq_univ_iff.mpr fun i => ⟨i,rfl⟩
    simpa only [hu] using isSigmaCompact_iUnion_of_isCompact (fun i : ι => ({i} : Set ι))
      (fun _ => isCompact_singleton)
  let s := {a : A × ι × B | a.1.val = c a.2.1 * N a.2.2}
  have hs : IsClosed s := isClosed_eq (continuous_subtype_val.comp continuous_fst)
    (((continuous_of_discreteTopology (f := c)).comp (continuous_fst.comp continuous_snd)).mul
      (hN.comp (continuous_snd.comp continuous_snd)))
  have he (w : A) : ∃ x : ι × B, (w,x) ∈ s := by
    obtain ⟨i,y,h⟩ := hcover w.val w.property.2
    exact ⟨(i,y),h⟩
  let φ := χ.comp A.subtype
  have hφ : Continuous fun a : s => φ a.val.1 := by
    have h : Continuous fun a : s => χ (c a.val.2.1) * (χ.comp N) a.val.2.2 :=
      ((continuous_of_discreteTopology (f := fun i => χ (c i))).comp
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).mul
      (hc.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
    refine h.congr fun a => ?_
    change χ (c a.val.2.1) * χ (N a.val.2.2) = χ a.val.1.val
    rw [← map_mul, ← show a.val.1.val = c a.val.2.1 * N a.val.2.2 from a.property]
  obtain ⟨w,hw⟩ := MatrixPairing.continuousAt_of_closed_lifts hs he hφ
  apply continuous_of_continuousAt_one φ
  have ht : ContinuousAt (fun x : A => w * x) 1 := continuousAt_const.mul continuousAt_id
  have hw' : ContinuousAt φ (w * 1) := by rwa [mul_one]
  have hu := (continuousAt_const (y := (φ w)⁻¹)).mul (hw'.comp ht)
  change ContinuousAt (fun x : A => (φ w)⁻¹ * φ (w * x)) 1 at hu
  simpa only [map_mul, inv_mul_cancel_left] using hu

include D hH hN hc hcover in
/-- Extend the restriction of `χ` to `H` continuously. It suffices that the norm
map into `H` has countably many cosets, acts by a nonzero power on `H` and
makes `χ` continuous after precomposition. -/
theorem extend (hNH : ∀ x, N x ∈ H) {n : ℕ} (hn : n ≠ 0)
    (hpow : ∀ x ∈ H, N x = x ^ n) :
    ∃ ψ : B →ₜ* ℂˣ, ∀ x ∈ H, ψ x = χ x := by
  let A := D.K ⊓ H
  let : CompactSpace D.K := isCompact_iff_compactSpace.mp D.compact
  let : CompactSpace A := isCompact_iff_compactSpace.mp (D.compact.inter_right hH)
  let j : A →ₜ* D.K :=
    { toMonoidHom := Subgroup.inclusion (show A ≤ D.K from inf_le_left)
      continuous_toFun := continuous_subtype_val.subtype_mk _ }
  let φ : A →ₜ* ℂˣ := ⟨χ.comp A.subtype, D.continuous_intersection H hH N hN χ hc c hcover⟩
  have hk (a : A) (ha : j a = 1) : φ a = 1 := by
    change χ a.val = 1
    rw [show a.val = 1 from congrArg Subtype.val ha, map_one]
  have extK : Local.CompactExtension.Statement.{u,u} := Local.CompactExtension.extend
  obtain ⟨θ,hθ⟩ := (extK j φ).mpr hk
  let q := D.divide n hn
  let d : B →ₜ* B := (ContinuousMonoidHom.mk N hN).comp q
  let g : B →ₜ* ℂˣ := (ContinuousMonoidHom.mk (χ.comp N) hc).comp q
  refine ⟨g * (θ.comp (D.retract.comp ((ContinuousMonoidHom.id B) / d))), ?_⟩
  intro x hx
  have hkx : x / d x ∈ D.K := by
    apply D.saturated hn
    rw [div_pow, ← hpow x hx]
    change N x / N (q x) ^ n ∈ D.K
    rw [← map_pow, ← map_div]
    exact D.stable N hN (D.divide_mem n hn x)
  let a : A := ⟨x / d x,hkx,H.div_mem hx (hNH (q x))⟩
  have hθa : θ (j a) = χ (x / d x) := DFunLike.congr_fun hθ a
  change χ (d x) * θ (D.retract (j a).val) = χ x
  rw [D.retract_mem, hθa, ← map_mul, mul_div_cancel]

end CompactFactor

end Langlands.Stabilization.TwistedElliptic.TorusClass
