import Langlands.Stabilization.TwistedElliptic.ToralObstructionOrder
import Langlands.Stabilization.TwistedElliptic.ToralObstructionProof
import Langlands.Stabilization.TwistedElliptic.ToralCentralDescentProof

/-! # Annihilating the toral obstruction by two products -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme InnerFormTransport

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace ToralObstruction

section Products

variable {Γ B : Type*} [Group Γ] [CommGroup B] [MulDistribMulAction Γ B]

private theorem act_prod (σ : Γ) {ι' : Type*} (s : Finset ι') (v : ι' → B) :
    σ • (∏ i ∈ s, v i) = ∏ i ∈ s, σ • v i :=
  map_prod (MulDistribMulAction.toMonoidHom B σ) v s

theorem orbit_product (u : Γ → B) (hf : (Set.range u).Finite)
    (hu : ∀ σ τ, u (σ * τ) = u σ * (σ • u τ)) :
    ∃ b : B, ∀ σ, u σ ^ Nat.card (Set.range u) * (σ • b) * b⁻¹ = 1 := by
  classical
  let s := hf.toFinset
  let f (σ : Γ) (x : B) := u σ * (σ • x)
  have mem (σ : Γ) (x : B) (hx : x ∈ s) : f σ x ∈ s := by
    rw [show s = hf.toFinset from rfl, Set.Finite.mem_toFinset] at hx ⊢
    obtain ⟨τ,rfl⟩ := hx
    exact ⟨σ * τ,hu σ τ⟩
  have left (σ : Γ) (x : B) (hx : x ∈ s) : f σ⁻¹ (f σ x) = x := by
    obtain ⟨τ,rfl⟩ := hf.mem_toFinset.mp hx
    unfold f
    rw [← hu, ← hu, inv_mul_cancel_left]
  have card : Nat.card (Set.range u) = s.card := by
    let := hf.fintype
    rw [Nat.card_eq_fintype_card]
    exact hf.card_toFinset.symm
  refine ⟨∏ x ∈ s, x, fun σ => ?_⟩
  have h : ∏ x ∈ s, f σ x = ∏ x ∈ s, x := by
    refine Finset.prod_bij' (fun x _ => f σ x) (fun x _ => f σ⁻¹ x)
      (mem σ) (mem σ⁻¹) (left σ) ?_ (fun _ _ => rfl)
    simpa only [inv_inv] using left σ⁻¹
  unfold f at h
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← act_prod] at h
  rw [card, h, mul_inv_cancel]

private theorem iterate_relation (θ : B ≃* B) (hθ : ∀ (σ : Γ) x, θ (σ • x) = σ • θ x)
    (C : Subgroup B) (hc : ∀ x ∈ C, θ x ∈ C) (u : Γ → B)
    (r : B) (h : ∀ σ, u σ * (σ • r) * r⁻¹ * (θ (u σ))⁻¹ ∈ C) (j : ℕ) :
    ∃ v : B, ∀ σ, u σ * (σ • v) * v⁻¹ * (θ^[j] (u σ))⁻¹ ∈ C := by
  induction j with
  | zero => exact ⟨1,fun σ => by simp⟩
  | succ j ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨r * θ v, fun σ => ?_⟩
    have he := C.mul_mem (h σ) (hc _ (hv σ))
    simp only [map_mul, map_inv, hθ, ← mul_assoc, inv_mul_cancel_right] at he
    rw [Function.iterate_succ_apply', smul_mul', mul_inv_rev]
    convert he using 1
    rw [mul_comm (θ v)⁻¹ r⁻¹, ← mul_assoc, ← mul_assoc, mul_right_comm _ (σ • θ v) r⁻¹]

theorem period_product (θ : B ≃* B) (hθ : ∀ (σ : Γ) x, θ (σ • x) = σ • θ x)
    (C H : Subgroup B) (hc : ∀ x ∈ C, θ x ∈ C) (hle : C ≤ H)
    (hfix : ∀ x, θ x = x → x ∈ H) (u : Γ → B)
    (r : B) (h : ∀ σ, u σ * (σ • r) * r⁻¹ * (θ (u σ))⁻¹ ∈ C)
    (m : ℕ) (hm : ∀ σ, θ^[m] (u σ) = u σ) :
    ∃ a : B, ∀ σ, u σ ^ m * (σ • a) * a⁻¹ ∈ H := by
  choose v hv using iterate_relation θ hθ C hc u r h
  refine ⟨∏ j ∈ Finset.range m, v j, fun σ => ?_⟩
  let w (j : ℕ) := θ^[j] (u σ)
  have hw : θ (∏ j ∈ Finset.range m, w j) = ∏ j ∈ Finset.range m, w j := by
    apply mul_right_cancel (b := u σ)
    rw [map_prod]
    have he (j : ℕ) : θ (w j) = w (j + 1) := (Function.iterate_succ_apply' θ j _).symm
    simp only [he]
    calc
      _ = ∏ j ∈ Finset.range (m + 1), w j := (Finset.prod_range_succ' w m).symm
      _ = _ := by rw [Finset.prod_range_succ, show w m = u σ from hm σ]
  have he : ∏ j ∈ Finset.range m,
      (u σ * (σ • v j) * (v j)⁻¹ * (w j)⁻¹) ∈ C :=
    C.prod_mem fun j _ => hv j σ
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    Finset.prod_inv_distrib, ← act_prod] at he
  have ht := H.mul_mem (hle he) (hfix _ hw)
  rwa [inv_mul_cancel_right] at ht

theorem coprime (H : Subgroup B) (u : Γ → B) {m n : ℕ} (h : Nat.Coprime m n)
    (a b : B) (ha : ∀ σ, u σ ^ m * (σ • a) * a⁻¹ ∈ H)
    (hb : ∀ σ, u σ ^ n * (σ • b) * b⁻¹ = 1) :
    ∃ t : B, ∀ σ, u σ * (σ • t) * t⁻¹ ∈ H := by
  refine ⟨a ^ m.gcdA n * b ^ m.gcdB n,fun σ => ?_⟩
  have he : (u σ ^ m) ^ m.gcdA n * (u σ ^ n) ^ m.gcdB n = u σ := by
    rw [← zpow_natCast, ← zpow_natCast (u σ) n, ← zpow_mul, ← zpow_mul, ← zpow_add,
      ← Nat.gcd_eq_gcd_ab, h.gcd_eq_one, Int.natCast_one, zpow_one]
  have ht := H.mul_mem (H.zpow_mem (ha σ) (m.gcdA n))
    (H.zpow_mem (show u σ ^ n * (σ • b) * b⁻¹ ∈ H by rw [hb]; exact H.one_mem) (m.gcdB n))
  simp only [mul_zpow, inv_zpow] at ht
  rw [smul_mul', smul_zpow', smul_zpow', ← he, mul_inv_rev]
  convert ht using 1
  ac_rfl

end Products

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}
  (Y : EndoscopicTorus L)

private theorem twist_center (b : Y.Points) (x : Y.Points)
    (hx : x ∈ (L.centerJ (Y.incl b)).comap Y.incl) :
    Y.twist x ∈ (L.centerJ (Y.incl b)).comap Y.incl := by
  let r := Y.incl b
  have hr : r ∈ Y.incl.range := ⟨b,rfl⟩
  obtain ⟨P,_⟩ := Y.exists_preserved_pair hr
  have hi := specialCentre L r ⟨P⟩
  change Y.incl x ∈ L.centerJ r at hx
  change Y.incl (Y.twist x) ∈ L.centerJ r
  apply hi.2.2.1
  · rw [Y.J_eq_sup hr]
    exact Subgroup.mem_sup_right (show Y.incl (Y.twist x) ∈ Y.incl.range from ⟨_,rfl⟩)
  intro z hz
  let e := (geomAut L.twist).trans (MulAut.conj r)
  have ez : e z = z := by
    have he := hi.2.1 z hz
    change z⁻¹ * r * geomAut L.twist z = r at he
    rw [mul_assoc, inv_mul_eq_iff_eq_mul] at he
    change r * geomAut L.twist z * r⁻¹ = z
    rw [he, mul_inv_cancel_right]
  have ex : e (Y.incl x) = Y.incl (Y.twist x) := by
    change Y.incl b * geomAut L.twist (Y.incl x) * (Y.incl b)⁻¹ = _
    rw [← (endoscopicTorusGeometric L Y).2.2.1, ← map_mul, mul_comm, map_mul, mul_inv_cancel_right]
  have hc : z * Y.incl x = Y.incl x * z := hx.2 _ (hi.1 hz)
  simpa only [map_mul, ez, ex] using congrArg e hc.symm

theorem twist_relation (X : SpecialData D) (d : Geom L.group) (b : Y.Points)
    (hr : Y.incl b = (geomChart L.twist).conj d X.point)
    (u : Gal F → Y.Points) (hu : ∀ σ, Y.incl (u σ) = d⁻¹ * (σ • d)) (σ : Gal F) :
    u σ * (σ • b) * b⁻¹ * (Y.twist (u σ))⁻¹ ∈ (L.centerJ (Y.incl b)).comap Y.incl := by
  have hq : σ • X.point * X.point⁻¹ ∈ L.centerJ X.point := by
    obtain ⟨A,hA,hS⟩ := X.special
    have h := (L.centerJ A.point).inv_mem (hS.1.2.2 σ)
    rwa [mul_inv_rev, inv_inv, hA] at h
  have hi : L.I X.point ≤ L.J X.point := by
    obtain ⟨A,hA,_⟩ := X.special
    rw [← hA]
    exact (specialCentre L _ A.quasiSemisimple).1
  rw [Subgroup.mem_comap, hr, center_iff Y ⟨b,hr⟩]
  intro z hz
  have he : d * Y.incl (u σ * (σ • b) * b⁻¹ * (Y.twist (u σ))⁻¹) * d⁻¹ =
      σ • X.point * X.point⁻¹ := by
    rw [mul_right_comm _ b⁻¹, map_mul, map_mul, map_mul, map_inv, map_inv,
      (endoscopicTorusGeometric L Y).2.2.1, Y.incl_smul, hr, hu]
    change d * (d⁻¹ * (σ • d) * (σ • (d⁻¹ * X.point * geomAut L.twist d)) *
      (geomAut L.twist (d⁻¹ * (σ • d)))⁻¹ * (d⁻¹ * X.point * geomAut L.twist d)⁻¹) * d⁻¹ = _
    rw [smul_mul', smul_mul', smul_inv', smul_geomAut, map_mul, map_inv]
    group
  rw [he]
  exact (show z * (σ • X.point * X.point⁻¹) = _ from hq.2 z (hi hz)).symm

private theorem fixed_mem (b : Y.Points) (x : Y.Points) (hx : Y.twist x = x) :
    x ∈ (L.I (Y.incl b)).comap Y.incl := by
  apply Y.toral_stabilizer_mem_I (show Y.incl b ∈ Y.incl.range from ⟨b,rfl⟩)
    (show Y.incl x ∈ Y.incl.range from ⟨x,rfl⟩)
  change (Y.incl x)⁻¹ * Y.incl b * geomAut L.twist (Y.incl x) = Y.incl b
  rw [← (endoscopicTorusGeometric L Y).2.2.1, hx, mul_assoc, ← map_mul, mul_comm, map_mul,
    inv_mul_cancel_left]

end ToralObstruction

open ToralObstruction

theorem toralObstructionOrder : ToralObstructionOrderStatement.{u} := by
  intro F _ _ L G θ D X Y d r H hr u hu n
  have hd (σ : Gal F) : d⁻¹ * (σ • d) ∈ Y.incl.range := ⟨_,hu σ⟩
  obtain ⟨_,v,hl,hv,hc,hiff,_⟩ := toralObstruction X Y d hr hd
  have he : v = u := funext fun σ => (endoscopicTorusGeometric L Y).1
    ((hv σ).trans (hu σ).symm)
  subst v
  obtain ⟨b,hb⟩ := orbit_product u hl.range_finite hc
  refine ⟨hl.range_finite,⟨b,hb⟩,?_⟩
  intro m hm
  obtain ⟨w,hw⟩ := hr
  have hθ (σ : Gal F) (x : Y.Points) : Y.twist (σ • x) = σ • Y.twist x :=
    (smul_geomAut Y.twistT σ x).symm
  have ha : ∃ a : Y.Points, ∀ σ, u σ ^ m * (σ • a) * a⁻¹ ∈ H := by
    unfold H
    rw [← hw]
    exact period_product Y.twist hθ _ _ (twist_center Y w) le_sup_right
      (fun x hx => Subgroup.mem_sup_left (fixed_mem Y w x hx)) u w
      (twist_relation Y X d w hw u hu) m hm
  refine ⟨ha, fun hcop => ?_⟩
  obtain ⟨a,ha⟩ := ha
  obtain ⟨t,ht⟩ := ToralObstruction.coprime H u hcop a b ha hb
  exact ⟨t,(hiff t).mpr ht⟩

end Langlands.Stabilization.TwistedElliptic
