import Langlands.Stabilization.TwistedElliptic.ApproximationLevel

/-! # Removing the infinite components of a relative adelic class -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing TensorProduct

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic Global

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 120000

namespace Approximation

open Arch

variable {F : Type u} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
  {i : I ⟶ G} (R : TorusResolution i) (E : Level F) (h : Splits E R)

local notation "Δ" => (E ≃ₐ[F] E)
local notation "D" => diagram E R h
local notation "S" => ideles F E

def triple (a : Δ → Δ → Coords E R.Ssc) (b : Δ → Coords E R.Tsc) (c : Coords E R.V) :
    R.tori.adelic.Triples :=
  (fun p => realize E h.A (a (res E p.1) (res E p.2)),
    fun s => realize E h.B (b (res E s)), realize E h.C c)

/-- At a splitting level the three cycle equations agree exactly with their
counterparts in the absolute Galois complex after inflation. -/
theorem triple_cycle_iff (a : Δ → Δ → Coords E R.Ssc) (b : Δ → Coords E R.Tsc)
    (c : Coords E R.V) : triple R E h a b c ∈ R.tori.adelic.cycles ↔ (D).Cycle S a b c := by
  let α := ((lattice E R.Ssc).points S).act
  let β := ((lattice E R.Tsc).points S).act
  let γ' := ((lattice E R.V).points S).act
  let f := ((restrict E R.f).pull S).toMonoidHom
  let g := ((restrict E (R.r ≫ R.v)).pull S).toMonoidHom
  let A := fun s t => realize E h.A (a (res E s) (res E t))
  let B := fun s => realize E h.B (b (res E s))
  let C := realize E h.C c
  have ea (s t r : Gal F) :
      action R.Ssc.toGrp s (A t r) * A s (t*r) = A (s*t) r * A s t ↔
      α (res E s) (a (res E t) (res E r)) * a (res E s) (res E t * res E r) =
        a (res E s * res E t) (res E r) * a (res E s) (res E t) := by
    rw [← (realize_inj E R.maxSsc.1 h.A).eq_iff]
    unfold α A
    rw [map_mul, map_mul, map_mul, map_mul, realize_action]
  have eb (s t : Gal F) :
      action R.Tsc.toGrp s (B t) * B s = Adelic.map R.f (A s t) * B (s*t) ↔
      β (res E s) (b (res E t)) * b (res E s) = f (a (res E s) (res E t)) * b (res E s * res E t) := by
    rw [← (realize_inj E R.maxTsc.1 h.B).eq_iff]
    unfold β f A B
    rw [map_mul (res E), map_mul, map_mul, realize_action, realize_map E R.f h.A h.B]
  have ec (s : Gal F) : action R.V.toGrp s C = Adelic.map (R.r ≫ R.v) (B s) * C ↔
      γ' (res E s) c = g (b (res E s)) * c := by
    rw [← (realize_inj E R.torusV h.C).eq_iff]
    unfold γ' g B C
    rw [map_mul, realize_action, realize_map E (R.r ≫ R.v) h.B h.C]
  constructor
  · rintro ⟨_,_,ha,hb,hc⟩
    constructor
    · intro s t r
      obtain ⟨s,rfl⟩ := onto E s
      obtain ⟨t,rfl⟩ := onto E t
      obtain ⟨r,rfl⟩ := onto E r
      exact (ea s t r).mp (ha s t r)
    · intro s t
      obtain ⟨s,rfl⟩ := onto E s
      obtain ⟨t,rfl⟩ := onto E t
      exact (eb s t).mp (hb s t)
    · intro s
      obtain ⟨s,rfl⟩ := onto E s
      exact (ec s).mp (hc s)
  · intro hz
    refine ⟨?_, (lc E).comp (fun s => realize E h.B (b s)),
      fun s t r => (ea s t r).mpr (hz.first _ _ _), fun s t => (eb s t).mpr (hz.second _ _),
      fun s => (ec s).mpr (hz.third _)⟩
    exact (((lc E).comp_continuous (continuous_fst (Y := Gal F))).prodMk
      ((lc E).comp_continuous (continuous_snd (X := Gal F)))).comp
        (fun p => realize E h.A (a p.1 p.2))

/-- Use a single finite Galois level for all tori, values and cochain arguments. -/
theorem exists_triple (z : R.tori.adelic.cycles) :
    ∃ (E : Level F) (h : Splits E R) (a : (E ≃ₐ[F] E) → (E ≃ₐ[F] E) → Coords E R.Ssc)
      (b : (E ≃ₐ[F] E) → Coords E R.Tsc) (c : Coords E R.V), triple R E h a b c = z.val := by
  obtain ⟨A,hA⟩ := exists_finiteGalois_isSplitTorus R.Ssc R.maxSsc.1
  obtain ⟨B,hB⟩ := exists_finiteGalois_isSplitTorus R.Tsc R.maxTsc.1
  obtain ⟨C,hC⟩ := exists_finiteGalois_isSplitTorus R.V R.torusV
  obtain ⟨T,hT⟩ := exists_finiteGalois_isSplitTorus R.T R.maxT.1
  have hz : R.tori.adelic.IsCycle z.val := z.property
  obtain ⟨K,hK⟩ := cochain_level R.maxSsc.1 z.val.1 hz.1
  obtain ⟨L,hL⟩ := cochain_level R.maxTsc.1 (fun p => z.val.2.1 p.1)
    (hz.2.1.comp_continuous continuous_fst)
  obtain ⟨M,hM⟩ := values_level R.torusV {z.val.2.2} (Set.finite_singleton _)
  let E := (A ⊔ B) ⊔ (C ⊔ T) ⊔ ((K ⊔ L) ⊔ M)
  have h : Splits E R := ⟨hA _ (le_sup_of_le_left (le_sup_of_le_left le_sup_left)),
    hB _ (le_sup_of_le_left (le_sup_of_le_left le_sup_right)),
    hC _ (le_sup_of_le_left (le_sup_of_le_right le_sup_left)),
    hT _ (le_sup_of_le_left (le_sup_of_le_right le_sup_right))⟩
  obtain ⟨a,ha⟩ := hK E (le_sup_of_le_right (le_sup_of_le_left le_sup_left)) h.A
  obtain ⟨b,hb⟩ := hL E (le_sup_of_le_right (le_sup_of_le_left le_sup_right)) h.B
  obtain ⟨c,hc⟩ := hM E (le_sup_of_le_right le_sup_right) h.C _ rfl
  refine ⟨E,h,a,fun s => b s (res E 1),c,?_⟩
  exact Prod.ext (funext fun p => ha p.1 p.2) (Prod.ext (funext fun s => hb s 1) hc)

/-- The realized parameter triple represents the class of its ambient point. -/
theorem parameter_class (p : (D).Param S) :
    ∃ (r : R.tori.adelic.cycles) (u : R.AmbientH0),
      r.val = triple R E h p.a p.b p.c ∧ R.tori.adelic.classOf r = R.fromAmbient.onH0 u := by
  let t := realize E h.T p.z
  have ht (s : Gal F) : action R.T.toGrp s t = t := by
    unfold t
    rw [← realize_action]
    exact congrArg (realize E h.T) (p.fixed (res E s))
  let y : R.ambient.cycles := ⟨(1,1,t), by
    refine ⟨IsLocallyConstant.one, IsLocallyConstant.one, ?_, ?_, ?_⟩
    · intros; simp
    · intros; simp
    · intro s
      simp
      exact ht s⟩
  let u : Δ → Coords E R.Ssc := p.u
  let w₀ : Coords E R.Tsc := p.w
  let L : LocallyConstant (Gal F) (Points R.Ssc (GeomAdeles F)) :=
    ⟨fun s => realize E h.A (u (res E s)), (lc E).comp (fun s => realize E h.A (u s))⟩
  let w := realize E h.B w₀
  let d := R.tori.adelic.toCycles ((adelicCoefficient (F := F)).1 R.tori).1 (L,w)
  have hd : R.tori.adelic.classOf d = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨(L,w),rfl⟩
  refine ⟨d * R.fromAmbient.cycles y, R.ambient.classOf y, ?_, ?_⟩
  · refine Prod.ext (funext fun st => ?_) (Prod.ext (funext fun s => ?_) ?_)
    · change action R.Ssc.toGrp st.1 (L st.2) * L st.1 / L (st.1 * st.2) * 1 =
        realize E h.A (((lattice E R.Ssc).points S).act (res E st.1) (u (res E st.2)) *
          u (res E st.1) / u (res E st.1 * res E st.2))
      rw [mul_one, map_div, map_mul (realize E h.A), realize_action, ← map_mul (res E)]
      rfl
    · change Adelic.map R.f (L s) * action R.Tsc.toGrp s w / w * 1 =
        realize E h.B (((restrict E R.f).pull S).toMonoidHom (u (res E s)) *
          ((lattice E R.Tsc).points S).act (res E s) w₀ / w₀)
      rw [mul_one, map_div, map_mul, realize_action, realize_map E R.f h.A h.B]
      rfl
    · change Adelic.map (R.r ≫ R.v) w * Adelic.map R.v t =
        realize E h.C (((restrict E (R.r ≫ R.v)).pull S).toMonoidHom w₀ *
          ((restrict E R.v).pull S).toMonoidHom p.z)
      rw [map_mul, realize_map E (R.r ≫ R.v) h.B h.C, realize_map E R.v h.T h.C]
  · rw [map_mul,hd,one_mul]; rfl

variable {R E h}

private theorem residual {U : CommGroupScheme (Spec (CommRingCat.of F))} (hU : Split E U)
    {x : Coords E U} {d : Pt (lattice E U) (fieldUnits F E)} {y : Coords E U}
    (he : ((infinity F E).push (lattice E U)).toMonoidHom x =
      ((infinity F E).push (lattice E U)).toMonoidHom ((principal F E).toMonoidHom.comp d * y))
    (v : NumberField.InfinitePlace F) :
    atInfinity U.toGrp v (realize E hU x / (realize E hU ((principal F E).toMonoidHom.comp d) *
      realize E hU y)) = 1 := by
  rw [← map_mul, map_div, realize_infinity E hU v he]
  exact div_self' _

/-- Remove the diagonal and parameter factors directly on representatives. -/
theorem decompose (z : R.tori.adelic.cycles) (h : Splits E R)
    (a : Δ → Δ → Coords E R.Ssc) (b : Δ → Coords E R.Tsc) (c : Coords E R.V)
    (he : triple R E h a b c = z.val) :
    ∃ (x e : R.tori.adelic.cycles) (u : R.AmbientH0),
      (∀ v : NumberField.InfinitePlace F,
        (∀ t, atInfinity R.Ssc.toGrp v (x.val.1 t) = 1) ∧
        (∀ s, atInfinity R.Tsc.toGrp v (x.val.2.1 s) = 1) ∧
        atInfinity R.V.toGrp v x.val.2.2 = 1) ∧
      R.tori.projection.triples e.val = 1 ∧
      R.tori.adelic.classOf z = R.tori.adelic.classOf x * R.tori.adelic.classOf e * R.fromAmbient.onH0 u := by
  have hz : (diagram E R h).Cycle S a b c := (triple_cycle_iff R E h a b c).mp
    (by rw [he]; exact z.property)
  let _ := Fintype.ofFinite Δ
  obtain ⟨m,hm,hs⟩ := equivariant_sign_exists F E
  let A : Signs F E := ⟨m,hm,hs⟩
  obtain ⟨a',b',c',p,h',ha,hb,hc⟩ := A.splitting.approximate (diagram_free E R h) hz
  let d := (principal F E).toMonoidHom
  let e : R.tori.adelic.cycles := ⟨triple R E h (fun s t => d.comp (a' s t))
    (fun s => d.comp (b' s)) (d.comp c'), (triple_cycle_iff R E h _ _ _).mpr (h'.map (principal F E))⟩
  obtain ⟨r,u,hr,hu⟩ := parameter_class R E h p
  refine ⟨z / (e*r),e,u,?_,?_,?_⟩
  · intro v
    change (∀ t, atInfinity R.Ssc.toGrp v (z.val.1 t / (e.val.1 t * r.val.1 t)) = 1) ∧
      (∀ s, atInfinity R.Tsc.toGrp v (z.val.2.1 s / (e.val.2.1 s * r.val.2.1 s)) = 1) ∧
      atInfinity R.V.toGrp v (z.val.2.2 / (e.val.2.2 * r.val.2.2)) = 1
    rw [← he,hr]
    exact ⟨fun t => residual h.A (ha (res E t.1) (res E t.2)) v,
      fun s => residual h.B (hb (res E s)) v, residual h.C hc v⟩
  · exact Prod.ext (funext fun t => realize_diag E h.A (a' (res E t.1) (res E t.2)))
      (Prod.ext (funext fun s => realize_diag E h.B (b' (res E s))) (realize_diag E h.C c'))
  · rw [← hu, ← map_mul, ← map_mul, mul_assoc, div_mul_cancel]

end Approximation

/-- Relative approximation for the given resolution. The construction takes
place entirely in the torus complex of the descended model. -/
theorem relativeClassApproximation : RelativeClassApproximationStatement.{u} := by
  intro F _ _ G _ θ L D q M R _ t
  obtain ⟨z,rfl⟩ := QuotientGroup.mk_surjective t
  obtain ⟨E,h,a,b,c,he⟩ := Approximation.exists_triple R z
  exact Approximation.decompose z h a b c he

end Langlands.Stabilization.TwistedElliptic
