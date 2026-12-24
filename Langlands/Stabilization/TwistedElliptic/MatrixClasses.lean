import Langlands.Endoscopy.Data.LocalizationOut

/-! # Global and fixed cohomology classes of twisted matrix data -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic.MatrixClasses

open Endoscopy Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter
open scoped Pointwise

universe u v t

set_option autoImplicit false

variable {W : Type u} [Group W]

section Centre

variable {M : MatrixLGroup W} {a b c : W → ComplexGL M.n}

private theorem conj_dual {x : ComplexGL M.n × W} (hx : x ∈ M.group)
    {z : ComplexGL M.n} (hz : z ∈ M.dual) : x.1 * z * x.1⁻¹ ∈ M.dual := by
  change (x.1 * z * x.1⁻¹, (1 : W)) ∈ M.group
  simpa only [Prod.mul_def, Prod.fst_inv, Prod.snd_inv, mul_one, mul_inv_cancel] using
    M.group.mul_mem (M.group.mul_mem hx (show (z,(1 : W)) ∈ M.group from hz)) (M.group.inv_mem hx)

private theorem refl (a : W → ComplexGL M.n) : Cohomologous M a a :=
  ⟨1,(center M).one_mem,fun _ _ => by simp⟩

private theorem symm (h : Cohomologous M a b) : Cohomologous M b a := by
  obtain ⟨z,hz,he⟩ := h
  refine ⟨z⁻¹,(center M).inv_mem hz,fun g hg => ?_⟩
  have hc : (g.1 * z⁻¹ * g.1⁻¹) * z⁻¹ = z⁻¹ * (g.1 * z⁻¹ * g.1⁻¹) :=
    Subgroup.mem_centralizer_iff.mp ((center M).inv_mem hz).2 _
      (conj_dual hg (M.dual.inv_mem hz.1))
  rw [he g hg, mul_assoc, mul_assoc z, ← mul_assoc (g.1 * z⁻¹ * g.1⁻¹), hc]
  group

theorem trans (h : Cohomologous M a b) (k : Cohomologous M b c) : Cohomologous M a c := by
  obtain ⟨z,hz,he⟩ := h
  obtain ⟨y,hy,hf⟩ := k
  refine ⟨y * z,(center M).mul_mem hy hz,fun g hg => ?_⟩
  have hc : (z * (g.1 * z⁻¹ * g.1⁻¹)) * y = y * (z * (g.1 * z⁻¹ * g.1⁻¹)) :=
    Subgroup.mem_centralizer_iff.mp hy.2 _ (M.dual.mul_mem hz.1
      (conj_dual hg (M.dual.inv_mem hz.1)))
  rw [hf g hg, he g hg, mul_assoc, ← mul_assoc _ y, hc]
  group

private theorem same_action {g h : ComplexGL M.n × W} (hg : g ∈ M.group)
    (hh : h ∈ M.group) (e : g.2 = h.2) {z : ComplexGL M.n} (hz : z ∈ center M) :
    g.1 * z * g.1⁻¹ = h.1 * z * h.1⁻¹ := by
  have hk : h.1⁻¹ * g.1 ∈ M.dual := by
    change (h.1⁻¹ * g.1, (1 : W)) ∈ M.group
    simpa only [Prod.mul_def, Prod.fst_inv, Prod.snd_inv, e, inv_mul_cancel] using
      M.group.mul_mem (M.group.inv_mem hh) hg
  have he : h.1⁻¹ * g.1 * z = z * (h.1⁻¹ * g.1) := Subgroup.mem_centralizer_iff.mp hz.2 _ hk
  calc
    _ = h.1 * (h.1⁻¹ * g.1 * z) * g.1⁻¹ := by group
    _ = _ := by rw [he]; group

end Centre

variable [TopologicalSpace W] {ι : Type t} {V : ι → Type v}
  [∀ i, Group (V i)] [∀ i, TopologicalSpace (V i)]
  {L : TwistedMatrixLGroup W} {a b : W → ComplexGL L.n} {f : ∀ i, V i →ₜ* W}
  {D E : GlobalEndoscopicDatum L a f}

private theorem commutator (D : GlobalEndoscopicDatum L a f)
    (g : ComplexGL L.n × W) (hg : g ∈ D.datum.group) :
    D.datum.s * g.1 = D.cocycle g.2 * g.1 * D.datum.s := by
  have h := congrArg Prod.fst (D.datum.conj g hg)
  change D.datum.s * g.1 * D.datum.s⁻¹ = D.datum.cocycle g.2 * g.1 at h
  rw [D.cocycle_eq] at h
  exact mul_inv_eq_iff_eq_mul.mp h

/-- Global equivalence preserves the actual global cohomology class, even
though only the classes at each place are prescribed in the definition. -/
theorem cohomologous {U R : GlobalEndoscopicDatum L a f} (hUR : U.Equivalent R) :
    Cohomologous L.toMatrixLGroup R.cocycle U.cocycle := by
  obtain ⟨x,hx,hgroup,z,hz,hz'⟩ := hUR
  refine ⟨z,hz,fun g hg => ?_⟩
  obtain ⟨c,_,hc⟩ := R.datum.split
  let y := c g.2
  have hy : y ∈ R.datum.group := (hc _).1
  have he : y.2 = g.2 := (hc _).2
  rw [← same_action (M := L.toMatrixLGroup) (R.datum.le hy) hg he
    ((center _).inv_mem hz), ← he]
  have hu : (x⁻¹ * y.1 * x, y.2) ∈ U.datum.group := by
    have k := hy
    rw [← hgroup, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      ← map_inv ConjAct.toConjAct, ConjAct.toConjAct_smul] at k
    simpa only [MonoidHom.inl_apply, Prod.mul_def, Prod.fst_inv, Prod.snd_inv, inv_inv, inv_one, one_mul,
      mul_one] using k
  have h1 : U.datum.s * (x⁻¹ * y.1 * x) = U.cocycle y.2 * (x⁻¹ * y.1 * x) * U.datum.s :=
    commutator U _ hu
  have h2 : x * U.cocycle y.2 = U.cocycle y.2 * x := by
    rw [← U.cocycle_eq]
    exact Subgroup.mem_centralizer_iff.mp (U.datum.isCocycle.2.1 _).2 x hx
  have h3 : z * R.cocycle y.2 = R.cocycle y.2 * z := by
    rw [← R.cocycle_eq]
    exact Subgroup.mem_centralizer_iff.mp (R.datum.isCocycle.2.1 _).2 z hz.1
  apply mul_right_cancel (b := y.1 * (z * R.datum.s))
  calc
    _ = (x * U.cocycle y.2) * (x⁻¹ * y.1 * x) * U.datum.s * x⁻¹ := by
      rw [← hz', h2]; group
    _ = x * (U.datum.s * (x⁻¹ * y.1 * x)) * x⁻¹ := by rw [h1]; group
    _ = (x * U.datum.s * x⁻¹) * y.1 := by group
    _ = z * (R.datum.s * y.1) := by rw [hz', mul_assoc]
    _ = _ := by rw [commutator R y hy, ← mul_assoc, ← mul_assoc, h3]; group

/-- Cocycles giving the prescribed class after restriction at each place. -/
def LocalClass (L : TwistedMatrixLGroup W) (a : W → ComplexGL L.n)
    (f : ∀ i, V i →ₜ* W) (b : W → ComplexGL L.n) : Prop :=
  IsCocycle L.toMatrixLGroup b ∧ ∀ i, Cohomologous
    (L.toMatrixLGroup.weilPullback (f i).toMonoidHom) (a ∘ f i) (b ∘ f i)

/-- One representative of each global cocycle class lying over the local classes. -/
def IsSystem (L : TwistedMatrixLGroup W) (a : W → ComplexGL L.n)
    (f : ∀ i, V i →ₜ* W) (P : Set (W → ComplexGL L.n)) : Prop :=
  (∀ b ∈ P, LocalClass L a f b) ∧ ∀ c, LocalClass L a f c →
    ∃! b : P, Cohomologous L.toMatrixLGroup b.val c

theorem exists_system (L : TwistedMatrixLGroup W) (a : W → ComplexGL L.n)
    (f : ∀ i, V i →ₜ* W) : ∃ P, IsSystem L a f P := by
  let s : Setoid {b // LocalClass L a f b} :=
    ⟨fun x y => Cohomologous L.toMatrixLGroup x.val y.val,
      ⟨fun _ => refl _,fun h => symm h,fun h k => trans h k⟩⟩
  let rep (c : Quotient s) := c.out.val
  refine ⟨Set.range rep,?_,?_⟩
  · rintro _ ⟨c,rfl⟩
    exact c.out.property
  · intro b hb
    let c := Quotient.mk s ⟨b,hb⟩
    refine ⟨⟨rep c,c,rfl⟩,Quotient.exact c.out_eq,?_⟩
    rintro ⟨_,d,rfl⟩ hd
    have e : d = c := d.out_eq.symm.trans (Quotient.sound (s := s) (a := d.out) (b := ⟨b,hb⟩) hd)
    exact Subtype.ext (congrArg rep e)

/-- Elliptic global data up to a single conjugating element over all places. -/
def globalSetoid (L : TwistedMatrixLGroup W) (a : W → ComplexGL L.n) (f : ∀ i, V i →ₜ* W) :
    Setoid {D : GlobalEndoscopicDatum L a f // D.datum.IsElliptic} :=
  Setoid.comap Subtype.val (GlobalEndoscopicDatum.equivalenceSetoid L a f)

abbrev GlobalClasses (L : TwistedMatrixLGroup W) (a : W → ComplexGL L.n) (f : ∀ i, V i →ₜ* W) :=
  Quotient (globalSetoid L a f)

/-- Regard a fixed-class datum as a global datum. The matrices are unchanged. -/
def globalize (ha : IsCocycle L.toMatrixLGroup a) (hb : LocalClass L a f b)
    (D : EndoscopicDatum L b) : GlobalEndoscopicDatum L a f where
  isCocycle := ha
  cocycle := D.cocycle
  datum := (GlobalEndoscopicDatum.ofDatum hb.1 D f).datum
  cocycle_eq := rfl
  locallyCohomologous i := trans (hb.2 i) (D.cohomologous.weilPullback (f i))

theorem equivalent_iff (ha : IsCocycle L.toMatrixLGroup a) (hb : LocalClass L a f b)
    (D E : EndoscopicDatum L b) :
    (globalize ha hb D).Equivalent (globalize ha hb E) ↔ D.Equivalent E := Iff.rfl

/-- Fixed-class elliptic quotient using `EndoscopicDatum.Equivalent`. -/
def fixedSetoid (ha : IsCocycle L.toMatrixLGroup a) (hb : LocalClass L a f b) :
    Setoid {D : EndoscopicDatum L b // D.IsElliptic} :=
  Setoid.comap (fun D => globalize ha hb D.val) (GlobalEndoscopicDatum.equivalenceSetoid L a f)

abbrev FixedClasses (ha : IsCocycle L.toMatrixLGroup a) (hb : LocalClass L a f b) :=
  Quotient (fixedSetoid ha hb)

variable {P : Set (W → ComplexGL L.n)} (ha : IsCocycle L.toMatrixLGroup a) (hP : IsSystem L a f P)

/-- Send an equivalence class for one global cocycle representative to its global class. -/
def collect (x : Σ b : P, FixedClasses ha (hP.1 b.val b.property)) : GlobalClasses L a f :=
  Quotient.lift (fun D => Quotient.mk (globalSetoid L a f)
    ⟨globalize ha (hP.1 x.1.val x.1.property) D.val,D.property⟩)
    (fun _ _ h => Quotient.sound h) x.2

theorem collect_injective : Function.Injective (collect ha hP) := by
  rintro ⟨b,d⟩ ⟨c,e⟩
  induction d using Quotient.inductionOn with
  | _ D =>
    induction e using Quotient.inductionOn with
    | _ E =>
      intro h
      have he : (globalize ha (hP.1 b.val b.property) D.val).Equivalent
          (globalize ha (hP.1 c.val c.property) E.val) := Quotient.exact h
      have hbc : Cohomologous L.toMatrixLGroup c.val D.val.cocycle :=
        trans E.val.cohomologous (cohomologous he)
      have hd : LocalClass L a f D.val.cocycle :=
        ⟨D.val.isCocycle,(globalize ha (hP.1 b.val b.property) D.val).locallyCohomologous⟩
      have hcb : c = b := (hP.2 _ hd).unique hbc D.val.cohomologous
      subst c
      exact congrArg (Sigma.mk b) (Quotient.sound he)

theorem collect_surjective : Function.Surjective (collect ha hP) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ D =>
    have hd : LocalClass L a f D.val.cocycle :=
      ⟨D.val.cocycle_eq ▸ D.val.datum.isCocycle,D.val.locallyCohomologous⟩
    obtain ⟨b,hb⟩ := (hP.2 _ hd).exists
    let E : EndoscopicDatum L b.val :=
      { D.val.datum with cohomologous := by rw [D.val.cocycle_eq]; exact hb }
    refine ⟨⟨b,Quotient.mk _ ⟨E,D.property⟩⟩, Quotient.sound ?_⟩
    exact ⟨1,GlobalEndoscopicDatum.IsEquivalence.refl D.val⟩

/-- Global elliptic data are the disjoint union of the fixed-class elliptic data. -/
def decomposition : (Σ b : P, FixedClasses ha (hP.1 b.val b.property)) ≃ GlobalClasses L a f :=
  Equiv.ofBijective (collect ha hP) ⟨collect_injective ha hP,collect_surjective ha hP⟩

end Langlands.Stabilization.TwistedElliptic.MatrixClasses
