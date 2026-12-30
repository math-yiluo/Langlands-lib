import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Tactic.Abel

/-! # Relative cycles with coefficients indexed by a free Galois set -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.TwistedElliptic.Approximation

universe u

variable {Γ : Type u} [Group Γ]

/-- Multiplicative Galois module. -/
structure Coeff (Γ : Type u) [Group Γ] where
  V : Type u
  [grp : CommGroup V]
  act : Γ →* Monoid.End V

attribute [instance] Coeff.grp

structure Arrow (X Y : Coeff Γ) extends MonoidHom X.V Y.V where
  comm : ∀ s x, toMonoidHom (X.act s x) = Y.act s (toMonoidHom x)

/-- The lattice is written multiplicatively in the point formula. -/
abbrev Pt (X S : Coeff Γ) := X.V →* S.V

variable {X Y S T : Coeff Γ}

def act (s : Γ) (p : Pt X S) : Pt X S :=
  (S.act s).comp (p.comp (X.act s⁻¹))

-- Keep both indices explicit when elaborating point operations.
namespace Coeff

abbrev points (X S : Coeff Γ) : Coeff Γ where
  V := Pt X S
  act := {
    toFun s := {
      toFun := Approximation.act (X := X) (S := S) s
      map_one' := by ext; simp [Approximation.act]
      map_mul' := by intros; ext; simp [Approximation.act] }
    map_one' := by
      ext p x
      change S.act 1 (p (X.act (1 : Γ)⁻¹ x)) = p x
      simp
    map_mul' := by
      intro s t
      ext p x
      change S.act (s*t) (p (X.act (s*t)⁻¹ x)) = S.act s (S.act t (p (X.act t⁻¹ (X.act s⁻¹ x))))
      rw [mul_inv_rev, map_mul, map_mul]; rfl }

end Coeff

namespace Arrow

def pull (f : Arrow X Y) (S : Coeff Γ) : Arrow (Y.points S) (X.points S) where
  toFun p := p.comp f.toMonoidHom
  map_one' := rfl
  map_mul' _ _ := rfl
  comm s p := by
    apply MonoidHom.ext
    intro x
    change S.act s (p (Y.act s⁻¹ (f.toMonoidHom x))) = S.act s (p (f.toMonoidHom (X.act s⁻¹ x)))
    rw [f.comm]

def push (j : Arrow S T) (X : Coeff Γ) : Arrow (X.points S) (X.points T) where
  toFun p := j.toMonoidHom.comp p
  map_one' := by ext; simp
  map_mul' := by intros; ext; simp
  comm s p := by
    apply MonoidHom.ext
    intro x
    exact j.comm _ _

end Arrow

/-- The character diagram of a three-term complex and its ambient torus. -/
structure Diagram (Γ : Type u) [Group Γ] where
  A : Coeff Γ
  B : Coeff Γ
  C : Coeff Γ
  T : Coeff Γ
  f : Arrow B A
  g : Arrow C B
  v : Arrow C T
  zero : ∀ x, f.toMonoidHom (g.toMonoidHom x) = 1
  inj : Function.Injective v.toMonoidHom

namespace Diagram

variable (D : Diagram Γ) (S : Coeff Γ)


structure Cycle (a : Γ → Γ → Pt D.A S) (b : Γ → Pt D.B S) (c : Pt D.C S) : Prop where
  first : ∀ s t r, (D.A.points S).act s (a t r) * a s (t*r) = a (s*t) r * a s t
  second : ∀ s t, (D.B.points S).act s (b t) * b s = (D.f.pull S).toMonoidHom (a s t) * b (s*t)
  third : ∀ s, (D.C.points S).act s c = (D.g.pull S).toMonoidHom (b s) * c

theorem complex (p : Pt D.A S) : (D.g.pull S).toMonoidHom ((D.f.pull S).toMonoidHom p) = 1 := by
  apply MonoidHom.ext
  intro x
  change p (D.f.toMonoidHom (D.g.toMonoidHom x)) = 1
  rw [D.zero, map_one]

theorem cycle_param (u : Γ → Pt D.A S) (w : Pt D.B S) (z : Pt D.T S)
    (hz : ∀ s, (D.T.points S).act s z = z) :
    D.Cycle S (fun s t => (D.A.points S).act s (u t) * u s / u (s*t))
      (fun s => (D.f.pull S).toMonoidHom (u s) * (D.B.points S).act s w / w)
      ((D.g.pull S).toMonoidHom w * (D.v.pull S).toMonoidHom z) := by
  constructor
  · intros
    simp only [map_div, map_mul, Monoid.End.coe_mul, Function.comp_apply, mul_assoc]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel
  · intro s t
    rw [map_div, map_mul, map_div, map_mul, (D.f.pull S).comm, map_mul (D.B.points S).act,
      Monoid.End.coe_mul, Function.comp_apply]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel
  · intro s
    rw [map_mul, map_div, map_mul, D.complex, (D.g.pull S).comm, ← (D.v.pull S).comm, hz]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_one]
    abel

variable {D S} {a : Γ → Γ → Pt D.A S} {b : Γ → Pt D.B S} {c : Pt D.C S}

theorem Cycle.map (h : D.Cycle S a b c) (j : Arrow S T) :
    D.Cycle T (fun s t => j.toMonoidHom.comp (a s t)) (fun s => j.toMonoidHom.comp (b s))
      (j.toMonoidHom.comp c) := by
  constructor
  · intro s t r
    have e := congrArg (j.push D.A).toMonoidHom (h.first s t r)
    rw [map_mul, map_mul, Arrow.comm] at e
    exact e
  · intro s t
    have e := congrArg (j.push D.B).toMonoidHom (h.second s t)
    rw [map_mul, map_mul, Arrow.comm] at e
    exact e
  · intro s
    have e := congrArg (j.push D.C).toMonoidHom (h.third s)
    rw [map_mul, Arrow.comm] at e
    exact e

theorem reflect (j : Arrow S T) (hj : Function.Injective j.toMonoidHom)
    (h : D.Cycle T (fun s t => j.toMonoidHom.comp (a s t)) (fun s => j.toMonoidHom.comp (b s))
      (j.toMonoidHom.comp c)) : D.Cycle S a b c := by
  have hinj (X : Coeff Γ) : Function.Injective (j.push X).toMonoidHom := by
    intro x y e
    exact MonoidHom.ext fun m => hj (DFunLike.congr_fun e m)
  constructor
  · intro s t r
    apply hinj
    rw [map_mul, map_mul, Arrow.comm]
    exact h.first s t r
  · intro s t
    apply hinj
    rw [map_mul, map_mul, Arrow.comm]
    exact h.second s t
  · intro s
    apply hinj
    rw [map_mul, Arrow.comm]
    exact h.third s

end Diagram

/-- A choice of orbit representatives on a free right set, encoded by the
coordinate of a point in its orbit. -/
structure Index (Γ : Type u) [Group Γ] where
  Ω : Type u
  move : Ω → Γ → Ω
  one : ∀ i, move i 1 = i
  mul : ∀ i s t, move (move i s) t = move i (s*t)
  pos : Ω → Γ
  shift : ∀ i s, pos (move i s) = pos i * s

namespace Index

variable (I : Index Γ) (M : Type) [CommGroup M]

def coeff : Coeff Γ where
  V := I.Ω → M
  act := {
    toFun s := { toFun := fun f i => f (I.move i s), map_one' := rfl, map_mul' := fun _ _ => rfl }
    map_one' := by ext f i; exact congrArg f (I.one i)
    map_mul' := by intro s t; ext f i; exact congrArg f (I.mul i s t).symm }

abbrev units := I.coeff ℂˣ
abbrev logs := I.coeff (Multiplicative ℂ)


def base (i : I.Ω) := I.move i (I.pos i)⁻¹

theorem base_move (i : I.Ω) (s : Γ) : I.base (I.move i s) = I.base i := by
  simp [base, I.shift, I.mul, ← mul_assoc]

variable {M}

/-- Evaluate a family of cochains at the orbit coordinate of each embedding. -/
def traceAt (X : Coeff Γ) : (Γ → Pt X (I.coeff M)) →* Pt X (I.coeff M) where
  toFun p := {
    toFun := fun x i => p (I.pos i) (X.act (I.pos i) x) (I.base i)
    map_one' := by funext i; rw [map_one, map_one]; rfl
    map_mul' := by intro x y; funext i; rw [map_mul, map_mul]; rfl }
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem end_apply {A : Type u} [CommGroup A] (s t : Monoid.End A) (x : A) :
    (s * t) x = s (t x) := rfl

theorem trace_act (p : Pt X (I.coeff M)) :
    I.traceAt X (fun r => (X.points (I.coeff M)).act r p) = p := by
  apply MonoidHom.ext
  intro x
  funext i
  change p (X.act (I.pos i)⁻¹ (X.act (I.pos i) x)) (I.move (I.base i) (I.pos i)) = p x i
  rw [← end_apply, ← map_mul, inv_mul_cancel, map_one]
  simp [base, I.mul, I.one]

theorem act_trace (p : Γ → Pt X (I.coeff M)) (s : Γ) :
    (X.points (I.coeff M)).act s (I.traceAt X p) = I.traceAt X (fun r => p (r*s)) := by
  apply MonoidHom.ext
  intro x
  funext i
  change p (I.pos (I.move i s)) (X.act (I.pos (I.move i s)) (X.act s⁻¹ x))
    (I.base (I.move i s)) = p (I.pos i * s) (X.act (I.pos i) x) (I.base i)
  rw [I.shift, I.base_move, ← end_apply, ← map_mul, mul_inv_cancel_right]

/-- Contraction in degree two. -/
theorem contract_two (a : Γ → Γ → Pt X (I.coeff M))
    (ha : ∀ s t r, (X.points (I.coeff M)).act s (a t r) * a s (t*r) = a (s*t) r * a s t) :
    ∃ u : Γ → Pt X (I.coeff M), ∀ s t,
      a s t = (X.points (I.coeff M)).act s (u t) * u s / u (s*t) := by
  refine ⟨fun s => I.traceAt X (fun r => a r s), fun s t => ?_⟩
  apply eq_div_iff_mul_eq'.mpr
  rw [I.act_trace, ← I.trace_act (a s t), ← map_mul, ← map_mul]
  exact congrArg (I.traceAt X) (funext fun r => ha r s t)

/-- Contraction in degree one. -/
theorem contract_one (b : Γ → Pt X (I.coeff M))
    (hb : ∀ s t, (X.points (I.coeff M)).act s (b t) * b s = b (s*t)) :
    ∃ w : Pt X (I.coeff M), ∀ s, b s = (X.points (I.coeff M)).act s w / w := by
  refine ⟨I.traceAt X b, fun s => ?_⟩
  apply eq_div_iff_mul_eq'.mpr
  rw [I.act_trace, ← I.trace_act (b s), ← map_mul]
  exact congrArg (I.traceAt X) (funext fun r => hb r s)

/-- Invariant projection, natural for maps on the character lattice and pointwise
maps on the value group. -/
def fix (p : Pt X (I.coeff M)) : Pt X (I.coeff M) := I.traceAt X (fun _ => p)

theorem fix_invariant (p : Pt X (I.coeff M)) (s : Γ) :
    (X.points (I.coeff M)).act s (I.fix p) = I.fix p := I.act_trace (fun _ => p) s

theorem fix_eq (p : Pt X (I.coeff M)) (hp : ∀ s, (X.points (I.coeff M)).act s p = p) :
    I.fix p = p := by
  unfold fix
  simpa only [hp] using I.trace_act p

theorem fix_pull (f : Arrow X Y) (p : Pt Y (I.coeff M)) :
    (f.pull (I.coeff M)).toMonoidHom (I.fix p) = I.fix (X := X) ((f.pull (I.coeff M)).toMonoidHom p) := by
  apply MonoidHom.ext
  intro x
  funext i
  change p (Y.act (I.pos i) (f.toMonoidHom x)) (I.base i) =
    p (f.toMonoidHom (X.act (I.pos i) x)) (I.base i)
  rw [f.comm]

/-- Exponentiation in every coordinate. -/
def exp : Arrow I.logs I.units where
  toFun z i := Units.mk0 (Complex.exp (z i).toAdd) (Complex.exp_ne_zero _)
  map_one' := funext fun _ => Units.ext Complex.exp_zero
  map_mul' x y := funext fun i => Units.ext (Complex.exp_add (x i).toAdd (y i).toAdd)
  comm _ _ := rfl

/-- Lifting the values on an integral basis gives an additive logarithm. -/
theorem lift_exp (hX : Module.Free ℤ (Additive X.V)) (p : Pt X I.units) :
    ∃ w : Pt X I.logs, I.exp.toMonoidHom.comp w = p := by
  let b := Module.Free.chooseBasis ℤ (Additive X.V)
  let L := b.constr ℤ fun j => Additive.ofMul (show I.logs.V from
    fun i => Multiplicative.ofAdd (Complex.log (p (b j).toMul i : ℂ)))
  refine ⟨MonoidHom.toAdditive.symm L.toAddMonoidHom, ?_⟩
  apply MonoidHom.toAdditive.injective
  apply AddMonoidHom.toIntLinearMap_injective
  apply b.ext
  intro j
  change Additive.ofMul (I.exp.toMonoidHom (L (b j)).toMul) = Additive.ofMul (p (b j).toMul)
  rw [show L (b j) = _ from b.constr_basis ℤ _ j]
  apply congrArg Additive.ofMul
  funext i
  exact Units.ext (Complex.exp_log (p (b j).toMul i).ne_zero)

/-- Extend a logarithm across an injection of character lattices. -/
theorem lift_invariant (f : Arrow X Y) (hf : Function.Injective f.toMonoidHom)
    (hX : Module.Free ℤ (Additive X.V)) (p : Pt X I.units)
    (hp : ∀ s, (X.points I.units).act s p = p) :
    ∃ z : Pt Y I.logs, (∀ s, (Y.points I.logs).act s z = z) ∧
      I.exp.toMonoidHom.comp ((f.pull I.logs).toMonoidHom z) = p := by
  obtain ⟨L, hL⟩ := I.lift_exp hX p
  let : DivisibleBy ℂ ℤ := divisibleByIntOfCharZero
  let l (i : I.Ω) : Additive X.V →+ ℂ := {
    toFun x := (L x.toMul i).toAdd
    map_zero' := by rw [toMul_zero, map_one]; rfl
    map_add' x y := by rw [toMul_add, map_mul]; rfl }
  choose m hm using fun i => (Module.Baer.of_divisible ℂ).extension_property_addMonoidHom
    (MonoidHom.toAdditive f.toMonoidHom)
    (fun x y e => Additive.toMul.injective (hf (Additive.ofMul.injective e))) (l i)
  let w : Pt Y I.logs := {
    toFun y i := Multiplicative.ofAdd (m i (Additive.ofMul y))
    map_one' := by funext; rw [ofMul_one, map_zero]; rfl
    map_mul' := by intros; funext; rw [ofMul_mul, map_add]; rfl }
  have hw : (f.pull I.logs).toMonoidHom w = L := by
    apply MonoidHom.ext
    intro x
    funext i
    exact congrArg Multiplicative.ofAdd (DFunLike.congr_fun (hm i) (Additive.ofMul x))
  refine ⟨I.fix w, I.fix_invariant w, ?_⟩
  rw [I.fix_pull, hw]
  exact (show I.exp.toMonoidHom.comp (I.fix L) = I.fix (X := X) (I.exp.toMonoidHom.comp L)
    from rfl).trans (by rw [hL, I.fix_eq p hp])

end Index

namespace Diagram

variable (D : Diagram Γ) (S : Coeff Γ)

/-- A boundary and an invariant ambient point. -/
structure Param where
  u : Γ → Pt D.A S
  w : Pt D.B S
  z : Pt D.T S
  fixed : ∀ s, (D.T.points S).act s z = z

variable {D S}

namespace Param

variable (p : D.Param S)

def a (s t : Γ) : Pt D.A S := (D.A.points S).act s (p.u t) * p.u s / p.u (s*t)
def b (s : Γ) : Pt D.B S := (D.f.pull S).toMonoidHom (p.u s) * (D.B.points S).act s p.w / p.w
def c : Pt D.C S := (D.g.pull S).toMonoidHom p.w * (D.v.pull S).toMonoidHom p.z

theorem cycle : D.Cycle S p.a p.b p.c := D.cycle_param S p.u p.w p.z p.fixed

def map (j : Arrow S T) : D.Param T where
  u s := (j.push D.A).toMonoidHom (p.u s)
  w := (j.push D.B).toMonoidHom p.w
  z := (j.push D.T).toMonoidHom p.z
  fixed s := by rw [← Arrow.comm, p.fixed]

theorem map_a (j : Arrow S T) (s t : Γ) :
    (j.push D.A).toMonoidHom (p.a s t) = (p.map j).a s t := by
  rw [a, map_div, map_mul, Arrow.comm]; rfl

theorem map_b (j : Arrow S T) (s : Γ) :
    (j.push D.B).toMonoidHom (p.b s) = (p.map j).b s := by
  rw [b, map_div, map_mul, Arrow.comm]; rfl

theorem map_c (j : Arrow S T) : (j.push D.C).toMonoidHom p.c = (p.map j).c := by
  rw [c, map_mul]; rfl

end Param

structure Free (D : Diagram Γ) : Prop where
  a : Module.Free ℤ (Additive D.A.V)
  b : Module.Free ℤ (Additive D.B.V)
  c : Module.Free ℤ (Additive D.C.V)

variable {I : Index Γ}

/-- A complex cycle is the exponential of a logarithmic boundary times an
invariant ambient logarithm. -/
theorem parametrize (hf : D.Free) {a : Γ → Γ → Pt D.A I.units}
    {b : Γ → Pt D.B I.units} {c : Pt D.C I.units} (h : D.Cycle I.units a b c) :
    ∃ p : D.Param I.logs, (p.map I.exp).a = a ∧ (p.map I.exp).b = b ∧ (p.map I.exp).c = c := by
  let F₁ := (D.f.pull I.units).toMonoidHom
  let F₂ := (D.g.pull I.units).toMonoidHom
  obtain ⟨u, hu⟩ := I.contract_two a h.first
  let y (s : Γ) : Pt D.B I.units := b s / F₁ (u s)
  have hy (s t : Γ) : (D.B.points I.units).act s (y t) * y s = y (s*t) := by
    have e := h.second s t
    rw [hu, map_div, map_mul] at e
    unfold y
    rw [map_div, ← (D.f.pull I.units).comm, div_mul_div_comm, e]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel
  obtain ⟨w, hw⟩ := I.contract_one y hy
  have hb (s : Γ) : b s = F₁ (u s) * (D.B.points I.units).act s w / w := by
    rw [mul_div_assoc, ← hw]
    exact (mul_div_cancel _ _).symm
  have hc (s : Γ) : (D.C.points I.units).act s (c / F₂ w) = c / F₂ w := by
    rw [map_div, h.third, hb, map_div, map_mul, D.complex, Arrow.comm, one_mul]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel
  obtain ⟨z, hz, he⟩ := I.lift_invariant D.v D.inj hf.c _ hc
  choose U hU using fun s => I.lift_exp hf.a (u s)
  obtain ⟨W, hW⟩ := I.lift_exp hf.b w
  let P : D.Param I.logs := ⟨U,W,z,hz⟩
  have ep : (P.map I.exp).u = u := funext hU
  have ew : (P.map I.exp).w = w := hW
  have ez : (D.v.pull I.units).toMonoidHom (P.map I.exp).z = c / F₂ w := he
  refine ⟨P, ?_, ?_, ?_⟩
  · funext s t
    rw [Param.a, ep, hu]
  · funext s
    rw [Param.b, ep, ew, hb]
  · rw [Param.c, ew, ez, mul_div_cancel]

end Diagram

/-- A factorization of real exponentials into a diagonal scalar and an
archimedean norm. `Z` includes into the logarithms with real exponential. -/
structure Splitting (I : Index Γ) (S K : Coeff Γ) (i : Arrow S I.units) (d : Arrow K S) where
  Z : Coeff Γ
  incl : Arrow Z I.logs
  inj : Function.Injective incl.toMonoidHom
  lift : ∀ x y, I.exp.toMonoidHom x = i.toMonoidHom y → ∃ z, incl.toMonoidHom z = x
  diag : Arrow Z K
  part : Arrow Z I.units
  norm : Arrow I.units S
  eq : ∀ z, I.exp.toMonoidHom (incl.toMonoidHom z) =
    i.toMonoidHom (d.toMonoidHom (diag.toMonoidHom z) * norm.toMonoidHom (part.toMonoidHom z))

namespace Splitting

variable {I : Index Γ} {K : Coeff Γ} {i : Arrow S I.units} {d : Arrow K S}
  (P : Splitting I S K i d)

theorem lift_point (x : Pt X I.logs) (y : Pt X S)
    (h : (I.exp.push X).toMonoidHom x = (i.push X).toMonoidHom y) :
    ∃ z : Pt X P.Z, P.incl.toMonoidHom.comp z = x := by
  choose t ht using fun χ => P.lift (x χ) (y χ) (DFunLike.congr_fun h χ)
  let z : Pt X P.Z := {
    toFun := t
    map_one' := P.inj (by rw [ht, map_one, map_one])
    map_mul' := fun a b => P.inj (by rw [ht, map_mul, map_mul, ht, ht]) }
  exact ⟨z, MonoidHom.ext ht⟩

theorem factor_point (x : Pt X P.Z) (y : Pt X S) (p : Pt X I.logs)
    (h : (I.exp.push X).toMonoidHom (P.incl.toMonoidHom.comp x) = (i.push X).toMonoidHom y)
    (hp : (I.exp.push X).toMonoidHom p = P.part.toMonoidHom.comp x) :
    (i.push X).toMonoidHom y = (i.push X).toMonoidHom
      (d.toMonoidHom.comp (P.diag.toMonoidHom.comp x) *
       (P.norm.push X).toMonoidHom ((I.exp.push X).toMonoidHom p)) := by
  rw [hp, ← h]
  exact MonoidHom.ext fun χ => P.eq (x χ)

include P in
/-- Factor a cycle at infinity. The comparison is termwise and retains the
parameters for the boundary and the invariant point. -/
theorem approximate {D : Diagram Γ} (hf : D.Free) {a : Γ → Γ → Pt D.A S}
    {b : Γ → Pt D.B S} {c : Pt D.C S} (h : D.Cycle S a b c) :
    ∃ (a' : Γ → Γ → Pt D.A K) (b' : Γ → Pt D.B K) (c' : Pt D.C K) (p : D.Param S),
      D.Cycle K a' b' c' ∧
      (∀ s t, (i.push D.A).toMonoidHom (a s t) =
        (i.push D.A).toMonoidHom (d.toMonoidHom.comp (a' s t) * p.a s t)) ∧
      (∀ s, (i.push D.B).toMonoidHom (b s) =
        (i.push D.B).toMonoidHom (d.toMonoidHom.comp (b' s) * p.b s)) ∧
      (i.push D.C).toMonoidHom c = (i.push D.C).toMonoidHom (d.toMonoidHom.comp c' * p.c) := by
  obtain ⟨p, ha, hb, hc⟩ := Diagram.parametrize hf (h.map i)
  have ea (s t : Γ) : (I.exp.push D.A).toMonoidHom (p.a s t) = (i.push D.A).toMonoidHom (a s t) :=
    (p.map_a _ s t).trans (congrFun (congrFun ha s) t)
  have eb (s : Γ) : (I.exp.push D.B).toMonoidHom (p.b s) = (i.push D.B).toMonoidHom (b s) :=
    (p.map_b _ s).trans (congrFun hb s)
  have ec := (p.map_c I.exp).trans hc
  choose A hA using fun s t => P.lift_point _ _ (ea s t)
  choose B hB using fun s => P.lift_point _ _ (eb s)
  obtain ⟨C, hC⟩ := P.lift_point (X := D.C) p.c c ec
  have hZ : D.Cycle P.Z A B C := by
    apply Diagram.reflect P.incl P.inj
    simp only [hA, hB, hC]
    exact p.cycle
  obtain ⟨q, qa, qb, qc⟩ := Diagram.parametrize hf (hZ.map P.part)
  refine ⟨_, _, _, (q.map I.exp).map P.norm, hZ.map P.diag, ?_, ?_, ?_⟩
  · intro s t
    rw [← Diagram.Param.map_a, ← Diagram.Param.map_a]
    exact P.factor_point _ _ _ (by rw [hA]; exact ea s t)
      ((q.map_a _ s t).trans (congrFun (congrFun qa s) t))
  · intro s
    rw [← Diagram.Param.map_b, ← Diagram.Param.map_b]
    exact P.factor_point _ _ _ (by rw [hB]; exact eb s) ((q.map_b _ s).trans (congrFun qb s))
  · rw [← Diagram.Param.map_c, ← Diagram.Param.map_c]
    exact P.factor_point _ _ _ (by rw [hC]; exact ec) ((q.map_c _).trans qc)

end Splitting

end Langlands.Stabilization.TwistedElliptic.Approximation
