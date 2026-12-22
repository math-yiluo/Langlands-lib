import Langlands.Stabilization.TwistedElliptic.TotalZero
import Mathlib.Tactic.Abel

/-! # Changing a three-term complex by a map equivariant up to homotopy -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic.CoeffComplex

universe u

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (D E : CoeffComplex Γ)

/-- A chain map `(a,b,c)` with homotopies `(U,V)` for the action of each
`σ` and a second homotopy `W` for the product of two such actions. -/
structure Transport where
  a : D.A →* E.A
  b : D.B →* E.B
  c : D.C →* E.C
  squareF : ∀ x, b (D.f x) = E.f (a x)
  squareG : ∀ y, c (D.g y) = E.g (b y)
  U : Γ → D.B →* E.A
  V : Γ → D.C →* E.B
  W : Γ → Γ → D.C →* E.A
  lcU : ∀ y, IsLocallyConstant fun σ => U σ y
  lcV : ∀ z, IsLocallyConstant fun σ => V σ z
  lcW : ∀ z, IsLocallyConstant fun p : Γ × Γ => W p.1 p.2 z
  actA : ∀ σ x, E.α σ (a x) = a (D.α σ x) * U σ (D.f x)
  actB : ∀ σ y, E.β σ (b y) = b (D.β σ y) * E.f (U σ y) * V σ (D.g y)
  actC : ∀ σ z, E.γ σ (c z) = c (D.γ σ z) * E.g (V σ z)
  actU : ∀ σ τ y, E.α σ (U τ y) = U (σ * τ) y / (W σ τ (D.g y) * U σ (D.β τ y))
  actV : ∀ σ τ z, E.β σ (V τ z) = E.f (W σ τ z) * V (σ * τ) z / V σ (D.γ τ z)
  actW : ∀ σ τ υ z, E.α σ (W τ υ z) = W (σ * τ) υ z * W σ τ (D.γ υ z) / W σ (τ * υ) z

namespace Transport

variable {D E} (φ : D.Transport E)

/-- The corrected map on triples, before imposing the cocycle equations. -/
def triples : D.Triples →* E.Triples where
  toFun x := (fun p => φ.a (x.1 p) * φ.U p.1 (x.2.1 p.2) * φ.W p.1 p.2 x.2.2,
    fun σ => φ.b (x.2.1 σ) * φ.V σ x.2.2, φ.c x.2.2)
  map_one' := by ext <;> simp
  map_mul' := by intros; ext <;> simp [mul_comm, mul_left_comm, mul_assoc]

private theorem lc_apply (b : Γ → D.B) (hb : IsLocallyConstant b) :
    IsLocallyConstant fun p : Γ × Γ => φ.U p.1 (b p.2) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro p
  filter_upwards [(hb.comp_continuous (continuous_snd (X := Γ))).eventually_eq p,
    ((φ.lcU (b p.2)).comp_continuous (continuous_fst (Y := Γ))).eventually_eq p]
    with q hq hσ
  change b q.2 = b p.2 at hq
  rw [hq]
  exact hσ

/-- The two homotopy identities and the identity on three group elements
ensure that the new first coordinate is a two-cocycle. -/
theorem isCycle {x : D.Triples} (h : D.IsCycle x) : E.IsCycle (φ.triples x) := by
  rcases x with ⟨a,b,c⟩
  change IsLocallyConstant a ∧ IsLocallyConstant b ∧
    (∀ σ τ υ, D.α σ (a (τ,υ)) * a (σ,τ * υ) = a (σ * τ,υ) * a (σ,τ)) ∧
    (∀ σ τ, D.β σ (b τ) * b σ = D.f (a (σ,τ)) * b (σ * τ)) ∧
    (∀ σ, D.γ σ c = D.g (b σ) * c) at h
  obtain ⟨ha,hb,da,db,dc⟩ := h
  refine ⟨((ha.comp φ.a).mul (φ.lc_apply b hb)).mul (φ.lcW c),
    (hb.comp φ.b).mul (φ.lcV c), ?_, ?_, ?_⟩
  · intro σ τ υ
    have ha' := eq_div_of_mul_eq' (da σ τ υ)
    have hb' := eq_div_of_mul_eq' (db τ υ)
    simp only [triples, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, φ.actA, φ.actU, φ.actW,
      ha', hb', dc, map_div]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel
  · intro σ τ
    have hb' := eq_div_of_mul_eq' (db σ τ)
    simp only [triples, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, φ.actB, φ.actV,
      hb', dc, map_div, φ.squareF]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel
  · intro σ
    simp only [triples, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, φ.actC, dc, φ.squareG]
    ac_rfl

def cycles : D.cycles →* E.cycles :=
  (φ.triples.comp D.cycles.subtype).codRestrict E.cycles (fun x => φ.isCycle x.property)

/-- The degree minus one correction has the inverse sign. -/
def lower (u : LocallyConstant Γ D.A) (v : D.B) : LocallyConstant Γ E.A × E.B :=
  (⟨fun σ => φ.a (u σ) / φ.U σ v, (u.isLocallyConstant.comp φ.a).div (φ.lcU v)⟩, φ.b v)

theorem boundary (u : LocallyConstant Γ D.A) (v : D.B) :
    E.boundary (φ.lower u v) = φ.triples (D.boundary (u,v)) := by
  ext p
  · simp only [lower, CoeffComplex.boundary, triples, MonoidHom.coe_mk, OneHom.coe_mk,
      LocallyConstant.coe_mk, map_mul, map_div, φ.actA, φ.actU]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel
  · simp only [lower, CoeffComplex.boundary, triples, MonoidHom.coe_mk, OneHom.coe_mk,
      LocallyConstant.coe_mk, map_mul, map_div, φ.actB, φ.squareF]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel
  · exact (φ.squareG v).symm

/-- The induced map on all degree-zero hypercohomology classes. -/
def onH0 : D.H0 →* E.H0 :=
  QuotientGroup.map D.boundaries E.boundaries φ.cycles (by
    intro x hx
    change ∃ y, D.boundary y = x.val at hx
    obtain ⟨⟨u,v⟩, h⟩ := hx
    change ∃ y, E.boundary y = φ.triples x.val
    exact ⟨φ.lower u v, (φ.boundary u v).trans (congrArg φ.triples h)⟩)

theorem onH0_classOf (x : D.cycles) : φ.onH0 (D.classOf x) = E.classOf (φ.cycles x) := rfl

end Transport
end Langlands.Stabilization.TwistedElliptic.CoeffComplex
