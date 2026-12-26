import Langlands.Stabilization.TwistedElliptic.CochainTransport
import Mathlib.Topology.Algebra.Group.GroupTopology

/-! # Identity, composition and homotopies of cochain transports -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic.CoeffComplex

universe u

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ]

omit [Group Γ] in
/-- A family that is locally constant in its first variable, evaluated at a
locally constant function of the second variable, is locally constant on pairs. -/
theorem isLocallyConstant_pair {X Y : Type*} (U : Γ → X → Y)
    (hU : ∀ y, IsLocallyConstant fun σ => U σ y) (b : Γ → X) (hb : IsLocallyConstant b) :
    IsLocallyConstant fun p : Γ × Γ => U p.1 (b p.2) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro p
  filter_upwards [(hb.comp_continuous (continuous_snd (X := Γ))).eventually_eq p,
    ((hU (b p.2)).comp_continuous (continuous_fst (Y := Γ))).eventually_eq p]
    with q hq hσ
  change b q.2 = b p.2 at hq
  rw [hq]
  exact hσ

namespace Transport

variable (D : CoeffComplex Γ)

/-- The identity transport, with trivial homotopies. -/
def refl : D.Transport D where
  a := MonoidHom.id _
  b := MonoidHom.id _
  c := MonoidHom.id _
  squareF _ := rfl
  squareG _ := rfl
  U _ := 1
  V _ := 1
  W _ _ := 1
  lcU _ := IsLocallyConstant.const _
  lcV _ := IsLocallyConstant.const _
  lcW _ := IsLocallyConstant.const _
  actA _ _ := by simp
  actB _ _ := by simp
  actC _ _ := by simp
  actU _ _ _ := by simp
  actV _ _ _ := by simp
  actW _ _ _ _ := by simp

theorem refl_triples (x : D.Triples) : (refl D).triples x = x := by
  ext <;> simp [refl, triples]

theorem onH0_refl : (refl D).onH0 = MonoidHom.id D.H0 := by
  apply MonoidHom.ext
  intro x
  induction x using QuotientGroup.induction_on with
  | _ y =>
    change D.classOf ((refl D).cycles y) = D.classOf y
    exact congrArg D.classOf (Subtype.ext (refl_triples D y.val))

variable {D} {E H : CoeffComplex Γ}

/-- Composition of transports. The homotopy for two Galois elements acquires the
cross term `ψ.U σ ∘ φ.V τ`. -/
def comp (φ : D.Transport E) (ψ : E.Transport H) : D.Transport H where
  a := ψ.a.comp φ.a
  b := ψ.b.comp φ.b
  c := ψ.c.comp φ.c
  squareF x := by simp only [MonoidHom.comp_apply, φ.squareF, ψ.squareF]
  squareG y := by simp only [MonoidHom.comp_apply, φ.squareG, ψ.squareG]
  U σ := ψ.a.comp (φ.U σ) * (ψ.U σ).comp φ.b
  V σ := ψ.b.comp (φ.V σ) * (ψ.V σ).comp φ.c
  W σ τ := ψ.a.comp (φ.W σ τ) * (ψ.U σ).comp (φ.V τ) * (ψ.W σ τ).comp φ.c
  lcU y := ((φ.lcU y).comp ψ.a).mul (ψ.lcU (φ.b y))
  lcV z := ((φ.lcV z).comp ψ.b).mul (ψ.lcV (φ.c z))
  lcW z := (((φ.lcW z).comp ψ.a).mul
    (isLocallyConstant_pair (fun σ y => ψ.U σ y) ψ.lcU (fun τ => φ.V τ z) (φ.lcV z))).mul
    (ψ.lcW (φ.c z))
  actA σ x := by
    simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, ψ.actA, φ.actA, map_mul, φ.squareF]
    ac_rfl
  actB σ y := by
    simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, ψ.actB, φ.actB, map_mul,
      ψ.squareF, ← φ.squareG]
    ac_rfl
  actC σ z := by
    simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, ψ.actC, φ.actC, map_mul,
      ψ.squareG]
    ac_rfl
  actU σ τ y := by
    simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, map_mul, ψ.actA, φ.actU, ψ.actU,
      φ.actB, ← φ.squareG, map_div]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel
  actV σ τ z := by
    simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, map_mul, ψ.actB, φ.actV, ψ.actV,
      φ.actC, ψ.squareF, map_div]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel
  actW σ τ υ z := by
    simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, map_mul, ψ.actA, φ.actW, ψ.actU,
      φ.actV, ψ.actW, φ.actC, map_div]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel

theorem comp_triples (φ : D.Transport E) (ψ : E.Transport H) (x : D.Triples) :
    (φ.comp ψ).triples x = ψ.triples (φ.triples x) := by
  ext <;> simp [comp, triples, map_mul, mul_comm, mul_left_comm, mul_assoc]

theorem onH0_comp (φ : D.Transport E) (ψ : E.Transport H) :
    (φ.comp ψ).onH0 = ψ.onH0.comp φ.onH0 := by
  apply MonoidHom.ext
  intro x
  induction x using QuotientGroup.induction_on with
  | _ y =>
    change H.classOf ((φ.comp ψ).cycles y) = H.classOf (ψ.cycles (φ.cycles y))
    exact congrArg H.classOf (Subtype.ext (comp_triples φ ψ y.val))

/-- Two transports with the same underlying chain map up to a chain homotopy
`(h,k)` and a Galois-indexed degree-two homotopy `K` give the same map on
degree-zero classes. For a cycle `(a,b,c)` the quotient of the two images is
the boundary of `(σ ↦ h(b σ) K_σ(c)⁻¹, k c)`. -/
theorem onH0_eq_of_homotopy (φ ψ : D.Transport E) (h : D.B →* E.A) (k : D.C →* E.B)
    (K : Γ → D.C →* E.A) (hK : ∀ z, IsLocallyConstant fun σ => K σ z)
    (ha : ∀ x, ψ.a x = φ.a x * h (D.f x))
    (hb : ∀ y, ψ.b y = φ.b y * E.f (h y) * k (D.g y))
    (hc : ∀ z, ψ.c z = φ.c z * E.g (k z))
    (hU : ∀ σ y, ψ.U σ y = φ.U σ y * E.α σ (h y) / h (D.β σ y) * K σ (D.g y))
    (hV : ∀ σ z, ψ.V σ z = φ.V σ z * E.β σ (k z) / k (D.γ σ z) / E.f (K σ z))
    (hW : ∀ σ τ z,
      ψ.W σ τ z = φ.W σ τ z * K (σ * τ) z / (E.α σ (K τ z) * K σ (D.γ τ z))) :
    ψ.onH0 = φ.onH0 := by
  apply MonoidHom.ext
  intro x
  induction x using QuotientGroup.induction_on with
  | _ y =>
    change E.classOf (ψ.cycles y) = E.classOf (φ.cycles y)
    obtain ⟨⟨a, b, c⟩, hy⟩ := y
    have hy' := hy
    change IsLocallyConstant a ∧ IsLocallyConstant b ∧
      (∀ σ τ υ, D.α σ (a (τ,υ)) * a (σ,τ * υ) = a (σ * τ,υ) * a (σ,τ)) ∧
      (∀ σ τ, D.β σ (b τ) * b σ = D.f (a (σ,τ)) * b (σ * τ)) ∧
      (∀ σ, D.γ σ c = D.g (b σ) * c) at hy'
    obtain ⟨_, hlb, _, db, dc⟩ := hy'
    let u : LocallyConstant Γ E.A :=
      ⟨fun σ => h (b σ) * (K σ c)⁻¹, (hlb.comp h).mul (hK c).inv⟩
    apply QuotientGroup.eq_iff_div_mem.mpr
    refine ⟨(u, k c), ?_⟩
    refine Prod.ext (funext fun p => ?_) (Prod.ext (funext fun σ => ?_) ?_)
    · obtain ⟨σ, τ⟩ := p
      have e : b (σ * τ) = D.β σ (b τ) * b σ / D.f (a (σ,τ)) :=
        eq_div_of_mul_eq' ((mul_comm _ _).trans (db σ τ).symm)
      change E.α σ (h (b τ) * (K τ c)⁻¹) * (h (b σ) * (K σ c)⁻¹) /
          (h (b (σ * τ)) * (K (σ * τ) c)⁻¹) =
        (ψ.a (a (σ,τ)) * ψ.U σ (b τ) * ψ.W σ τ c) /
          (φ.a (a (σ,τ)) * φ.U σ (b τ) * φ.W σ τ c)
      rw [ha, hU, hW, e, dc τ]
      simp only [map_mul, map_div, map_inv]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div, ofMul_inv]
      abel
    · change E.f (h (b σ) * (K σ c)⁻¹) * E.β σ (k c) / k c =
        (ψ.b (b σ) * ψ.V σ c) / (φ.b (b σ) * φ.V σ c)
      rw [hb, hV, dc σ]
      simp only [map_mul, map_inv]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div, ofMul_inv]
      abel
    · change E.g (k c) = ψ.c c / φ.c c
      rw [hc, mul_div_cancel_left]

end Transport

namespace Map

variable {D E : CoeffComplex Γ}

/-- An equivariant cochain map is a transport with trivial homotopies. -/
def toTransport (m : D.Map E) : D.Transport E where
  a := m.a
  b := m.b
  c := m.c
  squareF := m.squareF
  squareG := m.squareG
  U _ := 1
  V _ := 1
  W _ _ := 1
  lcU _ := IsLocallyConstant.const _
  lcV _ := IsLocallyConstant.const _
  lcW _ := IsLocallyConstant.const _
  actA σ x := by simp [m.actA]
  actB σ y := by simp [m.actB]
  actC σ z := by simp [m.actC]
  actU _ _ _ := by simp
  actV _ _ _ := by simp
  actW _ _ _ _ := by simp

theorem onH0_toTransport (m : D.Map E) : m.toTransport.onH0 = m.onH0 := by
  apply MonoidHom.ext
  intro x
  induction x using QuotientGroup.induction_on with
  | _ y =>
    change E.classOf (m.toTransport.cycles y) = E.classOf (m.cycles y)
    refine congrArg E.classOf (Subtype.ext ?_)
    ext <;> simp [toTransport, Transport.triples, Transport.cycles, Map.cycles, Map.triples]

end Map

end Langlands.Stabilization.TwistedElliptic.CoeffComplex

namespace Langlands.Stabilization.TwistedElliptic

/-- A homomorphism out of a group carrying the group topology coinduced by a map
`b` is continuous as soon as its composite with `b` is continuous. -/
theorem continuous_of_coinduced {X B B' : Type*} [TopologicalSpace X] [Group B] [Group B']
    [TopologicalSpace B'] [IsTopologicalGroup B'] (b : X → B) (f : B →* B')
    (hf : Continuous (f ∘ b)) :
    letI := (GroupTopology.coinduced b).toTopologicalSpace
    Continuous f := by
  let _ := (GroupTopology.coinduced b).toTopologicalSpace
  let T : GroupTopology B := ⟨TopologicalSpace.induced f inferInstance,
    isTopologicalGroup_induced f⟩
  apply continuous_iff_le_induced.mpr
  change (GroupTopology.coinduced b).toTopologicalSpace ≤ T.toTopologicalSpace
  apply GroupTopology.toTopologicalSpace_le.mpr
  apply sInf_le
  exact continuous_iff_coinduced_le.mp (continuous_induced_rng.mpr hf)

end Langlands.Stabilization.TwistedElliptic
