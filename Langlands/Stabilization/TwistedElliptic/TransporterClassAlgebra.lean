import Langlands.Stabilization.TwistedElliptic.TotalZero
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel

/-! # The group-theoretic core of the class of a transporter

Abstract groups and relations modelling the geometric adelic points used in
Labesse, *Stable twisted trace formula*, IV.2, pp. 513–514. The relations `LS`
and `LA` model conjugation lifted to the simply connected covers. -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic

namespace TransporterAlgebra

universe u

/-- The data of the transporter computation, with the properties used. -/
structure Frame (Γ : Type u) [Group Γ] [TopologicalSpace Γ] where
  H : Type u
  CI : Type u
  CG : Type u
  G0 : Type u
  CG0 : Type u
  S : Type u
  T : Type u
  Ssc : Type u
  Tsc : Type u
  V : Type u
  [gH : Group H]
  [gCI : Group CI]
  [gCG : Group CG]
  [gG0 : Group G0]
  [gCG0 : Group CG0]
  [gS : CommGroup S]
  [gT : CommGroup T]
  [gSsc : CommGroup Ssc]
  [gTsc : CommGroup Tsc]
  [gV : CommGroup V]
  aH : Γ →* Monoid.End H
  aCI : Γ →* Monoid.End CI
  aCG : Γ →* Monoid.End CG
  aG0 : Γ →* Monoid.End G0
  aCG0 : Γ →* Monoid.End CG0
  aT : Γ →* Monoid.End T
  aSsc : Γ →* Monoid.End Ssc
  aTsc : Γ →* Monoid.End Tsc
  aV : Γ →* Monoid.End V
  ι : CI →* H
  π : CG →* H
  lift : CI →* CG
  sS : Ssc →* CI
  tT : Tsc →* CG
  f : Ssc →* Tsc
  sT : S →* T
  tH : T →* H
  rr : Tsc →* T
  v : T →* V
  cP : G0 →* H
  π0 : CG0 →* G0
  dCG : CG0 →* CG
  ι_act : ∀ σ c, ι (aCI σ c) = aH σ (ι c)
  π_act : ∀ σ c, π (aCG σ c) = aH σ (π c)
  lift_act : ∀ σ c, lift (aCI σ c) = aCG σ (lift c)
  sS_act : ∀ σ e, sS (aSsc σ e) = aCI σ (sS e)
  tT_act : ∀ σ e, tT (aTsc σ e) = aCG σ (tT e)
  f_act : ∀ σ e, f (aSsc σ e) = aTsc σ (f e)
  tH_act : ∀ σ e, tH (aT σ e) = aH σ (tH e)
  rr_act : ∀ σ e, rr (aTsc σ e) = aT σ (rr e)
  v_act : ∀ σ e, v (aT σ e) = aV σ (v e)
  cP_act : ∀ σ g, cP (aG0 σ g) = aH σ (cP g)
  π0_act : ∀ σ g, π0 (aCG0 σ g) = aG0 σ (π0 g)
  dCG_act : ∀ σ g, dCG (aCG0 σ g) = aCG σ (dCG g)
  π_lift : ∀ c, π (lift c) = ι c
  tT_f : ∀ e, tT (f e) = lift (sS e)
  tH_rr : ∀ e, tH (rr e) = π (tT e)
  π_dCG : ∀ g, π (dCG g) = cP (π0 g)
  v_sT : ∀ s, v (sT s) = 1
  sS_inj : Function.Injective sS
  tT_inj : Function.Injective tT
  tH_inj : Function.Injective tH
  stable_preimage : ∀ g, ι g ∈ tH.range → g ∈ sS.range
  ambient_preimage : ∀ g, π g ∈ tH.range → g ∈ tT.range
  /-- Central geometric points. -/
  ZG : Subgroup G0
  /-- The centre of `J` on geometric points. -/
  ZJ : Subgroup G0
  /-- Elements acting trivially in the stable lifted conjugation. -/
  ZS : Subgroup H
  /-- Allowed outer conjugators for composition in `LS`. In the geometric frame
  this is the group of geometric adelic points of the normalizer functor of `range P.i`. -/
  NS : Subgroup H
  /-- Central elements of the enlarged group. -/
  ZA : Subgroup H
  /-- Geometric points of `Tsc` and of `V`. -/
  GTsc : Subgroup Tsc
  GV : Subgroup V
  ZG_central : ZG ≤ Subgroup.center G0
  ZG_act : ∀ σ, ∀ z ∈ ZG, aG0 σ z ∈ ZG
  ZJ_act : ∀ σ, ∀ b ∈ ZJ, aG0 σ b ∈ ZJ
  ZA_central : ZA ≤ Subgroup.center H
  ZA_le_ZS : ZA ≤ ZS
  ZS_le_NS : ZS ≤ NS
  ι_NS : ∀ c, ι c ∈ NS
  sT_NS : ∀ s, tH (sT s) ∈ NS
  ZG_cP : ∀ z ∈ ZG, cP z ∈ ZA
  ZG_torus : ∀ z ∈ ZG, ∃ β, tH β = cP z ∧ v β ∈ GV
  ZJ_cP : ∀ b ∈ ZJ, cP b ∈ ZS
  ZJ_torus : ∀ b ∈ ZJ, ∃ β, tH β = cP b ∧ v β ∈ GV
  ZG_lift : ∀ c, π0 c ∈ ZG → ∃ η ∈ GTsc, dCG c = tT η
  /-- Stable lifted conjugation. -/
  LS : H → CI → CI → Prop
  LS_unique : ∀ {h a b b'}, LS h a b → LS h a b' → b = b'
  LS_exists : ∀ s a, ∃ b, LS (tH (sT s)) a b
  LS_mul : ∀ {h a b a' b'}, LS h a b → LS h a' b' → LS h (a * a') (b * b')
  LS_comp : ∀ {h h' a b c}, h' ∈ NS → LS h a b → LS h' b c → LS (h' * h) a c
  LS_inner : ∀ e a, LS (ι e) a (e * a * e⁻¹)
  LS_neutral : ∀ {m h a b}, m ∈ ZS → LS h a b → LS (m * h) a b
  LS_act : ∀ σ {h a b}, LS h a b → LS (aH σ h) (aCI σ a) (aCI σ b)
  LS_torus : ∀ s e, LS (tH (sT s)) (sS e) (sS e)
  LS_image : ∀ {h a b}, LS h a b → ι b = h * ι a * h⁻¹
  /-- Ambient lifted conjugation. -/
  LA : H → CG → CG → Prop
  LA_unique : ∀ {h a b b'}, LA h a b → LA h a b' → b = b'
  LA_exists : ∀ τ a, ∃ b, LA (tH τ) a b
  LA_mul : ∀ {h a b a' b'}, LA h a b → LA h a' b' → LA h (a * a') (b * b')
  LA_comp : ∀ {h h' a b c}, LA h a b → LA h' b c → LA (h' * h) a c
  LA_inner : ∀ e a, LA (π e) a (e * a * e⁻¹)
  LA_neutral : ∀ {m h a b}, m ∈ ZA → LA h a b → LA (m * h) a b
  LA_act : ∀ σ {h a b}, LA h a b → LA (aH σ h) (aCG σ a) (aCG σ b)
  LA_torus : ∀ τ e, LA (tH τ) (tT e) (tT e)
  LA_image : ∀ {h a b}, LA h a b → π b = h * π a * h⁻¹
  LA_stable : ∀ {s a b}, LS (tH (sT s)) a b → LA (tH (sT s)) (lift a) (lift b)
  LA_ZJ : ∀ b ∈ ZJ, ∀ c, LA (cP b) (lift c) (lift c)
  aCI_lc : ∀ c, IsLocallyConstant fun σ => aCI σ c
  aCG_lc : ∀ c, IsLocallyConstant fun σ => aCG σ c
  /-- The inner twisting cochain, with central defect. -/
  u : Γ → G0
  u_defect : ∀ σ τ, u σ * aG0 σ (u τ) * (u (σ * τ))⁻¹ ∈ ZG
  /-- The coefficient complex and the projections to it. -/
  Dc : CoeffComplex Γ
  pA : Ssc →* Dc.A
  pB : Tsc →* Dc.B
  pC : V →* Dc.C
  pA_act : ∀ σ e, pA (aSsc σ e) = Dc.α σ (pA e)
  pB_act : ∀ σ e, pB (aTsc σ e) = Dc.β σ (pB e)
  pC_act : ∀ σ e, pC (aV σ e) = Dc.γ σ (pC e)
  pB_f : ∀ e, pB (f e) = Dc.f (pA e)
  pC_g : ∀ e, pC (v (rr e)) = Dc.g (pB e)
  pB_G : ∀ e ∈ GTsc, pB e = 1
  pC_G : ∀ e ∈ GV, pC e = 1

namespace Frame

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (Φ : Frame Γ)

attribute [instance] gH gCI gCG gG0 gCG0 gS gT gSsc gTsc gV

/-- The cochain `x · cP(u σ) · σ(x)⁻¹`. -/
def discrepancy (x : Φ.H) (σ : Γ) : Φ.H :=
  x * Φ.cP (Φ.u σ) * (Φ.aH σ x)⁻¹

/-- A factorization of a transporter `x`, as in `Enlargement.Factorization`. -/
structure Fact (x : Φ.H) where
  U : Γ → Φ.CG0
  z : Γ → Φ.G0
  U_cont : IsLocallyConstant U
  z_cont : IsLocallyConstant z
  central : ∀ σ, z σ ∈ Φ.ZG
  twist_eq : ∀ σ, Φ.u σ = Φ.π0 (U σ) * z σ
  X : Φ.CG
  t : Φ.T
  point_eq : x = Φ.π X * Φ.tH t
  b : Γ → Φ.G0
  k : Γ → Φ.CI
  s : Γ → Φ.S
  b_cont : IsLocallyConstant b
  k_cont : IsLocallyConstant k
  s_cont : IsLocallyConstant s
  centerJ : ∀ σ, b σ ∈ Φ.ZJ
  discrepancy_eq : ∀ σ, Φ.discrepancy x σ = Φ.cP (b σ) * Φ.ι (k σ) * Φ.tH (Φ.sT (s σ))

variable {Φ} {x : Φ.H}

namespace Fact

variable (A : Φ.Fact x)

/-- The residual toral factor. -/
def residual (σ : Γ) : Φ.H :=
  Φ.cP (A.b σ) * Φ.tH (Φ.sT (A.s σ)) * (Φ.cP (A.z σ))⁻¹

/-- The defect equation in the simply connected stable group. -/
def StableEquation (d : Γ × Γ → Φ.Ssc) : Prop :=
  ∀ σ τ : Γ, ∃ y : Φ.CI, Φ.LS (Φ.tH (Φ.sT (A.s σ))) (Φ.aCI σ (A.k τ)) y ∧
    A.k σ * y * Φ.sS (d (σ, τ)) = A.k (σ * τ)

/-- The defect equation in the ambient simply connected group. -/
def AmbientEquation (w : Γ → Φ.Tsc) : Prop :=
  ∀ σ : Γ, ∃ y v : Φ.CG, Φ.LA (Φ.tH A.t) (Φ.dCG (A.U σ)) y ∧
    Φ.LA (A.residual σ) (Φ.aCG σ A.X) v ∧
    A.X * y = Φ.lift (A.k σ) * v * Φ.tT (w σ)

/-- The triple in the coefficient complex. -/
def triple (d : Γ × Γ → Φ.Ssc) (w : Γ → Φ.Tsc) : Φ.Dc.Triples :=
  (fun p => Φ.pA (d p), fun σ => Φ.pB (w σ), Φ.pC (Φ.v A.t))

end Fact

/-! ### Elementary consequences of the axioms -/

omit [TopologicalSpace Γ] in
theorem act_mul_apply {M : Type u} [Monoid M] (a : Γ →* Monoid.End M) (σ τ : Γ) (m : M) :
    a (σ * τ) m = a σ (a τ m) := by
  rw [map_mul]
  rfl

variable (Φ)

/-- The defect of the inner twisting cochain. -/
def ξ (σ τ : Γ) : Φ.G0 := Φ.u σ * Φ.aG0 σ (Φ.u τ) * (Φ.u (σ * τ))⁻¹

variable {Φ}

theorem LS_one {m : Φ.H} (hm : m ∈ Φ.ZS) (c : Φ.CI) : Φ.LS m c c := by
  have h := Φ.LS_neutral hm (Φ.LS_inner 1 c)
  simpa only [map_one, mul_one, one_mul, inv_one] using h

theorem commute_ZS {m : Φ.H} (hm : m ∈ Φ.ZS) (c : Φ.CI) : Commute m (Φ.ι c) := by
  have h := Φ.LS_image (LS_one hm c)
  change m * Φ.ι c = Φ.ι c * m
  calc m * Φ.ι c = m * Φ.ι c * m⁻¹ * m := by group
    _ = Φ.ι c * m := by rw [← h]

theorem LA_one {m : Φ.H} (hm : m ∈ Φ.ZA) (c : Φ.CG) : Φ.LA m c c := by
  have h := Φ.LA_neutral hm (Φ.LA_inner 1 c)
  simpa only [map_one, mul_one, one_mul, inv_one] using h

theorem central_ZA {m : Φ.H} (hm : m ∈ Φ.ZA) (h : Φ.H) : m * h = h * m :=
  ((Subgroup.mem_center_iff.mp (Φ.ZA_central hm)) h).symm

theorem ξ_mem (σ τ : Γ) : Φ.ξ σ τ ∈ Φ.ZG := Φ.u_defect σ τ

theorem discrepancy_cocycle (σ τ : Γ) :
    Φ.discrepancy x σ * Φ.aH σ (Φ.discrepancy x τ) =
      Φ.cP (Φ.ξ σ τ) * Φ.discrepancy x (σ * τ) := by
  have hc := central_ZA (Φ.ZG_cP _ (ξ_mem (Φ := Φ) σ τ))
  have hu : Φ.u σ * Φ.aG0 σ (Φ.u τ) = Φ.ξ σ τ * Φ.u (σ * τ) := by
    simp only [ξ]
    group
  unfold discrepancy
  rw [act_mul_apply Φ.aH σ τ x]
  simp only [map_mul, map_inv]
  rw [show ∀ w : Φ.H, Φ.cP (Φ.ξ σ τ) * (x * Φ.cP (Φ.u (σ * τ)) * w) =
      x * Φ.cP (Φ.ξ σ τ) * Φ.cP (Φ.u (σ * τ)) * w from fun w => by
    rw [← mul_assoc, ← mul_assoc, hc x]]
  calc x * Φ.cP (Φ.u σ) * (Φ.aH σ x)⁻¹ *
        (Φ.aH σ x * Φ.aH σ (Φ.cP (Φ.u τ)) * (Φ.aH σ (Φ.aH τ x))⁻¹)
      = x * (Φ.cP (Φ.u σ) * Φ.cP (Φ.aG0 σ (Φ.u τ))) * (Φ.aH σ (Φ.aH τ x))⁻¹ := by
        rw [Φ.cP_act]
        group
    _ = x * Φ.cP (Φ.ξ σ τ) * Φ.cP (Φ.u (σ * τ)) * (Φ.aH σ (Φ.aH τ x))⁻¹ := by
        rw [← map_mul, hu, map_mul]
        group

namespace Fact

variable (A : Φ.Fact x)

/-- A toral lift of the factor in the centre of `J`. -/
def β (σ : Γ) : Φ.T := Classical.choose (Φ.ZJ_torus (A.b σ) (A.centerJ σ))

theorem tH_β (σ : Γ) : Φ.tH (A.β σ) = Φ.cP (A.b σ) :=
  (Classical.choose_spec (Φ.ZJ_torus (A.b σ) (A.centerJ σ))).1

theorem v_β (σ : Γ) : Φ.v (A.β σ) ∈ Φ.GV :=
  (Classical.choose_spec (Φ.ZJ_torus (A.b σ) (A.centerJ σ))).2

/-- The toral factor of the discrepancy. -/
def θ (σ : Γ) : Φ.T := A.β σ * Φ.sT (A.s σ)

theorem tH_θ (σ : Γ) : Φ.tH (A.θ σ) = Φ.cP (A.b σ) * Φ.tH (Φ.sT (A.s σ)) := by
  rw [θ, map_mul, tH_β]

theorem discrepancy_eq' (σ : Γ) :
    Φ.discrepancy x σ = Φ.ι (A.k σ) * Φ.tH (A.θ σ) := by
  rw [A.discrepancy_eq, tH_θ, ← mul_assoc,
    (commute_ZS (Φ.ZJ_cP _ (A.centerJ σ)) (A.k σ)).eq]

theorem LS_θ_iff (σ : Γ) {a b : Φ.CI} :
    Φ.LS (Φ.tH (A.θ σ)) a b ↔ Φ.LS (Φ.tH (Φ.sT (A.s σ))) a b := by
  have hb := Φ.ZJ_cP _ (A.centerJ σ)
  rw [tH_θ]
  constructor
  · intro h
    have h' := Φ.LS_neutral (Φ.ZS.inv_mem hb) h
    rwa [← mul_assoc, inv_mul_cancel, one_mul] at h'
  · exact Φ.LS_neutral hb

/-- The image of a solution of the stable equation in the enlarged group. -/
theorem stable_image {σ τ : Γ} {y : Φ.CI} {g : Φ.CI}
    (hy : Φ.LS (Φ.tH (Φ.sT (A.s σ))) (Φ.aCI σ (A.k τ)) y)
    (he : A.k σ * y * g = A.k (σ * τ)) :
    Φ.ι g =
      (Φ.cP (Φ.ξ σ τ))⁻¹ * Φ.tH (A.θ σ * Φ.aT σ (A.θ τ) * (A.θ (σ * τ))⁻¹) := by
  have hc := central_ZA (Φ.ZA.inv_mem (Φ.ZG_cP _ (ξ_mem (Φ := Φ) σ τ)))
  have himg := Φ.LS_image ((A.LS_θ_iff σ).mpr hy)
  rw [Φ.ι_act] at himg
  have hcoc := discrepancy_cocycle (x := x) (Φ := Φ) σ τ
  rw [A.discrepancy_eq', A.discrepancy_eq', A.discrepancy_eq', map_mul] at hcoc
  have h1 : Φ.ι g = (Φ.ι y)⁻¹ * (Φ.ι (A.k σ))⁻¹ * Φ.ι (A.k (σ * τ)) := by
    rw [← he]
    simp only [map_mul]
    group
  have h2 : Φ.ι (A.k (σ * τ)) =
      (Φ.ι (A.k σ) * Φ.tH (A.θ σ) * (Φ.aH σ (Φ.ι (A.k τ)) * Φ.aH σ (Φ.tH (A.θ τ)))) *
        (Φ.tH (A.θ (σ * τ)))⁻¹ * (Φ.cP (Φ.ξ σ τ))⁻¹ := by
    rw [hcoc, ← hc]
    group
  rw [h1, h2, himg, hc]
  simp only [map_mul, map_inv, ← Φ.tH_act]
  group

/-- Write `r σ = tH (sT (s σ))`. The stable equation gives
`ι (sS e) · r (σ * τ) = m · (r σ · σ(r τ))` for some `m ∈ ZS`. -/
theorem stable_image_mul {σ τ : Γ} {y : Φ.CI} {e : Φ.Ssc}
    (hy : Φ.LS (Φ.tH (Φ.sT (A.s σ))) (Φ.aCI σ (A.k τ)) y)
    (he : A.k σ * y * Φ.sS e = A.k (σ * τ)) :
    ∃ m ∈ Φ.ZS, Φ.ι (Φ.sS e) * Φ.tH (Φ.sT (A.s (σ * τ))) =
      m * (Φ.tH (Φ.sT (A.s σ)) * Φ.aH σ (Φ.tH (Φ.sT (A.s τ)))) := by
  refine ⟨(Φ.cP (Φ.ξ σ τ))⁻¹ * Φ.tH (A.β σ * Φ.aT σ (A.β τ) * (A.β (σ * τ))⁻¹), ?_, ?_⟩
  · refine Φ.ZS.mul_mem (Φ.ZS.inv_mem (Φ.ZA_le_ZS (Φ.ZG_cP _ (ξ_mem (Φ := Φ) σ τ)))) ?_
    rw [map_mul, map_mul, map_inv, Φ.tH_act, A.tH_β, A.tH_β, A.tH_β, ← Φ.cP_act]
    exact Φ.ZS.mul_mem (Φ.ZS.mul_mem (Φ.ZJ_cP _ (A.centerJ σ))
      (Φ.ZJ_cP _ (Φ.ZJ_act σ _ (A.centerJ τ)))) (Φ.ZS.inv_mem (Φ.ZJ_cP _ (A.centerJ _)))
  · rw [A.stable_image hy he, ← Φ.tH_act, mul_assoc, mul_assoc (Φ.cP (Φ.ξ σ τ))⁻¹, ← map_mul,
      ← map_mul, ← map_mul]
    congr 2
    apply Additive.ofMul.injective
    simp only [θ, map_mul, ofMul_mul, ofMul_inv]
    abel

/-- `∂d = 1`, compared through the two associations of three factors. -/
theorem stable_cocycle {d : Γ × Γ → Φ.Ssc} (hd : A.StableEquation d) (σ τ υ : Γ) :
    Φ.aSsc σ (d (τ, υ)) * d (σ, τ * υ) = d (σ * τ, υ) * d (σ, τ) := by
  obtain ⟨y1, hy1, he1⟩ := hd σ (τ * υ)
  obtain ⟨y2, hy2, he2⟩ := hd τ υ
  obtain ⟨y3, hy3, he3⟩ := hd σ τ
  obtain ⟨y4, hy4, he4⟩ := hd (σ * τ) υ
  obtain ⟨Y1, hY1⟩ := Φ.LS_exists (A.s σ) (Φ.aCI σ y2)
  have hprod : Φ.LS (Φ.tH (Φ.sT (A.s σ))) (Φ.aCI σ (A.k (τ * υ)))
      (y3 * Y1 * Φ.sS (Φ.aSsc σ (d (τ, υ)))) := by
    rw [← he2, map_mul, map_mul, ← Φ.sS_act]
    exact Φ.LS_mul (Φ.LS_mul hy3 hY1) (Φ.LS_torus _ _)
  have hy1' := Φ.LS_unique hy1 hprod
  have hact := Φ.LS_act σ hy2
  rw [← act_mul_apply Φ.aCI σ τ (A.k υ)] at hact
  have hc1 := Φ.LS_comp (Φ.sT_NS (A.s σ)) hact hY1
  have hc2 := Φ.LS_comp (Φ.ι_NS (Φ.sS (d (σ, τ)))) hy4 (Φ.LS_inner (Φ.sS (d (σ, τ))) y4)
  obtain ⟨m, hm, hmeq⟩ := A.stable_image_mul hy3 he3
  rw [hmeq] at hc2
  have hY := Φ.LS_unique (Φ.LS_neutral hm hc1) hc2
  have key : A.k σ * y1 * Φ.sS (d (σ, τ * υ)) = A.k (σ * τ) * y4 * Φ.sS (d (σ * τ, υ)) := by
    rw [he1, he4, mul_assoc]
  rw [he3.symm, hy1', hY] at key
  have h5 : (Φ.sS (d (σ, τ)))⁻¹ * Φ.sS (Φ.aSsc σ (d (τ, υ))) * Φ.sS (d (σ, τ * υ)) =
      Φ.sS (d (σ * τ, υ)) := by
    have := congrArg (fun g => (A.k σ * y3 * Φ.sS (d (σ, τ)) * y4)⁻¹ * g) key
    calc (Φ.sS (d (σ, τ)))⁻¹ * Φ.sS (Φ.aSsc σ (d (τ, υ))) * Φ.sS (d (σ, τ * υ))
        = (A.k σ * y3 * Φ.sS (d (σ, τ)) * y4)⁻¹ * (A.k σ * (y3 * (Φ.sS (d (σ, τ)) * y4 *
            (Φ.sS (d (σ, τ)))⁻¹) * Φ.sS (Φ.aSsc σ (d (τ, υ)))) * Φ.sS (d (σ, τ * υ))) := by
          group
      _ = Φ.sS (d (σ * τ, υ)) := by rw [this]; group
  apply Φ.sS_inj
  rw [map_mul, map_mul, ← map_mul Φ.sS (d (σ * τ, υ)), mul_comm (d (σ * τ, υ)), map_mul, ← h5]
  group

/-- Solutions of the stable equation exist. -/
theorem stable_exists : ∃ d : Γ × Γ → Φ.Ssc, A.StableEquation d := by
  have h : ∀ p : Γ × Γ, ∃ e : Φ.Ssc, ∃ y : Φ.CI,
      Φ.LS (Φ.tH (Φ.sT (A.s p.1))) (Φ.aCI p.1 (A.k p.2)) y ∧
        A.k p.1 * y * Φ.sS e = A.k (p.1 * p.2) := by
    rintro ⟨σ, τ⟩
    obtain ⟨y, hy⟩ := Φ.LS_exists (A.s σ) (Φ.aCI σ (A.k τ))
    obtain ⟨ζ, hζ, -⟩ := Φ.ZG_torus _ (ξ_mem (Φ := Φ) σ τ)
    have hg : A.k σ * y * ((A.k σ * y)⁻¹ * A.k (σ * τ)) = A.k (σ * τ) := by group
    obtain ⟨e, he⟩ := MonoidHom.mem_range.mp (Φ.stable_preimage _
      (MonoidHom.mem_range.mpr ⟨ζ⁻¹ * (A.θ σ * Φ.aT σ (A.θ τ) * (A.θ (σ * τ))⁻¹), by
        rw [A.stable_image hy hg]
        simp only [map_mul, map_inv, hζ]⟩))
    exact ⟨e, y, hy, by rw [he]; group⟩
  choose d y hy he using h
  exact ⟨d, fun σ τ => ⟨y (σ, τ), hy (σ, τ), he (σ, τ)⟩⟩

/-- Solutions of the stable equation are unique. -/
theorem stable_unique {d d' : Γ × Γ → Φ.Ssc} (hd : A.StableEquation d)
    (hd' : A.StableEquation d') : d = d' := by
  funext ⟨σ, τ⟩
  obtain ⟨y, hy, he⟩ := hd σ τ
  obtain ⟨y', hy', he'⟩ := hd' σ τ
  rw [Φ.LS_unique hy' hy] at he'
  exact Φ.sS_inj (mul_left_cancel (he.trans he'.symm))

/-- Solutions of the stable equation are locally constant. -/
theorem stable_lc [ContinuousMul Γ] {d : Γ × Γ → Φ.Ssc} (hd : A.StableEquation d) :
    IsLocallyConstant d := by
  rw [IsLocallyConstant.iff_eventually_eq]
  rintro ⟨σ, τ⟩
  have h1 : ∀ᶠ p in nhds (σ, τ), A.s p.1 = A.s σ ∧ A.k p.1 = A.k σ :=
    (continuous_fst.tendsto (σ, τ)).eventually
      (((IsLocallyConstant.iff_eventually_eq _).mp A.s_cont σ).and
        ((IsLocallyConstant.iff_eventually_eq _).mp A.k_cont σ))
  have h2 : ∀ᶠ p in nhds (σ, τ), A.k (p.1 * p.2) = A.k (σ * τ) :=
    (continuous_mul.tendsto (σ, τ)).eventually
      ((IsLocallyConstant.iff_eventually_eq _).mp A.k_cont (σ * τ))
  have h3 : ∀ᶠ p in nhds (σ, τ), Φ.aCI p.1 (A.k p.2) = Φ.aCI σ (A.k τ) := by
    rw [nhds_prod_eq]
    filter_upwards [((IsLocallyConstant.iff_eventually_eq _).mp (Φ.aCI_lc (A.k τ)) σ).prod_mk
      ((IsLocallyConstant.iff_eventually_eq _).mp A.k_cont τ)] with p hp
    rw [hp.2, hp.1]
  filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
  rcases p with ⟨σ', τ'⟩
  dsimp only at hp1 hp2 hp3
  obtain ⟨y, hy, he⟩ := hd σ τ
  obtain ⟨y', hy', he'⟩ := hd σ' τ'
  rw [hp1.1, hp3] at hy'
  rw [hp1.2, hp2, Φ.LS_unique hy' hy] at he'
  exact Φ.sS_inj (mul_left_cancel (he'.trans he.symm))

end Fact

/-! ### Lifted conjugation by toral elements in the ambient cover -/

omit [Group Γ] [TopologicalSpace Γ] in
/-- The rearrangement used for the ambient cocycle identity. -/
theorem ambient_aux {G : Type*} [Group G] {L1 L2 X Yσ Yστ Y' Wσ Wστ W' Fd : G}
    (h : L1⁻¹ * (X * Yσ) * Wσ⁻¹ * (Wσ * Y' * Wσ⁻¹) =
      L1⁻¹ * L2 * Fd⁻¹ * (Fd * (L2⁻¹ * (X * Yστ) * Wστ⁻¹) * Fd⁻¹) * W') :
    Yστ⁻¹ * Yσ * Y' = Wστ⁻¹ * Fd⁻¹ * W' * Wσ := by
  calc Yστ⁻¹ * Yσ * Y'
      = Yστ⁻¹ * X⁻¹ * L1 * (L1⁻¹ * (X * Yσ) * Wσ⁻¹ * (Wσ * Y' * Wσ⁻¹)) * Wσ := by group
    _ = Yστ⁻¹ * X⁻¹ * L1 *
          (L1⁻¹ * L2 * Fd⁻¹ * (Fd * (L2⁻¹ * (X * Yστ) * Wστ⁻¹) * Fd⁻¹) * W') * Wσ := by
        rw [h]
    _ = Wστ⁻¹ * Fd⁻¹ * W' * Wσ := by group

variable (Φ) in
/-- Lifted conjugation by the image of a toral element, as an endomorphism. -/
def Ad (τ : Φ.T) : Φ.CG →* Φ.CG where
  toFun a := Classical.choose (Φ.LA_exists τ a)
  map_one' := by
    show Classical.choose (Φ.LA_exists τ 1) = 1
    have h1 := Classical.choose_spec (Φ.LA_exists τ 1)
    have h3 := Φ.LA_mul h1 h1
    rw [mul_one] at h3
    have h2 := Φ.LA_unique h1 h3
    exact mul_left_cancel (h2.symm.trans (mul_one _).symm)
  map_mul' a b := Φ.LA_unique (Classical.choose_spec (Φ.LA_exists τ (a * b)))
    (Φ.LA_mul (Classical.choose_spec (Φ.LA_exists τ a)) (Classical.choose_spec (Φ.LA_exists τ b)))

theorem Ad_spec (τ : Φ.T) (a : Φ.CG) : Φ.LA (Φ.tH τ) a (Φ.Ad τ a) :=
  Classical.choose_spec (Φ.LA_exists τ a)

theorem Ad_eq {τ : Φ.T} {a b : Φ.CG} (h : Φ.LA (Φ.tH τ) a b) : Φ.Ad τ a = b :=
  Φ.LA_unique (Ad_spec τ a) h

theorem Ad_comp (τ τ' : Φ.T) (a : Φ.CG) : Φ.Ad (τ * τ') a = Φ.Ad τ (Φ.Ad τ' a) :=
  Ad_eq (by rw [map_mul]; exact Φ.LA_comp (Ad_spec τ' a) (Ad_spec τ _))

theorem Ad_rr (e : Φ.Tsc) (a : Φ.CG) : Φ.Ad (Φ.rr e) a = Φ.tT e * a * (Φ.tT e)⁻¹ :=
  Ad_eq (by rw [Φ.tH_rr]; exact Φ.LA_inner _ _)

theorem Ad_tT (τ : Φ.T) (e : Φ.Tsc) : Φ.Ad τ (Φ.tT e) = Φ.tT e :=
  Ad_eq (Φ.LA_torus τ e)

theorem Ad_act (σ : Γ) (τ : Φ.T) (a : Φ.CG) :
    Φ.aCG σ (Φ.Ad τ a) = Φ.Ad (Φ.aT σ τ) (Φ.aCG σ a) :=
  (Ad_eq (by rw [Φ.tH_act]; exact Φ.LA_act σ (Ad_spec τ a))).symm

theorem Ad_central {τ : Φ.T} (h : Φ.tH τ ∈ Φ.ZA) (a : Φ.CG) : Φ.Ad τ a = a :=
  Ad_eq (LA_one h a)

theorem π_Ad (τ : Φ.T) (a : Φ.CG) : Φ.π (Φ.Ad τ a) = Φ.tH τ * Φ.π a * (Φ.tH τ)⁻¹ :=
  Φ.LA_image (Ad_spec τ a)

namespace Fact

variable (A : Φ.Fact x)

/-- A toral lift of the central factor of the twist. -/
def ζ (σ : Γ) : Φ.T := Classical.choose (Φ.ZG_torus (A.z σ) (A.central σ))

theorem tH_ζ (σ : Γ) : Φ.tH (A.ζ σ) = Φ.cP (A.z σ) :=
  (Classical.choose_spec (Φ.ZG_torus (A.z σ) (A.central σ))).1

theorem v_ζ (σ : Γ) : Φ.v (A.ζ σ) ∈ Φ.GV :=
  (Classical.choose_spec (Φ.ZG_torus (A.z σ) (A.central σ))).2

/-- A toral element whose image is the residual factor. -/
def ρ (σ : Γ) : Φ.T := A.θ σ * (A.ζ σ)⁻¹

theorem tH_ρ' (σ : Γ) : Φ.tH (A.ρ σ) = Φ.tH (A.θ σ) * (Φ.cP (A.z σ))⁻¹ := by
  rw [ρ, map_mul, map_inv, tH_ζ]

theorem tH_ρ (σ : Γ) : Φ.tH (A.ρ σ) = A.residual σ := by
  rw [tH_ρ', tH_θ, residual]

/-- The ambient equation with the lifted conjugations written as functions. -/
theorem ambient_iff (w : Γ → Φ.Tsc) : A.AmbientEquation w ↔ ∀ σ,
    A.X * Φ.Ad A.t (Φ.dCG (A.U σ)) =
      Φ.lift (A.k σ) * Φ.Ad (A.ρ σ) (Φ.aCG σ A.X) * Φ.tT (w σ) := by
  constructor
  · intro h σ
    obtain ⟨y, v, hy, hv, he⟩ := h σ
    rw [← A.tH_ρ] at hv
    rw [Ad_eq hy, Ad_eq hv, he]
  · intro h σ
    exact ⟨Φ.Ad A.t (Φ.dCG (A.U σ)), Φ.Ad (A.ρ σ) (Φ.aCG σ A.X), Ad_spec _ _,
      by rw [← A.tH_ρ]; exact Ad_spec _ _, h σ⟩

/-- Project the missing factor `(lift(k σ) · Ad(ρ σ)(σ X))⁻¹ · (X · Ad t (dCG(U σ)))`
to the enlarged group. The ambient equation asks for `w σ` mapping to this factor
under `tT`. -/
theorem ambient_pi (σ : Γ) :
    Φ.π ((Φ.lift (A.k σ) * Φ.Ad (A.ρ σ) (Φ.aCG σ A.X))⁻¹ *
        (A.X * Φ.Ad A.t (Φ.dCG (A.U σ)))) =
      Φ.tH (A.ρ σ * Φ.aT σ A.t * A.t⁻¹) := by
  have hc : ∀ h : Φ.H, Φ.cP (A.z σ) * h = h * Φ.cP (A.z σ) :=
    central_ZA (Φ.ZG_cP _ (A.central σ))
  have hc' : ∀ h : Φ.H, (Φ.cP (A.z σ))⁻¹ * h = h * (Φ.cP (A.z σ))⁻¹ :=
    central_ZA (Φ.ZA.inv_mem (Φ.ZG_cP _ (A.central σ)))
  have hd : Φ.ι (A.k σ) * Φ.tH (A.θ σ) = Φ.π A.X * Φ.tH A.t * Φ.cP (Φ.π0 (A.U σ)) *
      Φ.cP (A.z σ) * (Φ.aH σ (Φ.tH A.t))⁻¹ * (Φ.aH σ (Φ.π A.X))⁻¹ := by
    calc Φ.ι (A.k σ) * Φ.tH (A.θ σ) = Φ.discrepancy x σ := (A.discrepancy_eq' σ).symm
      _ = (Φ.π A.X * Φ.tH A.t) * Φ.cP (Φ.π0 (A.U σ) * A.z σ) *
            (Φ.aH σ (Φ.π A.X * Φ.tH A.t))⁻¹ := by
          rw [← A.point_eq, ← A.twist_eq]; rfl
      _ = _ := by simp only [map_mul, mul_inv_rev, mul_assoc]
  have hk : Φ.ι (A.k σ) = Φ.π A.X * Φ.tH A.t * Φ.cP (Φ.π0 (A.U σ)) *
      Φ.cP (A.z σ) * (Φ.aH σ (Φ.tH A.t))⁻¹ * (Φ.aH σ (Φ.π A.X))⁻¹ * (Φ.tH (A.θ σ))⁻¹ := by
    rw [← hd]; group
  simp only [map_mul, map_inv, Φ.π_lift, π_Ad, Φ.π_act, Φ.π_dCG, Φ.tH_act, tH_ρ', hk]
  calc _ = Φ.tH (A.θ σ) * (Φ.cP (A.z σ))⁻¹ *
        ((Φ.aH σ (Φ.π A.X))⁻¹ * (Φ.cP (A.z σ) * Φ.aH σ (Φ.π A.X))) *
        (Φ.aH σ (Φ.tH A.t) * (Φ.cP (A.z σ))⁻¹) * (Φ.tH A.t)⁻¹ := by group
    _ = Φ.tH (A.θ σ) * (Φ.cP (A.z σ))⁻¹ *
        ((Φ.aH σ (Φ.π A.X))⁻¹ * (Φ.aH σ (Φ.π A.X) * Φ.cP (A.z σ))) *
        ((Φ.cP (A.z σ))⁻¹ * Φ.aH σ (Φ.tH A.t)) * (Φ.tH A.t)⁻¹ := by
      rw [hc (Φ.aH σ (Φ.π A.X)), ← hc' (Φ.aH σ (Φ.tH A.t))]
    _ = _ := by group

/-- Solutions of the ambient equation exist. -/
theorem ambient_exists : ∃ w : Γ → Φ.Tsc, A.AmbientEquation w := by
  have h : ∀ σ, ∃ e : Φ.Tsc, Φ.tT e = (Φ.lift (A.k σ) * Φ.Ad (A.ρ σ) (Φ.aCG σ A.X))⁻¹ *
      (A.X * Φ.Ad A.t (Φ.dCG (A.U σ))) := fun σ =>
    MonoidHom.mem_range.mp (Φ.ambient_preimage _
      (MonoidHom.mem_range.mpr ⟨_, (A.ambient_pi σ).symm⟩))
  choose w hw using h
  refine ⟨w, (A.ambient_iff w).mpr fun σ => ?_⟩
  rw [hw σ]
  group

/-- The toral image of a solution of the ambient equation. -/
theorem ambient_rr {w : Γ → Φ.Tsc} (hw : A.AmbientEquation w) (σ : Γ) :
    Φ.rr (w σ) = A.ρ σ * Φ.aT σ A.t * A.t⁻¹ := by
  apply Φ.tH_inj
  rw [Φ.tH_rr, ← A.ambient_pi σ, (A.ambient_iff w).mp hw σ]
  congr 1
  group

/-- Solutions of the ambient equation are unique. -/
theorem ambient_unique {w w' : Γ → Φ.Tsc} (hw : A.AmbientEquation w)
    (hw' : A.AmbientEquation w') : w = w' := by
  funext σ
  have h := ((A.ambient_iff w).mp hw σ).symm.trans ((A.ambient_iff w').mp hw' σ)
  exact Φ.tT_inj (mul_left_cancel h)

/-- Solutions of the ambient equation are locally constant. -/
theorem ambient_lc {w : Γ → Φ.Tsc} (hw : A.AmbientEquation w) : IsLocallyConstant w := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp A.k_cont σ,
    (IsLocallyConstant.iff_eventually_eq _).mp A.b_cont σ,
    (IsLocallyConstant.iff_eventually_eq _).mp A.s_cont σ,
    (IsLocallyConstant.iff_eventually_eq _).mp A.z_cont σ,
    (IsLocallyConstant.iff_eventually_eq _).mp A.U_cont σ,
    (IsLocallyConstant.iff_eventually_eq _).mp (Φ.aCG_lc A.X) σ] with σ' h1 h2 h3 h4 h5 h6
  obtain ⟨y, v, hy, hv, he⟩ := hw σ
  obtain ⟨y', v', hy', hv', he'⟩ := hw σ'
  have hr : A.residual σ' = A.residual σ := by rw [residual, residual, h2, h3, h4]
  rw [h5] at hy'
  rw [hr, h6] at hv'
  rw [Φ.LA_unique hy' hy, Φ.LA_unique hv' hv, h1] at he'
  exact Φ.tT_inj (mul_left_cancel (he'.symm.trans he))

/-- The last component of the total cocycle identity. -/
theorem third {w : Γ → Φ.Tsc} (hw : A.AmbientEquation w) (σ : Γ) :
    Φ.Dc.γ σ (Φ.pC (Φ.v A.t)) = Φ.Dc.g (Φ.pB (w σ)) * Φ.pC (Φ.v A.t) := by
  have h : Φ.aT σ A.t = (A.β σ * Φ.sT (A.s σ))⁻¹ * A.ζ σ * Φ.rr (w σ) * A.t := by
    rw [A.ambient_rr hw σ, ρ, θ]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  rw [← Φ.pC_act, ← Φ.v_act, h, ← Φ.pC_g]
  simp only [map_mul, map_inv, Φ.v_sT, Φ.pC_G _ (A.v_β σ), Φ.pC_G _ (A.v_ζ σ),
    inv_one, one_mul, mul_one]

/-- The comparison element of the two twists lies over the centre. -/
theorem twist_defect (σ τ : Γ) :
    Φ.π0 ((A.U (σ * τ))⁻¹ * A.U σ * Φ.aCG0 σ (A.U τ)) ∈ Φ.ZG := by
  have hU : ∀ ρ, Φ.π0 (A.U ρ) = Φ.u ρ * (A.z ρ)⁻¹ := fun ρ =>
    eq_mul_inv_of_mul_eq (A.twist_eq ρ).symm
  have hz : ∀ g : Φ.G0, (A.z σ)⁻¹ * g = g * (A.z σ)⁻¹ := fun g =>
    ((Subgroup.mem_center_iff.mp (Φ.ZG_central (Φ.ZG.inv_mem (A.central σ)))) g).symm
  have hξ : ∀ g : Φ.G0, Φ.ξ σ τ * g = g * Φ.ξ σ τ := fun g =>
    ((Subgroup.mem_center_iff.mp (Φ.ZG_central (ξ_mem (Φ := Φ) σ τ))) g).symm
  have hu : Φ.u σ * Φ.aG0 σ (Φ.u τ) = Φ.ξ σ τ * Φ.u (σ * τ) := by
    simp only [ξ]
    group
  have key : Φ.π0 ((A.U (σ * τ))⁻¹ * A.U σ * Φ.aCG0 σ (A.U τ)) =
      A.z (σ * τ) * Φ.ξ σ τ * (A.z σ)⁻¹ * (Φ.aG0 σ (A.z τ))⁻¹ := by
    rw [map_mul, map_mul, map_inv, Φ.π0_act, hU, hU, hU, map_mul (Φ.aG0 σ), map_inv (Φ.aG0 σ)]
    calc (Φ.u (σ * τ) * (A.z (σ * τ))⁻¹)⁻¹ * (Φ.u σ * (A.z σ)⁻¹) *
          (Φ.aG0 σ (Φ.u τ) * (Φ.aG0 σ (A.z τ))⁻¹)
        = A.z (σ * τ) * (Φ.u (σ * τ))⁻¹ * (Φ.u σ * ((A.z σ)⁻¹ * Φ.aG0 σ (Φ.u τ))) *
            (Φ.aG0 σ (A.z τ))⁻¹ := by group
      _ = A.z (σ * τ) * (Φ.u (σ * τ))⁻¹ * (Φ.u σ * Φ.aG0 σ (Φ.u τ)) * (A.z σ)⁻¹ *
            (Φ.aG0 σ (A.z τ))⁻¹ := by rw [hz (Φ.aG0 σ (Φ.u τ))]; group
      _ = A.z (σ * τ) * ((Φ.u (σ * τ))⁻¹ * (Φ.u (σ * τ) * Φ.ξ σ τ)) * (A.z σ)⁻¹ *
            (Φ.aG0 σ (A.z τ))⁻¹ := by rw [hu, hξ (Φ.u (σ * τ))]; group
      _ = _ := by group
  rw [key]
  exact Φ.ZG.mul_mem (Φ.ZG.mul_mem (Φ.ZG.mul_mem (A.central _) (ξ_mem (Φ := Φ) σ τ))
    (Φ.ZG.inv_mem (A.central σ))) (Φ.ZG.inv_mem (Φ.ZG_act σ _ (A.central τ)))

/-- The middle component of the total cocycle identity, before reduction modulo
geometric points. -/
theorem ambient_cocycle {d : Γ × Γ → Φ.Ssc} {w : Γ → Φ.Tsc} (hd : A.StableEquation d)
    (hw : A.AmbientEquation w) (σ τ : Γ) :
    ∃ η ∈ Φ.GTsc, Φ.aTsc σ (w τ) * w σ = Φ.f (d (σ, τ)) * w (σ * τ) * η := by
  have E := (A.ambient_iff w).mp hw
  obtain ⟨y, hy, he⟩ := hd σ τ
  have Eτ : Φ.aCG σ A.X * Φ.Ad (Φ.aT σ A.t) (Φ.dCG (Φ.aCG0 σ (A.U τ))) =
      Φ.lift (Φ.aCI σ (A.k τ)) * Φ.Ad (Φ.aT σ (A.ρ τ)) (Φ.aCG (σ * τ) A.X) *
        Φ.tT (Φ.aTsc σ (w τ)) := by
    have h := congrArg (fun a => Φ.aCG σ a) (E τ)
    simp only [map_mul (Φ.aCG σ), Ad_act, ← Φ.dCG_act, ← Φ.lift_act, ← Φ.tT_act,
      ← act_mul_apply] at h
    exact h
  have Eτ' := congrArg (fun a => Φ.Ad (A.ρ σ) a) Eτ
  simp only [map_mul (Φ.Ad (A.ρ σ)), ← Ad_comp, Ad_tT] at Eτ'
  have F1 : Φ.Ad (A.ρ σ) (Φ.lift (Φ.aCI σ (A.k τ))) = Φ.lift y := by
    have hζ : Φ.tH (A.ζ σ)⁻¹ ∈ Φ.ZA := by
      rw [map_inv, A.tH_ζ]
      exact Φ.ZA.inv_mem (Φ.ZG_cP _ (A.central σ))
    rw [ρ, mul_comm (A.θ σ), Ad_comp, Ad_central hζ, θ, Ad_comp, Ad_eq (Φ.LA_stable hy)]
    exact Ad_eq (by rw [A.tH_β]; exact Φ.LA_ZJ _ (A.centerJ σ) y)
  have F2 : ∀ a, Φ.Ad (A.ρ σ * Φ.aT σ A.t) a =
      Φ.tT (w σ) * Φ.Ad A.t a * (Φ.tT (w σ))⁻¹ := by
    intro a
    have h : A.ρ σ * Φ.aT σ A.t = Φ.rr (w σ) * A.t := by
      rw [A.ambient_rr hw σ]
      group
    rw [h, Ad_comp, Ad_rr]
  have F3 : ∀ a, Φ.Ad (A.ρ σ * Φ.aT σ (A.ρ τ)) a =
      Φ.tT (Φ.f (d (σ, τ))) * Φ.Ad (A.ρ (σ * τ)) a * (Φ.tT (Φ.f (d (σ, τ))))⁻¹ := by
    intro a
    have hT : A.ρ σ * Φ.aT σ (A.ρ τ) = (A.θ σ * Φ.aT σ (A.θ τ) * (A.θ (σ * τ))⁻¹) *
        (A.ζ σ * Φ.aT σ (A.ζ τ) * (A.ζ (σ * τ))⁻¹)⁻¹ * A.ρ (σ * τ) := by
      simp only [ρ]
      apply Additive.ofMul.injective
      simp only [map_mul, map_inv, ofMul_mul, ofMul_inv]
      abel
    have hZ : Φ.tH (A.ζ σ * Φ.aT σ (A.ζ τ) * (A.ζ (σ * τ))⁻¹) =
        Φ.cP (A.z σ * Φ.aG0 σ (A.z τ) * (A.z (σ * τ))⁻¹) := by
      simp only [map_mul, map_inv, Φ.tH_act, A.tH_ζ, Φ.cP_act]
    have hZA : Φ.tH (A.ζ σ * Φ.aT σ (A.ζ τ) * (A.ζ (σ * τ))⁻¹) ∈ Φ.ZA := by
      rw [hZ]
      exact Φ.ZG_cP _ (Φ.ZG.mul_mem (Φ.ZG.mul_mem (A.central σ) (Φ.ZG_act σ _ (A.central τ)))
        (Φ.ZG.inv_mem (A.central _)))
    have hΘ := eq_inv_mul_iff_mul_eq.mp (A.stable_image hy he)
    have hm : Φ.cP (Φ.ξ σ τ) * (Φ.tH (A.ζ σ * Φ.aT σ (A.ζ τ) * (A.ζ (σ * τ))⁻¹))⁻¹ ∈ Φ.ZA :=
      Φ.ZA.mul_mem (Φ.ZG_cP _ (ξ_mem (Φ := Φ) σ τ)) (Φ.ZA.inv_mem hZA)
    have hH : Φ.tH (A.ρ σ * Φ.aT σ (A.ρ τ)) =
        (Φ.cP (Φ.ξ σ τ) * (Φ.tH (A.ζ σ * Φ.aT σ (A.ζ τ) * (A.ζ (σ * τ))⁻¹))⁻¹) *
          (Φ.ι (Φ.sS (d (σ, τ))) * Φ.tH (A.ρ (σ * τ))) := by
      rw [hT, map_mul, map_mul, map_inv, ← hΘ, mul_assoc (Φ.cP _) (Φ.ι _),
        ← central_ZA (Φ.ZA.inv_mem hZA) (Φ.ι (Φ.sS (d (σ, τ))))]
      group
    have hπ : Φ.π (Φ.tT (Φ.f (d (σ, τ)))) = Φ.ι (Φ.sS (d (σ, τ))) := by
      rw [Φ.tT_f, Φ.π_lift]
    apply Ad_eq
    rw [hH]
    refine Φ.LA_neutral hm (Φ.LA_comp (Ad_spec _ a) ?_)
    have h := Φ.LA_inner (Φ.tT (Φ.f (d (σ, τ)))) (Φ.Ad (A.ρ (σ * τ)) a)
    rwa [hπ] at h
  have hV : Φ.Ad (A.ρ σ) (Φ.aCG σ A.X) =
      (Φ.lift (A.k σ))⁻¹ * (A.X * Φ.Ad A.t (Φ.dCG (A.U σ))) * (Φ.tT (w σ))⁻¹ := by
    rw [E σ]
    group
  have hV' : Φ.Ad (A.ρ (σ * τ)) (Φ.aCG (σ * τ) A.X) =
      (Φ.lift (A.k (σ * τ)))⁻¹ * (A.X * Φ.Ad A.t (Φ.dCG (A.U (σ * τ)))) *
        (Φ.tT (w (σ * τ)))⁻¹ := by
    rw [E (σ * τ)]
    group
  have hY : Φ.lift y =
      (Φ.lift (A.k σ))⁻¹ * Φ.lift (A.k (σ * τ)) * (Φ.tT (Φ.f (d (σ, τ))))⁻¹ := by
    rw [← he, Φ.tT_f]
    simp only [map_mul]
    group
  rw [F1, F2, F3, hV, hV', hY] at Eτ'
  have key := ambient_aux Eτ'
  obtain ⟨η, hηG, hη⟩ := Φ.ZG_lift _ (A.twist_defect σ τ)
  refine ⟨η, hηG, ?_⟩
  have h2 : Φ.tT η = Φ.tT ((w (σ * τ))⁻¹ * (Φ.f (d (σ, τ)))⁻¹ * Φ.aTsc σ (w τ) * w σ) := by
    rw [← Ad_tT A.t η, ← hη]
    simp only [map_mul Φ.tT, map_inv Φ.tT, map_mul Φ.dCG, map_inv Φ.dCG, map_mul (Φ.Ad A.t),
      map_inv (Φ.Ad A.t)]
    exact key
  rw [Φ.tT_inj h2]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

/-- Solutions of the two defect equations give total cocycles. -/
theorem isCycle [ContinuousMul Γ] {d : Γ × Γ → Φ.Ssc} {w : Γ → Φ.Tsc}
    (hd : A.StableEquation d) (hw : A.AmbientEquation w) : Φ.Dc.IsCycle (A.triple d w) := by
  refine ⟨(A.stable_lc hd).comp _, (A.ambient_lc hw).comp _, ?_, ?_, ?_⟩
  · intro σ τ υ
    simp only [triple]
    rw [← Φ.pA_act, ← map_mul, ← map_mul, A.stable_cocycle hd]
  · intro σ τ
    obtain ⟨η, hη, h⟩ := A.ambient_cocycle hd hw σ τ
    simp only [triple]
    rw [← Φ.pB_act, ← map_mul, h, map_mul, map_mul, Φ.pB_G _ hη, mul_one, Φ.pB_f]
  · intro σ
    exact A.third hw σ

/-- A class computed by a factorization, as in `Factorization.Represents`. -/
def Represents (c : Φ.Dc.H0) : Prop :=
  ∃ (d : Γ × Γ → Φ.Ssc) (w : Γ → Φ.Tsc),
    IsLocallyConstant d ∧ IsLocallyConstant w ∧ A.StableEquation d ∧ A.AmbientEquation w ∧
      ∃ h : A.triple d w ∈ Φ.Dc.cycles, Φ.Dc.classOf ⟨A.triple d w, h⟩ = c

end Fact

/-! ### Independence of the factorization -/

/-- The triples of two factorizations of the same transporter differ by a boundary. -/
theorem compare (A A' : Φ.Fact x) {d d' : Γ × Γ → Φ.Ssc} {w w' : Γ → Φ.Tsc}
    (hd : A.StableEquation d) (hw : A.AmbientEquation w)
    (hd' : A'.StableEquation d') (hw' : A'.AmbientEquation w') :
    ∃ p : LocallyConstant Γ Φ.Dc.A × Φ.Dc.B,
      A'.triple d' w' = A.triple d w * Φ.Dc.boundary p := by
  -- the stable factors differ by a solution in `Ssc`
  have hεex : ∀ σ, ∃ ε : Φ.Ssc, Φ.sS ε = (A.k σ)⁻¹ * A'.k σ := by
    intro σ
    refine MonoidHom.mem_range.mp (Φ.stable_preimage _
      (MonoidHom.mem_range.mpr ⟨A.θ σ * (A'.θ σ)⁻¹, ?_⟩))
    have h3 := (A.discrepancy_eq' σ).symm.trans (A'.discrepancy_eq' σ)
    rw [map_mul, map_inv, map_mul, map_inv]
    calc Φ.tH (A.θ σ) * (Φ.tH (A'.θ σ))⁻¹
        = (Φ.ι (A.k σ))⁻¹ * (Φ.ι (A.k σ) * Φ.tH (A.θ σ)) * (Φ.tH (A'.θ σ))⁻¹ := by group
      _ = _ := by rw [h3]; group
  choose ε hε using hεex
  have hk' : ∀ ρ, A'.k ρ = A.k ρ * Φ.sS (ε ρ) := fun ρ => by rw [hε ρ]; group
  have hεlc : IsLocallyConstant ε := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro σ
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp A.k_cont σ,
      (IsLocallyConstant.iff_eventually_eq _).mp A'.k_cont σ] with σ' h1 h2
    exact Φ.sS_inj (by rw [hε, hε, h1, h2])
  have hθ : ∀ σ, Φ.tH (A'.θ σ) = (Φ.ι (Φ.sS (ε σ)))⁻¹ * Φ.tH (A.θ σ) := by
    intro σ
    have h3 := (A.discrepancy_eq' σ).symm.trans (A'.discrepancy_eq' σ)
    rw [hε σ, map_mul, map_inv]
    calc Φ.tH (A'.θ σ) = (Φ.ι (A'.k σ))⁻¹ * (Φ.ι (A'.k σ) * Φ.tH (A'.θ σ)) := by group
      _ = _ := by rw [← h3]; group
  -- The ratio of the lifts projects into `ZG`, so its image under `dCG` belongs to `tT(GTsc)`.
  have hηex : ∀ σ, ∃ η ∈ Φ.GTsc, Φ.dCG ((A.U σ)⁻¹ * A'.U σ) = Φ.tT η := by
    intro σ
    refine Φ.ZG_lift _ ?_
    have h1 := A.twist_eq σ
    have h2 := A'.twist_eq σ
    have h : Φ.π0 ((A.U σ)⁻¹ * A'.U σ) = A.z σ * (A'.z σ)⁻¹ := by
      rw [map_mul, map_inv]
      calc (Φ.π0 (A.U σ))⁻¹ * Φ.π0 (A'.U σ)
          = (Φ.π0 (A.U σ))⁻¹ * (Φ.π0 (A'.U σ) * A'.z σ) * (A'.z σ)⁻¹ := by group
        _ = _ := by rw [← h2, h1]; group
    rw [h]
    exact Φ.ZG.mul_mem (A.central σ) (Φ.ZG.inv_mem (A'.central σ))
  choose η hηG hη using hηex
  -- the ambient factors differ by an element of `Tsc`
  have hπ : Φ.π (A.X⁻¹ * A'.X) = Φ.tH (A.t * A'.t⁻¹) := by
    have hx : Φ.π A.X * Φ.tH A.t = Φ.π A'.X * Φ.tH A'.t := A.point_eq.symm.trans A'.point_eq
    rw [map_mul, map_inv, map_mul, map_inv]
    calc (Φ.π A.X)⁻¹ * Φ.π A'.X
        = (Φ.π A.X)⁻¹ * (Φ.π A'.X * Φ.tH A'.t) * (Φ.tH A'.t)⁻¹ := by group
      _ = _ := by rw [← hx]; group
  obtain ⟨e, he⟩ := MonoidHom.mem_range.mp (Φ.ambient_preimage _
    (MonoidHom.mem_range.mpr ⟨_, hπ.symm⟩))
  have hX : A'.X = A.X * Φ.tT e := by rw [he]; group
  have hre : Φ.rr e = A.t * A'.t⁻¹ := Φ.tH_inj (by rw [Φ.tH_rr, he, hπ])
  have ht : A'.t = A.t * (Φ.rr e)⁻¹ := by
    rw [hre]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  -- comparison of the stable defects
  have hdd : ∀ σ τ, d' (σ, τ) = d (σ, τ) * ε (σ * τ) * (Φ.aSsc σ (ε τ))⁻¹ * (ε σ)⁻¹ := by
    intro σ τ
    obtain ⟨y, hy, he1⟩ := hd σ τ
    obtain ⟨y', hy', he'⟩ := hd' σ τ
    have hy2 : Φ.LS (Φ.tH (Φ.sT (A'.s σ))) (Φ.aCI σ (A'.k τ))
        ((Φ.sS (ε σ))⁻¹ * (y * Φ.sS (Φ.aSsc σ (ε τ))) * Φ.sS (ε σ)) := by
      rw [← A'.LS_θ_iff, hθ σ, hk' τ, map_mul, ← Φ.sS_act]
      have h4 := Φ.LS_mul ((A.LS_θ_iff σ).mpr hy)
        ((A.LS_θ_iff σ).mpr (Φ.LS_torus (A.s σ) (Φ.aSsc σ (ε τ))))
      have h5 := Φ.LS_comp (Φ.ι_NS ((Φ.sS (ε σ))⁻¹)) h4 (Φ.LS_inner ((Φ.sS (ε σ))⁻¹) _)
      rwa [inv_inv, map_inv] at h5
    rw [Φ.LS_unique hy' hy2, hk' σ, hk' (σ * τ), ← he1] at he'
    have h6 : Φ.sS (Φ.aSsc σ (ε τ)) * Φ.sS (ε σ) * Φ.sS (d' (σ, τ)) =
        Φ.sS (d (σ, τ)) * Φ.sS (ε (σ * τ)) := by
      calc _ = (A.k σ * y)⁻¹ * (A.k σ * Φ.sS (ε σ) *
            ((Φ.sS (ε σ))⁻¹ * (y * Φ.sS (Φ.aSsc σ (ε τ))) * Φ.sS (ε σ)) *
              Φ.sS (d' (σ, τ))) := by group
        _ = _ := by rw [he']; group
    have h6' : Φ.aSsc σ (ε τ) * ε σ * d' (σ, τ) = d (σ, τ) * ε (σ * τ) :=
      Φ.sS_inj (by simp only [map_mul Φ.sS]; exact h6)
    calc d' (σ, τ) = (Φ.aSsc σ (ε τ) * ε σ)⁻¹ * (Φ.aSsc σ (ε τ) * ε σ * d' (σ, τ)) := by group
      _ = (Φ.aSsc σ (ε τ) * ε σ)⁻¹ * (d (σ, τ) * ε (σ * τ)) := by rw [h6']
      _ = _ := by
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv]
        abel
  -- comparison of the ambient defects
  have hww : ∀ σ, w' σ = w σ * η σ * e * (Φ.aTsc σ e)⁻¹ * (Φ.f (ε σ))⁻¹ := by
    intro σ
    obtain ⟨y, v, hy, hv, hE⟩ := hw σ
    obtain ⟨y', v', hy', hv', hE'⟩ := hw' σ
    have ht2 : Φ.tH A'.t = Φ.π (Φ.tT e)⁻¹ * Φ.tH A.t := by
      rw [ht, mul_comm A.t, map_mul, map_inv, Φ.tH_rr, map_inv]
    have hUη : Φ.dCG (A'.U σ) = Φ.dCG (A.U σ) * Φ.tT (η σ) := by
      rw [← hη σ, ← map_mul, mul_inv_cancel_left]
    have hy2 : Φ.LA (Φ.tH A'.t) (Φ.dCG (A'.U σ)) ((Φ.tT e)⁻¹ * (y * Φ.tT (η σ)) * Φ.tT e) := by
      rw [ht2, hUη]
      have h1 := Φ.LA_comp (Φ.LA_mul hy (Φ.LA_torus A.t (η σ)))
        (Φ.LA_inner (Φ.tT e)⁻¹ (y * Φ.tT (η σ)))
      rwa [inv_inv] at h1
    have hres : A'.residual σ =
        Φ.cP (A.z σ * (A'.z σ)⁻¹) * ((Φ.ι (Φ.sS (ε σ)))⁻¹ * A.residual σ) := by
      have c1 := central_ZA (Φ.ZG_cP _ (A.central σ))
      have c2 := central_ZA (Φ.ZA.inv_mem (Φ.ZG_cP _ (A'.central σ)))
      rw [← A.tH_ρ, ← A'.tH_ρ, A.tH_ρ', A'.tH_ρ', hθ σ, map_mul, map_inv]
      calc _ = Φ.cP (A.z σ) * ((Φ.cP (A'.z σ))⁻¹ *
            ((Φ.ι (Φ.sS (ε σ)))⁻¹ * Φ.tH (A.θ σ))) * (Φ.cP (A.z σ))⁻¹ := by
            rw [c2, c1]; group
        _ = _ := by group
    have hπf : Φ.π (Φ.tT (Φ.f (ε σ))) = Φ.ι (Φ.sS (ε σ)) := by rw [Φ.tT_f, Φ.π_lift]
    have hv2 : Φ.LA (A'.residual σ) (Φ.aCG σ A'.X)
        ((Φ.tT (Φ.f (ε σ)))⁻¹ * (v * Φ.tT (Φ.aTsc σ e)) * Φ.tT (Φ.f (ε σ))) := by
      rw [hres, hX, map_mul (Φ.aCG σ), ← Φ.tT_act]
      have h0 : Φ.LA (A.residual σ) (Φ.tT (Φ.aTsc σ e)) (Φ.tT (Φ.aTsc σ e)) := by
        rw [← A.tH_ρ]; exact Φ.LA_torus _ _
      have h2 := Φ.LA_comp (Φ.LA_mul hv h0)
        (Φ.LA_inner (Φ.tT (Φ.f (ε σ)))⁻¹ (v * Φ.tT (Φ.aTsc σ e)))
      rw [inv_inv, map_inv, hπf] at h2
      exact Φ.LA_neutral (Φ.ZG_cP _ (Φ.ZG.mul_mem (A.central σ) (Φ.ZG.inv_mem (A'.central σ))))
        h2
    have he' := hE'
    rw [Φ.LA_unique hy' hy2, Φ.LA_unique hv' hv2, hX, hk' σ, map_mul Φ.lift, ← Φ.tT_f] at he'
    have h7 : Φ.tT (w σ) * Φ.tT (η σ) * Φ.tT e =
        Φ.tT (Φ.aTsc σ e) * Φ.tT (Φ.f (ε σ)) * Φ.tT (w' σ) := by
      calc _ = (Φ.lift (A.k σ) * v)⁻¹ * (A.X * y) * Φ.tT (η σ) * Φ.tT e := by rw [hE]; group
        _ = (Φ.lift (A.k σ) * v)⁻¹ *
              (A.X * Φ.tT e * ((Φ.tT e)⁻¹ * (y * Φ.tT (η σ)) * Φ.tT e)) := by group
        _ = (Φ.lift (A.k σ) * v)⁻¹ * (Φ.lift (A.k σ) * Φ.tT (Φ.f (ε σ)) *
              ((Φ.tT (Φ.f (ε σ)))⁻¹ * (v * Φ.tT (Φ.aTsc σ e)) * Φ.tT (Φ.f (ε σ))) *
                Φ.tT (w' σ)) := by rw [he']
        _ = _ := by group
    have h7' : w σ * η σ * e = Φ.aTsc σ e * Φ.f (ε σ) * w' σ :=
      Φ.tT_inj (by simp only [map_mul Φ.tT]; exact h7)
    calc w' σ = (Φ.aTsc σ e * Φ.f (ε σ))⁻¹ * (Φ.aTsc σ e * Φ.f (ε σ) * w' σ) := by group
      _ = (Φ.aTsc σ e * Φ.f (ε σ))⁻¹ * (w σ * η σ * e) := by rw [h7']
      _ = _ := by
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv]
        abel
  refine ⟨(⟨fun σ => Φ.pA (ε σ)⁻¹, hεlc.comp (fun a => Φ.pA a⁻¹)⟩, Φ.pB e⁻¹), ?_⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext ⟨σ, τ⟩
    simp only [Fact.triple, CoeffComplex.boundary, MonoidHom.coe_mk, OneHom.coe_mk,
      Prod.fst_mul, Pi.mul_apply, LocallyConstant.coe_mk]
    rw [hdd σ τ, ← Φ.pA_act]
    simp only [map_mul, map_inv, div_eq_mul_inv]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  · funext σ
    simp only [Fact.triple, CoeffComplex.boundary, MonoidHom.coe_mk, OneHom.coe_mk,
      Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, LocallyConstant.coe_mk]
    rw [hww σ, ← Φ.pB_act, ← Φ.pB_f]
    simp only [map_mul, map_inv, div_eq_mul_inv, Φ.pB_G _ (hηG σ), mul_one]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  · simp only [Fact.triple, CoeffComplex.boundary, MonoidHom.coe_mk, OneHom.coe_mk,
      Prod.snd_mul]
    rw [ht, ← Φ.pC_g]
    simp only [map_mul, map_inv]

/-- Two factorizations of the same transporter compute the same class. -/
theorem classOf_eq (A A' : Φ.Fact x) {d d' : Γ × Γ → Φ.Ssc} {w w' : Γ → Φ.Tsc}
    (hd : A.StableEquation d) (hw : A.AmbientEquation w)
    (hd' : A'.StableEquation d') (hw' : A'.AmbientEquation w')
    (h : A.triple d w ∈ Φ.Dc.cycles) (h' : A'.triple d' w' ∈ Φ.Dc.cycles) :
    Φ.Dc.classOf ⟨A.triple d w, h⟩ = Φ.Dc.classOf ⟨A'.triple d' w', h'⟩ := by
  obtain ⟨p, hp⟩ := compare A A' hd hw hd' hw'
  simp only [CoeffComplex.classOf, QuotientGroup.mk'_apply]
  rw [QuotientGroup.eq, CoeffComplex.boundaries, Subgroup.mem_comap, MonoidHom.mem_range]
  refine ⟨p, ?_⟩
  change Φ.Dc.boundary p = (A.triple d w)⁻¹ * A'.triple d' w'
  rw [hp]
  group

/-- The abstract form of the existence and independence of the class. -/
theorem transporter_class [ContinuousMul Γ] (Φ : Frame Γ) (x : Φ.H) :
    ∃ c : Φ.Dc.H0, ∀ A : Φ.Fact x, (∀ e, A.Represents e ↔ e = c) ∧
      ∀ (d : Γ × Γ → Φ.Ssc) (w : Γ → Φ.Tsc), A.StableEquation d → A.AmbientEquation w →
        IsLocallyConstant d ∧ IsLocallyConstant w ∧ Φ.Dc.IsCycle (A.triple d w) := by
  by_cases hA : Nonempty (Φ.Fact x)
  · obtain ⟨A0⟩ := hA
    obtain ⟨d0, hd0⟩ := A0.stable_exists
    obtain ⟨w0, hw0⟩ := A0.ambient_exists
    refine ⟨Φ.Dc.classOf ⟨A0.triple d0 w0, A0.isCycle hd0 hw0⟩, fun A =>
      ⟨fun e => ⟨?_, ?_⟩, fun d w hd hw => ⟨A.stable_lc hd, A.ambient_lc hw, A.isCycle hd hw⟩⟩⟩
    · rintro ⟨d, w, -, -, hd, hw, h, rfl⟩
      exact classOf_eq A A0 hd hw hd0 hw0 h _
    · rintro rfl
      obtain ⟨d, hd⟩ := A.stable_exists
      obtain ⟨w, hw⟩ := A.ambient_exists
      exact ⟨d, w, A.stable_lc hd, A.ambient_lc hw, hd, hw, A.isCycle hd hw,
        classOf_eq A A0 hd hw hd0 hw0 _ _⟩
  · exact ⟨1, fun A => (hA ⟨A⟩).elim⟩

end Frame

end TransporterAlgebra

end Langlands.Stabilization.TwistedElliptic
