import Langlands.Stabilization.TwistedElliptic.TransporterClassConcrete
import Langlands.Stabilization.TwistedElliptic.TransporterShift
import Langlands.Stabilization.TwistedElliptic.SpecialSpace
import Langlands.Stabilization.TwistedElliptic.InnerFormTransport

/-! # Descent of the special adelic space from geometric inputs -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

namespace SpecialDescent

open GroupScheme Global Adelic TransporterConcrete

universe u

/-! ### Group-theoretic identities -/

section Algebra

variable {K : Type*} [Group K] (θ' : K →* K)

/-- Applying a Galois element to the transporter equation: the computation behind
the descent of the special point. -/
theorem transporter_apply {x Jφ Q I Bb Uu Zz : K}
    (h1 : x * Jφ * (θ' x)⁻¹ = Q) (hZ : ∀ k, Zz * k = k * Zz) (hB : Bb * I = I * Bb)
    (hI : I⁻¹ * Q * θ' I = Q) :
    (I⁻¹ * Bb⁻¹ * x * Uu) * (Uu⁻¹ * Zz * Jφ * θ' Uu) * (θ' (I⁻¹ * Bb⁻¹ * x * Uu))⁻¹ =
      Zz * Bb⁻¹ * Q * θ' Bb := by
  have hB' : θ' Bb * θ' I = θ' I * θ' Bb := by rw [← map_mul, hB, map_mul]
  have hBi : I⁻¹ * Bb⁻¹ = Bb⁻¹ * I⁻¹ := by rw [← mul_inv_rev, hB, mul_inv_rev]
  simp only [map_mul, map_inv]
  calc I⁻¹ * Bb⁻¹ * x * Uu * (Uu⁻¹ * Zz * Jφ * θ' Uu) *
        ((θ' I)⁻¹ * (θ' Bb)⁻¹ * θ' x * θ' Uu)⁻¹
      = I⁻¹ * Bb⁻¹ * (x * Zz) * Jφ * (θ' x)⁻¹ * (θ' Bb * θ' I) := by group
    _ = Zz * (I⁻¹ * Bb⁻¹) * (x * Jφ * (θ' x)⁻¹) * (θ' Bb * θ' I) := by
        rw [← hZ x]
        rw [show I⁻¹ * Bb⁻¹ * (Zz * x) = Zz * (I⁻¹ * Bb⁻¹) * x by
          rw [← mul_assoc, ← hZ (I⁻¹ * Bb⁻¹)]]
        group
    _ = Zz * Bb⁻¹ * (I⁻¹ * Q * θ' I) * θ' Bb := by
        rw [h1, hBi, hB']
        group
    _ = Zz * Bb⁻¹ * Q * θ' Bb := by rw [hI]

/-- The twisted conjugate of the special point by an admissible point transforms
like the image of a rational point under the chart. -/
theorem conj_apply {x Q I Bb Uu Zz : K}
    (hZ : ∀ k, Zz * k = k * Zz) (hB : Bb * I = I * Bb) (hI : I⁻¹ * Q * θ' I = Q) :
    (I⁻¹ * Bb⁻¹ * x * Uu)⁻¹ * (Zz * Bb⁻¹ * Q * θ' Bb) * θ' (I⁻¹ * Bb⁻¹ * x * Uu) =
      Uu⁻¹ * Zz * (x⁻¹ * Q * θ' x) * θ' Uu := by
  have hB' : θ' Bb * θ' I = θ' I * θ' Bb := by rw [← map_mul, hB, map_mul]
  have hIQ : I * Q * (θ' I)⁻¹ = Q := by
    calc I * Q * (θ' I)⁻¹ = I * (I⁻¹ * Q * θ' I) * (θ' I)⁻¹ := by rw [hI]
      _ = Q := by group
  have hBI : Bb * I * Bb⁻¹ = I := by rw [hB]; group
  have hZ' : Bb * I * (Zz * Bb⁻¹) = Zz * I := by
    rw [hZ Bb⁻¹, ← mul_assoc, hBI, ← hZ I]
  have hθ : θ' Bb * (θ' I)⁻¹ * (θ' Bb)⁻¹ = (θ' I)⁻¹ := by
    rw [show θ' Bb * (θ' I)⁻¹ = (θ' I)⁻¹ * (θ' I * θ' Bb * (θ' I)⁻¹) by group, ← hB']
    group
  simp only [map_mul, map_inv]
  calc (I⁻¹ * Bb⁻¹ * x * Uu)⁻¹ * (Zz * Bb⁻¹ * Q * θ' Bb) *
        ((θ' I)⁻¹ * (θ' Bb)⁻¹ * θ' x * θ' Uu)
      = Uu⁻¹ * x⁻¹ * (Bb * I * (Zz * Bb⁻¹)) * Q * (θ' Bb * (θ' I)⁻¹ * (θ' Bb)⁻¹) *
          θ' x * θ' Uu := by group
    _ = Uu⁻¹ * (x⁻¹ * Zz) * (I * Q * (θ' I)⁻¹) * θ' x * θ' Uu := by
        rw [hZ', hθ]
        group
    _ = Uu⁻¹ * Zz * (x⁻¹ * Q * θ' x) * θ' Uu := by
        rw [hIQ, ← hZ x⁻¹]
        group

/-- In an abstract frame, a factorization of `x` and one of its translate by the
element of a shift datum represent the same class. -/
theorem frame_class_eq {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ]
    {Φ : TransporterAlgebra.Frame Γ} (E : Φ.Shift) {x x' : Φ.H} (h : E.elem * x = x')
    (A : Φ.Fact x) (B : Φ.Fact x') {e e' : Φ.Dc.H0} (hA : A.Represents e)
    (hB : B.Represents e') : e = e' := by
  subst h
  obtain ⟨c, hc⟩ := Φ.transporter_class (E.elem * x)
  exact ((hc (A.shift E)).1 e |>.mp (A.shift_represents E hA)).trans
    ((hc B).1 e' |>.mp hB).symm

end Algebra

/-! ### The geometric inputs of the descent -/

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F} {q : Geom L.group} {M : StableModel L q}
  {R : TorusResolution M.i}

/-- The geometric inputs of the descent, beyond those of the transporter class. -/
structure Inputs (P : Enlargement M R) (D : TwistedInnerForm θ L) : Prop where
  ambient_lc : ∀ x : WidePoints P.H, IsLocallyConstant fun σ : Gal F => action P.H σ x
  stable_lc : ∀ c : WidePoints P.I, IsLocallyConstant fun σ : Gal F => action P.I σ c
  torus_lc : ∀ s : WidePoints P.S.toGrp,
    IsLocallyConstant fun σ : Gal F => action P.S.toGrp σ s
  twisted_fixed : ∀ c : WidePoints P.I,
    (wideMap P.i c)⁻¹ * P.constantPoint q * wideMap P.twist.hom (wideMap P.i c) =
      P.constantPoint q
  twisted_conj : ∀ x : WidePoints P.H,
    x⁻¹ * P.constantPoint q * wideMap P.twist.hom x ∈ (wideMap P.j).range
  chart_descent : ∀ (δ : Lie.AffinePoints G 𝔸[F]) (σ : Gal F),
    action L.group σ (D.phiAdelic δ) = diagonal L.group ((D.u σ)⁻¹ * D.z σ) *
      D.phiAdelic δ * diagonal L.group (geomAut L.twist (D.u σ))
  chart_surjective : ∀ g : WidePoints L.group, (∀ σ : Gal F, action L.group σ g =
      diagonal L.group ((D.u σ)⁻¹ * D.z σ) * g * diagonal L.group (geomAut L.twist (D.u σ))) →
    ∃ δ : Lie.AffinePoints G 𝔸[F], D.phiAdelic δ = g
  chart_injective : Function.Injective D.phiAdelic
  diagonal_injective : Function.Injective (diagonal L.group)

variable {P : Enlargement M R} {D : TwistedInnerForm θ L}

/-! ### Elementary identities in the enlargement -/

theorem constantPoint_apply (g : Geom L.group) :
    P.constantPoint g = wideMap P.j (diagonal L.group g) := rfl

theorem constantPoint_smul (σ : Gal F) (g : Geom L.group) :
    P.constantPoint (σ • g) = action P.H σ (P.constantPoint g) := by
  change wideMap P.j (diagonal L.group (σ • g)) = action P.H σ (wideMap P.j (diagonal L.group g))
  rw [← wideMap_action, action_diagonal]
  rfl

theorem twist_wideMap_j (y : WidePoints L.group) :
    wideMap P.twist.hom (wideMap P.j y) = wideMap P.j (wideMap L.twist.hom y) := by
  rw [← wideMap_comp, ← wideMap_comp, P.onGroup]

theorem twist_constantPoint (g : Geom L.group) :
    wideMap P.twist.hom (P.constantPoint g) = P.constantPoint (geomAut L.twist g) := by
  rw [constantPoint_apply, constantPoint_apply, twist_wideMap_j, wideMap_diagonal,
    InnerFormTransport.geomAut_apply]

theorem discrepancy_mul (h x : WidePoints P.H) (σ : Gal F) :
    P.discrepancy D (h * x) σ = h * P.discrepancy D x σ * (action P.H σ h)⁻¹ := by
  simp only [Enlargement.discrepancy, map_mul, mul_inv_rev]
  group

theorem centerJ_commute (hin : TransporterConcrete.Inputs P) {b : Geom L.group}
    (hb : b ∈ L.centerJ q) (c : WidePoints P.I) :
    Commute (P.constantPoint b) (wideMap P.i c) := by
  have h := hin.centerJ_centralizes b hb (base F) (𝟙 _) (wideMap P.i c)
    (SubgroupFunctor.mem_range.2 ⟨c, rfl⟩)
  simpa only [Category.id_comp] using h

theorem central_commute (hin : TransporterConcrete.Inputs P) (σ : Gal F) (k : WidePoints P.H) :
    P.constantPoint (D.z σ) * k = k * P.constantPoint (D.z σ) :=
  (center_commute (hin.center_enlarged _ (D.z_central σ)) k).eq

/-- The Galois conjugate of a point with prescribed discrepancy. -/
theorem action_eq_of_discrepancy {x : WidePoints P.H} {σ : Gal F} {b : Geom L.group}
    {c : WidePoints P.I}
    (h : P.discrepancy D x σ = P.constantPoint b * wideMap P.i c) :
    action P.H σ x = (wideMap P.i c)⁻¹ * (P.constantPoint b)⁻¹ * x * P.constantPoint (D.u σ) := by
  change x * P.constantPoint (D.u σ) * (action P.H σ x)⁻¹ = _ at h
  calc action P.H σ x = (x * P.constantPoint (D.u σ) * (action P.H σ x)⁻¹)⁻¹ * x *
        P.constantPoint (D.u σ) := by group
    _ = _ := by rw [h]; group

/-- The B-level descent of the chart, read in the enlargement. -/
theorem action_chart (hD : Inputs P D) (δ : Lie.AffinePoints G 𝔸[F]) (σ : Gal F) :
    action P.H σ (wideMap P.j (D.phiAdelic δ)) = (P.constantPoint (D.u σ))⁻¹ *
      P.constantPoint (D.z σ) * wideMap P.j (D.phiAdelic δ) *
      wideMap P.twist.hom (P.constantPoint (D.u σ)) := by
  rw [twist_constantPoint, ← wideMap_action P.j σ, hD.chart_descent]
  simp only [constantPoint_apply, map_mul, map_inv]

/-! ### Admissibility -/

/-- Admissibility is invariant under left translation by the connected stable group. -/
theorem admissible_mul (hin : TransporterConcrete.Inputs P) {x : WidePoints P.H}
    (hx : P.Admissible D x) (c : WidePoints P.I) : P.Admissible D (wideMap P.i c * x) := by
  obtain ⟨b, hb, hdesc, hbJ, hmem⟩ := hx
  refine ⟨b, hb, hdesc, hbJ, fun σ => ?_⟩
  obtain ⟨e, he⟩ := MonoidHom.mem_range.mp (hmem σ)
  refine MonoidHom.mem_range.mpr ⟨c * e * (action P.I σ c)⁻¹, ?_⟩
  have hcomm := (centerJ_commute hin (hbJ σ) c).inv_left.eq
  rw [map_mul, map_mul, map_inv, he, wideMap_action, discrepancy_mul,
    show (P.constantPoint (b σ))⁻¹ * (wideMap P.i c * P.discrepancy D x σ *
        (action P.H σ (wideMap P.i c))⁻¹) = ((P.constantPoint (b σ))⁻¹ * wideMap P.i c) *
        P.discrepancy D x σ * (action P.H σ (wideMap P.i c))⁻¹ by group, hcomm]
  group

/-- A transporter is admissible: the central cochain of a transporter gives the
descent of the special point. -/
theorem admissible_of_transporter (hin : TransporterConcrete.Inputs P) (hD : Inputs P D)
    {δ : Lie.AffinePoints G 𝔸[F]} {x : WidePoints P.H} (hx : P.IsTransporter D δ x) :
    P.Admissible D x := by
  obtain ⟨h1, b, c, hb, hc, hbJ, hdisc⟩ := hx
  have h1' : x * wideMap P.j (D.phiAdelic δ) * (wideMap P.twist.hom x)⁻¹ = P.constantPoint q :=
    h1
  refine ⟨b, hb, fun σ => ?_, hbJ, fun σ => MonoidHom.mem_range.mpr ⟨c σ, ?_⟩⟩
  · apply hD.diagonal_injective
    apply wideMap_injective P.closedJ
    change P.constantPoint (σ • q) =
      P.constantPoint (D.z σ * ((b σ)⁻¹ * q * geomAut L.twist (b σ)))
    have hL : action P.H σ (P.constantPoint q) = P.constantPoint (D.z σ) *
        (P.constantPoint (b σ))⁻¹ * P.constantPoint q *
        wideMap P.twist.hom (P.constantPoint (b σ)) := by
      calc action P.H σ (P.constantPoint q)
          = action P.H σ x * action P.H σ (wideMap P.j (D.phiAdelic δ)) *
              (wideMap P.twist.hom (action P.H σ x))⁻¹ := by
            rw [← h1', map_mul, map_mul, map_inv, wideMap_action P.twist.hom σ x]
        _ = _ := by
            rw [action_eq_of_discrepancy (hdisc σ), action_chart hD]
            exact transporter_apply _ h1' (central_commute hin σ)
              (centerJ_commute hin (hbJ σ) (c σ)).eq (hD.twisted_fixed (c σ))
    rw [constantPoint_smul, hL, twist_constantPoint]
    simp only [map_mul, map_inv, mul_assoc]
  · rw [hdisc σ, ← constantPoint_apply]
    group

/-! ### Transporters of admissible points -/

theorem discrepancy_lc (hD : Inputs P D) (x : WidePoints P.H) :
    IsLocallyConstant (P.discrepancy D x) :=
  IsLocallyConstant.comp₂ D.u_cont (hD.ambient_lc x)
    fun u y => x * wideMap P.j (diagonal L.group u) * y⁻¹

variable (P D) in
/-- The connected stable factor of the discrepancy of an admissible point. -/
def stableCochain (x : WidePoints P.H) (b : Gal F → Geom L.group) (σ : Gal F) :
    WidePoints P.I :=
  Function.invFun (wideMap P.i) ((P.constantPoint (b σ))⁻¹ * P.discrepancy D x σ)

theorem stableCochain_spec {x : WidePoints P.H} {b : Gal F → Geom L.group}
    (hmem : ∀ σ, (P.constantPoint (b σ))⁻¹ * P.discrepancy D x σ ∈ (wideMap P.i).range)
    (σ : Gal F) :
    P.discrepancy D x σ = P.constantPoint (b σ) * wideMap P.i (stableCochain P D x b σ) := by
  rw [stableCochain, Function.invFun_eq (MonoidHom.mem_range.mp (hmem σ)),
    mul_inv_cancel_left]

theorem stableCochain_lc (hD : Inputs P D) {b : Gal F → Geom L.group}
    (hb : IsLocallyConstant b) (x : WidePoints P.H) :
    IsLocallyConstant (stableCochain P D x b) :=
  (IsLocallyConstant.comp₂ hb (discrepancy_lc hD x)
    fun b' y => (P.constantPoint b')⁻¹ * y).comp (Function.invFun (wideMap P.i))

/-- Every admissible point is a transporter: Galois descent of the twisted conjugate
of the special point through the chart. -/
theorem transporter_of_admissible (hin : TransporterConcrete.Inputs P) (hD : Inputs P D)
    {x : WidePoints P.H} (hx : P.Admissible D x) :
    ∃ δ : Lie.AffinePoints G 𝔸[F], P.IsTransporter D δ x := by
  obtain ⟨b, hb, hdesc, hbJ, hmem⟩ := hx
  obtain ⟨g, hg⟩ := MonoidHom.mem_range.mp (hD.twisted_conj x)
  have hdisc := stableCochain_spec hmem
  obtain ⟨δ, hδ⟩ := hD.chart_surjective g fun σ => by
    apply wideMap_injective P.closedJ
    have hdσ : σ • q = D.z σ * ((b σ)⁻¹ * q * geomAut L.twist (b σ)) := hdesc σ
    have hq : action P.H σ (P.constantPoint q) = P.constantPoint (D.z σ) *
        (P.constantPoint (b σ))⁻¹ * P.constantPoint q *
        wideMap P.twist.hom (P.constantPoint (b σ)) := by
      rw [← constantPoint_smul, twist_constantPoint, hdσ]
      simp only [constantPoint_apply, map_mul, map_inv, mul_assoc]
    rw [wideMap_action, hg, map_mul, map_mul, map_inv, ← wideMap_action P.twist.hom σ x,
      action_eq_of_discrepancy (hdisc σ), hq,
      conj_apply _ (central_commute hin σ) (centerJ_commute hin (hbJ σ) _).eq
        (hD.twisted_fixed _), ← hg, twist_constantPoint]
    simp only [constantPoint_apply, map_mul, map_inv]
  refine ⟨δ, ?_, b, stableCochain P D x b, hb, stableCochain_lc hD hb x, hbJ, hdisc⟩
  rw [hδ, hg, constantPoint_apply]
  group

/-- The point of a transporter is unique. -/
theorem transporter_unique (hD : Inputs P D) {δ δ' : Lie.AffinePoints G 𝔸[F]}
    {x : WidePoints P.H} (h : P.IsTransporter D δ x) (h' : P.IsTransporter D δ' x) :
    δ = δ' := by
  apply hD.chart_injective
  apply wideMap_injective P.closedJ
  exact mul_left_cancel (mul_right_cancel (h.1.trans h'.1.symm))

/-- Left translation by the connected stable group preserves transporters. -/
theorem transporter_mul (hin : TransporterConcrete.Inputs P) (hD : Inputs P D)
    {δ : Lie.AffinePoints G 𝔸[F]} {x : WidePoints P.H} (hx : P.IsTransporter D δ x)
    (c₀ : WidePoints P.I) : P.IsTransporter D δ (wideMap P.i c₀ * x) := by
  obtain ⟨h1, b, c, hb, hc, hbJ, hdisc⟩ := hx
  have h1' : x * wideMap P.j (D.phiAdelic δ) * (wideMap P.twist.hom x)⁻¹ = P.constantPoint q :=
    h1
  refine ⟨?_, b, fun σ => c₀ * c σ * (action P.I σ c₀)⁻¹, hb,
    IsLocallyConstant.comp₂ hc (hD.stable_lc c₀) fun c' a => c₀ * c' * a⁻¹, hbJ, fun σ => ?_⟩
  · change _ = P.constantPoint q
    have hf := hD.twisted_fixed c₀
    calc wideMap P.i c₀ * x * wideMap P.j (D.phiAdelic δ) *
          (wideMap P.twist.hom (wideMap P.i c₀ * x))⁻¹
        = wideMap P.i c₀ * (x * wideMap P.j (D.phiAdelic δ) * (wideMap P.twist.hom x)⁻¹) *
            (wideMap P.twist.hom (wideMap P.i c₀))⁻¹ := by
          rw [map_mul]
          group
      _ = wideMap P.i c₀ * ((wideMap P.i c₀)⁻¹ * P.constantPoint q *
            wideMap P.twist.hom (wideMap P.i c₀)) * (wideMap P.twist.hom (wideMap P.i c₀))⁻¹ := by
          rw [h1', hf]
      _ = P.constantPoint q := by group
  · have hcomm := (centerJ_commute hin (hbJ σ) c₀).eq
    rw [discrepancy_mul, hdisc σ, map_mul, map_mul, map_inv, ← wideMap_action P.i σ c₀,
      ← constantPoint_apply,
      show wideMap P.i c₀ * (P.constantPoint (b σ) * wideMap P.i (c σ)) *
          (wideMap P.i (action P.I σ c₀))⁻¹ = (wideMap P.i c₀ * P.constantPoint (b σ)) *
          wideMap P.i (c σ) * (wideMap P.i (action P.I σ c₀))⁻¹ by group, ← hcomm]
    group

/-! ### Cosets of the connected stable group -/

theorem eq_mul_of_mk_eq {x x' : WidePoints P.H}
    (h : Quotient.mk (QuotientGroup.rightRel (wideMap P.i).range) x' = Quotient.mk _ x) :
    ∃ c : WidePoints P.I, x' = wideMap P.i c * x := by
  obtain ⟨c, hc⟩ := MonoidHom.mem_range.mp (QuotientGroup.rightRel_apply.mp (Quotient.exact h))
  exact ⟨c⁻¹, by rw [map_inv, hc]; group⟩

/-- Factorizations of two points of one coset represent the same class. -/
theorem class_mul (hin : TransporterConcrete.Inputs P) (hD : Inputs P D) (hS : L.SemiSpecial q)
    {x x' : WidePoints P.H} {c₀ : WidePoints P.I} (h : x' = wideMap P.i c₀ * x)
    (A : P.Factorization D x) (B : P.Factorization D x') {e e' : R.ClassH0}
    (hA : A.Represents e) (hB : B.Represents e') : e = e' := by
  obtain ⟨k₀, s₀, hks⟩ := hin.stable_factor c₀
  let E : (frame hin hS D).Shift :=
    { aS := action P.S.toGrp
      sT_act := wideMap_action _
      k₀ := k₀
      s₀ := s₀
      lc := hD.torus_lc s₀ }
  have hE : E.elem = wideMap P.i c₀ := by
    rw [hks, stableTorus_eq]
    rfl
  exact frame_class_eq E (by rw [hE, h]; rfl) (toFact hin hS A) (toFact hin hS B)
    ((represents_iff hin hS A e).2 hA) ((represents_iff hin hS B e').2 hB)

/-- An admissible point is a transporter whose factorizations represent a class. -/
theorem image_exists (hin : TransporterConcrete.Inputs P) (hD : Inputs P D)
    (hq : D.IsSpecialPoint q) {x : WidePoints P.H} (hx : P.Admissible D x) :
    ∃ v : AdelicGroupPoints F G × R.ClassH0,
      P.IsTransporter D v.1 x ∧ ∃ B : P.Factorization D x, B.Represents v.2 := by
  obtain ⟨δ, hδ⟩ := transporter_of_admissible hin hD hx
  obtain ⟨⟨A⟩, c, hc⟩ := transporter_class_of_inputs hin D δ x hq hδ
  exact ⟨(δ, c), hδ, A, ((hc A).1 c).2 rfl⟩

/-- Descent of the special adelic space from the geometric inputs. -/
theorem descent_of_inputs (hin : TransporterConcrete.Inputs P) (hD : Inputs P D)
    (hq : D.IsSpecialPoint q) : P.Descent D := by
  have hS : L.SemiSpecial q := by
    obtain ⟨A, hA, hsp⟩ := hq
    exact hA ▸ hsp.1
  -- the image of a point of the space is attained at every representative
  have key : ∀ (a : P.Space D) (v : AdelicGroupPoints F G × R.ClassH0), P.HasImage D a v →
      ∀ x : WidePoints P.H, Quotient.mk _ x = a.val →
        P.IsTransporter D v.1 x ∧ ∀ B : P.Factorization D x, B.Represents v.2 := by
    rintro a v ⟨x₀, hx₀, hδ, B₀, hB₀⟩ x hx
    obtain ⟨c, rfl⟩ := eq_mul_of_mk_eq (hx.trans hx₀.symm)
    have hδ' := transporter_mul hin hD hδ c
    refine ⟨hδ', fun B => ?_⟩
    obtain ⟨⟨A⟩, e, he⟩ := transporter_class_of_inputs hin D v.1 _ hq hδ'
    have hA : A.Represents e := ((he A).1 e).2 rfl
    rw [class_mul hin hD hS rfl B₀ A hB₀ hA]
    exact ((he B).1 e).2 rfl
  refine ⟨fun x => ⟨fun hx => ⟨⟨Quotient.mk _ x, fun x' hx' => ?_⟩, rfl⟩, ?_⟩,
    fun δ x hx => admissible_of_transporter hin hD hx, fun a => ?_⟩
  · obtain ⟨c, rfl⟩ := eq_mul_of_mk_eq hx'
    exact admissible_mul hin hx c
  · rintro ⟨a, ha⟩
    exact a.2 x ha
  · have hex : ∃ v, P.HasImage D a v := by
      obtain ⟨x, hx⟩ := Quotient.exists_rep a.val
      obtain ⟨v, hv, B, hB⟩ := image_exists hin hD hq (a.2 x hx)
      exact ⟨v, x, hx, hv, B, hB⟩
    have huniq : ∃! v, P.HasImage D a v := by
      obtain ⟨v, hv⟩ := hex
      refine ⟨v, hv, fun v' hv' => ?_⟩
      obtain ⟨x, hx, hδ, B, hB⟩ := hv'
      obtain ⟨hδ', hB'⟩ := key a v hv x hx
      refine Prod.ext (transporter_unique hD hδ hδ') ?_
      exact class_mul hin hD hS (c₀ := 1) (by rw [map_one, one_mul]) B B hB (hB' B)
    have himage : P.HasImage D a (P.image D a) := Classical.epsilon_spec hex
    refine ⟨huniq, fun x hx => ?_⟩
    obtain ⟨hδ, hB⟩ := key a _ himage x hx
    obtain ⟨⟨A⟩, -⟩ := transporter_class_of_inputs hin D _ x hq hδ
    exact ⟨fun δ => ⟨fun h => transporter_unique hD h hδ, fun h => h ▸ hδ⟩, A, hB A⟩

end SpecialDescent

end Langlands.Stabilization.TwistedElliptic
