import Langlands.Stabilization.TwistedElliptic.EndoscopicFixes
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylRealization
import Langlands.Stabilization.TwistedElliptic.StableGroupTorus
import Langlands.Stabilization.TwistedElliptic.StableGroupGalois

/-! # The orbit and stabilizer assertion for elliptic endoscopic pairs -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}

namespace EndoscopicTorus

variable {T : EndoscopicTorus L} {κ : T.DualPoint} (H : T.Realization κ)

omit [NumberField F] in
theorem Realization.acts_smul (σ : Gal F) {X : Geom H.group} {α : MulAut T.Target}
    (hX : H.Acts X α) : H.Acts (σ • X) (T.gal σ * α * (T.gal σ)⁻¹) := by
  intro a
  change (σ • X) * onPoints H.i a * (σ • X)⁻¹ = onPoints H.i (σ • α (σ⁻¹ • a))
  rw [onPoints_smul, ← hX, smul_mul', smul_mul', smul_inv', ← onPoints_smul, smul_inv_smul]

end EndoscopicTorus

namespace EllipticEndoscopy

open EndoscopicTorus

section Transport

variable {A B : EllipticEndoscopy L} {W : A.I.TorusMap B.I} {e : A.M.group ≅ B.M.group}
  {y : Geom B.M.group}

private theorem onPoints_hom_inv (e : A.M.group ≅ B.M.group) (x : Geom A.M.group) :
    onPoints e.inv (onPoints e.hom x) = x := by
  change (x ≫ e.hom.hom.hom) ≫ e.inv.hom.hom = x
  rw [Category.assoc, ← Grp.comp_hom_hom, e.hom_inv_id, Grp.id_hom_hom, Category.comp_id]

/-- The inverse isomorphism is compatible with the inverse torus map. -/
theorem compat_symm (hy : ∀ a, onPoints e.hom (A.M.incl a) = y * B.M.incl (W a) * y⁻¹)
    (b : B.I.T.Target) : onPoints e.inv (B.M.incl b) =
      (onPoints e.inv y)⁻¹ * A.M.incl (W.symm b) * (onPoints e.inv y)⁻¹⁻¹ := by
  have k := congrArg (onPoints e.inv) (hy (W.symm b))
  rw [onPoints_hom_inv, map_mul, map_mul, map_inv, W.apply_symm_apply] at k
  rw [k]
  group

/-- A normalizer element of the source torus is carried to one of the target torus. -/
theorem acts_push (hy : ∀ a, onPoints e.hom (A.M.incl a) = y * B.M.incl (W a) * y⁻¹)
    {m : Geom A.M.group} {r : MulAut A.I.T.Target} (hm : A.H.Acts m r) :
    B.H.Acts (y⁻¹ * onPoints e.hom m * y) ((W.symm.trans r).trans W) := by
  intro b
  change _ * B.M.incl b * _ = B.M.incl (W (r (W.symm b)))
  have k := congrArg (onPoints e.hom) (hm (W.symm b))
  change onPoints e.hom (m * A.M.incl (W.symm b) * m⁻¹) =
    onPoints e.hom (A.M.incl (r (W.symm b))) at k
  rw [map_mul, map_mul, map_inv, hy, hy, W.apply_symm_apply] at k
  calc
    _ = y⁻¹ * (onPoints e.hom m * (y * B.M.incl b * y⁻¹) * (onPoints e.hom m)⁻¹) * y := by
      group
    _ = _ := by rw [k]; group

theorem acts_pull (hy : ∀ a, onPoints e.hom (A.M.incl a) = y * B.M.incl (W a) * y⁻¹)
    {n : Geom B.M.group} {ω : MulAut B.I.T.Target} (hn : B.H.Acts n ω) :
    ∃ m, A.H.Acts m ((W.trans ω).trans W.symm) := by
  have h := acts_push (A := B) (B := A) (W := W.symm) (e := e.symm)
    (y := (onPoints e.inv y)⁻¹) (compat_symm hy) hn
  rw [MulEquiv.symm_symm] at h
  exact ⟨_, h⟩

theorem stable_push (hy : ∀ a, onPoints e.hom (A.M.incl a) = y * B.M.incl (W a) * y⁻¹)
    {c : A.I.T.Target} {z : Geom A.M.group} (hz : z ∈ A.stableGroup (A.M.incl c)) :
    y⁻¹ * onPoints e.hom z * y ∈ B.stableGroup (B.M.incl (W c)) := by
  have h1 := (A.mem_stableGroup_iso B e z _).mp hz
  rw [hy] at h1
  have h2 := B.mem_stableGroup_conj y (y⁻¹ * onPoints e.hom z * y) (y * B.M.incl (W c) * y⁻¹)
  rw [show y⁻¹ * (y * B.M.incl (W c) * y⁻¹) * y = B.M.incl (W c) by group,
    show y * (y⁻¹ * onPoints e.hom z * y) * y⁻¹ = onPoints e.hom z by group] at h2
  exact h2.mpr h1

theorem centralWeyl_push (hy : ∀ a, onPoints e.hom (A.M.incl a) = y * B.M.incl (W a) * y⁻¹)
    {c : A.I.T.Target} {ρ : MulAut A.I.T.Target} (hρ : ρ ∈ A.centralWeyl c) :
    (W.symm.trans ρ).trans W ∈ B.centralWeyl (W c) := by
  obtain ⟨z, hz, hza⟩ := hρ
  exact ⟨_, stable_push hy hz, acts_push hy hza⟩

theorem centralWeyl_pull (hy : ∀ a, onPoints e.hom (A.M.incl a) = y * B.M.incl (W a) * y⁻¹)
    {c : A.I.T.Target} {ν : MulAut B.I.T.Target} (hν : ν ∈ B.centralWeyl (W c)) :
    (W.trans ν).trans W.symm ∈ A.centralWeyl c := by
  have h := centralWeyl_push (A := B) (B := A) (W := W.symm) (e := e.symm)
    (y := (onPoints e.inv y)⁻¹) (compat_symm hy) hν
  rwa [MulEquiv.symm_symm, MulEquiv.symm_apply_apply] at h

/-- The Galois discrepancy of a conjugator normalizes the target torus. -/
theorem compat_smul (hy : ∀ a, onPoints e.hom (A.M.incl a) = y * B.M.incl (W a) * y⁻¹)
    (σ : Gal F) : B.H.Acts (y⁻¹ * σ • y) (A.I.discrepancy B.I W σ) := by
  intro b
  change _ * B.M.incl b * _ = B.M.incl (W (σ • W.symm (σ⁻¹ • b)))
  have h1 := hy (σ • W.symm (σ⁻¹ • b))
  rw [A.M.incl_smul, onPoints_smul, hy, smul_mul', smul_mul', smul_inv', ← B.M.incl_smul,
    W.apply_symm_apply, smul_inv_smul] at h1
  calc
    _ = y⁻¹ * (σ • y * B.M.incl b * (σ • y)⁻¹) * y := by group
    _ = _ := by rw [h1]; group

end Transport

section Classification

variable {A B : EllipticEndoscopy L}

/-- The Weyl action read off from the Galois discrepancy of a transporter. -/
abbrev twistedAction (W₁ W₂ : A.I.TorusMap B.I) (ω : MulAut B.I.T.Target) (σ : Gal F) :
    MulAut B.I.T.Target :=
  ω⁻¹ * A.I.discrepancy B.I W₂ σ * (B.I.T.gal σ * ω * (B.I.T.gal σ)⁻¹) *
    (A.I.discrepancy B.I W₁ σ)⁻¹

theorem galois_acts {W₁ W₂ : A.I.TorusMap B.I} {e₁ e₂ : A.M.group ≅ B.M.group}
    {y₁ y₂ : Geom B.M.group}
    (hy₁ : ∀ a, onPoints e₁.hom (A.M.incl a) = y₁ * B.M.incl (W₁ a) * y₁⁻¹)
    (hy₂ : ∀ a, onPoints e₂.hom (A.M.incl a) = y₂ * B.M.incl (W₂ a) * y₂⁻¹)
    {n : Geom B.M.group} {ω : MulAut B.I.T.Target} (hn : B.H.Acts n ω) (σ : Gal F) :
    B.H.Acts (n⁻¹ * (y₂⁻¹ * σ • y₂) * σ • n * (y₁⁻¹ * σ • y₁)⁻¹) (twistedAction W₁ W₂ ω σ) :=
  Realization.Acts.mul
    (Realization.Acts.mul (Realization.Acts.mul (Realization.Acts.inv hn) (compat_smul hy₂ σ))
      (B.H.acts_smul σ hn)) (Realization.Acts.inv (compat_smul hy₁ σ))

theorem twistedAction_eq (W₁ W₂ : A.I.TorusMap B.I) (ω : MulAut B.I.T.Target) (σ : Gal F) :
    (W₁.trans (twistedAction W₁ W₂ ω σ)).trans W₁.symm =
      A.I.discrepancy A.I ((W₁.trans ω).trans W₂.symm)⁻¹ σ := by
  ext b
  simp [twistedAction, PreIndex.discrepancy, MulAut.mul_apply, MulAut.inv_apply, EndoscopicTorus.gal]

private theorem aut_relation (u v R : MulAut A.I.T.Target) (w : A.I.TorusMap B.I)
    (ω : MulAut B.I.T.Target) (hR : R = ((u.trans w).trans ω).trans (u.trans w).symm) :
    v⁻¹ * u * R = ((u.trans w).trans ω).trans (v.trans w).symm := by
  subst hR
  ext b
  simp [MulAut.mul_apply, MulAut.inv_apply]

private theorem conjugator_identity {K : Type*} [Group K] (n h y₁ y₂ s₁ s₂ sn sh : K) :
    n⁻¹ * (y₂⁻¹ * s₂) * sn * (y₁⁻¹ * s₁)⁻¹ =
      (n⁻¹ * (h * ((y₂⁻¹ * s₂) * sh * (y₂⁻¹ * s₂)⁻¹)⁻¹) * n)⁻¹ *
        (y₁⁻¹ * ((y₁ * n⁻¹ * h * y₂⁻¹) * (s₁ * sn⁻¹ * sh * s₂⁻¹)⁻¹) * y₁) := by
  group

variable {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}

/-- Normality only requires compatible isomorphisms on the generators. -/
theorem inner_normal_of_realizes (A : EllipticEndoscopy L) (hs : A.RealizesSelfEquivalences) :
    A.inner.Normal := by
  constructor
  intro r hr w
  obtain ⟨z, hz⟩ := (A.H.mem_endoWeyl_iff r.val).mp hr
  obtain ⟨e, y, hy⟩ := A.exists_compatible hs w.property
  exact (A.H.mem_endoWeyl_iff (w.val * r.val * w.val⁻¹)).mpr ⟨_, acts_push hy hz⟩

/-- The stable class of a transported point determines the coset of the automorphism. -/
theorem classifies (hi : A.I.Weyl ≤ A.Aut) (hs : A.RealizesSelfEquivalences)
    (D : TwistedInnerForm θ L) {w : A.I.TorusMap B.I}
    (hcw : A.Carries B w) {c : A.I.T.Target} (hc : A.I.T.Rational D c) :
    A.Classifies B w c := by
  have cA := A.H.mem_endoWeyl_iff
  rintro u v p q ⟨e₁, ⟨y₁, hy₁⟩, rfl⟩ ⟨e₂, ⟨y₂, hy₂⟩, rfl⟩
  rw [hy₁ c, hy₂ c, QuotientGroup.eq]
  set W₁ := u.val.trans w with hW₁
  set W₂ := v.val.trans w with hW₂
  constructor
  · rintro ⟨x, hx, hσ⟩
    have hg : (y₂⁻¹ * x⁻¹ * y₁) * B.M.incl (W₁ c) * (y₂⁻¹ * x⁻¹ * y₁)⁻¹ = B.M.incl (W₂ c) := by
      calc _ = y₂⁻¹ * (x⁻¹ * (y₁ * B.M.incl (W₁ c) * y₁⁻¹) * x) * y₂ := by group
        _ = _ := by rw [hx]; group
    obtain ⟨h, hh, hht, ω, hω⟩ := B.torus_normalize hg
    obtain ⟨n, hn⟩ : ∃ n, n = h * (y₂⁻¹ * x⁻¹ * y₁) := ⟨_, rfl⟩
    rw [← hn] at hω
    have hxn : x = y₁ * n⁻¹ * h * y₂⁻¹ := by rw [hn]; group
    have hnc : n * B.M.incl (W₁ c) * n⁻¹ = B.M.incl (W₂ c) := by
      rw [hn]
      calc _ = h * ((y₂⁻¹ * x⁻¹ * y₁) * B.M.incl (W₁ c) * (y₂⁻¹ * x⁻¹ * y₁)⁻¹) * h⁻¹ := by
            group
        _ = _ := by rw [hg, hht]
    have hωc : ω (W₁ c) = W₂ c := by
      apply B.M.incl_injective
      exact (hω (W₁ c)).symm.trans hnc
    obtain ⟨m, hm⟩ := acts_pull hy₁ hω
    have hr : (W₁.trans ω).trans W₁.symm ∈ A.I.Weyl := (cA _).mpr ⟨m, hm⟩
    let R : A.Aut := ⟨_, hi hr⟩
    have hR : R ∈ A.inner := Subgroup.mem_subgroupOf.mpr hr
    have hX : ((v⁻¹ * u * R : A.Aut) : MulAut A.I.T.Target) = (W₁.trans ω).trans W₂.symm := by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
      exact aut_relation u.val v.val R.val w ω rfl
    have hXc : ((W₁.trans ω).trans W₂.symm) c = c := by
      simp only [MulEquiv.trans_apply, hωc, MulEquiv.symm_apply_apply]
    have hfix : A.Fixes c (v⁻¹ * u * R)⁻¹ := by
      refine ⟨?_, fun σ => ?_⟩
      · rw [Subgroup.coe_inv, hX, MulAut.inv_apply, MulEquiv.symm_apply_eq, hXc]
      · rw [Subgroup.coe_inv, hX, ← twistedAction_eq W₁ W₂ ω σ]
        apply centralWeyl_pull hy₁
        refine ⟨_, ?_, galois_acts hy₁ hy₂ hω σ⟩
        have hE : y₁⁻¹ * (x * (σ • x)⁻¹) * y₁ ∈ B.stableGroup (B.M.incl (W₁ c)) := by
          have k := (B.mem_stableGroup_conj y₁ (y₁⁻¹ * (x * (σ • x)⁻¹) * y₁)
            (y₁ * B.M.incl (W₁ c) * y₁⁻¹)).mpr
          rw [show y₁⁻¹ * (y₁ * B.M.incl (W₁ c) * y₁⁻¹) * y₁ = B.M.incl (W₁ c) by group,
            show y₁ * (y₁⁻¹ * (x * (σ • x)⁻¹) * y₁) * y₁⁻¹ = x * (σ • x)⁻¹ by group] at k
          exact k (hσ σ)
        have hκ : W₂ (A.I.T.centralTwist D σ) = B.I.T.centralTwist D σ := by
          obtain ⟨_, hv⟩ := A.aut_le v.property
          obtain ⟨_, hw⟩ := hcw.geometric
          exact (hv.trans hw).centralTwist D A.geometric B.geometric σ
        have hcσ : σ • c = A.I.T.centralTwist D σ * c := inv_mul_eq_iff_eq_mul.mp (hc σ)
        have hY : (y₂⁻¹ * σ • y₂) * (σ • B.M.incl (W₂ c)) * (y₂⁻¹ * σ • y₂)⁻¹ =
            B.M.z D σ * B.M.incl (W₂ c) := by
          rw [← B.M.incl_smul]
          refine (compat_smul hy₂ σ (σ • W₂ c)).trans ?_
          change B.M.incl (W₂ (σ • W₂.symm (σ⁻¹ • σ • W₂ c))) = _
          rw [inv_smul_smul, W₂.symm_apply_apply, hcσ, map_mul, hκ, map_mul]
          rfl
        have hYh : (y₂⁻¹ * σ • y₂) * σ • h * (y₂⁻¹ * σ • y₂)⁻¹ ∈
            B.stableGroup (B.M.incl (W₂ c)) := by
          rw [← B.stableGroup_central_mul (B.M.z_central D σ), ← hY]
          apply (B.mem_stableGroup_conj (y₂⁻¹ * σ • y₂) _ _).mp
          rw [show (y₂⁻¹ * σ • y₂)⁻¹ * ((y₂⁻¹ * σ • y₂) * (σ • B.M.incl (W₂ c)) *
            (y₂⁻¹ * σ • y₂)⁻¹) * (y₂⁻¹ * σ • y₂) = σ • B.M.incl (W₂ c) by group]
          exact B.smul_mem_stableGroup hh σ
        have hK := Subgroup.mul_mem _ hh (Subgroup.inv_mem _ hYh)
        have hz : n⁻¹ * (h * ((y₂⁻¹ * σ • y₂) * σ • h * (y₂⁻¹ * σ • y₂)⁻¹)⁻¹) * n ∈
            B.stableGroup (B.M.incl (W₁ c)) := by
          rw [show B.M.incl (W₁ c) = n⁻¹ * B.M.incl (W₂ c) * n by rw [← hnc]; group]
          apply (B.mem_stableGroup_conj n _ _).mpr
          rw [show n * (n⁻¹ * (h * ((y₂⁻¹ * σ • y₂) * σ • h * (y₂⁻¹ * σ • y₂)⁻¹)⁻¹) * n) * n⁻¹ =
            h * ((y₂⁻¹ * σ • y₂) * σ • h * (y₂⁻¹ * σ • y₂)⁻¹)⁻¹ by group]
          exact hK
        have hsx : σ • x = σ • y₁ * (σ • n)⁻¹ * σ • h * (σ • y₂)⁻¹ := by
          rw [hxn]; simp only [smul_mul', smul_inv']
        rw [conjugator_identity n h y₁ y₂ (σ • y₁) (σ • y₂) (σ • n) (σ • h), ← hsx, ← hxn]
        exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hz) hE
    have hmem := (A.mem_autAt_iff hs c _).mpr hfix
    rw [show u⁻¹ * v = R * (v⁻¹ * u * R)⁻¹ by group]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hR) (Subgroup.mem_sup_left hmem)
  · intro hmem
    have := A.inner_normal_of_realizes hs
    have hmem' : u⁻¹ * v ∈ ((A.inner ⊔ A.autAt c : Subgroup A.Aut) : Set A.Aut) := by
      rw [sup_comm]; exact hmem
    rw [Subgroup.normal_mul] at hmem'
    obtain ⟨R, hR, a, ha, hRa⟩ := Set.mem_mul.mp hmem'
    have hfix := (A.mem_autAt_iff hs c a).mp ha
    have hr : R.val ∈ A.I.Weyl := Subgroup.mem_subgroupOf.mp hR
    obtain ⟨m, hm⟩ := (cA _).mp hr
    have hn := acts_push hy₁ hm
    obtain ⟨n, hn'⟩ : ∃ n, n = y₁⁻¹ * onPoints e₁.hom m * y₁ := ⟨_, rfl⟩
    rw [← hn'] at hn
    obtain ⟨ω, hω⟩ : ∃ ω, ω = (W₁.symm.trans R.val).trans W₁ := ⟨_, rfl⟩
    rw [← hω] at hn
    have hRω : R.val = (W₁.trans ω).trans W₁.symm := by
      rw [hω]; ext b; simp
    have hX : ((v⁻¹ * u * R : A.Aut) : MulAut A.I.T.Target) = (W₁.trans ω).trans W₂.symm := by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
      exact aut_relation u.val v.val R.val w ω hRω
    have ha' : a.val = ((W₁.trans ω).trans W₂.symm)⁻¹ := by
      have k : a = (v⁻¹ * u * R)⁻¹ := by
        rw [show v⁻¹ * u * R = (u⁻¹ * v)⁻¹ * R by group, ← hRa]; group
      rw [← hX, k, Subgroup.coe_inv]
    have huv : u.val (R.val c) = v.val c := by
      have k : (u * (R * a)).val c = v.val c := by rw [hRa, mul_inv_cancel_left]
      rwa [Subgroup.coe_mul, Subgroup.coe_mul, MulAut.mul_apply, MulAut.mul_apply, hfix.1] at k
    have hωc : ω (W₁ c) = W₂ c := by
      rw [hω]
      change W₁ (R.val (W₁.symm (W₁ c))) = W₂ c
      rw [W₁.symm_apply_apply]
      change w (u.val (R.val c)) = w (v.val c)
      rw [huv]
    refine ⟨y₁ * n⁻¹ * y₂⁻¹, ?_, fun σ => ?_⟩
    · calc _ = y₂ * (n * B.M.incl (W₁ c) * n⁻¹) * y₂⁻¹ := by group
        _ = _ := by rw [show n * B.M.incl (W₁ c) * n⁻¹ = B.M.incl (ω (W₁ c)) from hn _, hωc]
    · have htw := galois_acts hy₁ hy₂ hn σ
      have hcw' : twistedAction W₁ W₂ ω σ ∈ B.centralWeyl (W₁ c) := by
        have h1 := centralWeyl_push hy₁ (hfix.2 σ)
        rw [ha', ← twistedAction_eq W₁ W₂ ω σ] at h1
        convert h1 using 1
        ext b
        simp
      obtain ⟨z, hz, hza⟩ := hcw'
      have h1 : B.H.Acts ((n⁻¹ * (y₂⁻¹ * σ • y₂) * σ • n * (y₁⁻¹ * σ • y₁)⁻¹) * z⁻¹) 1 := by
        have k := Realization.Acts.mul htw (Realization.Acts.inv (hza : B.H.Acts z _))
        rwa [mul_inv_cancel] at k
      obtain ⟨b, hb⟩ := B.exists_incl_of_acts_one h1
      have hMz := B.incl_mem_stableGroup b (W₁ c)
      rw [hb] at hMz
      have hM := Subgroup.mul_mem _ hMz hz
      rw [inv_mul_cancel_right] at hM
      have k := (B.mem_stableGroup_conj y₁ _ (y₁ * B.M.incl (W₁ c) * y₁⁻¹)).mp
        (by rwa [show y₁⁻¹ * (y₁ * B.M.incl (W₁ c) * y₁⁻¹) * y₁ = B.M.incl (W₁ c) by group])
      have e : y₁ * n⁻¹ * y₂⁻¹ * (σ • (y₁ * n⁻¹ * y₂⁻¹))⁻¹ =
          y₁ * (n⁻¹ * (y₂⁻¹ * σ • y₂) * σ • n * (y₁⁻¹ * σ • y₁)⁻¹) * y₁⁻¹ := by
        simp only [smul_mul', smul_inv']; group
      rw [e]
      exact k

end Classification

end EllipticEndoscopy

/-- The geometric criterion for stable orbits and stabilizers of elliptic pairs. -/
theorem endoscopicAutomorphismGeometry : EndoscopicAutomorphismGeometryStatement.{u} := by
  intro F _ _ L G θ D A
  exact ⟨A.stable_equivalence_points D, fun hs =>
    ⟨A.inner_normal_of_realizes hs, A.mem_autAt_iff hs,
      fun hi c hc B w hcw => EllipticEndoscopy.classifies hi hs D hcw hc⟩⟩

end Langlands.Stabilization.TwistedElliptic
