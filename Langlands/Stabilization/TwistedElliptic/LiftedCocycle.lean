import Langlands.MathlibBase

/-! # Cocycle identities for lifted conjugation, abstractly

Group-theoretic core of the cocycle equations satisfied by the defects of a factorization
in an adelic pair. -/

namespace Langlands.Stabilization.TwistedElliptic.LiftedCocycle

variable {Γ C C' H S T : Type*} [Group Γ] [Group C] [Group C'] [Group H] [CommGroup S]
  [CommGroup T]

theorem end_mul_apply {M : Type*} [Monoid M] (a : Γ →* Monoid.End M) (σ τ : Γ) (m : M) :
    a (σ * τ) m = a σ (a τ m) := by
  rw [map_mul]
  rfl

/-- The discrepancy of `x` at `σ τ` is the discrepancy at `σ` times the `σ`-transform of the
discrepancy at `τ`. -/
theorem discrepancy_mul (aH : Γ →* Monoid.End H) (x : H) (σ τ : Γ) :
    x * (aH (σ * τ) x)⁻¹ = x * (aH σ x)⁻¹ * aH σ (x * (aH τ x)⁻¹) := by
  rw [end_mul_apply, map_mul, map_inv]
  group

/-- The toral parts of a factorization multiply to the toral part of the product up to the
image of the stable defect. -/
theorem toral_mul {aC : Γ →* Monoid.End C} {aH : Γ →* Monoid.End H} {ρ : C →* H} {s : S →* C}
    {L : H → C → C → Prop} {K : Subgroup H}
    (Lproj : ∀ h ∈ K, ∀ x y, L h x y → ρ y = h * ρ x * h⁻¹)
    (hρ : ∀ σ X, ρ (aC σ X) = aH σ (ρ X))
    {x : H} {k : Γ → C} {tor : Γ → H} {d : Γ × Γ → S}
    (hdisc : ∀ σ, x * (aH σ x)⁻¹ = ρ (k σ) * tor σ) (htorK : ∀ σ, tor σ ∈ K)
    (hD : ∀ σ τ, ∃ y, L (tor σ) (aC σ (k τ)) y ∧ k σ * y * s (d (σ, τ)) = k (σ * τ))
    (σ τ : Γ) :
    tor σ * aH σ (tor τ) = ρ (s (d (σ, τ))) * tor (σ * τ) := by
  obtain ⟨y, hy, he⟩ := hD σ τ
  have hp := Lproj _ (htorK σ) _ _ hy
  have h1 := discrepancy_mul aH x σ τ
  rw [hdisc, hdisc, hdisc, map_mul, ← hρ] at h1
  have hk : k σ * y = k (σ * τ) * (s (d (σ, τ)))⁻¹ := by
    rw [← he]; group
  have hc : tor σ * ρ (aC σ (k τ)) = ρ y * tor σ := by rw [hp]; group
  have h2 : ρ (k σ) * tor σ * (ρ (aC σ (k τ)) * aH σ (tor τ)) =
      ρ (k (σ * τ)) * ((ρ (s (d (σ, τ))))⁻¹ * (tor σ * aH σ (tor τ))) := by
    calc _ = ρ (k σ) * (tor σ * ρ (aC σ (k τ))) * aH σ (tor τ) := by group
      _ = ρ (k σ * y) * tor σ * aH σ (tor τ) := by rw [hc, map_mul]; group
      _ = _ := by rw [hk, map_mul, map_inv]; group
  rw [h2] at h1
  have h3 := mul_left_cancel h1
  rw [h3]
  group

/-- The stable defect of a factorization is a `2`-cocycle. -/
theorem stable_cocycle {aC : Γ →* Monoid.End C} {aH : Γ →* Monoid.End H}
    {aS : Γ →* Monoid.End S} {ρ : C →* H} {s : S →* C} {L : H → C → C → Prop}
    {K : Subgroup H}
    (Lex : ∀ h ∈ K, ∀ x, ∃ y, L h x y)
    (Luniq : ∀ h ∈ K, ∀ x y y', L h x y → L h x y' → y = y')
    (Lmul : ∀ h ∈ K, ∀ x x' y y', L h x y → L h x' y' → L h (x * x') (y * y'))
    (Lcomp : ∀ h ∈ K, ∀ h' ∈ K, ∀ x y y', L h' x y → L h y y' → L (h * h') x y')
    (Linner : ∀ X x, L (ρ X) x (X * x * X⁻¹))
    (Lgal : ∀ σ, ∀ h ∈ K, ∀ x y, L h x y → L (aH σ h) (aC σ x) (aC σ y))
    (Lproj : ∀ h ∈ K, ∀ x y, L h x y → ρ y = h * ρ x * h⁻¹)
    (hKgal : ∀ σ, ∀ h ∈ K, aH σ h ∈ K) (hρK : ∀ X, ρ X ∈ K)
    (hρ : ∀ σ X, ρ (aC σ X) = aH σ (ρ X)) (hsσ : ∀ σ e, s (aS σ e) = aC σ (s e))
    (hs : Function.Injective s)
    {x : H} {k : Γ → C} {tor : Γ → H} {d : Γ × Γ → S}
    (hdisc : ∀ σ, x * (aH σ x)⁻¹ = ρ (k σ) * tor σ) (htorK : ∀ σ, tor σ ∈ K)
    (hfix : ∀ σ e, L (tor σ) (s e) (s e))
    (hD : ∀ σ τ, ∃ y, L (tor σ) (aC σ (k τ)) y ∧ k σ * y * s (d (σ, τ)) = k (σ * τ))
    (σ τ υ : Γ) :
    aS σ (d (τ, υ)) * d (σ, τ * υ) = d (σ * τ, υ) * d (σ, τ) := by
  obtain ⟨y1, hy1, he1⟩ := hD σ τ
  obtain ⟨y2, hy2, he2⟩ := hD (σ * τ) υ
  obtain ⟨y3, hy3, he3⟩ := hD τ υ
  obtain ⟨y4, hy4, he4⟩ := hD σ (τ * υ)
  have hg := Lgal σ _ (htorK τ) _ _ hy3
  rw [← end_mul_apply] at hg
  obtain ⟨y5, hy5⟩ := Lex _ (htorK σ) (aC σ y3)
  have hc1 := Lcomp _ (htorK σ) _ (hKgal σ _ (htorK τ)) _ _ _ hg hy5
  rw [toral_mul Lproj hρ hdisc htorK hD] at hc1
  have hc2 := Lcomp _ (hρK _) _ (htorK (σ * τ)) _ _ _ hy2 (Linner (s (d (σ, τ))) y2)
  have h5 := Luniq _ (mul_mem (hρK _) (htorK _)) _ _ _ hc1 hc2
  have hk : aC σ (k (τ * υ)) = aC σ (k τ) * aC σ y3 * s (aS σ (d (τ, υ))) := by
    rw [← he3, map_mul, map_mul, hsσ]
  have hm := Lmul _ (htorK σ) _ _ _ _ (Lmul _ (htorK σ) _ _ _ _ hy1 hy5)
    (hfix σ (aS σ (d (τ, υ))))
  rw [← hk] at hm
  have h4 := Luniq _ (htorK σ) _ _ _ hy4 hm
  have key : k (σ * τ) * y2 * ((s (d (σ, τ)))⁻¹ * s (aS σ (d (τ, υ))) * s (d (σ, τ * υ))) =
      k (σ * τ) * y2 * s (d (σ * τ, υ)) := by
    rw [he2, mul_assoc σ τ υ, ← he4, h4, h5, ← he1]
    group
  have key2 := mul_left_cancel key
  rw [← map_inv, ← map_mul, ← map_mul] at key2
  rw [← hs key2, mul_comm _ (d (σ, τ))]
  group

/-- The ambient defect of a factorization has differential the image of the stable defect. -/
theorem ambient_cocycle {aC : Γ →* Monoid.End C} {aC' : Γ →* Monoid.End C'}
    {aH : Γ →* Monoid.End H} {aT : Γ →* Monoid.End T} {ρ : C →* H} {π : C' →* H}
    {ℓ : C →* C'} {s : S →* C} {tsc : T →* C'} {f : S →* T}
    {L : H → C → C → Prop} {M : H → C' → C' → Prop} {K : Subgroup H}
    (Lproj : ∀ h ∈ K, ∀ x y, L h x y → ρ y = h * ρ x * h⁻¹)
    (Mex : ∀ h x, ∃ y, M h x y)
    (Muniq : ∀ h x y y', M h x y → M h x y' → y = y')
    (Mmul : ∀ h x x' y y', M h x y → M h x' y' → M h (x * x') (y * y'))
    (Mcomp : ∀ h h' x y y', M h' x y → M h y y' → M (h * h') x y')
    (Minner : ∀ X x, M (π X) x (X * x * X⁻¹))
    (Mgal : ∀ σ h x y, M h x y → M (aH σ h) (aC' σ x) (aC' σ y))
    (hρ : ∀ σ X, ρ (aC σ X) = aH σ (ρ X)) (hπℓ : ∀ X, π (ℓ X) = ρ X)
    (hℓs : ∀ e, ℓ (s e) = tsc (f e)) (hℓσ : ∀ σ X, ℓ (aC σ X) = aC' σ (ℓ X))
    (htscσ : ∀ σ v, tsc (aT σ v) = aC' σ (tsc v)) (htsc : Function.Injective tsc)
    {x : H} {k : Γ → C} {tor : Γ → H} {d : Γ × Γ → S} {X : C'} {w : Γ → T}
    (hdisc : ∀ σ, x * (aH σ x)⁻¹ = ρ (k σ) * tor σ) (htorK : ∀ σ, tor σ ∈ K)
    (hlift : ∀ σ x y, L (tor σ) x y → M (tor σ) (ℓ x) (ℓ y))
    (hfixT : ∀ σ v, M (tor σ) (tsc v) (tsc v))
    (hD : ∀ σ τ, ∃ y, L (tor σ) (aC σ (k τ)) y ∧ k σ * y * s (d (σ, τ)) = k (σ * τ))
    (hW : ∀ σ, ∃ y, M (tor σ) (aC' σ X) y ∧ X = ℓ (k σ) * y * tsc (w σ))
    (σ τ : Γ) :
    aT σ (w τ) * w σ = f (d (σ, τ)) * w (σ * τ) := by
  obtain ⟨y1, hy1, he1⟩ := hD σ τ
  obtain ⟨g1, hg1, hX1⟩ := hW σ
  obtain ⟨g2, hg2, hX2⟩ := hW τ
  obtain ⟨g3, hg3, hX3⟩ := hW (σ * τ)
  have hga := Mgal σ _ _ _ hg2
  rw [← end_mul_apply] at hga
  obtain ⟨g5, hg5⟩ := Mex (tor σ) (aC' σ g2)
  have hc1 := Mcomp _ _ _ _ _ hga hg5
  rw [toral_mul Lproj hρ hdisc htorK hD] at hc1
  have hc2 := Mcomp _ _ _ _ _ hg3 (Minner (ℓ (s (d (σ, τ)))) g3)
  rw [hπℓ] at hc2
  have h5 := Muniq _ _ _ _ hc1 hc2
  have hXσ : aC' σ X = ℓ (aC σ (k τ)) * aC' σ g2 * tsc (aT σ (w τ)) := by
    conv_lhs => rw [hX2]
    rw [map_mul, map_mul, hℓσ, htscσ]
  have hm := Mmul _ _ _ _ _ (Mmul _ _ _ _ _ (hlift σ _ _ hy1) hg5) (hfixT σ (aT σ (w τ)))
  rw [← hXσ] at hm
  have h1 := Muniq _ _ _ _ hg1 hm
  have key : ℓ (k (σ * τ)) * g3 * ((ℓ (s (d (σ, τ))))⁻¹ * tsc (aT σ (w τ)) * tsc (w σ)) =
      ℓ (k (σ * τ)) * g3 * tsc (w (σ * τ)) := by
    rw [← hX3, ← he1, map_mul, map_mul]
    conv_rhs => rw [hX1]
    rw [h1, h5]
    group
  have key2 := mul_left_cancel key
  rw [hℓs, ← map_inv, ← map_mul, ← map_mul] at key2
  rw [← htsc key2]
  group

/-- The Galois transform of the toral part of a representative, computed from the ambient
defect and the toral part of the discrepancy. -/
theorem toral_action {T' : Type*} [CommGroup T'] {aC' : Γ →* Monoid.End C'} {aH : Γ →* Monoid.End H} {aT : Γ →* Monoid.End T'}
    {ρ : C →* H} {π : C' →* H} {ℓ : C →* C'} {tsc : T →* C'} {tT : T' →* H} {rr : T →* T'}
    {M : H → C' → C' → Prop}
    (Mproj : ∀ h x y, M h x y → π y = h * π x * h⁻¹)
    (hπℓ : ∀ X, π (ℓ X) = ρ X) (hπtsc : ∀ v, π (tsc v) = tT (rr v))
    (hπσ : ∀ σ X, π (aC' σ X) = aH σ (π X)) (hTσ : ∀ σ t, tT (aT σ t) = aH σ (tT t))
    (hT : Function.Injective tT)
    {x : H} {k : Γ → C} {tor : Γ → H} {stor : Γ → T'} {X : C'} {t : T'} {w : Γ → T}
    (hx : x = π X * tT t) (hdisc : ∀ σ, x * (aH σ x)⁻¹ = ρ (k σ) * tor σ)
    (htor : ∀ σ, tor σ = tT (stor σ))
    (hW : ∀ σ, ∃ y, M (tor σ) (aC' σ X) y ∧ X = ℓ (k σ) * y * tsc (w σ))
    (σ : Γ) :
    aT σ t = (stor σ)⁻¹ * rr (w σ) * t := by
  obtain ⟨g, hg, hX⟩ := hW σ
  have hp := Mproj _ _ _ hg
  have hxσ : aH σ x = π (aC' σ X) * tT (aT σ t) := by
    rw [hx, map_mul, hπσ, hTσ]
  have e1 := eq_mul_of_mul_inv_eq (hdisc σ)
  rw [hxσ] at e1
  have e2 : x = ρ (k σ) * (tor σ * π (aC' σ X) * (tor σ)⁻¹) * tT (rr (w σ)) * tT t := by
    rw [hx]
    conv_lhs => rw [hX]
    rw [map_mul, map_mul, hπℓ, hp, hπtsc]
  rw [e2] at e1
  have e : ρ (k σ) * tor σ * π (aC' σ X) * ((tor σ)⁻¹ * tT (rr (w σ)) * tT t) =
      ρ (k σ) * tor σ * π (aC' σ X) * tT (aT σ t) := by
    calc _ = ρ (k σ) * (tor σ * π (aC' σ X) * (tor σ)⁻¹) * tT (rr (w σ)) * tT t := by group
      _ = _ := by rw [e1]; group
  have e' := mul_left_cancel e
  apply hT
  rw [map_mul, map_mul, map_inv, ← htor, e']

/-! ## Changing the factorization -/

/-- Two decompositions `π(X) t` of the same point differ by a point of `Tsc`. -/
theorem cover_change {T' : Type*} [CommGroup T'] {π : C' →* H} {tsc : T →* C'}
    {tT : T' →* H} {rr : T →* T'}
    (hpre : ∀ Y, (∃ t, π Y = tT t) → ∃ v, tsc v = Y) (hπtsc : ∀ v, π (tsc v) = tT (rr v))
    (hT : Function.Injective tT) {x : H} {X X' : C'} {t t' : T'}
    (hx : x = π X * tT t) (hx' : x = π X' * tT t') :
    ∃ v, X = X' * tsc v ∧ rr v = t' * t⁻¹ := by
  have h : π (X'⁻¹ * X) = tT (t' * t⁻¹) := by
    have e : π X = x * (tT t)⁻¹ := by rw [hx]; group
    have e' : π X' = x * (tT t')⁻¹ := by rw [hx']; group
    rw [map_mul, map_inv, e, e', map_mul, map_inv]
    group
  obtain ⟨v, hv⟩ := hpre _ ⟨_, h⟩
  refine ⟨v, by rw [hv]; group, hT ?_⟩
  rw [← hπtsc, hv, h]

/-- Two discrepancy factorizations differ by a point of `Ssc`. -/
theorem stable_change {T' : Type*} [CommGroup T'] {aH : Γ →* Monoid.End H} {ρ : C →* H}
    {s : S →* C} {tT : T' →* H}
    (hpre : ∀ Y, (∃ t, ρ Y = tT t) → ∃ e, s e = Y) {x : H} {k k' : Γ → C}
    {tor tor' : Γ → H} {stor stor' : Γ → T'}
    (hdisc : ∀ σ, x * (aH σ x)⁻¹ = ρ (k σ) * tor σ)
    (hdisc' : ∀ σ, x * (aH σ x)⁻¹ = ρ (k' σ) * tor' σ)
    (htor : ∀ σ, tor σ = tT (stor σ)) (htor' : ∀ σ, tor' σ = tT (stor' σ)) (σ : Γ) :
    ∃ e, k σ = k' σ * s e := by
  have h : ρ ((k' σ)⁻¹ * k σ) = tT (stor' σ * (stor σ)⁻¹) := by
    have e := (hdisc σ).symm.trans (hdisc' σ)
    rw [map_mul, map_mul, map_inv, map_inv, ← htor, ← htor']
    calc _ = (ρ (k' σ))⁻¹ * (ρ (k σ) * tor σ) * (tor σ)⁻¹ := by group
      _ = _ := by rw [e]; group
  obtain ⟨e, he⟩ := hpre _ ⟨_, h⟩
  exact ⟨e, by rw [he]; group⟩

/-- Changing the discrepancy factorization by `u` changes the stable defect by `∂u`. -/
theorem stable_change_defect {aC : Γ →* Monoid.End C} {aH : Γ →* Monoid.End H}
    {aS : Γ →* Monoid.End S} {ρ : C →* H} {s : S →* C} {L : H → C → C → Prop}
    {K : Subgroup H}
    (Lex : ∀ h ∈ K, ∀ x, ∃ y, L h x y)
    (Luniq : ∀ h ∈ K, ∀ x y y', L h x y → L h x y' → y = y')
    (Lmul : ∀ h ∈ K, ∀ x x' y y', L h x y → L h x' y' → L h (x * x') (y * y'))
    (Lcomp : ∀ h ∈ K, ∀ h' ∈ K, ∀ x y y', L h' x y → L h y y' → L (h * h') x y')
    (Linner : ∀ X x, L (ρ X) x (X * x * X⁻¹)) (hρK : ∀ X, ρ X ∈ K)
    (hsσ : ∀ σ e, s (aS σ e) = aC σ (s e)) (hs : Function.Injective s)
    {x : H} {k k' : Γ → C} {tor tor' : Γ → H} {d d' : Γ × Γ → S} {u : Γ → S}
    (hdisc : ∀ σ, x * (aH σ x)⁻¹ = ρ (k σ) * tor σ)
    (hdisc' : ∀ σ, x * (aH σ x)⁻¹ = ρ (k' σ) * tor' σ) (htorK : ∀ σ, tor σ ∈ K)
    (hfix : ∀ σ e, L (tor σ) (s e) (s e))
    (hD : ∀ σ τ, ∃ y, L (tor σ) (aC σ (k τ)) y ∧ k σ * y * s (d (σ, τ)) = k (σ * τ))
    (hD' : ∀ σ τ, ∃ y, L (tor' σ) (aC σ (k' τ)) y ∧ k' σ * y * s (d' (σ, τ)) = k' (σ * τ))
    (hu : ∀ σ, k σ = k' σ * s (u σ)) (σ τ : Γ) :
    aS σ (u τ) * u σ / u (σ * τ) = (d (σ, τ))⁻¹ * d' (σ, τ) := by
  have htor' : tor' σ = ρ (s (u σ)) * tor σ := by
    have e := (hdisc σ).symm.trans (hdisc' σ)
    rw [hu, map_mul, mul_assoc] at e
    exact (mul_left_cancel e).symm
  obtain ⟨y1, hy1, he1⟩ := hD σ τ
  obtain ⟨y1', hy1', he1'⟩ := hD' σ τ
  obtain ⟨z, hz⟩ := Lex _ (htorK σ) (aC σ (k' τ))
  have hm := Lmul _ (htorK σ) _ _ _ _ hz (hfix σ (aS σ (u τ)))
  rw [hsσ, ← map_mul, ← hu] at hm
  have h1 := Luniq _ (htorK σ) _ _ _ hy1 hm
  have hc := Lcomp _ (hρK _) _ (htorK σ) _ _ _ hz (Linner (s (u σ)) z)
  rw [← htor'] at hc
  have h1' := Luniq _ (by rw [htor']; exact mul_mem (hρK _) (htorK σ)) _ _ _ hy1' hc
  have key : k' σ * s (u σ) * z * (s (aS σ (u τ)) * s (d (σ, τ))) =
      k' σ * s (u σ) * z * ((s (u σ))⁻¹ * s (d' (σ, τ)) * s (u (σ * τ))) := by
    calc _ = k σ * y1 * s (d (σ, τ)) := by rw [h1, hu, hsσ]; group
      _ = k' (σ * τ) * s (u (σ * τ)) := by rw [he1, hu]
      _ = _ := by rw [← he1', h1']; group
  have key2 := mul_left_cancel key
  rw [← map_mul, ← map_inv, ← map_mul, ← map_mul] at key2
  have e := eq_mul_inv_of_mul_eq (hs key2)
  rw [div_eq_iff_eq_mul]
  calc aS σ (u τ) * u σ = u σ * aS σ (u τ) := mul_comm _ _
    _ = u σ * ((u σ)⁻¹ * d' (σ, τ) * u (σ * τ) * (d (σ, τ))⁻¹) := by rw [e]
    _ = d' (σ, τ) * u (σ * τ) * (d (σ, τ))⁻¹ := by group
    _ = (d (σ, τ))⁻¹ * (d' (σ, τ) * u (σ * τ)) := mul_comm _ _
    _ = _ := by group

/-- Changing both factorizations by `u` and `v` changes the ambient defect by `f(u) ∂v`. -/
theorem ambient_change_defect {aC' : Γ →* Monoid.End C'} {aH : Γ →* Monoid.End H}
    {aT : Γ →* Monoid.End T} {ρ : C →* H} {π : C' →* H} {ℓ : C →* C'} {s : S →* C}
    {tsc : T →* C'} {f : S →* T} {M : H → C' → C' → Prop}
    (Mex : ∀ h x, ∃ y, M h x y)
    (Muniq : ∀ h x y y', M h x y → M h x y' → y = y')
    (Mmul : ∀ h x x' y y', M h x y → M h x' y' → M h (x * x') (y * y'))
    (Mcomp : ∀ h h' x y y', M h' x y → M h y y' → M (h * h') x y')
    (Minner : ∀ X x, M (π X) x (X * x * X⁻¹))
    (hπℓ : ∀ X, π (ℓ X) = ρ X) (hℓs : ∀ e, ℓ (s e) = tsc (f e))
    (htscσ : ∀ σ v, tsc (aT σ v) = aC' σ (tsc v)) (htsc : Function.Injective tsc)
    {x : H} {k k' : Γ → C} {tor tor' : Γ → H} {X X' : C'} {w w' : Γ → T} {u : Γ → S}
    {v : T}
    (hdisc : ∀ σ, x * (aH σ x)⁻¹ = ρ (k σ) * tor σ)
    (hdisc' : ∀ σ, x * (aH σ x)⁻¹ = ρ (k' σ) * tor' σ)
    (hfixT : ∀ σ v, M (tor σ) (tsc v) (tsc v))
    (hW : ∀ σ, ∃ y, M (tor σ) (aC' σ X) y ∧ X = ℓ (k σ) * y * tsc (w σ))
    (hW' : ∀ σ, ∃ y, M (tor' σ) (aC' σ X') y ∧ X' = ℓ (k' σ) * y * tsc (w' σ))
    (hu : ∀ σ, k σ = k' σ * s (u σ)) (hv : X = X' * tsc v) (σ : Γ) :
    f (u σ) * aT σ v / v = (w σ)⁻¹ * w' σ := by
  have htor' : tor' σ = π (ℓ (s (u σ))) * tor σ := by
    have e := (hdisc σ).symm.trans (hdisc' σ)
    rw [hu, map_mul, mul_assoc] at e
    rw [hπℓ]
    exact (mul_left_cancel e).symm
  obtain ⟨g, hg, hX⟩ := hW σ
  obtain ⟨g', hg', hX'⟩ := hW' σ
  obtain ⟨z, hz⟩ := Mex (tor σ) (aC' σ X')
  have hm := Mmul _ _ _ _ _ hz (hfixT σ (aT σ v))
  rw [htscσ, ← map_mul, ← hv] at hm
  have h1 := Muniq _ _ _ _ hg hm
  have hc := Mcomp _ _ _ _ _ hz (Minner (ℓ (s (u σ))) z)
  rw [← htor'] at hc
  have h1' := Muniq _ _ _ _ hg' hc
  have key : ℓ (k' σ) * ℓ (s (u σ)) * z * (tsc (aT σ v) * tsc (w σ)) =
      ℓ (k' σ) * ℓ (s (u σ)) * z * ((ℓ (s (u σ)))⁻¹ * tsc (w' σ) * tsc v) := by
    calc _ = X := by rw [hX, h1, hu, map_mul, htscσ]; group
      _ = X' * tsc v := hv
      _ = _ := by rw [hX', h1']; group
  have key2 := mul_left_cancel key
  rw [hℓs, ← map_mul, ← map_inv, ← map_mul, ← map_mul] at key2
  have e := eq_mul_inv_of_mul_eq (htsc key2)
  rw [div_eq_iff_eq_mul]
  calc f (u σ) * aT σ v = f (u σ) * ((f (u σ))⁻¹ * w' σ * v * (w σ)⁻¹) := by rw [e]
    _ = w' σ * v * (w σ)⁻¹ := by group
    _ = (w σ)⁻¹ * (w' σ * v) := mul_comm _ _
    _ = _ := by group

end Langlands.Stabilization.TwistedElliptic.LiftedCocycle
