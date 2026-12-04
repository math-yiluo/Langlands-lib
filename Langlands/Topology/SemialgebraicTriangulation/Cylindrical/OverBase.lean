import Langlands.Topology.SemialgebraicTriangulation.Cylindrical.RootAttraction

/-! # Continuous ordered real roots over a set with a constant number of complex roots -/

noncomputable section

set_option autoImplicit false

open Filter Topology

namespace Langlands.Topology.SemialgebraicTriangulation.Cylindrical

open Polynomial ComplexConjugate

variable {n : ℕ}

/-- The distinct complex roots of the specialization of `F` at `x`. -/
abbrev cRoots (F : (MvPolynomial (Fin n) ℝ)[X]) (x : Fin n → ℝ) : Finset ℂ :=
  (specC x F).roots.toFinset

/-- The distinct real roots of the specialization of `F` at `x`. -/
abbrev rRoots (F : (MvPolynomial (Fin n) ℝ)[X]) (x : Fin n → ℝ) : Finset ℝ :=
  (spec x F).roots.toFinset

section Roots

variable {F : (MvPolynomial (Fin n) ℝ)[X]}

lemma mem_cRoots (hF : LcConst F) {x : Fin n → ℝ} {β : ℂ} :
    β ∈ cRoots F x ↔ (specC x F).eval β = 0 := by
  rw [Multiset.mem_toFinset, mem_roots (hF.specC_ne_zero x), IsRoot.def]

lemma mem_rRoots (hF : LcConst F) {x : Fin n → ℝ} {b : ℝ} :
    b ∈ rRoots F x ↔ (spec x F).eval b = 0 := by
  rw [Multiset.mem_toFinset, mem_roots (hF.spec_ne_zero x), IsRoot.def]

lemma ofReal_mem_cRoots (hF : LcConst F) {x : Fin n → ℝ} {b : ℝ} :
    (b : ℂ) ∈ cRoots F x ↔ b ∈ rRoots F x := by
  rw [mem_cRoots hF, mem_rRoots hF, specC_eval_ofReal, Complex.ofReal_eq_zero]

lemma norm_ofReal_sub (a b : ℝ) : ‖(a : ℂ) - (b : ℂ)‖ = |a - b| := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

end Roots

/-- A radius adapted to the complex roots at `x0`: distinct roots are at distance at least `2 r`,
and every non-real root is at distance at least `r` from the real line. -/
def GoodRadius (F : (MvPolynomial (Fin n) ℝ)[X]) (x0 : Fin n → ℝ) (r : ℝ) : Prop :=
  0 < r ∧ (∀ α ∈ cRoots F x0, ∀ α' ∈ cRoots F x0, α ≠ α' → 2 * r ≤ ‖α - α'‖) ∧
    (∀ α ∈ cRoots F x0, α.im ≠ 0 → r ≤ |α.im|)

lemma GoodRadius.mono {F : (MvPolynomial (Fin n) ℝ)[X]} {x0 : Fin n → ℝ} {r r' : ℝ}
    (h : GoodRadius F x0 r) (hr' : 0 < r') (hle : r' ≤ r) : GoodRadius F x0 r' :=
  ⟨hr', fun α hα α' hα' hne => by linarith [h.2.1 α hα α' hα' hne],
    fun α hα him => hle.trans (h.2.2 α hα him)⟩

lemma exists_goodRadius (F : (MvPolynomial (Fin n) ℝ)[X]) (x0 : Fin n → ℝ) :
    ∃ r, GoodRadius F x0 r := by
  have h1 : ∀ᶠ r in 𝓝 (0 : ℝ),
      ∀ α ∈ cRoots F x0, ∀ α' ∈ cRoots F x0, α ≠ α' → 2 * r ≤ ‖α - α'‖ := by
    refine (eventually_all_finset _).2 fun α _ => (eventually_all_finset _).2 fun α' _ => ?_
    by_cases hne : α = α'
    · exact Eventually.of_forall fun _ h => absurd hne h
    · have hpos : 0 < ‖α - α'‖ / 2 := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      exact (eventually_lt_nhds hpos).mono fun r hr _ => by linarith
  have h2 : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ α ∈ cRoots F x0, α.im ≠ 0 → r ≤ |α.im| := by
    refine (eventually_all_finset _).2 fun α _ => ?_
    by_cases him : α.im = 0
    · exact Eventually.of_forall fun _ h => absurd him h
    · exact (eventually_lt_nhds (abs_pos.mpr him)).mono fun r hr _ => hr.le
  obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ :=
    (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨r, hr, hr1, hr2⟩

lemma GoodRadius.rsep {F : (MvPolynomial (Fin n) ℝ)[X]} (hF : LcConst F) {x0 : Fin n → ℝ}
    {r : ℝ} (h : GoodRadius F x0 r) :
    ∀ a ∈ rRoots F x0, ∀ a' ∈ rRoots F x0, a ≠ a' → 2 * r ≤ |a - a'| := by
  intro a ha a' ha' hne
  have := h.2.1 _ ((ofReal_mem_cRoots hF).2 ha) _ ((ofReal_mem_cRoots hF).2 ha')
    (by exact_mod_cast hne)
  rwa [norm_ofReal_sub] at this

section Matching

variable {F : (MvPolynomial (Fin n) ℝ)[X]} {Z : Set (Fin n → ℝ)} {x0 : Fin n → ℝ}

/-- Near `x0` within a set on which the number of distinct complex roots is constant, the
complex roots of the specialization are matched with those at `x0`. -/
lemma eventually_cmatch (hF : LcConst F) (hN : ∀ x ∈ Z, nroots x F = nroots x0 F) {r : ℝ}
    (hr : GoodRadius F x0 r) :
    ∀ᶠ x in 𝓝[Z] x0, (∀ α ∈ cRoots F x0, ∃ β ∈ cRoots F x, ‖β - α‖ < r) ∧
      (∀ β ∈ cRoots F x, ∃ α ∈ cRoots F x0, ‖β - α‖ < r) ∧
      (∀ α ∈ cRoots F x0, ∀ β ∈ cRoots F x, ∀ β' ∈ cRoots F x,
        ‖β - α‖ < r → ‖β' - α‖ < r → β = β') := by
  have hatt : ∀ᶠ x in 𝓝 x0, ∀ α ∈ cRoots F x0, ∃ β ∈ cRoots F x, ‖β - α‖ < r := by
    refine (eventually_all_finset _).2 fun α hα => ?_
    exact (eventually_exists_root_near hF x0 ((mem_cRoots hF).1 hα) hr.1).mono
      fun x ⟨β, hβ, h⟩ => ⟨β, Multiset.mem_toFinset.2 hβ, h⟩
  filter_upwards [nhdsWithin_le_nhds hatt, self_mem_nhdsWithin] with x hx hxZ
  have hm := matching_of_card hr.2.1 (hN x hxZ) hx
  exact ⟨hx, hm.1, hm.2⟩

/-- The real version of `eventually_cmatch`: the real roots near `x0` are matched with the real
roots at `x0`, since a root close to a real root is real (complex conjugation) and a real root
cannot be close to a non-real root. -/
lemma eventually_rmatch (hF : LcConst F) (hN : ∀ x ∈ Z, nroots x F = nroots x0 F) {r : ℝ}
    (hr : GoodRadius F x0 r) :
    ∀ᶠ x in 𝓝[Z] x0, (∀ a ∈ rRoots F x0, ∃ b ∈ rRoots F x, |b - a| < r) ∧
      (∀ b ∈ rRoots F x, ∃ a ∈ rRoots F x0, |b - a| < r) ∧
      (∀ a ∈ rRoots F x0, ∀ b ∈ rRoots F x, ∀ b' ∈ rRoots F x,
        |b - a| < r → |b' - a| < r → b = b') := by
  filter_upwards [eventually_cmatch hF hN hr] with x ⟨h1, h2, h3⟩
  refine ⟨fun a ha => ?_, fun b hb => ?_, fun a ha b hb b' hb' hab hab' => ?_⟩
  · have ha' := (ofReal_mem_cRoots hF).2 ha
    obtain ⟨β, hβ, hβa⟩ := h1 a ha'
    have hc : conj β ∈ cRoots F x := by
      rw [mem_cRoots hF] at hβ ⊢
      rw [specC_eval_conj, hβ, map_zero]
    have hcd : ‖conj β - a‖ < r := by
      rw [← Complex.conj_ofReal a, ← map_sub, Complex.norm_conj]
      exact hβa
    obtain ⟨b, rfl⟩ := Complex.conj_eq_iff_real.1 (h3 _ ha' _ hc _ hβ hcd hβa)
    exact ⟨b, (ofReal_mem_cRoots hF).1 hβ, by rwa [norm_ofReal_sub] at hβa⟩
  · obtain ⟨α, hα, hbα⟩ := h2 b ((ofReal_mem_cRoots hF).2 hb)
    have him : α.im = 0 := by
      by_contra him
      have h1 := hr.2.2 α hα him
      have h2 : |α.im| ≤ ‖(b : ℂ) - α‖ := by
        calc |α.im| = |((b : ℂ) - α).im| := by simp [abs_neg]
          _ ≤ ‖(b : ℂ) - α‖ := Complex.abs_im_le_norm _
      linarith
    have hα' : ((α.re : ℝ) : ℂ) = α := Complex.ext (by simp) (by simp [him])
    rw [← hα'] at hα hbα
    exact ⟨α.re, (ofReal_mem_cRoots hF).1 hα, by rwa [norm_ofReal_sub] at hbα⟩
  · have := h3 _ ((ofReal_mem_cRoots hF).2 ha) _ ((ofReal_mem_cRoots hF).2 hb) _
      ((ofReal_mem_cRoots hF).2 hb') (by rwa [norm_ofReal_sub]) (by rwa [norm_ofReal_sub])
    exact_mod_cast this

end Matching

/-- Ordered matching of finite sets of reals: if `A` is `2 r`-separated and the points of `B`
are matched with those of `A` within `r`, then `A` and `B` have the same cardinality and their
increasing enumerations are `r`-close. -/
lemma ordered_match {A B : Finset ℝ} {r : ℝ} {k : ℕ} (hA : A.card = k)
    (hsep : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → 2 * r ≤ |a - a'|)
    (h1 : ∀ a ∈ A, ∃ b ∈ B, |b - a| < r) (h2 : ∀ b ∈ B, ∃ a ∈ A, |b - a| < r)
    (h3 : ∀ a ∈ A, ∀ b ∈ B, ∀ b' ∈ B, |b - a| < r → |b' - a| < r → b = b') :
    ∃ hB : B.card = k, ∀ j, |B.orderEmbOfFin hB j - A.orderEmbOfFin hA j| < r := by
  set e := A.orderEmbOfFin hA
  have he : ∀ j, e j ∈ A := fun j => A.orderEmbOfFin_mem hA j
  choose g hgB hg using fun j => h1 (e j) (he j)
  have hgmono : StrictMono g := by
    intro i j hij
    have hlt : e i < e j := e.strictMono hij
    have hs := hsep (e i) (he i) (e j) (he j) hlt.ne
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt)] at hs
    have hi := abs_lt.1 (hg i)
    have hj := abs_lt.1 (hg j)
    linarith [hi.1, hi.2, hj.1, hj.2]
  have himage : ∀ b ∈ B, ∃ j, g j = b := by
    intro b hb
    obtain ⟨a, ha, hba⟩ := h2 b hb
    have : a ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact ha
    obtain ⟨j, rfl⟩ := this
    exact ⟨j, h3 _ (he j) _ (hgB j) _ hb (hg j) hba⟩
  have hcard : B.card = k := by
    have hB : B = Finset.univ.image g := by
      ext b
      constructor
      · intro hb
        obtain ⟨j, rfl⟩ := himage b hb
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · intro hb
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hb
        exact hgB j
    rw [hB, Finset.card_image_of_injective _ hgmono.injective, Finset.card_univ,
      Fintype.card_fin]
  refine ⟨hcard, fun j => ?_⟩
  rw [← Finset.orderEmbOfFin_unique hcard hgB hgmono]
  exact hg j

/-- A function that is locally constant within a preconnected set is constant on it. -/
lemma eq_of_locally_eq {X β : Type*} [TopologicalSpace X] {Z : Set X} (hZ : IsPreconnected Z)
    {f : X → β} (h : ∀ x0 ∈ Z, ∀ᶠ x in 𝓝[Z] x0, f x = f x0) {x y : X} (hx : x ∈ Z)
    (hy : y ∈ Z) : f x = f y := by
  classical
  let g : X → Bool := fun z => decide (f z = f x)
  have hg : ContinuousOn g Z := by
    intro x0 hx0
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    exact (h x0 hx0).mono fun z hz => by simp only [g, hz]
  have := hZ.constant hg hx hy
  simp only [g, decide_true] at this
  exact (of_decide_eq_true this.symm).symm

/-- Over a preconnected set on which the number of distinct complex roots of the specialization
of `F` is constant, the real roots are the values of finitely many continuous, strictly ordered
functions; moreover a factor of `F` vanishing on the graph of one of them at a point of the set
vanishes on that graph near the point. -/
theorem exists_sections {F : (MvPolynomial (Fin n) ℝ)[X]} (hF : LcConst F)
    {Z : Set (Fin n → ℝ)} (hZ : IsPreconnected Z)
    (hN : ∀ x ∈ Z, ∀ y ∈ Z, nroots x F = nroots y F) :
    ∃ (l : ℕ) (ξ : Fin l → (Fin n → ℝ) → ℝ),
      (∀ j, ContinuousOn (ξ j) Z) ∧ (∀ x ∈ Z, StrictMono fun j => ξ j x) ∧
      (∀ x ∈ Z, ∀ t : ℝ, (spec x F).eval t = 0 ↔ ∃ j, ξ j x = t) ∧
      (∀ G : (MvPolynomial (Fin n) ℝ)[X], LcConst G → G ∣ F → ∀ j, ∀ x0 ∈ Z,
        (spec x0 G).eval (ξ j x0) = 0 → ∀ᶠ x in 𝓝[Z] x0, (spec x G).eval (ξ j x) = 0) := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z0, hz0⟩
  · exact ⟨0, fun j => j.elim0, fun j => j.elim0, fun x hx => hx.elim, fun x hx => hx.elim,
      fun _ _ _ j => j.elim0⟩
  have hloc : ∀ x0 ∈ Z, ∀ r, GoodRadius F x0 r → ∀ k (hA : (rRoots F x0).card = k),
      ∀ᶠ x in 𝓝[Z] x0, ∃ hB : (rRoots F x).card = k,
        ∀ j, |(rRoots F x).orderEmbOfFin hB j - (rRoots F x0).orderEmbOfFin hA j| < r := by
    intro x0 hx0 r hr k hA
    filter_upwards [eventually_rmatch hF (fun x hx => hN x hx x0 hx0) hr] with x ⟨h1, h2, h3⟩
    exact ordered_match hA (hr.rsep hF) h1 h2 h3
  set l := (rRoots F z0).card with hl
  have hcard : ∀ x ∈ Z, (rRoots F x).card = l := by
    intro x hx
    refine eq_of_locally_eq hZ (f := fun x => (rRoots F x).card) (fun x0 hx0 => ?_) hx hz0
    obtain ⟨r, hr⟩ := exists_goodRadius F x0
    exact (hloc x0 hx0 r hr _ rfl).mono fun x ⟨h, _⟩ => h
  let ξ : Fin l → (Fin n → ℝ) → ℝ := fun j x =>
    if h : (rRoots F x).card = l then (rRoots F x).orderEmbOfFin h j else 0
  have hξ : ∀ x (hx : x ∈ Z) j, ξ j x = (rRoots F x).orderEmbOfFin (hcard x hx) j :=
    fun x hx j => dite_eq_left (hcard x hx)
  have hcont : ∀ j, ContinuousOn (ξ j) Z := by
    intro j x0 hx0
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨r0, hr0⟩ := exists_goodRadius F x0
    have hr := hr0.mono (lt_min hε hr0.1) (min_le_right ε r0)
    filter_upwards [hloc x0 hx0 _ hr l (hcard x0 hx0), self_mem_nhdsWithin] with x ⟨hB, hx⟩ hxZ
    rw [hξ x hxZ, hξ x0 hx0, Real.dist_eq]
    exact (hx j).trans_le (min_le_left _ _)
  refine ⟨l, ξ, hcont, fun x hx i j hij => ?_, fun x hx t => ?_, ?_⟩
  · show ξ i x < ξ j x
    rw [hξ x hx, hξ x hx]
    exact (OrderEmbedding.strictMono _) hij
  · rw [← mem_rRoots hF, ← Finset.mem_coe, ← Finset.range_orderEmbOfFin _ (hcard x hx)]
    simp only [Set.mem_range, hξ x hx]
  · intro G hG hGF j x0 hx0 hz
    obtain ⟨r, hr⟩ := exists_goodRadius F x0
    have ha : ((ξ j x0 : ℝ) : ℂ) ∈ cRoots F x0 := by
      rw [ofReal_mem_cRoots hF, hξ x0 hx0]
      exact Finset.orderEmbOfFin_mem _ _ _
    have hclose : ∀ᶠ x in 𝓝[Z] x0, |ξ j x - ξ j x0| < r := by
      have := Metric.tendsto_nhds.1 (hcont j x0 hx0) r hr.1
      simpa only [Real.dist_eq] using this
    have hatt := eventually_exists_root_near hG x0 (α := ((ξ j x0 : ℝ) : ℂ))
      (by rw [specC_eval_ofReal, hz, Complex.ofReal_zero]) hr.1
    filter_upwards [hclose, eventually_cmatch hF (fun x hx => hN x hx x0 hx0) hr,
      nhdsWithin_le_nhds hatt, self_mem_nhdsWithin] with x hxa ⟨_, _, h3⟩ ⟨γ, hγ, hγa⟩ hxZ
    have hγF : γ ∈ cRoots F x := by
      rw [mem_cRoots hF]
      have hdvd : specC x G ∣ specC x F := Polynomial.map_dvd _ (Polynomial.map_dvd _ hGF)
      exact eval_eq_zero_of_dvd_of_eval_eq_zero hdvd
        ((mem_roots (hG.specC_ne_zero x)).1 hγ)
    have hξF : ((ξ j x : ℝ) : ℂ) ∈ cRoots F x := by
      rw [ofReal_mem_cRoots hF, hξ x hxZ]
      exact Finset.orderEmbOfFin_mem _ _ _
    have heq := h3 _ ha _ hγF _ hξF hγa (by rwa [norm_ofReal_sub])
    have hγroot := (mem_roots (hG.specC_ne_zero x)).1 hγ
    rw [heq, IsRoot.def, specC_eval_ofReal, Complex.ofReal_eq_zero] at hγroot
    exact hγroot

end Langlands.Topology.SemialgebraicTriangulation.Cylindrical
