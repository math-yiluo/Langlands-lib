import Langlands.TraceFormula.L2Factorization.HeckeClauses
import Langlands.TraceFormula.L2Factorization.TraceInduction
import Langlands.TraceFormula.RestrictedTensor.TailProjection

/-!
# The vectors of an irreducible summand fixed by a compact tail

For a finite set `S` of finite places, `tailFixed U S` is the closed subspace of `L²([G])` of
the vectors fixed by the compact tail `RestrictedTensor.compactTail U S` (the adelic points with
trivial archimedean component, trivial components at `S` and components in `U v` at the finite
places `v ∉ S`), and `placeFixed U p` is the closed subspace of the vectors fixed by `U p` at
the finite place `p`; both are instances of `RestrictedTensor.fixedSubspace`. For an
irreducible summand `P`, the subspace `E_S = P ⊓ tailFixed U S` is invariant under `G(F_∞)` and
under `G(F_p)`, `p ∈ S`. If the double coset operators at the places outside `S` act on the
`U p`-fixed vectors of `P` by scalars, then every closed subspace of `E_S` invariant under these
groups is `0` or `E_S` (`spherical_irreducible`, via the double coset computation
`inner_ofPlace_eq_zero_of_doubleCoset`); in particular `E_S` is topologically irreducible under
them when it is nonzero.
-/

noncomputable section

set_option linter.deprecated false

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory IsDedekindDomain
open scoped CategoryTheory.MonObj ComplexConjugate
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.IsotypicTrace Langlands.HarmonicAnalysis

namespace Langlands.TraceFormula.L2Factorization

variable (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  (U : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))

/-- The vectors of `L²([G])` fixed by the compact tail `compactTail U S`. -/
abbrev tailFixed (S : Finset (Langlands.Global.FinitePlace F)) :
    Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) :=
  RestrictedTensor.fixedSubspace ((Rb F G hG).comp (RestrictedTensor.compactTail U S).subtype)

/-- The vectors of `L²([G])` fixed by `U p` at the finite place `p`. -/
abbrev placeFixed (p : Langlands.Global.FinitePlace F) :
    Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) :=
  RestrictedTensor.fixedSubspace (((Rb F G hG).comp (ofPlace F G (.inr p))).comp
    (U p).toSubgroup.subtype)

variable {F G hG U} in
theorem mem_tailFixed {S : Finset (Langlands.Global.FinitePlace F)}
    {x : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)} :
    x ∈ tailFixed F G hG U S ↔ ∀ k ∈ RestrictedTensor.compactTail U S, Rb F G hG k x = x :=
  ⟨fun h k hk => h ⟨k, hk⟩, fun h k => h k k.2⟩

variable {F G hG U} in
theorem mem_placeFixed {p : Langlands.Global.FinitePlace F}
    {x : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)} :
    x ∈ placeFixed F G hG U p ↔ ∀ u ∈ U p, Rb F G hG (ofPlace F G (.inr p) u) x = x :=
  ⟨fun h u hu => h ⟨u, hu⟩, fun h u => h u u.2⟩

/-- `tailFixed U S` is invariant under `G(F_∞)`. -/
theorem tailFixed_invariant_inf (S : Finset (Langlands.Global.FinitePlace F))
    (g : InfiniteAdelicGroupPoints F G) :
    ∀ x ∈ tailFixed F G hG U S, αinf F G hG g x ∈ tailFixed F G hG U S := by
  intro x hx
  refine mem_tailFixed.mpr fun k hk => ?_
  have hc := RestrictedTensor.commute_ofInfinite_of_mem_compactTail U g hk
  change Rb F G hG k (Rb F G hG (ofInfinite F G g) x) = Rb F G hG (ofInfinite F G g) x
  rw [← ContinuousLinearMap.mul_apply, ← map_mul, ← hc.eq, map_mul, ContinuousLinearMap.mul_apply,
    mem_tailFixed.mp hx k hk]

/-- `tailFixed U S` is invariant under `G(F_p)` for `p ∈ S`. -/
theorem tailFixed_invariant_place (S : Finset (Langlands.Global.FinitePlace F))
    {p : Langlands.Global.FinitePlace F} (hp : p ∈ S) (y : PlaceGroupPoints F G (.inr p)) :
    ∀ x ∈ tailFixed F G hG U S, αq F G hG p y x ∈ tailFixed F G hG U S := by
  intro x hx
  refine mem_tailFixed.mpr fun k hk => ?_
  have hc := (RestrictedTensor.commute_ofPlace_of_mem_compactTail U hp y hk).eq
  change Rb F G hG k (Rb F G hG (ofPlace F G (.inr p) y) x) = Rb F G hG (ofPlace F G (.inr p) y) x
  rw [← ContinuousLinearMap.mul_apply, ← map_mul, ← hc, map_mul, ContinuousLinearMap.mul_apply,
    mem_tailFixed.mp hx k hk]

/-- The orthogonal projection onto `tailFixed U S` maps every closed `G(𝔸_F)`-invariant
subspace `P` into itself. -/
theorem starProjection_tailFixed_mem (S : Finset (Langlands.Global.FinitePlace F))
    (P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) [CompleteSpace P]
    (hPinv : ∀ g, ∀ x ∈ P, Rb F G hG g x ∈ P) :
    ∀ w ∈ P, (tailFixed F G hG U S).starProjection w ∈ P := by
  intro w hw
  have hPP : ∀ x ∈ tailFixed F G hG U S, P.starProjection x ∈ tailFixed F G hG U S := by
    intro x hx
    refine mem_tailFixed.mpr fun k hk => ?_
    rw [← starProjection_commute (Rb F G hG) (inner_Rb F G hG) P k (hPinv k) (hPinv k⁻¹) x,
      mem_tailFixed.mp hx k hk]
  have hcomm := Langlands.Analysis.commute_starProjection_of_invariant (tailFixed F G hG U S)
    P.starProjection hPP (by rw [(isSelfAdjoint_starProjection P).star_eq]; exact hPP)
  have h1 : (tailFixed F G hG U S).starProjection w =
      P.starProjection ((tailFixed F G hG U S).starProjection w) := by
    have := congrArg (fun T => T w) hcomm
    simp only [ContinuousLinearMap.mul_apply] at this
    rw [Submodule.starProjection_eq_self_iff.mpr hw] at this
    exact this.symm
  rw [h1]
  exact P.starProjection_apply_mem _

/-- **The double coset computation.** If `z` and `q` are fixed by `compactTail U S`, `p ∉ S`,
`z ⊥ q`, and the double coset operator of `U p y₀ U p` maps `q` to a multiple of `q`, then `z` is
orthogonal to `αq p y₀ q`. -/
theorem inner_ofPlace_eq_zero_of_doubleCoset (S : Finset (Langlands.Global.FinitePlace F))
    {p : Langlands.Global.FinitePlace F} (hp : p ∉ S)
    (hUc : IsCompact (U p : Set (PlaceGroupPoints F G (.inr p))))
    (ν : Measure (PlaceGroupPoints F G (.inr p))) [ν.IsHaarMeasure]
    (z q : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))
    (hz : z ∈ tailFixed F G hG U S) (hq : q ∈ tailFixed F G hG U S)
    (hzq : inner ℂ z q = 0) (y₀ : PlaceGroupPoints F G (.inr p)) (c : ℂ)
    (hc : ∫ y, (Hecke.HeckeAlgebra.Corner.doubleCoset (U p) hUc ν y₀) y • αq F G hG p y q ∂ν =
      c • q) :
    inner ℂ z (αq F G hG p y₀ q) = 0 := by
  classical
  set D := Hecke.TestFunction.doubleCosetSet (U p) y₀ with hD
  set φ : PlaceGroupPoints F G (.inr p) → ℂ := fun y => inner ℂ z (αq F G hG p y q) with hφ
  have hαinv : ∀ g x y, inner ℂ (αq F G hG p g⁻¹ x) y = inner ℂ x (αq F G hG p g y) :=
    fun g x y => by
      rw [RestrictedTensor.inner_act_left (τ := αq F G hG p) (fun k x => norm_Rb F G hG _ x),
        inv_inv]
  have hfixU : ∀ u ∈ U p, ∀ x ∈ tailFixed F G hG U S, αq F G hG p u x = x := fun u hu x hx =>
    mem_tailFixed.mp hx _ (RestrictedTensor.ofPlace_mem_compactTail U hp hu)
  have hconst : ∀ y ∈ D, φ y = φ y₀ := by
    intro y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := (Hecke.TestFunction.mem_doubleCosetSet (U p) y₀ y).mp hy
    change inner ℂ z (αq F G hG p (a * y₀ * b) q) = inner ℂ z (αq F G hG p y₀ q)
    rw [map_mul, map_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
      hfixU b hb q hq, ← hαinv,
      hfixU a⁻¹ ((U p).inv_mem ha) z hz]
  set f := Hecke.HeckeAlgebra.toTestFunction ν (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra ν (U p) hUc
    (Hecke.HeckeAlgebra.Corner.doubleCoset (U p) hUc ν y₀)) with hf
  have hint := testFunction_orbit_integrable (αq F G hG p) ν (continuous_αq F G hG p) f q
  have hc' : ∫ y, f y • αq F G hG p y q ∂ν = c • q := hc
  have h1 : ∫ y, inner ℂ z (f y • αq F G hG p y q) ∂ν = 0 := by
    rw [integral_inner hint, hc', inner_smul_right, hzq, mul_zero]
  simp_rw [inner_smul_right] at h1
  have hfun : (fun y => f y * inner ℂ z (αq F G hG p y q)) =
      D.indicator (fun _ => (ν.real (U p : Set _) : ℂ)⁻¹ * φ y₀) := by
    funext y
    change (Hecke.HeckeAlgebra.Corner.doubleCoset (U p) hUc ν y₀) y * φ y = _
    rw [Hecke.HeckeAlgebra.Corner.doubleCoset_apply]
    by_cases hy : y ∈ D
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, hconst y hy, mul_one]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero, zero_mul]
  rw [hfun, integral_indicator (Hecke.TestFunction.isOpen_doubleCosetSet (U p) y₀).measurableSet,
    setIntegral_const] at h1
  have hy₀D : y₀ ∈ D := (Hecke.TestFunction.mem_doubleCosetSet (U p) y₀ y₀).mpr
    ⟨1, (U p).one_mem, 1, (U p).one_mem, by group⟩
  have hDpos : 0 < ν.real D := ENNReal.toReal_pos
    ((Hecke.TestFunction.isOpen_doubleCosetSet (U p) y₀).measure_pos ν ⟨y₀, hy₀D⟩).ne'
    (Hecke.TestFunction.isCompact_doubleCosetSet (U p) hUc y₀).measure_lt_top.ne
  have hUpos : 0 < ν.real (U p : Set (PlaceGroupPoints F G (.inr p))) := ENNReal.toReal_pos
    ((U p).isOpen.measure_pos ν ⟨1, (U p).one_mem⟩).ne' hUc.measure_lt_top.ne
  rw [Complex.real_smul] at h1
  have h2 : (ν.real (U p : Set _) : ℂ)⁻¹ * φ y₀ = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exfalso
      exact hDpos.ne' (by exact_mod_cast h)
    · exact h
  rcases mul_eq_zero.mp h2 with h | h
  · exfalso
    exact hUpos.ne' (by exact_mod_cast inv_eq_zero.mp h)
  · exact h

section Irreducible

set_option maxHeartbeats 1000000 in
open Classical in
/-- **The vectors of an irreducible summand fixed by a compact tail.** If the double coset
operators at the places outside `S` act on the `U p`-fixed vectors of `P` by scalars, then every
closed subspace of `E_S = P ⊓ tailFixed U S` invariant under `G(F_∞)` and under `G(F_p)`,
`p ∈ S` (listed by `l`), is `0` or `E_S`. -/
theorem spherical_irreducible
    (P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G))) [CompleteSpace P]
    (hP : Langlands.Analysis.IsIrreducibleSubrepresentation
      (RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG) P)
    (hUc : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
    (hii : ∀ g : AdelicGroupPoints F G,
      ∀ᶠ v : Langlands.Global.FinitePlace F in Filter.cofinite, atPlace F G (.inr v) g ∈ U v)
    (μp : ∀ v : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v)))
    [∀ v, (μp v).IsHaarMeasure] (S : Finset (Langlands.Global.FinitePlace F))
    (hHecke : ∀ p ∉ S, ∀ y₀ : PlaceGroupPoints F G (.inr p), ∃ c : ℂ,
      ∀ x ∈ P, (∀ u ∈ U p, αq F G hG p u x = x) →
        ∫ y, (Hecke.HeckeAlgebra.Corner.doubleCoset (U p) (hUc p) (μp p) y₀) y •
          αq F G hG p y x ∂(μp p) = c • x)
    (l : List (Langlands.Global.FinitePlace F)) (hl : ∀ q, q ∈ l ↔ q ∈ S) :
    IrredUnder (P ⊓ tailFixed F G hG U S)
      (gens (fun q => αq F G hG q) (αinf F G hG) l) := by
  intro Q hQES hQc hQinv
  set FS := tailFixed F G hG U S with hFS
  set ES := P ⊓ FS with hES
  have : CompleteSpace Q := hQc.completeSpace_coe
  have hQP : Q ≤ P := hQES.trans inf_le_left
  have hQFS : Q ≤ FS := hQES.trans inf_le_right
  have hQinf : ∀ g, ∀ x ∈ Q, αinf F G hG g x ∈ Q := fun g x hx =>
    hQinv _ (Or.inl ⟨g, rfl⟩) x hx
  have hQS : ∀ p ∈ S, ∀ y, ∀ x ∈ Q, αq F G hG p y x ∈ Q := fun p hp y x hx =>
    hQinv _ (Or.inr ⟨p, (hl p).mpr hp, y, rfl⟩) x hx
  have hPinv : ∀ g, ∀ x ∈ P, Rb F G hG g x ∈ P := hP.2.2.1
  have hRinv : ∀ g x y, inner ℂ (Rb F G hG g⁻¹ x) y = inner ℂ x (Rb F G hG g y) :=
    fun g x y => by rw [RestrictedTensor.inner_act_left (norm_Rb F G hG), inv_inv]
  let Z : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) := ES ⊓ Qᗮ
  let Good : Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G) → Prop :=
    fun w => ∀ z ∈ Z, inner ℂ z w = 0
  -- membership in `Q` from orthogonality to `Z`
  have hmemQ : ∀ x ∈ ES, Good x → x ∈ Q := by
    intro x hx hgood
    set r := x - Q.starProjection x with hr
    have hrZ : r ∈ Z := ⟨ES.sub_mem hx (hQES (Q.starProjection_apply_mem x)),
      Q.sub_starProjection_mem_orthogonal x⟩
    have h1 : inner ℂ r x = 0 := hgood r hrZ
    have h2 : inner ℂ r (Q.starProjection x) = 0 :=
      inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hrZ.2 _ (Q.starProjection_apply_mem x))
    have h3 : inner ℂ r r = 0 := by
      rw [hr, inner_sub_right, ← hr, h1, h2, sub_zero]
    have h4 : r = 0 := inner_self_eq_zero.mp h3
    rw [hr, sub_eq_zero] at h4
    rw [h4]
    exact Q.starProjection_apply_mem x
  -- `Good` is preserved by elements preserving `FS` and `Q`
  have hgoodTrans : ∀ g : AdelicGroupPoints F G,
      (∀ x ∈ FS, Rb F G hG g⁻¹ x ∈ FS) → (∀ x ∈ Q, Rb F G hG g x ∈ Q) →
      ∀ w, Good w → Good (Rb F G hG g w) := by
    intro g h2 h3 w hw z hz
    rw [← hRinv]
    apply hw
    refine ⟨⟨hPinv _ _ hz.1.1, h2 _ hz.1.2⟩, ?_⟩
    change Rb F G hG g⁻¹ z ∈ Qᗮ
    rw [Submodule.mem_orthogonal]
    intro u hu
    have := hRinv g⁻¹ u z
    rw [inv_inv] at this
    rw [← this]
    exact (Submodule.mem_orthogonal _ _).mp hz.2 _ (h3 u hu)
  have hgoodInf : ∀ g w, Good w → Good (αinf F G hG g w) := by
    intro g w hw
    refine hgoodTrans (ofInfinite F G g) (fun x hx => ?_) (hQinf g) w hw
    rw [← map_inv]
    exact tailFixed_invariant_inf F G hG U S g⁻¹ x hx
  have hgoodS : ∀ p ∈ S, ∀ y w, Good w → Good (αq F G hG p y w) := by
    intro p hp y w hw
    refine hgoodTrans (ofPlace F G (.inr p) y) (fun x hx => ?_) (hQS p hp y) w hw
    rw [← map_inv]
    exact tailFixed_invariant_place F G hG U S hp y⁻¹ x hx
  -- the one-place lemma
  have honePlace : ∀ p ∉ S, ∀ q ∈ Q, ∀ y₀, Good (αq F G hG p y₀ q) := by
    intro p hp q hq y₀ z hz
    obtain ⟨c, hc⟩ := hHecke p hp y₀
    have hqfix : ∀ u ∈ U p, αq F G hG p u q = q := fun u hu =>
      mem_tailFixed.mp (hQFS hq) _ (RestrictedTensor.ofPlace_mem_compactTail U hp hu)
    have hzq : inner ℂ z q = 0 :=
      inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hz.2 q hq)
    exact inner_ofPlace_eq_zero_of_doubleCoset F G hG U S hp (hUc p) (μp p) z q
      hz.1.2 (hQFS hq) hzq y₀ c (hc q (hQP hq) hqfix)
  -- the projection onto `FS` preserves `P`
  have heSP : ∀ w ∈ P, FS.starProjection w ∈ P := starProjection_tailFixed_mem F G hG U S P hPinv
  -- the decomposition step at a place outside `S`
  have hstep : ∀ p ∉ S, ∀ w ∈ P, (∀ u ∈ U p, αq F G hG p u w = w) → Good w →
      ∀ y, Good (αq F G hG p y w) := by
    intro p hp w hwP hwfix hwgood y z hz
    let w' := FS.starProjection w
    have hw' : w' = FS.starProjection w := rfl
    have hw'Q : w' ∈ Q := by
      refine hmemQ w' ⟨heSP w hwP, FS.starProjection_apply_mem w⟩ fun z hz => ?_
      rw [hw', ← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr hz.1.2]
      exact hwgood z hz
    let u := w - w'
    have hu : u = w - w' := rfl
    have hsplit : w = w' + u := by rw [hu]; abel
    rw [hsplit, map_add, inner_add_right, honePlace p hp w' hw'Q y z hz, zero_add]
    -- the remaining term
    let Fp := placeFixed F G hG U p
    have hawayle : ∀ k ∈ RestrictedTensor.compactTail U (insert p S),
        k ∈ RestrictedTensor.compactTail U S := fun k hk =>
      RestrictedTensor.compactTail_anti U (Finset.subset_insert p S) hk
    have hRcomm : ∀ k ∈ RestrictedTensor.compactTail U (insert p S), ∀ y' x,
        Rb F G hG k (Rb F G hG (ofPlace F G (.inr p) y') x) =
          Rb F G hG (ofPlace F G (.inr p) y') (Rb F G hG k x) := by
      intro k hk y' x
      rw [← ContinuousLinearMap.mul_apply, ← map_mul,
        ← (RestrictedTensor.commute_ofPlace_of_mem_compactTail U (Finset.mem_insert_self p S) y'
          hk).eq, map_mul, ContinuousLinearMap.mul_apply]
    let v := αq F G hG p y⁻¹ z
    have hv : v = αq F G hG p y⁻¹ z := rfl
    have hvfix : v ∈ tailFixed F G hG U (insert p S) := by
      refine mem_tailFixed.mpr fun k hk => ?_
      change Rb F G hG k (Rb F G hG (ofPlace F G (.inr p) y⁻¹) z) = _
      rw [hRcomm k hk, mem_tailFixed.mp hz.1.2 k (hawayle k hk)]
      rfl
    have hFpinv : ∀ k ∈ RestrictedTensor.compactTail U (insert p S), ∀ x ∈ Fp,
        Rb F G hG k x ∈ Fp := by
      intro k hk x hx
      refine mem_placeFixed.mpr fun u' hu' => ?_
      rw [← hRcomm k hk u' x, mem_placeFixed.mp hx u' hu']
    have hep : Fp.starProjection v ∈ FS := by
      refine (RestrictedTensor.fixedSubspace_compactTail_eq_inf (π := Rb F G hG) U hp).ge
        ⟨Fp.starProjection_apply_mem v, mem_tailFixed.mpr fun k hk => ?_⟩
      rw [← starProjection_commute (Rb F G hG) (inner_Rb F G hG) Fp k (hFpinv k hk)
        (hFpinv k⁻¹ ((RestrictedTensor.compactTail U (insert p S)).inv_mem hk)) v,
        mem_tailFixed.mp hvfix k hk]
    have huFp : u ∈ Fp := by
      refine Fp.sub_mem (mem_placeFixed.mpr hwfix) (mem_placeFixed.mpr fun u' hu' => ?_)
      exact mem_tailFixed.mp (FS.starProjection_apply_mem w) _
        (RestrictedTensor.ofPlace_mem_compactTail U hp hu')
    have huperp : u ∈ FSᗮ := FS.sub_starProjection_mem_orthogonal w
    have h1 : inner ℂ z (αq F G hG p y u) = inner ℂ v u := by
      rw [hv]
      have := hRinv (ofPlace F G (.inr p) y) z u
      rw [← map_inv] at this
      exact this.symm
    rw [h1, ← Submodule.starProjection_eq_self_iff.mpr huFp,
      ← Submodule.inner_starProjection_left_eq_right]
    exact (Submodule.mem_orthogonal _ _).mp huperp _ hep
  -- induction over the finite set of bad places
  have hind : ∀ T : Finset (Langlands.Global.FinitePlace F), ∀ a : AdelicGroupPoints F G,
      infinite F G a = 1 → (∀ v ∉ T, atPlace F G (.inr v) a ∈ U v ∧
        (v ∈ S → atPlace F G (.inr v) a = 1)) → ∀ q ∈ Q, Good (Rb F G hG a q) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro a ha1 ha2 q hq z hz
      have hak : a ∈ RestrictedTensor.compactTail U S :=
        (RestrictedTensor.mem_compactTail U).mpr ⟨ha1,
          fun v hv => (ha2 v (Finset.notMem_empty v)).2 hv,
          fun v _ => (ha2 v (Finset.notMem_empty v)).1⟩
      rw [mem_tailFixed.mp (hQFS hq) a hak]
      exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hz.2 q hq)
    | insert p T hpT ih =>
      intro a ha1 ha2 q hq
      let a' := (ofPlace F G (.inr p) (atPlace F G (.inr p) a))⁻¹ * a
      have ha' : a' = (ofPlace F G (.inr p) (atPlace F G (.inr p) a))⁻¹ * a := rfl
      have ha'1 : infinite F G a' = 1 := by
        rw [ha', map_mul, map_inv, RestrictedTensor.infinite_of_finitePlace, inv_one, one_mul, ha1]
      have ha'p : atPlace F G (.inr p) a' = 1 := by
        rw [ha', map_mul, map_inv, atPlace_ofPlace_same, inv_mul_cancel]
      have ha'v : ∀ v ≠ p, atPlace F G (.inr v) a' = atPlace F G (.inr v) a := by
        intro v hvp
        rw [ha', map_mul, map_inv, atPlace_ofPlace_of_ne F G _ _ (fun e => hvp (Sum.inr_injective e)),
          inv_one, one_mul]
      have ha'2 : ∀ v ∉ T, atPlace F G (.inr v) a' ∈ U v ∧ (v ∈ S → atPlace F G (.inr v) a' = 1) := by
        intro v hvT
        by_cases hvp : v = p
        · subst hvp
          rw [ha'p]
          exact ⟨(U v).one_mem, fun _ => rfl⟩
        · rw [ha'v v hvp]
          exact ha2 v (fun h => (Finset.mem_insert.mp h).elim hvp hvT)
      have hgood' := ih a' ha'1 ha'2 q hq
      have hadec : a = ofPlace F G (.inr p) (atPlace F G (.inr p) a) * a' := by
        rw [ha']; group
      rw [hadec, map_mul, ContinuousLinearMap.mul_apply]
      by_cases hpS : p ∈ S
      · exact hgoodS p hpS _ _ hgood'
      · refine hstep p hpS _ (hPinv _ _ (hQP hq)) (fun u hu => ?_) hgood' _
        have hcomm : ofPlace F G (.inr p) u * a' = a' * ofPlace F G (.inr p) u :=
          IsotypicTrace.ofPlace_mul_comm F G p u ((IsotypicTrace.mem_awaySubgroup F G p).mpr ha'p)
        change Rb F G hG (ofPlace F G (.inr p) u) (Rb F G hG a' q) = _
        rw [← ContinuousLinearMap.mul_apply, ← map_mul, hcomm, map_mul,
          ContinuousLinearMap.mul_apply,
          mem_tailFixed.mp (hQFS hq) _ (RestrictedTensor.ofPlace_mem_compactTail U hpS hu)]
  -- every translate of `Q` is good
  have hall : ∀ a : AdelicGroupPoints F G, ∀ q ∈ Q, Good (Rb F G hG a q) := by
    intro a q hq
    let a'' := (ofInfinite F G (infinite F G a))⁻¹ * a
    have ha'' : a'' = (ofInfinite F G (infinite F G a))⁻¹ * a := rfl
    have hfin := (Filter.eventually_cofinite.mp (hii a))
    let T := S ∪ hfin.toFinset
    have h1 : infinite F G a'' = 1 := by
      rw [ha'', map_mul, map_inv, infinite_ofInfinite, inv_mul_cancel]
    have h2 : ∀ v ∉ T, atPlace F G (.inr v) a'' ∈ U v ∧
        (v ∈ S → atPlace F G (.inr v) a'' = 1) := by
      intro v hvT
      have hv' : atPlace F G (.inr v) a'' = atPlace F G (.inr v) a := by
        rw [ha'', map_mul, map_inv, RestrictedTensor.finitePlace_of_infinite, inv_one, one_mul]
      rw [hv']
      refine ⟨?_, fun hvS => (hvT (Finset.mem_union_left _ hvS)).elim⟩
      by_contra hbad
      exact hvT (Finset.mem_union_right _ (hfin.mem_toFinset.mpr hbad))
    have hdec : a = ofInfinite F G (infinite F G a) * a'' := by rw [ha'']; group
    rw [hdec, map_mul, ContinuousLinearMap.mul_apply]
    exact hgoodInf _ _ (hind T a'' h1 h2 q hq)
  -- conclusion
  let gensQ : Set (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) :=
    {w | ∃ a, ∃ q ∈ Q, w = Rb F G hG a q}
  let Qt := (Submodule.span ℂ gensQ).topologicalClosure
  have hQtP : Qt ≤ P := by
    refine Submodule.topologicalClosure_minimal _ ?_ hP.1
    rw [Submodule.span_le]
    rintro _ ⟨a, q, hq, rfl⟩
    exact hPinv a q (hQP hq)
  have hQtinv : ∀ g, ∀ x ∈ Qt,
      RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG g x ∈ Qt := by
    intro g
    refine mapsTo_closure_span (Rb F G hG g) gensQ ?_
    rintro _ ⟨a, q, hq, rfl⟩
    refine ⟨g * a, q, hq, ?_⟩
    rw [map_mul, ContinuousLinearMap.mul_apply]
  rcases hP.2.2.2 Qt hQtP (Submodule.isClosed_topologicalClosure _) hQtinv with h | h
  · left
    rw [eq_bot_iff]
    intro q hq
    have : q ∈ Qt := Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨1, q, hq, by rw [map_one, ContinuousLinearMap.one_apply]⟩)
    rw [h] at this
    exact this
  · right
    apply le_antisymm hQES
    intro x hx
    refine hmemQ x hx fun z hz => ?_
    have hz0 : z = 0 := by
      refine eq_zero_of_mem_closure_span (s := gensQ) ?_ ?_
      · rw [show (Submodule.span ℂ gensQ).topologicalClosure = Qt from rfl, h]
        exact hz.1.1
      · rintro _ ⟨a, q, hq, rfl⟩
        exact hall a q hq z hz
    rw [hz0, inner_zero_left]

end Irreducible

end Langlands.TraceFormula.L2Factorization
