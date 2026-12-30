import Langlands.Stabilization.TwistedElliptic.InnerVolume
import Langlands.Stabilization.TwistedElliptic.SpecialPeriodicity

/-! # Translation of the special space and periods of the orbital integrals -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer QuotientIntegration Langlands.Analysis

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L}

namespace Enlargement.Inner

variable (Y : P.Inner D) (hD : P.Descent D)

/-- Right action of an adelic point of the enlarged inner form on the special space. -/
def translate (hD : P.Descent D) (g : AdelicGroupPoints F Y.B) (a : P.Space D) : P.Space D :=
  ⟨Induction.quotientRight _ (Y.wide (extend Y.B g)) a.val, by
    obtain ⟨x, hx⟩ := Quotient.exists_rep a.val
    rw [← hx]
    exact acts_mem_space hD.1 (a.property x hx) g⟩

theorem translate_val (g : AdelicGroupPoints F Y.B) {a : P.Space D} {x : WidePoints P.H}
    (hx : Quotient.mk _ x = a.val) :
    (Y.translate hD g a).val = Quotient.mk _ (Y.acts x g) := by
  unfold translate
  dsimp only
  rw [← hx]
  rfl

theorem translate_cancel (g : AdelicGroupPoints F Y.B) (a : P.Space D) :
    Y.translate hD g⁻¹ (Y.translate hD g a) = a := by
  obtain ⟨x, hx⟩ := Quotient.exists_rep a.val
  apply Subtype.ext
  rw [Y.translate_val hD _ (Y.translate_val hD _ hx).symm, acts_acts,
    mul_inv_cancel, acts_one, hx]

theorem translate_orbitSpace [IsAffine Y.B.X.left] (g : AdelicGroupPoints F Y.B)
    {x : WidePoints P.H} (hx : P.Admissible D x) :
    Y.translate hD g ∘ Y.orbitSpace hD.1 hx =
      Y.orbitSpace hD.1 hx ∘ rightTranslate (Y.stabilizer x) g := by
  funext b
  obtain ⟨k, rfl⟩ := Quotient.exists_rep b
  apply Subtype.ext
  change (Y.translate hD g (Y.orbitSpace hD.1 hx (Y.orbitMap x k))).val =
    Quotient.mk _ (Y.acts x (k * g))
  rw [Y.translate_val hD _ (Y.orbitSpace_orbitMap hD.1 hx k).symm, acts_acts]

variable {Y} {dx : P.Volume D}

include hD in
theorem Measures.continuous_translate (h : Y.Measures dx) (g : AdelicGroupPoints F Y.B) :
    @Continuous _ _ dx.topology dx.topology (Y.translate hD g) := by
  let := Y.reductive.isAffineHom
  let : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  rw [Y.topology_eq_of_measures hD.1 h]
  let := Y.orbitTopology hD.1
  apply continuous_def.mpr
  intro s hs
  apply (Y.isOpen_orbitTopology_iff hD.1 _).mpr
  intro x hx
  rw [← Set.preimage_comp, Y.translate_orbitSpace hD g hx]
  exact ((Y.isOpenEmbedding_orbitSpace hD.1 hx).continuous.comp
    (rightTranslate _ g).continuous).isOpen_preimage s hs

/-- A translation is a homeomorphism because its restrictions to the open orbits are. -/
def Measures.translateHomeomorph (hD : P.Descent D) (h : Y.Measures dx)
    (g : AdelicGroupPoints F Y.B) :
    @Homeomorph (P.Space D) (P.Space D) dx.topology dx.topology := by
  let := dx.topology
  exact {
    toFun := Y.translate hD g
    invFun := Y.translate hD g⁻¹
    left_inv := Y.translate_cancel hD g
    right_inv := fun a => by simpa only [inv_inv] using Y.translate_cancel hD g⁻¹ a
    continuous_toFun := h.continuous_translate hD g
    continuous_invFun := h.continuous_translate hD g⁻¹ }

/-- Invariance of the special volume follows orbit by orbit from the quotient measures. -/
theorem Measures.measurePreserving_translate (h : Y.Measures dx) (g : AdelicGroupPoints F Y.B) :
    letI := dx.topology
    letI := borel (P.Space D)
    MeasurePreserving (Y.translate hD g) dx.measure dx.measure := by
  let := dx.topology
  let := borel (P.Space D)
  have : BorelSpace (P.Space D) := ⟨rfl⟩
  let := Y.reductive.isAffineHom
  let : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  let : ∀ x : WidePoints P.H, MeasurableSpace (Y.Orbit x) := fun _ => borel _
  have : ∀ x : WidePoints P.H, BorelSpace (Y.Orbit x) := fun _ => ⟨rfl⟩
  have hmg := (h.continuous_translate hD g).measurable
  obtain ⟨⟨T, hT, hTa, hTc⟩, db, -, hm⟩ := h
  have : Countable T := hT.to_subtype
  have : Countable (Y.orbitSets hD.1 T hTa) := (Set.countable_range _).to_subtype
  have he : ∀ (x : WidePoints P.H) (hx : P.Admissible D x),
      IsOpenEmbedding (Y.orbitSpace hD.1 hx) := by
    intro x hx
    obtain ⟨_, _, e, _, _, he, hge, _, _⟩ := hm x hx
    rwa [Y.eq_orbitSpace hD.1 hx e hge] at he
  have hpart := Y.isOpenPartition_orbitSpace hD.1 (hT := hTa) hTc dx.topology he
  refine ⟨hmg, ?_⟩
  ext s hs
  rw [Measure.map_apply hmg hs, hpart.measure_eq_tsum dx.measure (hmg hs),
    hpart.measure_eq_tsum dx.measure hs]
  refine tsum_congr fun S => ?_
  let x := (Y.orbitRep hD.1 S).val
  have hx : P.Admissible D x := hTa _ (Y.orbitRep hD.1 S).property
  obtain ⟨m, dq, e, hinv, -, he', hge, hc, hdq⟩ := hm x hx
  rw [Y.eq_orbitSpace hD.1 hx e hge] at hdq
  have hq := (he x hx).continuous.measurable
  have hg := hc.right_invariant g
  rw [← hdq _ (hq (hmg hs)), ← hdq _ (hq hs), ← Set.preimage_comp,
    Y.translate_orbitSpace hD g hx, Set.preimage_comp]
  exact hg.measure_preimage (hq hs).nullMeasurableSet

end Enlargement.Inner

namespace Enlargement.Volume

variable (dx : P.Volume D) (f : Test G)

/-- Common kernel of the characters whose orbital integrals are nonzero. -/
def periods : Subgroup R.ClassH0 where
  carrier := {u | ∀ κ : R.K, dx.orbital κ f ≠ 0 → κ u = 1}
  mul_mem' := by
    intro x y hx hy κ hk
    rw [map_mul, hx κ hk, hy κ hk, one_mul]
  one_mem' κ _ := map_one κ
  inv_mem' := by
    intro x hx κ hk
    rw [map_inv, hx κ hk, inv_one]

theorem periodic_of_finiteIndex (h : (R.ambientToClasses.range ⊔ dx.periods f).FiniteIndex) :
    dx.Periodic f := by
  refine ⟨dx.periods f, h, fun κ u hu => ?_⟩
  by_cases hk : dx.orbital κ f = 0
  · rw [hk, mul_zero]
  rw [hu κ hk, Circle.coe_one, one_mul]

variable {dx f}

/-- A translation preserving the signed test value and multiplying the class by a
constant contributes that constant to the common kernel. -/
theorem mem_periods_of_translate (hD : P.Descent D) {Y : P.Inner D} (h : Y.Measures dx)
    (g : AdelicGroupPoints F Y.B) {z : R.ClassH0}
    (hc : ∀ a, P.classOf D (Y.translate hD g a) = z * P.classOf D a)
    (hs : ∀ a, P.sign D (Y.translate hD g a) = P.sign D a)
    (hf : ∀ a, f (P.endpoint D (Y.translate hD g a)) = f (P.endpoint D a)) :
    z ∈ dx.periods f := by
  let := dx.topology
  let := borel (P.Space D)
  have : BorelSpace (P.Space D) := ⟨rfl⟩
  intro κ hk
  have he : dx.orbital κ f = (κ z : ℂ) * dx.orbital κ f := by
    unfold orbital
    conv_lhs =>
      rw [← (h.measurePreserving_translate hD g).integral_comp
        (h.translateHomeomorph hD g).measurableEmbedding]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with a
    simp only [integrand, pairing, hs, hf, hc, map_mul, Circle.coe_mul]
    ring
  exact Subtype.ext (mul_right_cancel₀ hk (he.symm.trans (one_mul _).symm))

/-- An ambient factor in a class shift disappears after adjoining the ambient image. -/
theorem mem_sup_periods_of_translate (hD : P.Descent D) {Y : P.Inner D} (h : Y.Measures dx)
    (g : AdelicGroupPoints F Y.B) {z : R.ClassH0} (w : R.AmbientH0)
    (hc : ∀ a, P.classOf D (Y.translate hD g a) =
      z * R.ambientToClasses w * P.classOf D a)
    (hs : ∀ a, P.sign D (Y.translate hD g a) = P.sign D a)
    (hf : ∀ a, f (P.endpoint D (Y.translate hD g a)) = f (P.endpoint D a)) :
    z ∈ R.ambientToClasses.range ⊔ dx.periods f := by
  have hz := mem_periods_of_translate hD h g hc hs hf
  let U := R.ambientToClasses.range ⊔ dx.periods f
  have h₁ : z * R.ambientToClasses w ∈ U := (le_sup_right : dx.periods f ≤ U) hz
  have h₂ : R.ambientToClasses w ∈ U := (le_sup_left : R.ambientToClasses.range ≤ U) ⟨w, rfl⟩
  simpa only [mul_inv_cancel_right] using U.mul_mem h₁ (U.inv_mem h₂)

end Enlargement.Volume

end Langlands.Stabilization.TwistedElliptic
