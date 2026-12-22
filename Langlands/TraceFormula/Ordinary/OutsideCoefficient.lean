import Langlands.TraceFormula.Ordinary.OutsideSatake

/-! # The continued outside coefficient of a Satake family -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Filter Classical Langlands.GMFamily
open scoped CategoryTheory.MonObj Topology ComplexConjugate
open Langlands.Global Langlands.Stabilization.Global Langlands.Stabilization.Spectral

namespace Langlands.TraceFormula.Ordinary.OutsideRatios
open OutsideSplitting OutsideEstimate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a L : Submodule ℝ E} {R P : Finset E}

theorem partialCoefficient_self (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hP : P ∈ parabolics R a) (f : E → PartialL) : partialCoefficient R a P f a = 1 := by
  have he : P ∩ subsystem R a = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro β hβ
    obtain ⟨hp, hs⟩ := Finset.mem_inter.mp hβ
    exact (chamber_root hP hp).2 (Finset.mem_filter.mp hs).2
  have h := rootLimits_self (f := fun _ _ => 1) (g := fun _ _ => 1) (T := ∅) hR ha
    (by simp [Normalized])
  funext x
  simpa only [partialCoefficient, polynomial, he, rootLimits, derivativeSum,
    Finset.empty_inter, Finset.powerset_empty, Finset.sum_singleton, Finset.prod_empty,
    Pi.one_apply] using h

section Uniqueness
variable [MeasurableSpace E] [BorelSpace E]

/-- Only the ratios on joint regular points enter the continued coefficient.
In particular there is no dependence on the values chosen at singularities. -/
theorem partialCoefficient_eq (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hP : P ∈ parabolics R a) (hL : L ∈ leviSpaces R a) {f g : E → PartialL}
    (hf : ∀ β ∈ P, (f β).FiniteOrder) (hg : ∀ β ∈ P, (g β).FiniteOrder)
    (he : ∀ β ∈ P, ∀ t ∈ jointDomain f g β, (f β).ratio t = (g β).ratio t) :
    partialCoefficient R a P f L = partialCoefficient R a P g L := by
  have hd (β : E) (_ : β ∈ R) : IsOpen (jointDomain f g β) ∧ Dense (jointDomain f g β) :=
    ⟨(f β).open_domain.inter (g β).open_domain,
      (f β).dense_domain.inter_of_isOpen_left (g β).dense_domain (f β).open_domain⟩
  obtain ⟨af, ef⟩ := extends_partial hR ha hP hf L hL
  obtain ⟨ag, eg⟩ := extends_partial hR ha hP hg L hL
  have eq : Set.EqOn (partialCoefficient R a P f L) (partialCoefficient R a P g L)
      (regularSet R a (jointDomain f g) L) := by
    intro x hx
    rw [← ef (fun β hβ hn hu => (hx β hβ hn hu).1), ← eg (fun β hβ hn hu => (hx β hβ hn hu).2)]
    exact raw_congr hP ((mem_leviSpaces_iff hR ha L).mp hL).1 (fun β hβ => (hd β hβ).1)
      (fun β hβ t ht => ⟨he β hβ t ht, congrArg (starRingEnd ℂ) (he β hβ t ht)⟩) hx
  exact funext fun x => eq.closure af.1.continuous ag.1.continuous (dense_regularSet hd a L x)

end Uniqueness

namespace Satake

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {U : HeckeSpectrum F G} {V T : Finset (FinitePlace F)}

section Products
variable {J : Type*} {S : Finset J} {D : S → Weight U} {p : U.Family V}

/-- Data required only for the roots in the reference chamber. -/
def Products (D : S → Weight U) (p : U.Family V) (f : J → PartialL) : Prop :=
  ∀ β : S, HasL (D β) p (f β.val)

/-- Existence of meromorphic products of finite order for the positive roots. -/
def FiniteOrder (D : S → Weight U) (p : U.Family V) : Prop :=
  ∃ f : J → PartialL, Products D p f ∧ ∀ β ∈ S, (f β).FiniteOrder

/-- The unit polynomial off `S` fills unused coordinates of a root family. -/
def blocks (D : S → Weight U) (p : U.Family V) (v : FinitePlace F) (β : J) : EulerBlock :=
  if h : β ∈ S then block (D ⟨β, h⟩) p v else
    ⟨Ideal.absNorm v.asIdeal, by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v,
      1, one_ne_zero, 1, Polynomial.eval_one⟩

theorem blocks_of_mem (v : FinitePlace F) {β : J} (hβ : β ∈ S) :
    blocks D p v β = block (D ⟨β, hβ⟩) p v := dite_eq_left hβ

variable {f g : J → PartialL}

theorem Products.product (hf : Products D p f) {β : J} (hβ : β ∈ S) :
    HasEulerProduct (V : Set (FinitePlace F))ᶜ (fun v => blocks D p v β) (f β).value :=
  (hf ⟨β, hβ⟩).2.congr_blocks fun v _ => (blocks_of_mem v hβ).symm

theorem Products.ratio_eq (hf : Products D p f) (hg : Products D p g) :
    ∀ β ∈ S, ∀ t ∈ jointDomain f g β, (f β).ratio t = (g β).ratio t := by
  intro β hβ _ ht
  exact (hf.product hβ).ratio_eq (hg.product hβ)
    ((hf ⟨β, hβ⟩).1.trans (hg ⟨β, hβ⟩).1.symm) ht

theorem Products.growth (hf : Products D p f) (hg : Products D p g)
    (h : ∀ β ∈ S, (f β).FiniteOrder) : ∀ β ∈ S, (g β).FiniteOrder := by
  intro β hβ
  exact (h β hβ).congr ((hf.product hβ).germ (hg.product hβ) (f β).mero (g β).mero)

theorem FiniteOrder.restrict (hp : FiniteOrder D p) (h : V ⊆ T) : FiniteOrder D (p.restrict h) := by
  obtain ⟨f, hf, hg⟩ := hp
  refine ⟨fun β => (f β).deplete (T \ V) (fun v => blocks D p v β), ?_, fun β hβ =>
    ((f β).finiteOrder_deplete_iff _ _).mpr (hg β hβ)⟩
  intro β
  have he : (fun v => blocks D p v β.val) = block (D β) p :=
    funext fun v => blocks_of_mem v β.property
  dsimp only
  rw [he]
  exact (hf β).restrict h

end Products

variable {D : P → Weight U} {p : U.Family V} {q : U.Family T}

/-- The coefficient for the outside Satake family, on every Levi quotient. -/
def r (R : Finset E) (a : Submodule ℝ E) (D : P → Weight U) (p : U.Family V)
    (hp : FiniteOrder D p) : Coefficients a := partialCoefficient R a P hp.choose

theorem r_self (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hp : FiniteOrder D p) : r R a D p hp a = 1 := partialCoefficient_self hR ha hP _

variable [MeasurableSpace E] [BorelSpace E]

theorem estimate (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hp : FiniteOrder D p) (hL : L ∈ leviSpaces R a) : AnalyticEstimate (r R a D p hp L) :=
  (extends_partial hR ha hP hp.choose_spec.2 L hL).1

theorem r_eq (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hp : FiniteOrder D p) (hL : L ∈ leviSpaces R a) {f : E → PartialL} (hf : Products D p f) :
    r R a D p hp L = partialCoefficient R a P f L :=
  partialCoefficient_eq hR ha hP hL hp.choose_spec.2
    (hp.choose_spec.1.growth hf hp.choose_spec.2) (hp.choose_spec.1.ratio_eq hf)

/-- The two directions may be given by independent partial products. -/
theorem limit (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hp : FiniteOrder D p) (hL : L ∈ leviSpaces R a) {f g : E → PartialL}
    (hf : Products D p f) {D' : P → Weight U} (hg : Products D' p g)
    (ho : ∀ β : P, ∀ v ∉ V, (block (D β) p v).Opposite (block (D' β) p v))
    (hk : ∀ β : P, (D' β).scale = -(D β).scale)
    {x : ↥(a ⊓ Lᗮ)} (hx : x ∈ regularSet R a (jointDomain f g) L) :
    Tendsto (fun u : a => cM (subsystem R L) a
      (family a (P ∩ subsystem R L) (pairedRatios f g) x) (innerSL ℝ u))
      (approach (subsystem R L) a) (𝓝 (r R a D p hp L x)) := by
  have h : PairedProducts (V : Set (FinitePlace F))ᶜ (blocks D p) (blocks D' p) P f g := by
    intro β hβ
    refine ⟨hf.product hβ, hg.product hβ, fun v hv => ?_, ?_⟩
    · rw [blocks_of_mem v hβ, blocks_of_mem v hβ]
      exact ho _ v hv
    · exact (hg ⟨β, hβ⟩).1.trans ((hk _).trans (congrArg Neg.neg (hf ⟨β, hβ⟩).1.symm))
  rw [r_eq hR ha hP hp hL hf]
  exact h.limit hR ha hP (hp.choose_spec.1.growth hf hp.choose_spec.2) hL hx

theorem change (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hp : FiniteOrder D p) (hL : L ∈ leviSpaces R a) (h : V ⊆ T) :
    r R a D p hp L = combine R a (r R a D (p.restrict h) (hp.restrict h))
      (finiteCoefficient (T \ V) (blocks D p) R a P) L := by
  have hf := hp.choose_spec.1
  have hg := (hp.restrict h).choose_spec.1
  refine change_of_initial_growth (A := (V : Set (FinitePlace F))ᶜ) (T \ V) (blocks D p)
    hp.choose (hp.restrict h).choose hR ha hP (fun _ hv => (Finset.mem_sdiff.mp hv).2)
    ?_ ?_ (fun _ hβ => hf.product hβ) ?_ hp.choose_spec.2 hL
  · intro β hβ v _
    rw [blocks_of_mem v hβ]
    exact (hf ⟨β, hβ⟩).1.symm
  · exact fun β hβ => (hf ⟨β, hβ⟩).1.trans (hg ⟨β, hβ⟩).1.symm
  · intro β hβ
    exact ((hg ⟨β, hβ⟩).of_restriction h).congr_blocks fun v _ => (blocks_of_mem v hβ).symm

variable [IsAffine G.X.left] {K : AdelicLevels F G} {c : K.Character V} {d : K.Character T}

/-- Single-place equality of the two realized Hecke labels gives the
splitting formula on every Levi. -/
theorem change_of_localValue (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hp : FiniteOrder D p) (hL : L ∈ leviSpaces R a) (h : V ⊆ T)
    (hc : AdelicLevels.Realizes c p) (hd : AdelicLevels.Realizes d q)
    (he : ∀ v ∉ T, ∀ x, AdelicLevels.localValue c v x = AdelicLevels.localValue d v x) :
    ∃ hq : FiniteOrder D q, r R a D p hp L = combine R a (r R a D q hq)
      (finiteCoefficient (T \ V) (blocks D p) R a P) L := by
  rw [← family_eq_of_localValue hc hd h he]
  exact ⟨hp.restrict h, change hR ha hP hp hL h⟩

end Satake
end Langlands.TraceFormula.Ordinary.OutsideRatios
