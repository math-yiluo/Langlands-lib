import Langlands.TraceFormula.Ordinary.OutsideScaledRoots

/-! # Satake coefficients on the set of distinct scaled restrictions -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Filter Classical Langlands.GMFamily
open scoped CategoryTheory.MonObj Topology
open Langlands.Global Langlands.Stabilization.Global

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.Satake
open OutsideSplitting OutsideEstimate Chamber

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {U : HeckeSpectrum F G} {V W : Finset (FinitePlace F)} {p : U.Family V}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a L : Submodule ℝ E} {R P S T : Finset E} {k : E → ℝ}
  {D : ↥(P.image (scaledRoot a k)) → Weight U}

/-- A chamber test uses the weight at the scaled restriction and the root coordinate. -/
def pullWeights (hk : ∀ β, 0 < k β) (D : ↥(P.image (scaledRoot a k)) → Weight U)
    (β : P) : Weight U :=
  let d := D ⟨_, Finset.mem_image_of_mem (scaledRoot a k) β.property⟩
  { d with scale := d.scale * k β.val, nonzero := mul_ne_zero d.nonzero (hk β.val).ne' }

theorem Products.pull {f : a → PartialL} (hf : Products D p f)
    (hk : ∀ β, 0 < k β) (hS : S ⊆ P) :
    Products (onSubset (pullWeights hk D) hS) p (Chamber.pull hk f) := by
  intro β
  have h := hf ⟨_, Finset.mem_image_of_mem (scaledRoot a k) (hS β.property)⟩
  rw [hasL_iff] at h ⊢
  exact ⟨congrArg (· * k β.val) h.1, h.2⟩

theorem FiniteOrder.pull (hp : FiniteOrder D p) (hk : ∀ β, 0 < k β) (hS : S ⊆ P) :
    FiniteOrder (onSubset (pullWeights hk D) hS) p := by
  obtain ⟨f, hf, ho⟩ := hp
  exact ⟨_, hf.pull hk hS, fun β hb => ho _ (Finset.mem_image_of_mem (scaledRoot a k) (hS hb))⟩

/-- Choose one root per weight and assign the zero space to the other indices. -/
def distinctWeights (hk : ∀ β, 0 < k β) (D : ↥(P.image (scaledRoot a k)) → Weight U) :
    P → Weight U :=
  supported (pullWeights hk D) (exists_representatives a k P).choose

theorem FiniteOrder.distinct (hp : FiniteOrder D p) (hk : ∀ β, 0 < k β) :
    FiniteOrder (distinctWeights hk D) p :=
  (hp.pull hk (exists_representatives a k P).choose_spec.1).supported

/-- The coefficient indexed by distinct weight vectors in the reference chamber. -/
def distinct (R : Finset E) (hk : ∀ β, 0 < k β) (D : ↥(P.image (scaledRoot a k)) → Weight U)
    (p : U.Family V) (hp : FiniteOrder D p) : Coefficients a :=
  r R a (distinctWeights hk D) p (hp.distinct hk)

variable [MeasurableSpace E] [BorelSpace E]

theorem r_representatives (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hk : ∀ β, 0 < k β) (hp : FiniteOrder D p) (hL : L ∈ leviSpaces R a)
    (hS : S ⊆ P) (hT : T ⊆ P) (hi : Set.InjOn (scaledRoot a k) S)
    (hj : Set.InjOn (scaledRoot a k) T) (he : S.image (scaledRoot a k) = T.image (scaledRoot a k)) :
    r R a (supported (pullWeights hk D) S) p (hp.pull hk hS).supported L =
      r R a (supported (pullWeights hk D) T) p (hp.pull hk hT).supported L := by
  let f := Chamber.pull hk hp.choose
  have hPR : P ⊆ R := fun _ h => (chamber_root hP h).1
  have hle := ((mem_leviSpaces_iff hR ha L).mp hL).1
  have hd (β : E) (_ : β ∈ R) : IsOpen (f β).domain ∧ Dense (f β).domain :=
    ⟨(f β).open_domain, (f β).dense_domain⟩
  have hsum (x : E) (Λ : StrongDual ℝ a) :
      cM (subsystem R L) a (halfShift a (S ∩ subsystem R L) f (fun β => (f β).reflect) x) Λ =
      cM (subsystem R L) a (halfShift a (T ∩ subsystem R L) f (fun β => (f β).reflect) x) Λ := by
    refine Finset.sum_congr rfl fun Q hQ => congrArg (· * _) ?_
    exact halfShift_image hk hle (hS.trans hPR) (hT.trans hPR) hi hj he hQ hp.choose x Λ
  have hreg : Set.EqOn (r R a _ p (hp.pull hk hS).supported L)
      (r R a _ p (hp.pull hk hT).supported L) (regularSet R a (fun β => (f β).domain) L) := by
    intro x hx
    have ht (B : Finset E) (hb : B ⊆ P) := supported_limit hR ha hP (hp.pull hk hb) hL
      (hp.choose_spec.1.pull hk hb) (x := x) (fun β hβ hv =>
        hx β (hPR (hb hβ)) (chamber_root hP (hb hβ)).2 hv)
    have hs := ht S hS
    simp only [f] at hsum
    simp only [hsum] at hs
    exact tendsto_nhds_unique hs (ht T hT)
  exact funext fun x => hreg.closure (estimate hR ha hP (hp.pull hk hS).supported hL).1.continuous
    (estimate hR ha hP (hp.pull hk hT).supported hL).1.continuous (dense_regularSet hd a L x)

theorem distinct_eq (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hk : ∀ β, 0 < k β) (hp : FiniteOrder D p) (hL : L ∈ leviSpaces R a)
    (hS : S ⊆ P) (hi : Set.InjOn (scaledRoot a k) S)
    (he : S.image (scaledRoot a k) = P.image (scaledRoot a k)) :
    distinct R hk D p hp L = r R a (supported (pullWeights hk D) S) p (hp.pull hk hS).supported L := by
  obtain ⟨hs, hj, ht⟩ := (exists_representatives a k P).choose_spec
  exact r_representatives hR ha hP hk hp hL hs hS hj hi (ht.trans he.symm)

theorem distinct_limit (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hk : ∀ β, 0 < k β) (hp : FiniteOrder D p) (hL : L ∈ leviSpaces R a)
    (hS : S ⊆ P) (hi : Set.InjOn (scaledRoot a k) S)
    (he : S.image (scaledRoot a k) = P.image (scaledRoot a k))
    {f : a → PartialL} (hf : Products D p f) {x : ↥(a ⊓ Lᗮ)}
    (hx : ∀ β ∈ S, (restrictedRoot a β : E) ∈ Lᗮ →
      coord a x β ∈ (Chamber.pull hk f β).domain) :
    Tendsto (fun u : a => cM (subsystem R L) a (halfShift a (S ∩ subsystem R L)
      (Chamber.pull hk f) (fun β => (Chamber.pull hk f β).reflect) x) (innerSL ℝ u))
      (approach (subsystem R L) a) (𝓝 (distinct R hk D p hp L x)) := by
  rw [distinct_eq hR ha hP hk hp hL hS hi he]
  exact supported_limit hR ha hP (hp.pull hk hS) hL (hf.pull hk hS) hx

theorem distinct_estimate (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hk : ∀ β, 0 < k β) (hp : FiniteOrder D p) (hL : L ∈ leviSpaces R a) :
    AnalyticEstimate (distinct R hk D p hp L) := estimate hR ha hP (hp.distinct hk) hL

theorem distinct_change (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hk : ∀ β, 0 < k β) (hp : FiniteOrder D p) (hL : L ∈ leviSpaces R a) (h : V ⊆ W) :
    distinct R hk D p hp L = combine R a (distinct R hk D (p.restrict h) (hp.restrict h))
      (finiteCoefficient (W \ V) (blocks (distinctWeights hk D) p) R a P) L :=
  change hR ha hP (hp.distinct hk) hL h

end Langlands.TraceFormula.Ordinary.OutsideRatios.Satake
