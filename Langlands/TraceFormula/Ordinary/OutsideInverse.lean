import Langlands.TraceFormula.Ordinary.OutsideStar

/-! # Reflection of the adjoint products of a Satake family -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Filter Classical Langlands.GMFamily
open scoped CategoryTheory.MonObj Topology ComplexConjugate
open Langlands.Global Langlands.Stabilization.Global Langlands.LocalFactor
open Langlands.Stabilization.Local.WeightedCharacters

namespace Langlands.TraceFormula.Ordinary.OutsideRatios
open OutsideSplitting OutsideEstimate

namespace PartialL

theorem FiniteOrder.reflect {f : PartialL} (hf : f.FiniteOrder) : f.reflect.FiniteOrder := by
  obtain ⟨P, Q, hP, hQ, ⟨c, hc⟩, he⟩ := hf
  refine finiteOrder_of_germ hP.reflect hQ.reflect ⟨conj c, by simpa using hc⟩ (fun z => ?_)
  have ht : Tendsto (conj : ℂ → ℂ) (𝓝[≠] z) (𝓝[≠] (conj z)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact tendsto_nhdsWithin_of_tendsto_nhds (Complex.continuous_conj.tendsto z)
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact fun heq => hw ((starRingEnd ℂ).injective heq)
  filter_upwards [ht.eventually (f.mero (conj z) trivial).eventually_analyticAt] with w hw
  exact (congrArg (starRingEnd ℂ) (he _ hw)).trans (map_mul _ _ _)

end PartialL

namespace Satake

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {U : HeckeSpectrum F G} {V T : Finset (FinitePlace F)} {p : U.Family V}

/-- The inverse character has the opposite imaginary twist. -/
def Weight.inverse (D : Weight U) : Weight U where
  test v hv := Adjoint.inverseTest (D.test v hv)
  scale := -D.scale
  nonzero := neg_ne_zero.mpr D.nonzero

/-- The inverse conjugate transpose fixes each Satake class, witnessed on a lift. -/
def Unitary (p : U.Family V) : Prop :=
  ∀ v : FinitePlace F, ∀ hv : v ∉ V, ∃ x : FrobeniusLift (U.L v).toMatrixLGroup,
    Quotient.mk _ x = p.value v hv ∧ Adjoint.UnitaryClass (U.L v) x.val

theorem Unitary.restrict (hu : Unitary p) (h : V ⊆ T) : Unitary (p.restrict h) :=
  fun v hv => hu v (fun hv' => hv (h hv'))

section Products
variable {J : Type*} {P : Finset J} {D : P → Weight U} {f : J → PartialL}

/-- Compatibility is needed only at the included places. -/
def StarCompatible (D : P → Weight U) (p : U.Family V) : Prop :=
  ∀ β : P, ∀ v : FinitePlace F, ∀ hv : v ∉ V,
    Adjoint.StarCompatible ((D β).test v fun hb => hv (p.good hb))

theorem StarCompatible.restrict (hs : StarCompatible D p) (h : V ⊆ T) :
    StarCompatible D (p.restrict h) := fun β v hv => hs β v (fun hv' => hv (h hv'))

theorem StarCompatible.opposite (hs : StarCompatible D p) (hu : Unitary p)
    (β : P) (v : FinitePlace F) (hv : v ∉ V) :
    (block (D β) p v).Opposite (block (D β).inverse p v) := by
  refine ⟨rfl, rfl, fun z => ?_⟩
  obtain ⟨x, hx, h⟩ := hu v hv
  rw [block_poly _ _ hv, block_poly _ _ hv, ← hx]
  exact (hs β v hv).euler x.property.1 h z

theorem Products.inverse (hf : Products D p f) (hs : StarCompatible D p) (hu : Unitary p) :
    Products (fun β => (D β).inverse) p (fun α => (f α).reflect) := by
  intro β
  refine ⟨congrArg Neg.neg (hf β).1, ?_⟩
  exact HasEulerProduct.reflect (F := f β.val) (hf β).2 (hs.opposite hu β)

theorem FiniteOrder.inverse (hp : FiniteOrder D p) (hs : StarCompatible D p) (hu : Unitary p) :
    FiniteOrder (fun β => (D β).inverse) p := by
  obtain ⟨f, hf, hg⟩ := hp
  exact ⟨_, hf.inverse hs hu, fun β hβ => (hg β hβ).reflect⟩

/-- Every choice of signs gives a partial product of the twisted adjoint
operators using only the initial meromorphic continuations. -/
theorem Products.chamber_inverse (hf : Products D p f) (hs : StarCompatible D p)
    (hu : Unitary p) {S : Finset J} (hS : S ⊆ P) (Q : Finset J) (t : J → ℝ)
    (x : ∀ v : Outside V, FrobeniusLift (U.L v.val).toMatrixLGroup)
    (hx : ∀ v, Quotient.mk _ (x v) = p.value v.val v.property) :
    HasPartialL (fun v : Outside V => Ideal.absNorm v.val.asIdeal)
      (fun v => eulerPolynomial
        (twistedAction (weights Q D (fun β => (D β).inverse)) p hS t v (x v)))
      (Chamber.value S (Chamber.select Q f (fun β => (f β).reflect)) t) :=
  hf.chamber (hf.inverse hs hu) hS Q t x hx

end Products

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {a L : Submodule ℝ E} {R P : Finset E}
  {D : P → Weight U} {f : E → PartialL}

/-- Limit of the chamber ratios on the regular set of the original weights. -/
theorem chamber_limit_inverse (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hp : FiniteOrder D p) (hL : L ∈ leviSpaces R a) (hf : Products D p f)
    (hs : StarCompatible D p) (hu : Unitary p)
    {x : ↥(a ⊓ Lᗮ)} (hx : x ∈ regularSet R a (fun β => (f β).domain) L) :
    Tendsto (fun u : a => cM (subsystem R L) a
      (Chamber.halfShift a (P ∩ subsystem R L) f (fun β => (f β).reflect) x) (innerSL ℝ u))
      (approach (subsystem R L) a) (𝓝 (r R a D p hp L x)) := by
  refine chamber_limit hR ha hP hp hL hf (hf.inverse hs hu) (hs.opposite hu) (fun _ => rfl) ?_
  intro β hβ hn hv
  exact ⟨hx β hβ hn hv, (f β).mem_reflect_domain (hx β hβ hn hv)⟩

end Satake
end Langlands.TraceFormula.Ordinary.OutsideRatios
