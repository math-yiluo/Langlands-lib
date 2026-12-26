import Langlands.TraceFormula.Local.ConstantTerm.Iwasawa
import Langlands.Endoscopy.TwistedSpace
import Langlands.Endoscopy.SimultaneousTransfer.Centralizer
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar

/-! # The normalized constant term on a twisted Levi space -/

noncomputable section

namespace Langlands.TraceFormula.Local.ConstantTerm

open MeasureTheory Topology Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer
open scoped NNReal ENNReal
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w z

/-- A twisted Levi chart: an Iwasawa chart `G = i(M) U K` together with a twisted space `Y` under
`M` embedded in a twisted space `X` under `G` compatibly with both actions, such that the
adjoint action of every point of `Y` preserves `U`, and such that `(y, u) ↦ j(y) u` is a closed
embedding of `Y × U` onto the parabolic space `P̃ = j(Y) U`. -/
structure LeviChart {G : Type u} [Group G] [TopologicalSpace G] {X : Type v} [TopologicalSpace X]
    {M : Type w} [Group M] [TopologicalSpace M] {Y : Type z} [TopologicalSpace Y]
    (B : TwistedSpace G X) (C : TwistedSpace M Y) extends IwasawaChart G M where
  ambient : B.IsTopological
  leviTopological : C.IsTopological
  j : Y → X
  left : ∀ m y, j (C.left m y) = B.left (i m) (j y)
  right : ∀ y m, j (C.right y m) = B.right (j y) (i m)
  product : IsClosedEmbedding (fun q : Y × U => B.right (j q.1) q.2.val)
  stable : ∀ y, ∀ g : G, B.ad (j y) g ∈ U ↔ g ∈ U

namespace IwasawaChart

variable {G : Type u} [Group G] [TopologicalSpace G] {M : Type w} [Group M] [TopologicalSpace M]
  (I : IwasawaChart G M)

instance borelSpaceRadical [MeasurableSpace G] [BorelSpace G] : BorelSpace I.U :=
  inferInstanceAs (BorelSpace (I.U : Set G))

instance borelSpaceCompact [MeasurableSpace G] [BorelSpace G] : BorelSpace I.K :=
  inferInstanceAs (BorelSpace (I.K : Set G))

instance secondCountableRadical [SecondCountableTopology G] : SecondCountableTopology I.U :=
  inferInstanceAs (SecondCountableTopology (I.U : Set G))

instance secondCountableCompact [SecondCountableTopology G] : SecondCountableTopology I.K :=
  inferInstanceAs (SecondCountableTopology (I.K : Set G))

end IwasawaChart

namespace LeviChart

variable {G : Type u} [Group G] [TopologicalSpace G] {X : Type v} [TopologicalSpace X]
  {M : Type w} [Group M] [TopologicalSpace M] {Y : Type z} [TopologicalSpace Y]
  {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : LeviChart B C)

/-- The adjoint action `u ↦ j(y) u j(y)⁻¹` of a point of the Levi space on `U`. -/
def adU [IsTopologicalGroup G] (y : Y) : P.U ≃ₜ* P.U where
  toFun u := ⟨B.ad (P.j y) u.val, (P.stable y u.val).2 u.2⟩
  invFun u := ⟨(B.ad (P.j y)).symm u.val, (P.stable y _).1 (by simp)⟩
  left_inv u := Subtype.ext (by simp)
  right_inv u := Subtype.ext (by simp)
  map_mul' u v := Subtype.ext (by simp)
  continuous_toFun :=
    ((B.continuousAd P.ambient (P.j y)).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((B.continuousAd P.ambient (P.j y)).symm.continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem adU_apply [IsTopologicalGroup G] (y : Y) (u : P.U) :
    (P.adU y u : G) = B.ad (P.j y) u.val := rfl

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]
  [MeasurableSpace M]

/-- The modulus `δ_P(y)`: the factor by which `u ↦ j(y) u j(y)⁻¹` multiplies Haar measures on
`U`, in the sense of `MeasureTheory.mulEquivHaarChar`. -/
def modulus (y : Y) : ℝ≥0 := mulEquivHaarChar (P.adU y)

/-- The normalized constant term
`f_{M,ω}(y) = δ_P(y)^{1/2} ∫_{U × K} ω(k) f(k⁻¹ j(y) u k) du dk`, for the measure on `U × K`
deduced from the Haar measures `dg` and `dm` by the Iwasawa integration formula. -/
def constantTerm (dg : Measure G) (dm : Measure M) (ω : G →* ℂˣ) (f : X → ℂ) (y : Y) : ℂ :=
  (NNReal.sqrt (P.modulus y) : ℂ) * ∫ z : P.U × P.K,
    (ω z.2.val : ℂ) * f (B.conj z.2.val (B.right (P.j y) z.1.val)) ∂P.radicalMeasure dg dm

/-- The unipotent coordinate of `u⁻¹ j(y) u = j(y) · commutator y u`. -/
def commutator (y : Y) (u : P.U) : P.U := (P.adU y).symm u⁻¹ * u

/-- The map `u ↦ commutator (m⁻¹ p m) u` multiplies Haar measures on `U` by `a > 0`, for every
`m ∈ M`. For a point `p` of the Levi space that is regular in the ambient twisted space, this is
the Jacobian of `u ↦ γ⁻¹ u⁻¹ γ u` on `U`. -/
def Jacobian (p : Y) (a : ℝ≥0) : Prop :=
  0 < a ∧ ∀ m : M, ∀ du : Measure P.U, du.IsHaarMeasure →
    du.map (P.commutator (C.conj m p)) = (a : ℝ≥0∞)⁻¹ • du

end LeviChart

/-- For a continuous compactly supported function `f` on `X` and a continuous character `ω` of
`G`, the integral defining the constant term converges absolutely at every point of `Y`, and the
constant term is continuous and compactly supported on `Y`. -/
def ConstantTermCompactStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {X : Type v} [TopologicalSpace X] [T2Space X]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {Y : Type z} [TopologicalSpace Y] [T2Space Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : LeviChart B C)
    (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M) [dm.IsHaarMeasure]
    (ω : G →* ℂˣ), Continuous ω → ∀ f : X → ℂ, Continuous f → HasCompactSupport f →
    (∀ y, Integrable (fun z : P.U × P.K =>
        (ω z.2.val : ℂ) * f (B.conj z.2.val (B.right (P.j y) z.1.val)))
      (P.radicalMeasure dg dm)) ∧
    Continuous (P.constantTerm dg dm ω f) ∧ HasCompactSupport (P.constantTerm dg dm ω f)

/-- Change of Haar measures: multiplying the Haar measures on `G` and `M` by `a` and `b`
multiplies the constant term by `a / b`. -/
def ConstantTermMesStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {X : Type v} [TopologicalSpace X]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {Y : Type z} [TopologicalSpace Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : LeviChart B C)
    (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M) [dm.IsHaarMeasure]
    (ω : G →* ℂˣ) (f : X → ℂ) (a b : ℝ≥0), a ≠ 0 → b ≠ 0 →
    P.constantTerm (a • dg) (b • dm) ω f = ((a / b : ℝ≥0) : ℂ) • P.constantTerm dg dm ω f

/-- The regular orbital identity. Let `A ≅ H` be matched subgroups centralizing `p` and `j(p)`
with matched Haar measures. Let `a` be the Jacobian of the commutator map at `p` and assume
`d_G = d_M δ_P(p)^{1/2} a`. Take a continuous character `ω` trivial on `U` and a continuous
compactly supported `f`. If the ambient `weightedOrbit` is integrable for the chosen quotient
measure `r.ν` on `H\G`, then `d_M · I^M(p, ω ∘ i, f_{M,ω}) = d_G · I^G(j(p), ω, f)`.
Both orbital integrals are zero by definition when `ω` is nontrivial on `H`. -/
def ConstantTermOrbitalStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {X : Type v} [TopologicalSpace X] [T2Space X]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {Y : Type z} [TopologicalSpace Y] [T2Space Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : LeviChart B C)
    (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M) [dm.IsHaarMeasure]
    (p : Y) (A : Subgroup M) (H : Subgroup G) (l : OrbitMeasure dm A) (r : OrbitMeasure dg H)
    (e : A ≃ₜ* H), (∀ a : A, (e a).val = P.i a.val) → MeasurePreserving e l.dh r.dh →
    ∀ (hl : A ≤ C.centralizer p) (hr : H ≤ B.centralizer (P.j p)) (a : ℝ≥0) (dG dM : ℂ),
    P.Jacobian p a → dG = dM * (NNReal.sqrt (P.modulus p) : ℂ) * (a : ℂ) →
    ∀ (ω : G →* ℂˣ), Continuous ω → P.U ≤ ω.ker →
    ∀ f : X → ℂ, Continuous f → HasCompactSupport f →
      Integrable (weightedOrbit B (P.j p) hr ω f) r.ν →
      dM * orbital C p hl l (ω.comp P.i.toMonoidHom) (P.constantTerm dg dm ω f) =
        dG * orbital B (P.j p) hr r ω f

/-- The modular factor: the modulus `δ_P` is a continuous function on `Y`, invariant under
conjugation by `M`. -/
def ModulusStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {X : Type v} [TopologicalSpace X]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [MeasurableSpace M]
    {Y : Type z} [TopologicalSpace Y] [LocallyCompactSpace Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : LeviChart B C),
    Continuous (fun y => (P.modulus y : ℝ)) ∧ ∀ m y, P.modulus (C.conj m y) = P.modulus y

/-- The character factor: for `k₀ ∈ K`, replacing `f` by `x ↦ ω(k₀) f(k₀⁻¹ x k₀)` does not change
the constant term. -/
def ConstantTermConjugationStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {X : Type v} [TopologicalSpace X]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {Y : Type z} [TopologicalSpace Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : LeviChart B C)
    (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M) [dm.IsHaarMeasure]
    (ω : G →* ℂˣ) (f : X → ℂ) (k₀ : G), k₀ ∈ P.K →
    P.constantTerm dg dm ω (fun x => (ω k₀ : ℂ) * f (B.conj k₀ x)) = P.constantTerm dg dm ω f

/-- Comparison of two charts at a point, the pointwise form of the independence of `K` and of the
parabolic. Two twisted Levi charts `P` and `Q` with the same Levi space (the same `i` and `j`) but
possibly different `U` and `K` give constant terms with the same orbital integral at a point `p`
where both carry the data of the orbital identity, provided the normalizing factors
`δ_P(p)^{1/2} a` and `δ_Q(p)^{1/2} b` agree and the common ambient `weightedOrbit` is
integrable for the chosen quotient measure `r.ν` on `H\G`. -/
def ConstantTermIndependenceStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {X : Type v} [TopologicalSpace X] [T2Space X]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {Y : Type z} [TopologicalSpace Y] [T2Space Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} (P Q : LeviChart B C),
    P.i = Q.i → P.j = Q.j →
    ∀ (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M) [dm.IsHaarMeasure]
      (p : Y) (A : Subgroup M) (H : Subgroup G) (l : OrbitMeasure dm A) (r : OrbitMeasure dg H)
      (e : A ≃ₜ* H), (∀ a : A, (e a).val = P.i a.val) → MeasurePreserving e l.dh r.dh →
    ∀ (hl : A ≤ C.centralizer p) (hr : H ≤ B.centralizer (P.j p)) (a b : ℝ≥0),
    P.Jacobian p a → Q.Jacobian p b →
    NNReal.sqrt (P.modulus p) * a = NNReal.sqrt (Q.modulus p) * b →
    ∀ (ω : G →* ℂˣ), Continuous ω → P.U ≤ ω.ker → Q.U ≤ ω.ker →
    ∀ f : X → ℂ, Continuous f → HasCompactSupport f →
      Integrable (weightedOrbit B (P.j p) hr ω f) r.ν →
      orbital C p hl l (ω.comp P.i.toMonoidHom) (P.constantTerm dg dm ω f) =
        orbital C p hl l (ω.comp P.i.toMonoidHom) (Q.constantTerm dg dm ω f)

/-- The properties of the normalized constant term stated in this module, together. -/
def ConstantTermStatement : Prop :=
  ConstantTermCompactStatement.{u, v, w, z} ∧ ConstantTermMesStatement.{u, v, w, z} ∧
    ConstantTermOrbitalStatement.{u, v, w, z} ∧ ModulusStatement.{u, v, w, z} ∧
    ConstantTermConjugationStatement.{u, v, w, z} ∧ ConstantTermIndependenceStatement.{u, v, w, z}

end Langlands.TraceFormula.Local.ConstantTerm
