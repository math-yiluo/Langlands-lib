import Langlands.Stabilization.Vanishing.FactorProduct
import Langlands.Endoscopy.Global.FactorProduct

/-! # The canonical factor on a common central extension -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical
open Langlands.Stabilization.Geometric Langlands.Endoscopy.Global

namespace Langlands.Stabilization.Vanishing

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}
  {R : Realization d} {Z : GlobalCentralTorus S.G} {ζ : Z.Character}
  {T : TransferSetup R ζ}

/-- A single z-extension used for a family of auxiliary groups. -/
structure ZCover (S : Setting F) where
  upper : Setting F
  projection : GlobalCentralExtension upper.G S.G
  sc : ∀ j, IsIso (upper.G.component j).π

/-- The auxiliary target may be a further central extension of the
endoscopic group upstairs, with compatible projection to the original datum. -/
structure OnCover (C : ZCover S) (T : TransferSetup R ζ) where
  datum : C.upper.Datum
  group : Realization datum
  model : GlobalKGroup F
  refineTarget : GlobalCentralExtension T.aux.H model
  iso : (model.component (refineTarget.index T.aux.index)).G ≅ group.group.G
  forget : group.group.G ⟶ R.group.G
  triangle : refineTarget.map T.aux.index ≫ iso.hom ≫ forget = T.aux.projection T.aux.index

variable {C : ZCover S}

namespace OnCover

variable (U : OnCover C T)

def localMap (v : Place F) : (T.aux.localTarget v).G ⟶ U.group.localGroup v :=
  (T.aux.localIso v).inv ≫ (GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))).map
    (U.refineTarget.map T.aux.index ≫ U.iso.hom)

/-- Strongly regular matching pair upstairs. -/
structure Pair (v : Place F) where
  δ : rationalPoints (U.group.localGroup v)
  j : (C.upper.G.localGroup v).Index
  sourcePoint : (C.upper.localComponent v j).points
  image : U.group.IsImage v δ j sourcePoint

/-- The two projections of an upstairs pair. -/
def Above {v : Place F} (y : U.Pair v) (x : T.Pair v) : Prop :=
  y.δ = rationalPoints.map (U.localMap v) x.q.val.2.val ∧
    (⟨(C.projection.localExtension v).index y.j,
      rationalPoints.map ((C.projection.localExtension v).map y.j) y.sourcePoint⟩ :
      Σ j, (S.localComponent v j).points) = ⟨x.p.1, x.p.2.val⟩

/-- Local inputs upstairs, in the order I, II, III₂, and the relative III₁. -/
structure Pieces where
  terms : ∀ v, U.Pair v → Fin 3 → ℂˣ
  inv : ∀ v, U.Pair v → U.Pair v → ℂˣ

variable {U}

def Pieces.relative (L : U.Pieces) (v : Place F) (x y : U.Pair v) : ℂˣ :=
  (∏ k, L.terms v x k / L.terms v y k) * L.inv v x y

end OnCover

/-- LS §4.4 and the normalization inputs for a single datum. Only required
in the presence of matching pairs. -/
structure CanonicalData (C : ZCover S) (D : TransferData T) where
  up : OnCover C T
  pieces : up.Pieces
  lift : ∀ v, T.Pair v → up.Pair v
  above : ∀ v x, up.Above (lift v x) x
  unique : ∀ v x y, up.Above y x → y = lift v x
  law : T.ProductFormula
  descent : ∀ v x y, law.relative v x y = pieces.relative v (lift v x) (lift v y)
  base : T.BasePoint
  normalized : D.Normalization law base
  rational : ∀ k, (∏ᶠ v, pieces.terms v (lift v (base.atPlace v)) k) = 1
  absolute : Place F → ℂˣ
  compactI : Place F → ℂˣ
  compact : ∀ v ∉ S.ramified, law.canonical v (base.atPlace v) =
    compactI v * pieces.terms v (lift v (base.atPlace v)) 1 * absolute v *
      pieces.terms v (lift v (base.atPlace v)) 2
  finite : ∀ᶠ v in Filter.cofinite, compactI v = 1 ∧ absolute v = 1 ∧
    ∀ k, pieces.terms v (lift v (base.atPlace v)) k = 1

variable {D : TransferData T} {V : Finset (Place F)}

namespace CanonicalData

variable (A : CanonicalData C D)

def baseTerms (v : Place F) := A.pieces.terms v (A.lift v (A.base.atPlace v))

/-- The outside places at which at least one factor can contribute. -/
def Complete (V O : Finset (Place F)) : Prop :=
  Disjoint V O ∧ ∀ v ∉ V ∪ O, A.compactI v = 1 ∧ A.absolute v = 1 ∧ ∀ k, A.baseTerms v k = 1

def product (O : Finset (Place F)) (x : ∀ i : V, T.Pair i.val) : FactorProduct V O where
  base i := A.baseTerms i.val
  outside o := A.baseTerms o.val
  relative i := A.pieces.inv i.val (A.lift i.val (x i)) (A.lift i.val (A.base.atPlace i.val))
  absolute o := A.absolute o.val
  compactI o := A.compactI o.val
  d := A.law.pairing A.base

/-- Replacing the inherited embedding by a fixed Levi embedding alters
only the third numerator. -/
def numerator (x : ∀ i : V, T.Pair i.val) (a : V → ℂˣ) (i : V) (k : Fin 3) : ℂˣ :=
  (if k = 2 then a i else 1) * A.pieces.terms i.val (A.lift i.val (x i)) k

end CanonicalData

/-- Canonical factor restricted to the chosen Levi, in normalized orbital
coordinates and with the change of auxiliary embedding. -/
def modified (D : TransferData T) (x : ∀ i : V, T.Pair i.val) (a : V → ℂˣ) : ℂˣ :=
  ∏ i : V, a i * D.value i.val (x i)

/-- Conversion of canonical transfer to (9.5) and (9.6), with the
individual rational product formulas and freedom to enlarge the cutoff. -/
def CanonicalProductStatement {F : Type} [Field F] [NumberField F] {S : Setting F}
    {d : S.Datum} {R : Realization d} {Z : GlobalCentralTorus S.G} {ζ : Z.Character}
    {T : TransferSetup R ζ} {D : TransferData T} {C : ZCover S}
    (A : CanonicalData C D) (V : Finset (Place F)) (_hV : S.IsAdmissible V)
    (x : ∀ i : V, T.Pair i.val) : Prop :=
  (∀ E : Finset (Place F), ∃ O, A.Complete V O ∧ E ⊆ V ∪ O) ∧
  ∀ O, A.Complete V O → (A.product O x).Rational ∧
    ∀ a, modified D x a = (A.product O x).value (A.numerator x a)

end Langlands.Stabilization.Vanishing
