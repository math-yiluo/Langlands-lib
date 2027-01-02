import Langlands.Stabilization.TwistedElliptic.CentralCocenterIndices
import Langlands.Stabilization.TwistedElliptic.CentralOrderTools
import Langlands.Stabilization.TwistedElliptic.TorusTamagawaIndexProof

/-! # The central index formula via the exact sequence of cocenters -/

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme CentralSequence CocenterIntegration

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 4000

/-- Reduction of the central torus formula to the torus case when the
derived group of the quotient is simply connected. -/
theorem cocenterTamagawaIndex : CocenterTamagawaIndexStatement.{u} := by
  intro F _ _ B H K k π hK h hsc hK' hB hH x y z hx hy hz ox oy oz
  obtain ⟨D,i,V,W,q,r,p,hD,hi,hi',hV,hW,hq,hr,e,hp⟩ := h.cocenters hK hB hH hsc
  have hV' := hV.isConnectedReductive_of_fieldSplitting
  have hW' := hW.isConnectedReductive_of_fieldSplitting
  obtain ⟨y',_,oy'⟩ := exists_order hV'
  obtain ⟨z',_,oz'⟩ := exists_order hW'
  have ey := order_eq hi hD hq hB hV hV' oy oy'
  have ez := order_eq hi' hD hr hH hW hW' oz oz'
  subst y' z'
  have hl := characterIndex_cocenter k hB hV hi hq
  have he := liftingIndex_of_injective h hp (q := q) rfl hK' hB hH hV' hW'
    (shaMap_injective hi hD hq hB hV)
  have hd := adelicIndex_cocenter hi hi' hD hB hH hV' hW' hq hr e
  rw [← hl, he, hd]
  exact torusTamagawaIndex _ _ hK hV hW hp hK' hV' hW' x y z hx hy hz ox oy' oz'

end Langlands.Stabilization.TwistedElliptic
