# Lifting homomorphisms to simply connected derived covers

`derivedCoverLift` proves `DerivedCoverLiftStatement`: given simply connected
derived covers \(C_H\xrightarrow{\pi_H}D_H\xrightarrow{d_H}H\) and
\(C_G\xrightarrow{\pi_G}D_G\xrightarrow{d_G}G\) and a homomorphism
\(\varphi:H\to G\), there is \(\ell:C_H\to C_G\) with
\(\ell\,\pi_G\,d_G=\pi_H\,d_H\,\varphi\). The characteristic-zero hypothesis of
the statement is not used.

The argument is the one of Milne, *Algebraic Groups* (2017), Proposition 18.8
and Remark 19.30:

1. The derived subgroup is functorial: `IsDerivedSubgroup.map` gives
   \(\varphi^{\rm der}:D_H\to D_G\) with \(\varphi^{\rm der}d_G=d_H\varphi\)
   (`IsDerivedSubgroup.map_comp`). Put \(f=\pi_H\varphi^{\rm der}:C_H\to D_G\).
2. \(\pi_G\) is a central isogeny, \(C_H\) is simply connected, \(C_G\) is
   semisimple, hence connected reductive, and \(D_G\) is affine, hence
   separated. `SimplyConnectedHomLift.liftHom` lifts \(f\) through \(\pi_G\) to
   \(\ell:C_H\to C_G\) with \(\ell\,\pi_G=f\)
   (`SimplyConnectedHomLift.liftHom_comp`).
3. Then \(\ell\,\pi_G\,d_G=\pi_H\,\varphi^{\rm der}d_G=\pi_H\,d_H\,\varphi\).
