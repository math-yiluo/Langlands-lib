# Matching on the full adelic general linear groups

`fullOrbitalIntegral_matching` proves matching at a rational norm pair
for the full ambient Haar measures. Its inputs give a finite
`T ⊇ S` outside which the unit coset conditions hold and the localized
conjugating matrix is integral. It also takes the full centralizer
homeomorphism with its local formulas and the pushforward measure
relation `E_* M = s • M'`. The resulting identity multiplies the twisted
integral by `s κG` and the ordinary integral by `κW`, with `κW`, `κG`
the positive ambient Haar scalars.

`splitProductFunction_eq_of_factorization` rewrites both tests using
the factors at `T`, with the original factors at `S`, unit factors at
`T \ S`, and a single unit indicator on the complement. The local
centralizer measures at `T` are chosen on the twisted side and pushed
forward on the ordinary side. They give equal masses to compact identity
neighborhoods and their images. The resulting boxes also impose
centralizer integrality outside `T`. The local formula for `E` and
integrality of the conjugating matrix identify the preimage of the
ordinary box with the twisted box. Their full masses are thus in ratio
`s`. With local concordance at `S`, unit concordance at `T \ S`, and
the glued coset conditions on the complements, `splitOrbital_matching`
gives the claimed identity. This realizes the adelic product comparison
of Arthur–Clozel, I.4, and Henniart–Lemaire, II.6.2–II.6.6, with the
Haar scalars kept explicit. [Product comparison](SplitOrbitalMatching.md)
