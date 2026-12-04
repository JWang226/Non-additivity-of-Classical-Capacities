# Lean proof

Import `CapacityGap` for the deterministic and probabilistic theorems and the one-use code. The public theorem `Nonadditivity.DeterministicCatalogue.catalogue_letter` fixes both physical channels before quantifying over the two separate blocklengths. In the channel model, index zero means one channel use and index $n$ means $n+1$ uses. The regularization takes the supremum over all those indices. [Entry point](CapacityGap.lean) · [Theorem statement](verification/CatalogueChallenge.lean)

The proofs of the finite heterogeneous shortfall and the weighted row-query inequality explain how the same bound applies to an arbitrary entangled input over different good blocks. The one-shot theorem constructs a code for the physical Bell readout and bounds its error for each individual message. [Entropy shortfall](CapacityGap/CatalogueWideTrial.lean) · [Row-query estimate](CapacityGap/CatalogueWideRowQuery.lean) · [One-shot code](CapacityGap/CatalogueWideOneShot.lean)

Build with `lake build +CapacityGap` and run `lake env lean FinalCheck.lean` from this directory. [Dependency setup](../README.md#reproduce-the-checks) · [Manuscript correspondence](../PROOF-PATH.md) · [Comparator and nanoda](verification/README.md)
