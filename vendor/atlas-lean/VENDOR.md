# Vendored files from facebookresearch/atlas-lean

- Upstream: https://github.com/facebookresearch/atlas-lean
- Commit: `0be3f06b649648a28a6336b08ddb3fc4f9d17dcd` (2026-12-07)
- License: Apache-2.0 with Meta's preamble; see `LICENSE` (copied verbatim). Files keep their
  original Meta copyright headers.
- Files: the full atlas-internal import closure of `Domains.Economics.{HiddenAction,
  ImplementableAction, MinimumAgencyPayment, BinaryContracts}`: 8 files, which depend only on
  Mathlib `v4.36.0`. `UPSTREAM_BLOBS.txt` lists the upstream git blob hash of each file;
  check with `git hash-object <file>`.
- **Do not edit these files.** Put project changes in `LinearContractTheory/`. To update, re-copy
  from a new pinned commit, recompute the import closure, and update this note.

Why vendored rather than a Lake git dependency: the atlas-lean repository is about 8.4 GB of git
data, which did not fit on the development disk.
