# Portable Lean Docker Runner

**Status:** Complete

## START HERE

Portable all/module Docker commands are implemented, documented and validated.
Native ARM64 and emulated AMD64 check all67 declarations offline. Critic and
Monitor PASS. No proof/article edits. Proof development resumes separately in
the active Gap Dynamics foundations ticket.

## Goal

Anyone with Docker can check the pinned Lean project without a host Lean/elan
installation, temporary user paths, or host Mathlib/build caches.

## Strategy

Build an isolated Linux image from the committed toolchain/manifest. Obtain
official Lean4.19 archives for amd64/arm64. Fresh exact-revision Git clones
populate all manifest dependencies; do not invoke Lake update/checkout. Install
the matching public Mathlib cache, then expose all/module checks via Compose.
Exclude .lake from build context; mount proof sources read-only for iteration.

## Related Tickets

- [Lean pilot](../done/lean-math-articles-pilot-2026-12-07.md)
- [Gap Dynamics foundations](../active/lean-gap-dynamics-foundations-2026-12-07.md)
- [Article-first backlog](../active/lean-article-first-property-backlog-2026-12-08.md)

## Current State

Clean externally advanced checkout79b4646f on codex/lean-math-articles-pilot.
67 theorem declarations and existing backlog work preserved. Docker29.8.2
available through escalated socket access, native aarch64 Linux engine. Existing
Compose service is Stainless; add a separate Lean service without changing it.
Lean4.19/Mathlib4.19 manifest pinned. Container feature implemented after review:
profile isolation, official architecture-specific Lean archives, exact fresh
dependency clones, cache bootstrap, full/module runner and source-only context.
Shell/Python syntax and Compose service isolation green. Native arm64 image
build, selected module/imports, full67 Compose build, standalone offline full67,
expected invalid-proof rejection, bad-path/argument rejection and help all PASS.
Initial image64690f0417f9 built without host cache. Corrected AMD64 image
e0a834f051c1 passes selected1011/full1019 target builds offline under emulation,
checking all67 declarations. Shared Dockerfile now uses additive bsdtar PATH
selection. Corrected native image d8b527e32348 passes documented Compose
selected/full checks, standalone full offline, invalid-proof rejection,
five invalid-path/argument cases and help. README commands are portable; source
inventory and catalogue both contain67 theorems. Syntax, Compose configuration,
local documentation links, whitespace and original Stainless stanza checks PASS.
No source/proof/article changes; no registry publication.

## Assumptions, Alternatives and Risks

- Official Ubuntu26.04 Git2.53 supports fresh clone --revision (verified Ubuntu
  package listing); actual image version will be checked before cloning.
- Lean release assets must exist for both supported architectures; verify URLs.
- Dependency clones must match manifest HEAD/URL and remain source-clean.
- ProofWidgets needs its pinned release tag metadata for cache lookup.
- A prebuilt generic Lean image may float versions; direct official pinned
  archives avoid host elan and mutable toolchain defaults.
- Image builds require network/disk; runtime proof checks should work offline
  after the image and dependency cache are built.
- Selected-file checks must build imports, not rely on stale host oleans.

## Validation

Confirm current Lean baseline, Docker Compose configuration, native image build,
full container proof build, selected module with imports, and expected failure
for a deliberately invalid temporary proof supplied read-only. Confirm host
publication/proof files and original Compose service remain unchanged. Inspect
image context to exclude .lake, Git metadata, host toolchains and credentials.
Test amd64 too if supported by the engine; state architecture coverage honestly.

## What is Learned

The temporary ELAN_HOME instructions are machine-specific. The committed version
pins are portable, but the project needs a self-contained execution interface.
Normal Lake bootstrap calls checkout; fresh Git>=2.49 exact-SHA clones avoid it.
The user already authorized cleanup of downloaded dependency caches/generated
dependency build outputs, not repository sources.
The Docker image is independent of host toolchain/cache paths. Compose checks
read-only live sources; direct docker run checks the baked source snapshot.
The image build requires network, but full proof checking works offline after
build. Use bsdtar on both architectures to avoid GNU tar's unsupported openat2
path under the local AMD64 emulator; both official Lean and cache extraction
were checked with the additive PATH shim.

## Failed Paths

Default-sandbox Docker socket access denied; read-only escalation succeeds.
Do not retry default socket access expecting different permissions. Ordinary
Lake update preempted by no-checkout constraint; use reviewed fresh clones.
Initial implementation patch failed atomically on an unmatched ticket line;
no files changed. Read exact context, applied implementation separately, syntax
checks green. Retry patch context only after inspecting the actual text.
Native build attempt1 rejected modern Git help because its option spelling is
--[no-]revision rather than literal --revision. Corrected capability regex accepts
both supported forms; actual oldGit2.48 rejected/newGit2.56 accepted. Attempt2
native image/cache build passed. Do not retry the literal check without an
upstream help-format change.
AMD64 attempt1 failed on Ubuntu26 GNU tar nested extraction with ENOSYS.
Minimal nested-file/symlink archive reproduced the emulator limitation while
ordinary file/symlink creation succeeded. The same roundtrip with bsdtar3.8.5
passed. Added libarchive-tools and a new /usr/local/bin/tar symlink, preserving
GNU tar; AMD64 attempt2 passed official Lean and dependency extraction and both
offline proof checks. Do not retry GNU tar under this emulator unchanged.

## Open Concerns

No open portability gate. AMD64 was tested under emulation, not on a native
AMD64 host. Initial builds need internet and substantial disk space. The image
is locally built, not published. The broader article proof work remains open.

## Next Action

Commit the reviewed feature, normal-push the existing branch and refresh draft
PR67 progress/next steps under the user's earlier explicit authorization.

## Learning Log

| Date | Learning | Action |
|---|---|---|
| 2026-12-08 | User requests shareable Docker execution; engine available. | Research exact pinned bootstrap and native/full/module validation. |
| 2026-12-08 | Both official release URLs200, Git2.53 supports exact-SHA clones; baseline67 green. | Critic/Monitor PASS implementation; syntax/Compose isolation green, native build next. |
| 2026-12-08 | Native image attempt2 passes after Git-help spelling fix; selected/full/offline67, negative-proof/path and help gates all green. | Validate second supported architecture under separate tag, then document portable commands. |
| 2026-12-08 | AMD64 GNU tar ENOSYS reproduced; additive bsdtar correction passes AMD64 image attempt2 and selected/full67 offline. | Repeat native gates for shared Dockerfile change before final documentation. |
| 2026-12-08 | Corrected native build and selected/full/offline/negative gates pass; docs and67 catalogue reconciled, publications preserved. | Completed Docker scope; commit/push and refresh draftPR progress. |
