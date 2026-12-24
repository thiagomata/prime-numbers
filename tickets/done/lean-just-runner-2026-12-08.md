# Lean Just Runner

**Status:** Complete

## START HERE

`just verify-lean [module] [--docker]` is implemented and documented, native by
default, matching the Stainless mode convention. All four real public command
forms pass, checking all 67 declarations in full mode. No proof/article changes.

## Goal

Provide one clear Just entry point for checking all Lean proofs or one module
and its imports, using either the host's pinned Lean installation or Docker.

## Strategy

Reuse the checked Lean runner and Compose service. Add one isolated recipe and
a small shell dispatcher with quoted arguments, explicit Docker selection,
help and invalid-argument handling, and unchanged verifier exit status.
Preserve existing Just/Scala behavior and all mathematical/publication sources.

## Related Tickets

- [Portable Docker runner](../done/lean-docker-runner-2026-12-08.md)
- [Gap Dynamics foundations](../active/lean-gap-dynamics-foundations-2026-12-07.md)

## Current State

Clean branch at d89f3c28; Docker runner already checks all 67 declarations.
Existing verify-ch defaults to native execution and accepts --docker. Its logger
uses file removal, so the new isolated recipe will not invoke that logger.
Installed Just is 1.39; exported recipe parameters were verified in the official
Just1.16 README, avoiding a newer attribute/global setting. Native full and
prepared Docker offline full67 baselines PASS. Isolated recipe/dispatcher
implemented after Critic/Monitor PASS. Shell syntax, Just parsing/help and mocked
full/module routing, both flag positions, prefix normalization, literal quoting,
invalid inputs, exit37 propagation, missing-tool127 messages and independent
working-directory checks PASS after the Bash3.2 correction. Real native and
Docker full67 and CopyGapSurvival module/import checks all PASS. Root/Lean
README now prefer Just commands while retaining direct/offline instructions.

## Assumptions, Alternatives and Risks

- Native mode uses lake on PATH and the committed toolchain, with no private
  temporary path embedded in code. Validate using the available isolated host
  toolchain only as test environment configuration.
- Docker mode reuses the already tested image/service; initial builds need
  internet, and source mounts remain read-only.
- A shared runner avoids native/Docker differences in selected-module imports.
- Shell forwarding must preserve arguments without eval or command expansion.
- Recipe changes must not affect unrelated Stainless commands. No Scala gates
  are needed if the recipe and dispatcher remain isolated from those commands.

## Validation

Establish existing native full and Docker full/module baselines. Check shell
syntax and Just parsing. Run actual full/module commands in both modes, test
flag position/help/invalid/extra arguments and missing-tool messages, and verify
nonzero verifier status propagates. Inspect existing recipe bodies and proof/
article files unchanged. After green, update usage docs and validate links and
whitespace. No article/PDF changes and no mathematical lemma changes.

## What is Learned

Stainless already uses native by default and explicit --docker. The checked
Lean entrypoint supports full builds and selected-module import builds and can
be reused by native execution. The temporary ELAN_HOME is test setup, never a
portable user requirement.

## Failed Paths

Existing unquoted Just interpolation is not
suitable for the new runner. Per-recipe positional-arguments was rejected in
research because it requires1.29 and would break the documented1.16 parser;
use supported exported parameters instead.
First native-default mock failed because Bash3.2 with nounset rejects an empty
array expansion. Replaced only the dispatcher array with `set --` and optional
`set -- "$source_file"`, forwarding quoted `"$@"`. The formerly failing case
passes, followed by all dispatch gates. Do not restore the empty-array pattern.

## Open Concerns

No open runtime gate. Native requires a prepared Lean/Lake installation and Git;
the wrapper does not embed or install a private toolchain. Docker initial builds
need network; prepared offline image execution remains documented separately.

## Next Action

Audit final docs/scope, commit and normal-push the existing branch, then update
draft PR67 with the Just interface under the user's earlier authorization.

## Learning Log

| Date | Learning | Action |
|---|---|---|
| 2026-12-08 | User requests a Just native/Docker interface; existing convention is native plus --docker. | Ticket/bootstrap approved; compatibility and baseline checks next. |
| 2026-12-08 | Exported parameters preserve Just1.16 compatibility and safe quoting; both67 baselines green. | Reviewed isolated dispatcher implemented; validate static and runtime behavior. |
| 2026-12-08 | Bash3.2 empty-array nounset case failed once; positional forwarding fixes it and all static/mocked gates pass. | Actual native and Docker full checks running, module checks next. |
| 2026-12-08 | All four real Just command forms pass; existing Stainless, Docker, proof and article sources preserved. | Docs prefer Just; final audit and scoped commit/PR update next. |
