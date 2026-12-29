# Comparator gate

This directory packages the main theorem for
[leanprover/comparator](https://github.com/leanprover/comparator), which checks that a Lean proof
proves exactly the statement a reader sees.

There is one group, [`Headline/`](Headline/):

| File | Purpose |
|---|---|
| `Challenge.lean` | imports Mathlib only; restates the definition `IsSidon` and states the theorem with a `sorry` proof |
| `Solution.lean` | imports the project; same definition and same statement, proved from the project theorem |
| `config.json` | the comparator configuration |
| `axiom-audit.lean` | one `#print axioms` line for each listed theorem |
| `formalization.yaml` | metadata about the formalization |

| Name in the gate | Project theorem | External hypotheses |
|---|---|---|
| `Headline.sidon_avoiding_differences` | `Erdos42.main` | none |

To know what is claimed, read `Challenge.lean`; nothing else in the repository has to be trusted for
that. Both files use the namespace `Headline` because the comparator looks up each theorem under the
same full name in both modules.

The gate covers the main theorem (Theorem 1.1 of the paper). It does not cover the threshold
`N₀(M)` or the consequence for problem #43 (Corollaries 1.2 and 1.3), which are proved only in
[the paper](../paper/erdos-42.pdf).

## Quick check

This builds both modules and checks the axioms. It does not need the comparator.

```bash
lake exe cache get
comparator/check-conformance.sh
```

It does not check that the two statements agree; the comparator does.

## Full check

The comparator exports both modules with `lean4export`, checks that the statements agree and that
only the permitted axioms are used, and replays the proof in the Lean kernel and in
[nanoda](https://github.com/ammkrn/nanoda_lib). A successful run ends with
`Your solution is okay!`.

As of December 2026 the comparator has no tag for Lean v4.37. Use commit
`865edc14486c3388e9225daa971da8e157488c3e` with its toolchain set to v4.37.0, and a one-line patch.
From the root of this repository:

```bash
TOOLS="$(mktemp -d)"

git clone https://github.com/leanprover/comparator "$TOOLS/cmp"
( cd "$TOOLS/cmp"
  git checkout 865edc14486c3388e9225daa971da8e157488c3e
  echo 'leanprover/lean4:v4.37.0' > lean-toolchain
  # This first build fetches lean4export and then fails in Export/Parse.lean. That is expected.
  lake build
  # Patch lean4export (see below), then build again.
  perl -pi -e 's/\QJson.Parser.anyCore.run line\E/Json.parse line/' \
    .lake/packages/lean4export/Export/Parse.lean
  grep -F 'Json.parse line' .lake/packages/lean4export/Export/Parse.lean
  lake build comparator lean4export )

git clone https://github.com/ammkrn/nanoda_lib "$TOOLS/nanoda"
( cd "$TOOLS/nanoda"
  git checkout 7aa17cf6d5aca6a298db935f5a317076db2d1e25
  cargo build --release )

lake build Erdos42 Headline
COMPARATOR_LANDRUN="$TOOLS/cmp/scripts/fake-landrun.sh" \
COMPARATOR_LEAN4EXPORT="$TOOLS/cmp/.lake/packages/lean4export/.lake/build/bin/lean4export" \
COMPARATOR_NANODA="$TOOLS/nanoda/target/release/nanoda_bin" \
  lake env "$TOOLS/cmp/.lake/build/bin/comparator" comparator/Headline/config.json
```

`lake update` is not needed in the comparator checkout.

**The patch.** In `.lake/packages/lean4export/Export/Parse.lean`, the function `parseJsonObj` parses
each line of the export with `Json.Parser.anyCore.run line`. We replace this with
`Json.parse line`. The patch concerns only how the comparator reads its own export file; it changes
neither the statements nor the kernels.

**Sandbox.** `fake-landrun.sh` is the comparator's stand-in for systems without
[landrun](https://github.com/Zouuup/landrun), such as macOS; it does not sandbox anything. On Linux,
use the real `landrun`, as the CI workflow does.
