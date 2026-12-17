#!/bin/sh
# Build the project, check the full axiom list and compare the stated hypotheses.
set -eu
cd "$(dirname "$0")/.."

lake build Dar
lake env lean Check.lean > .lake/dar-axioms.raw
# Lean wraps long lists. Join continuation lines before checking the axiom names.
awk '
  /^ / { line = line $0; next }
  NR > 1 { print line }
  { line = $0 }
  END { if (NR) print line }
' .lake/dar-axioms.raw > .lake/dar-axioms.txt
lake env lean Inspect.lean > .lake/dar-signatures.txt

# The audit must not accept a new axiom even if the snapshot was regenerated.
awk -F '[][]' '
  /depends on axioms/ {
    if (NF != 3) exit 1
    n = split($2, a, ", ")
    for (i = 1; i <= n; ++i) {
      if (a[i] != "propext" && a[i] != "Classical.choice" && a[i] != "Quot.sound") {
        print "Unexpected axiom", a[i]
        exit 1
      }
    }
    next
  }
  /does not depend on any axioms/ { next }
  { print "Unexpected output", $0; exit 1 }
' .lake/dar-axioms.txt

expected=$(grep -c '^#print axioms ' Check.lean)
actual=$(wc -l < .lake/dar-axioms.txt)
test "$expected" -eq "$actual"
diff -u axioms.txt .lake/dar-axioms.txt
diff -u docs/lean-signatures.txt .lake/dar-signatures.txt
printf 'Matched the axiom reports for %d theorems and all recorded signatures.\n' "$actual"
for name in dar_for_sets best_constant fmp_for_sets weighted_for_sets wulff_for_sets induction_step dual_product best_stability_constants weighted_optimal sharp_profile brunn_even wulff_plane facet_bound
do
  grep -Fqx "#print axioms Dar.$name" Check.lean
  grep -Fqx "#check @Dar.$name" Inspect.lean
done
printf 'Checked the all-dimensional Dar and stability theorems. See docs/lean-signatures.txt for their hypotheses.\n'
