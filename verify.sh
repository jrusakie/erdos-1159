#!/usr/bin/env bash
# The optional --fresh flag includes the imported Lean and Mathlib modules.
set -euo pipefail
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
cd "$(dirname "$0")"
cd lean
lean --version
lake build Erdos1159
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake env lean -DautoImplicit=false Check.lean | tee "$log"
python3 - "$log" <<'PY'
import re
import sys

with open(sys.argv[1], encoding="utf-8") as source:
    source_text = source.read()
    got = re.findall(r"'(.*?)' depends on axioms: \[(.*?)\]", source_text)
    got += [(name, "") for name in re.findall(r"'(.*?)' does not depend on any axioms", source_text)]
expected = {
    "Erdos1159.prod_deriv_scaled",
    "Erdos1159.product_clock",
    "Erdos1159.loss_sum",
    "Erdos1159.compensated_deriv",
    "Erdos1159.section_iff",
    "Erdos1159.hits_zero",
    "Erdos1159.hits_insert",
    "Erdos1159.hits_disjoint_union",
    "Erdos1159.one_crossing",
    "Erdos1159.crossing_mass",
    "Erdos1159.crossing_product",
    "Erdos1159.distinctMass_lower",
    "Erdos1159.distinctMass_upper",
    "Erdos1159.product_at_most_one",
    "Erdos1159.joint_loss_upper",
    "Erdos1159.joint_loss_error",
    "Erdos1159.joint_loss_pairs",
    "Erdos1159.rooted_factor",
    "Erdos1159.normalize_rate",
    "Erdos1159.Repair.pot_insert",
    "Erdos1159.Repair.potential_cap",
    "Erdos1159.Repair.cost_sum",
    "Erdos1159.Repair.cheap_point",
    "Erdos1159.Repair.allowed_card",
    "Erdos1159.Repair.safe_add",
    "Erdos1159.Repair.pot_bound",
    "Erdos1159.Repair.extend",
    "Erdos1159.Repair.finish",
    "Erdos1159.ratio_zero",
    "Erdos1159.series_zero",
    "Erdos1159.series_succ",
    "Erdos1159.ratio_succ",
    "Erdos1159.atom_nonneg",
    "Erdos1159.series_pos",
    "Erdos1159.ratio_pos",
    "Erdos1159.ratio_nonneg",
    "Erdos1159.ratio_le_one",
    "Erdos1159.atom_shift",
    "Erdos1159.capacity_bound",
    "Erdos1159.ratio_mono",
    "Erdos1159.atom_deriv",
    "Erdos1159.series_deriv",
    "Erdos1159.series_deriv_ratio",
    "Erdos1159.ratio_deriv",
    "Erdos1159.loss_nonneg",
    "Erdos1159.loss_bound",
    "Erdos1159.loss_le_one",
    "Erdos1159.loss_cancel",
    "Erdos1159.along_clock",
    "Erdos1159.blocking_of_seed",
}
if {name for name, _ in got} != expected:
    raise SystemExit("Missing conclusion in the axiom report")
for name, axioms in got:
    if axioms and not set(axioms.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit("Unexpected axioms in " + name)
print("Axiom lists checked.")
PY
lake env leanchecker -v Erdos1159
echo "Replay of all local modules passed."
if [[ "${1:-}" = --fresh ]]; then
  lake env leanchecker --fresh -v Erdos1159
  echo "Transitive replay passed."
fi
