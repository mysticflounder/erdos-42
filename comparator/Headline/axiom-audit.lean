import Headline.Solution

/-
Prints the axioms used by each theorem that `config.json` lists in `theorem_names`. Each report
must be a subset of {propext, Classical.choice, Quot.sound}.

Run: lake env lean comparator/Headline/axiom-audit.lean
-/

#print axioms Headline.sidon_avoiding_differences
