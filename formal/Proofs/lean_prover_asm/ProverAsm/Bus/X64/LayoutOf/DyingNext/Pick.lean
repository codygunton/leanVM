module

public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Contract
public import ProverAsm.Bus.X64.BTree.Pick

/-!
# `dying_next`'s model: where the front is in a node

`pick cs k` places the front after `k` entries of a node whose children have the counts `cs`, a
child's entries before the node's key that follows it. One more entry moves the front inside its
child or, past the child's last entry, to the next child's start (`pick_succ_in`, `pick_succ_next`);
the node has an entry left exactly when one of the two applies (`lt_total_iff`). The lemmas are
`BTree/Pick.lean`'s.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf.DyingNext

export BTree (pick_nil pick_one pick_cons_cons pick_zero pick_lt pick_le pick_succ_in pick_succ_next
  lt_total_iff pick_total)

end ProverAsm.Bus.X64.LayoutOf.DyingNext

end
