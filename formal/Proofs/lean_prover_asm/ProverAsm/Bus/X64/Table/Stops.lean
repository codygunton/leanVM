module

public import ProverAsm.Bus.X64.Table.Cuts
public import Elf.X64.Sym.Cfg.Rt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Rt
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# `table_sumcheck::prove`'s calls of `raw_vec::handle_error`

Decision 14(c): a run of `table_sumcheck::prove` may stop only at an allocation failure. The body's
13 calls of `alloc::raw_vec::handle_error` (`allocSites`, directives of
`drafts/TableSumcheck-directives.txt`) are its only stops that a phase's walk may take as leaves,
and only on their `AllocError` arm: the caller reaches them after `malloc`, `calloc` or
`posix_memalign` failed, with EDI the layout's alignment (nonzero). Their `CapacityOverflow` arm
(EDI `0`, from the capacity checks at `.LBB336_537`, `_614`, `_622`, `_625`, `_627`, `_629`) is
an internal panic, which each phase refutes from `TablePre`'s size bounds.

From a state at one of them whose 8 bytes below RSP are data memory, the call's own walk from
`stopS` reaches the stop entry (`alloc_site`).

The body's other panics (`panic_bounds_check` 5562, 5639, 5646, 5740, 5808, 5813;
`slice_index_fail` 5593, 5601, 5659, 5680, 5714, 5788; `panic_fmt` 5607, 5633, 5653, 5696, 5757,
5764; `option::expect_failed` 5614; `result::unwrap_failed` 5672, 5690, 5707, 5724, 5780, 5798;
`resume_unwind` 5820, 5842, 5852) are internal: no lemma here makes them stops, and each phase
refutes the leaves that reach them.
-/

namespace ProverAsm.Bus.X64.Table

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement
open ProverAsm.Statement.Bus.X64
open ProverX64V3Clmul.Bus.TableSumcheckProve

set_option Elab.async false

@[expose] public section

/-- The calls of `raw_vec::handle_error`. -/
def allocSites : List Nat := [1203, 5064, 5519, 5556, 5569, 5576, 5584, 5619, 5729, 5769, 5825, 5833, 5838]

sym_walk wStop1203 := run code jumpTargets [] 1203 stopS
sym_walk wStop5064 := run code jumpTargets [] 5064 stopS
sym_walk wStop5519 := run code jumpTargets [] 5519 stopS
sym_walk wStop5556 := run code jumpTargets [] 5556 stopS
sym_walk wStop5569 := run code jumpTargets [] 5569 stopS
sym_walk wStop5576 := run code jumpTargets [] 5576 stopS
sym_walk wStop5584 := run code jumpTargets [] 5584 stopS
sym_walk wStop5619 := run code jumpTargets [] 5619 stopS
sym_walk wStop5729 := run code jumpTargets [] 5729 stopS
sym_walk wStop5769 := run code jumpTargets [] 5769 stopS
sym_walk wStop5825 := run code jumpTargets [] 5825 stopS
sym_walk wStop5833 := run code jumpTargets [] 5833 stopS
sym_walk wStop5838 := run code jumpTargets [] 5838 stopS

end

set_option hygiene false in
/-- A site's case of `alloc_site`: its walk ends at a call of a stop entry. -/
local macro "site" w:ident : tactic =>
  `(tactic| exact stop_call hp $w (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap)

public section

variable [Host] {k : Nat}

/-- **A call of `handle_error`**: from a state at one of `allocSites` whose 8 bytes below RSP are data
memory, the run is at a stop. -/
theorem alloc_site (hp : Placed code k) {d : Nat} (hd : d ∈ allocSites) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + d)) (h8 : 8 ≤ (rspOf st.data).toNat)
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) :
    Eventually (step1 Host.exe) AtStop st := by
  simp only [allocSites, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · site wStop1203
  · site wStop5064
  · site wStop5519
  · site wStop5556
  · site wStop5569
  · site wStop5576
  · site wStop5584
  · site wStop5619
  · site wStop5729
  · site wStop5769
  · site wStop5825
  · site wStop5833
  · site wStop5838

end

end ProverAsm.Bus.X64.Table
