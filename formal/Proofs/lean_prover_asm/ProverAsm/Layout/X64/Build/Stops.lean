module

public import ProverAsm.Layout.X64.Build.Cuts
public import ProverAsm.Contract.Layout.Build
public import ProverAsm.Contract.Layout.FillStops
public import ProverAsm.Runtime.X64.FailStop
public import Elf.X64.Sym.Cfg.Rt
public import ProverAsm.Runtime.Fragment
public import ProverAsm.Heavy
public meta import ProverAsm.Layout.X64.Build.Cuts
public meta import Elf.X64.Sym.Cfg.Rt
public meta import Bridge.ProverAsm.Statement.Runtime
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# The build fragment's calls of stop entries

The calls of stop entries (`stopSites`) are cuts of every segment's walks, since their return addresses are not the
cuts' `ret`. `stops_ok` checks once that each site's own walk from `stopSites`' 8 bytes below RSP (`stopS`) reaches
only calls of stop entries (`stopOk`). From a state at one of them whose 8 bytes below RSP are data memory the run
is at a stop (`stop_site`); from a walk's leaf there with RSP 8 into the frame region, so from any cut of the
fragment (`stop_leaf`).

A run that ends at any stop entry is not enough for the build's callers: of the stops only a failed allocation may be
left. The stops are a parameter `Stp` of the segments' runs. `StopOk Stp a` says what `Stp` must hold: a failed
allocation (`FailStop`: `raw_vec::handle_error` with `0` in RDI is a capacity overflow, a panic), and either every
stop
entry, or the facts of the arguments that refute the panics (`StopFacts`).

- `StopOk` is a class, so that a step says only which stops it ends at.
- `failSites`: the calls of `handle_error` after a failed `malloc`; `failLf` checks that a leaf is at one with RDI not
  `0`.
- `panic_leaf`: a leaf at another stop call is in `Stp`, or its conditions contradict `StopFacts`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

/-- Directive `d`'s walk from `stopS` ends, every leaf a call of a stop entry returning to `d + 1`. -/
def stopOk (d : Nat) : Bool :=
  match run code jt [] d stopS with
  | some lv => lv.all fun lf => match lf.stop with
    | .call l r => stopEntries.contains l && r == d + 1
    | _ => false
  | none => false

/-- Every stop site's walk reaches only calls of stop entries. -/
theorem stops_ok : stopSites.all stopOk = true := by
  decide +kernel

/-! ## The stops as a parameter -/

/-- **The facts of the arguments that refute the build's panics** and that `BuildPre` does not have: `g_powers`' span
and the stack's length are below the largest allocation; the memory's length is a power of two; the `Blocks` are the
trace's `KECCAK` rows; `taus[KECCAK]` is the rounded rows' log, and `q_keccak`'s window has `64` slots a row; the
memory's four columns are placed, each as long as the memory; every trace row's instruction is its
table's. -/
structure StopFacts (a : ProverAsm.Contract.Layout.BuildArgs) : Prop where
  span : a.run.span < 2 ^ 60
  memLen : ∃ k, a.mem.len = 2 ^ k
  rows : a.blocks.size = a.trace.keccak.size
  len : a.layout.shape.nLanes * 2 ^ (a.layout.shape.mu - 6) < 2 ^ 60
  height : a.layout.taus.toList.getD LeanVM.Protocol.Verifier.opKeccak 0 =
    ProverAsm.Model.Witness.Columns.nStepsLog a.blocks.size
  heightLt : a.layout.taus.toList.getD LeanVM.Protocol.Verifier.opKeccak 0 < 60
  window : ∃ p, a.layout.placements.getD LeanVM.Protocol.Verifier.qkeccak none = some p ∧
    p.variableCount = a.layout.taus.toList.getD LeanVM.Protocol.Verifier.opKeccak 0 + 6
  memory : ∀ c < 4, ∃ p, a.layout.placements.getD c none = some p ∧ 2 ^ p.variableCount = a.mem.len
  ops : ProverAsm.Contract.Layout.OpsFit a.trace a.prog

/-- **What the stops `Stp` of a run of the build hold**: a failed allocation, and every stop entry, unless the
arguments
refute the panics. -/
class StopOk [Kraken.Labels] (Stp : MachineState → Prop) (a : ProverAsm.Contract.Layout.BuildArgs) : Prop where
  fail : ∀ st, FailStop st → Stp st
  panic : StopFacts a ∨ ∀ st, AtStop st → Stp st

/-- The calls of `raw_vec::handle_error`. -/
def failSites : List Nat := [361, 595, 635, 7571, 7599, 7604, 7839, 7844]

/-- **The leaf is at a failed allocation's call**, the alignment `8` in RDI. -/
def failLf (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i => failSites.contains i && lf.S.reg .rdi == some (.lit 8)
  | _ => false

end

public section

variable [Host] {k : Nat}

/-- **A stop call's cut**: from a state at one of `stopSites` whose 8 bytes below RSP are data memory, the run is
at a stop. -/
theorem stop_site (hp : Placed code k) {d : Nat} (hd : d ∈ stopSites) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + d)) (h8 : 8 ≤ (rspOf st.data).toNat)
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) :
    Eventually (step1 Host.exe) AtStop st := by
  have hok := List.all_eq_true.mp stops_ok d hd
  unfold stopOk at hok
  split at hok
  · rename_i lv hw
    refine stop_call (d' := d + 1) hp hw (fun lf hlf => ?_) hpc h8 hmap
    have hl := List.all_eq_true.mp hok lf hlf
    cases hs : lf.stop with
    | call l r =>
      rw [hs] at hl
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hl
      exact ⟨l, hl.1, by rw [hl.2]⟩
    | _ => rw [hs] at hl; cases hl
  · cases hok

/-- **A leaf at a stop call's cut**, RSP 8 into the frame region (a cut of the fragment entered with `fsz = 8`,
region 0 the frame): the run is at a stop. -/
theorem stop_leaf (hp : Placed code k) {m0 : MachineData} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H A P g st rel)
    (hrs : A.rs[0]? = some (17, 2896)) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) {d : Nat} (hd : d ∈ stopSites) (hpc : st'.pc = Host.addrOf (k + d)) :
    Eventually (step1 Host.exe) AtStop st' :=
  hA.stop_leaf (Fragment.region0 (size := 2888) hA hrs st.data) (by decide) hm hrsp (fun _ => stop_site hp hd) hpc

section
variable {Stp : MachineState → Prop}

end

end

end ProverAsm.Layout.X64.Build
