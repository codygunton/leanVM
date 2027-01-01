module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.PerfCores.Count
public import ProverAsm.Runtime.X64.Topology.PerfCores.CpuList
public import ProverAsm.Runtime.X64.Topology.PerfCores.SetState
public import ProverAsm.Runtime.X64.Topology.Str.Contract

/-!
# `perf_cores`: its segments' statements

`Seg P Q`: from a state `P`, a run reaches a state `Q`. The parts of `perf_cores` that `PerfCores/Proof.lean` joins,
each a field of `Segments`; the directives are those of the pinned module.

| Field | From | To |
|---|---|---|
| `read` | the entry | `ReadEnd`: `144`, the file `/proc/self/cgroup` read; `511`, an error; `524`, not opened |
| `fold` | `FoldStart`: `144` | `FoldEnd`: `476` or `1422`, a cgroup found (v2, v1); `524`, none |
| `quota` | `QuotaIn`: `476` or `1422` | `QuotaEnd`: `526` |
| `status` | `Counted`: `637` | `StatusEnd`: `684`, the status read; `1402`, an error |
| `key` | `StatusIn`: `684` | `KeyEnd`: `871`, the start of the CPU list; `1395`, no such line |
| `siblings` | `SiblingsStart`: `2374` | `SiblingsEnd`: `2605`, every CPU done |

Each may also run into a stop. The slot `n(%rsp)` of the assembly is the offset `n + 8`.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high

@[expose] public section

section
variable [Host] (rt : Runtime) (S k : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)

/-- **A state in the body**: at the directive `j`, with the blocks `L` and the words `ex`. -/
def At (j : Nat) (L : List Blk) (ex : List (Nat × BitVec 64)) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + j) ∧ ∃ σ, Cr rt S σ0 tb R m0 8 σ L ex st.data

/-- A count of CPUs. -/
def CountOk (x : BitVec 64) : Prop := 1 ≤ x.toNat ∧ x.toNat < 2 ^ 64

/-- At `j` with the cgroup file's buffer only, as `count_run` takes it. -/
def BufOnly (j : Nat) (st : MachineState) : Prop :=
  ∃ cap p, At rt S k σ0 tb R m0 j (bufBlk p cap.toNat) [(112, cap), (120, p)] st

/-- The entry. -/
def Start (st : MachineState) : Prop := st.pc = Host.addrOf (k + 0) ∧ st.data = m0

/-- **The cgroup file's text**, at `144`: R15 bytes at RBX, the buffer's start; R13 is `-1`, no cgroup yet. -/
def FoldStart (st : MachineState) : Prop :=
  ∃ cap p, At rt S k σ0 tb R m0 144 (bufBlk p cap.toNat) [(112, cap), (120, p)] st ∧ reg st.data .rbx = p ∧
    (reg st.data .r15).toNat ≤ cap.toNat ∧ reg st.data .r13 = 18446744073709551615#64

/-- What reading the file reaches. At `511` the error is in RDX. -/
def ReadEnd (st : MachineState) : Prop :=
  FoldStart rt S k σ0 tb R m0 st ∨ (BufOnly rt S k σ0 tb R m0 511 st ∧ IoErrOk (reg st.data .rdx)) ∨
    BufOnly rt S k σ0 tb R m0 524 st ∨ TopoOut rt st

/-- **A cgroup's path**, `len` bytes at `q`, its block `c` bytes: at the start of v2 (`476`) or v1 (`1422`). -/
def QuotaIn (st : MachineState) : Prop :=
  ∃ j, (j = 476 ∨ j = 1422) ∧ ∃ cap p c q len, At rt S k σ0 tb R m0 j (bufBlk p cap.toNat ++ bufBlk q c.toNat)
    [(112, cap), (120, p), (48, c), (104, q), (16, len)] st ∧ len.toNat ≤ c.toNat

/-- What the file's lines give. -/
def FoldEnd (st : MachineState) : Prop :=
  QuotaIn rt S k σ0 tb R m0 st ∨ BufOnly rt S k σ0 tb R m0 524 st ∨ TopoOut rt st

/-- The quota's end: any word in R13. -/
def QuotaEnd (st : MachineState) : Prop := BufOnly rt S k σ0 tb R m0 526 st ∨ TopoOut rt st

/-- **The status**, at `684`: RBP bytes of text at RSI, the block's start. -/
def StatusIn (st : MachineState) : Prop :=
  ∃ sp sc cnt, At rt S k σ0 tb R m0 684 (bufBlk sp sc.toNat) [(56, sp), (64, cnt), (104, sc)] st ∧ CountOk cnt ∧
    reg st.data .rsi = sp ∧ (reg st.data .rbp).toNat ≤ sc.toNat ∧ reg st.data .rbx = 0#64 ∧ reg st.data .rax = 0#64 ∧
    StrAt st.data.dmem sp (reg st.data .rbp).toNat

/-- What reading the status reaches: `1402` with the count in R14 if there is none. -/
def StatusEnd (st : MachineState) : Prop :=
  StatusIn rt S k σ0 tb R m0 st ∨ (At rt S k σ0 tb R m0 1402 [] [] st ∧ CountOk (reg st.data .r14)) ∨ TopoOut rt st

/-- **The key's line**: the CPU list's start, with an empty `Vec` and the empty set's words in the frame; or `1395`,
there is no such line. -/
def KeyEnd (st : MachineState) : Prop :=
  (∃ sp sc cnt c0 k0 k1 A n, CountOk cnt ∧
      AtPart rt S k σ0 tb R m0 (listW sp cnt sc c0 0#64 0#64 0#64 k0 k1) (bufBlk sp sc.toNat) A n 0 st) ∨
    (∃ sp sc cnt, At rt S k σ0 tb R m0 1395 (bufBlk sp sc.toNat) [(56, sp), (64, cnt), (104, sc)] st ∧ CountOk cnt ∧
      reg st.data .rsi = sp) ∨ TopoOut rt st

/-- **The CPUs' list**, at `2374`: RSI words in the block at `q`, and a set. -/
def SiblingsStart (st : MachineState) : Prop :=
  ∃ sp sc cnt cap q, st.pc = Host.addrOf (k + 2374) ∧
    SetHeld rt S σ0 tb R m0 (wordsBlk q cap.toNat ++ bufBlk sp sc.toNat)
      [(88, reg st.data .rsi), (72, cap), (80, q), (56, sp), (64, cnt), (104, sc)] st.data ∧
    (reg st.data .rsi).toNat ≤ cap.toNat ∧ CountOk cnt

/-- **Every CPU done**, at `2605`: the list's address in RBX, its capacity in R13. -/
def SiblingsEnd (st : MachineState) : Prop :=
  (∃ sp sc cnt cap q, st.pc = Host.addrOf (k + 2605) ∧
    SetHeld rt S σ0 tb R m0 (wordsBlk q cap.toNat ++ bufBlk sp sc.toNat) [(56, sp), (64, cnt), (104, sc)] st.data ∧
    CountOk cnt ∧ reg st.data .rbx = q ∧ reg st.data .r13 = cap) ∨ TopoOut rt st

end

/-- **A segment**: at every entry of `perf_cores`, from `P` to `Q`. `R` is what the runtime holds at the entry. -/
def Seg [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64)
    (P Q : RtState → List Blk → MachineData → MachineState → Prop) : Prop :=
  ∀ σ0 R m0, Ent rt S σ0 tb m0 → σ0.live.Perm R → ∀ st, P σ0 R m0 st → Eventually (step1 Host.exe) (Q σ0 R m0) st

/-- **The segments that `Proof` joins.** -/
structure Segments [Host] (rt : Runtime) (S k : Nat) (tb : BitVec 64) : Prop where
  read : Seg rt S tb (fun _ _ m0 ↦ Start k m0) (fun σ0 R m0 ↦ ReadEnd rt S k σ0 tb R m0)
  fold : Seg rt S tb (fun σ0 R m0 ↦ FoldStart rt S k σ0 tb R m0) (fun σ0 R m0 ↦ FoldEnd rt S k σ0 tb R m0)
  quota : Seg rt S tb (fun σ0 R m0 ↦ QuotaIn rt S k σ0 tb R m0) (fun σ0 R m0 ↦ QuotaEnd rt S k σ0 tb R m0)
  status : Seg rt S tb (fun σ0 R m0 ↦ Counted rt S k σ0 tb R m0) (fun σ0 R m0 ↦ StatusEnd rt S k σ0 tb R m0)
  key : Seg rt S tb (fun σ0 R m0 ↦ StatusIn rt S k σ0 tb R m0) (fun σ0 R m0 ↦ KeyEnd rt S k σ0 tb R m0)
  siblings : Seg rt S tb (fun σ0 R m0 ↦ SiblingsStart rt S k σ0 tb R m0) (fun σ0 R m0 ↦ SiblingsEnd rt S k σ0 tb R m0)

end

end ProverAsm.Runtime.Topo.PerfCores
