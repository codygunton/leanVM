module

public import ProverX64V3Clmul.Execute.WalkMem.MemCallDef
public import ProverX64V3Clmul.Runtime.FailStop
public import ProverX64V3Clmul.Shim.Spec

/-!
# `walk::<Mem>`'s callees on the `Mem` (x86-64)

| callee | contract | model |
|---|---|---|
| `Mem::grow(self, idx)` | `MemGrowSpecIn` | `Mem.grow` |
| `Mem::spread(out, self, c, &v)` | `MemSpreadSpecIn` | `Mem.spread` |
| `Mem::conflict(out, self, c, &v)` | `MemConflictSpecIn` | an error, the `Mem` unchanged |
| `Mem::link(self, a, b)` | `MemLinkSpecIn` | `Mem.link` |
| `Index::insert(self.g.index, g^k, k)` | `MemNoteSpecIn` | `Mem.gNote`, `g^k` covered and not indexed |
| `RawVec<u32>::grow_one(self.unwritten_reads)` | `ReadsGrowOneSpecIn` | the `Mem` unchanged, the `Vec` not full |

Each contract is over the stack `S` its proof needs. A run stops only at a failed allocation (`SpecOrAbort`), but where
the model fails: `Mem::spread` (`SpecOrFail`) and `Mem::conflict`, which always builds an `ExecError` (`SpecOrAlloc`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk (u32Arg NewErrAt errBytes)
open ProverX64V3Clmul.Runtime (SpecOrAbort SpecOrFail)

@[expose] public section

/-- **`Mem::grow(self, idx)`** (RDI, RSI, `execute.rs:565`), `Machine::ensure`'s cold path: the
model's `grow`, `idx` a cell (`u32`) at or past `used`. -/
def MemGrowSpecIn [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb, SpecOrAbort (Kraken.label! memGrowLabel)
    (fun m ↦ MemCallPre rt S σ (reg m .rdi) hm x tb m ∧ (reg m .rsi).toNat < 2 ^ 32 ∧
      x.used ≤ (reg m .rsi).toNat)
    (fun m m' ↦ MemCallPost rt S σ (reg m .rdi) hm x tb (x.grow (reg m .rsi).toNat)
      (fun _ ↦ False) [] (fun _ _ ↦ True) m m')

/-- **`Mem::spread(out, self, c, &v)`** (RDI, RSI, EDX, RCX; `execute.rs:622`), into the
`Result<(), ExecError>` at `out`: the model's `spread`. `Ok` is the niche `-1` at `0`; an error is
the conflict's `ExecError` (`NewErrAt`, its fault `Fault::Conflict`, tag `0`, at the `Mem`'s pc (`764`);
its site's block `eb` new, none of the `Mem`'s blocks), and the `Mem` is then some `x'` the walk drops. -/
def MemSpreadSpecIn [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb (v : E), SpecOrFail (Kraken.label! memSpreadLabel)
    (fun m ↦ MemCallPre rt S σ (reg m .rsi) hm x tb m ∧ ErrArgs σ S (reg m .rsi) hm x tb v m)
    (fun m ↦ ∃ e, x.spread (u32Arg m .rdx) v = .error e)
    (fun m m' ↦ let out := reg m .rdi
      match x.spread (u32Arg m .rdx) v with
      | .ok x' => MemCallPost rt S σ (reg m .rsi) hm x tb x' (InRange out errBytes) []
          (fun _ m' ↦ WordAt m'.dmem out 8 (2 ^ 64 - 1)) m m'
      | .error _ => ∃ x' eb, MemCallPost rt S σ (reg m .rsi) hm x tb x' (InRange out errBytes) eb
          (fun hm' m' ↦ ∃ f pc, NewErrAt m'.dmem out f pc eb ∧
            WordAt m.dmem (reg m .rsi + 764#64) 4 pc ∧ (∀ i < 4, f i = some 0) ∧
            ∀ b ∈ eb, b ∉ hm'.blocks x') m m')

/-- **`Mem::conflict(out, self, c, &v)`** (RDI, RSI, EDX, RCX; `execute.rs:643`), the cell `c`
below `used`: the `ExecError` of `Fault::Conflict` (tag `0`) at the `Mem`'s pc (`764`), its site's
block `eb` new, none of the `Mem`'s blocks; the `Mem` unchanged; `TABLE`'s `Once` word (at
`onceOff`) unchanged, so that a table not built stays not built and the error's block is none of
its blocks (`MemCallPost` alone would let the call build it). -/
def MemConflictSpecIn [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb (v : E), Shim.SpecOrAlloc (Kraken.label! memConflictLabel)
    (fun m ↦ MemCallPre rt S σ (reg m .rsi) hm x tb m ∧ ErrArgs σ S (reg m .rsi) hm x tb v m ∧
      u32Arg m .rdx < x.used)
    (fun m m' ↦ let out := reg m .rdi
      ∃ eb, MemCallPost rt S σ (reg m .rsi) hm x tb x (InRange out errBytes) eb
        (fun hm' m' ↦ ∃ f pc, NewErrAt m'.dmem out f pc eb ∧
          WordAt m.dmem (reg m .rsi + 764#64) 4 pc ∧ (∀ i < 4, f i = some 0) ∧
          (∀ b ∈ eb, b ∉ hm'.blocks x) ∧
          ∀ w, WordAt m.dmem (addrOf tableLabel + BitVec.ofNat 64 onceOff) 4 w →
            WordAt m'.dmem (addrOf tableLabel + BitVec.ofNat 64 onceOff) 4 w) m m')

/-- **`Mem::link(self, a, b)`** (RDI, ESI, EDX; `execute.rs:633`): the model's `link`. The code reads
its constant pools (`LinkPoolsOk`); each cell's list is short enough to double its capacity. -/
def MemLinkSpecIn [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb, SpecOrAbort (Kraken.label! memLinkLabel)
    (fun m ↦ MemCallPre rt S σ (reg m .rdi) hm x tb m ∧
      LinkPoolsOk σ m S (memRegions (reg m .rdi) hm x) tb ∧ ∀ k, (x.links k).length < 2 ^ 59)
    (fun m m' ↦ MemCallPost rt S σ (reg m .rdi) hm x tb (x.link (u32Arg m .rsi) (u32Arg m .rdx))
      (fun _ ↦ False) [] (fun _ _ ↦ True) m m')

/-- **`RawVec<u32>::grow_one(&mut self.unwritten_reads)`** (RDI `ma + 24`), as `Machine::read`
calls it on a full `Vec` (`execute.rs:674`): the model's `Mem` unchanged, its unwritten reads in
the new header `hm'.rd`, below its capacity. -/
def ReadsGrowOneSpecIn [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb ma, SpecOrAbort (Kraken.label! u32GrowOneLabel)
    (fun m ↦ MemCallPre rt S σ ma hm x tb m ∧ reg m .rdi = ma + 24#64 ∧
      x.unwrittenReads.size = hm.rd.cap.toNat ∧ x.unwrittenReads.size < 2 ^ 59)
    (fun m m' ↦ MemCallPost rt S σ ma hm x tb x (fun _ ↦ False) []
      (fun hm' _ ↦ x.unwrittenReads.size < hm'.rd.cap.toNat) m m')

/-- **`Index::insert(&mut self.g.index, g^k, k)`** (RDI `ma + 72`, RSI, EDX), as `GPow::note`
calls it: `k`'s stride covered and `g^k` not in the index; the model's `gNote`. It stops only on an
allocation failure: a sound table's index has at most `2^32` slots (`GPow.Inv.index_size`). -/
def MemNoteSpecIn [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb ma (k : Nat), SpecOrAbort (Kraken.label! indexInsertLabel)
    (fun m ↦ MemCallPre rt S σ ma hm x tb m ∧ reg m .rdi = ma + 72#64 ∧
      k < ProverAsm.Model.Hints.maxIndex ∧ x.g.covers k = true ∧
      (x.g.index.find (x.g.pow k)).isNone ∧ reg m .rsi = (x.g.pow k).lane.toBitVec ∧
      u32Arg m .rdx = k)
    (fun m m' ↦ MemCallPost rt S σ ma hm x tb (x.gNote k) (fun _ ↦ False) [] (fun _ _ ↦ True) m m')

end

end ProverX64V3Clmul.Execute.WalkMem
