module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Mid
public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), the write: `Cell`'s three tails

`Cell` (`deref_cell(a2, a3)`, from 6574) reads the slots of `a2` and `a3` (`c2`, `c3`, the
machine `s` after both), then branches on their states into one of three tails, each a contract
from its entry over the machine's state there (`TailPre`) to the bumps' entry (8317) with
`BumpsPre`:

| tail | entry | model | word |
|---|---|---|---|
| `PutA3Spec` | 7133 | `s.put a3 c2.word` (`c2` written) | `c2`'s, at `528(%rsp)` |
| `PutA2Spec` | 7153 | `s.put a2 c3.word` (`c2` not written, `c3` written) | `c3`'s, at `192(%rsp)` |
| `LinkTailSpec` | 7194 | `s.link a2 a3` (neither written) | |

At each entry: `Mid` at `s`; `a2` and `a3` below `MAX_CELLS`; `a2`'s 8 bytes at `32(%rsp)` (`v32`,
`a2` their low 32 bits); `a3` at `24(%rsp)` and `48(%rsp)` (8 bytes); RDI the segment, R12 `a2`,
R9 `a3`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Write

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells)
open LeanVM.Parameters (E)

@[expose] public section

/-- **At a tail's entry**: `Mid` at the machine `s`; the cells below `MAX_CELLS`; `a2`'s 8 bytes
`v32` at `32(%rsp)` (`a2` their low 32 bits), `a3` at `24(%rsp)` and `48(%rsp)`; RDI the
segment, R12 `a2`, R9 `a3`. -/
structure TailPre [Kraken.Labels] (c : OpCtx) (a2 a3 v32 : Nat) (s : SegMem GPow)
    (m : MachineData) : Prop extends Mid c s m where
  a2Lt : a2 < maxCells
  a3Lt : a3 < maxCells
  a2W8 : WordAt m.dmem (c.R + 32#64) 8 v32
  v32a : v32 % 2 ^ 32 = a2
  a3W : WordAt m.dmem (c.R + 24#64) 8 a3
  a3W48 : WordAt m.dmem (c.R + 48#64) 8 a3
  rdi : reg m .rdi = c.sa
  r12 : (reg m .r12).toNat = a2
  r9 : (reg m .r9).toNat = a3

/-- **`put(a3, c2.word)`'s tail** (7133): the word `v` at `528(%rsp)`; the bumps' entry with
`s.put a3 v`, or a stop entry. -/
def PutA3Spec [Host] (ρ : RunCfg) (k : Nat) (c : OpCtx) : Prop :=
  ∀ a2 a3 v32 s (v : E) m, TailPre c a2 a3 v32 s m → Room ρ s 1 1 → WordE m.dmem (c.R + 528#64) v →
    Eventually ρ.tr
      (fun st ↦ (st.pc = Host.addrOf (k + 8317) ∧ BumpsPre c a2 a3 (s.put a3 v) st.data) ∨
        ρ.Stp st)
      ⟨m, Host.addrOf (k + 7133)⟩

/-- **`put(a2, c3.word)`'s tail** (7153): the word `v` at `192(%rsp)`; the bumps' entry with
`s.put a2 v`, or a stop entry. -/
def PutA2Spec [Host] (ρ : RunCfg) (k : Nat) (c : OpCtx) : Prop :=
  ∀ a2 a3 v32 s (v : E) m, TailPre c a2 a3 v32 s m → Room ρ s 1 1 → WordE m.dmem (c.R + 192#64) v →
    Eventually ρ.tr
      (fun st ↦ (st.pc = Host.addrOf (k + 8317) ∧ BumpsPre c a2 a3 (s.put a2 v) st.data) ∨
        ρ.Stp st)
      ⟨m, Host.addrOf (k + 7153)⟩

/-- **`link(a2, a3)`'s tail** (7194): the bumps' entry with `s.link a2 a3`, or a stop entry. -/
def LinkTailSpec [Host] (ρ : RunCfg) (k : Nat) (c : OpCtx) : Prop :=
  ∀ a2 a3 v32 s m, TailPre c a2 a3 v32 s m → Room ρ s 1 1 →
    Eventually ρ.tr
      (fun st ↦ (st.pc = Host.addrOf (k + 8317) ∧ BumpsPre c a2 a3 (s.link a2 a3) st.data) ∨
        ρ.Stp st)
      ⟨m, Host.addrOf (k + 7194)⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write
