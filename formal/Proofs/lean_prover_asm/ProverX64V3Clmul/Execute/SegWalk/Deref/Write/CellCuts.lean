module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.Cuts

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), the write: `Cell`'s prologue, the cuts

`deref_cell(a2, a3)`'s prologue, from `Cell`'s entry (`cellEnt`, 6574) to the tails' entries
(7133, 7153, 7194, `Write.Tails`), in three pieces of the kit's convention (regions the frame and
the segment, `rsC`):

- the event `Link` unless both cells are own (`evS` 6600, `evR` 6607 where `grow_one<Event>`
  returns, `evSl` 6612 the event's slot), to `pre2` (6622);
- the slot of `a2` (re-based at 6622, `sl2`): its page's slot (`pg2`, 6642), `Segment::over`'s
  return (`ov2`, 6995), the slot's cell (`c2`, 6999); its word to `528(%rsp)`, its state in EBP,
  to `rd2` (7005);
- the slot of `a3` (re-based at 7005, `a3t`): `pg3` (7023), `ov3` (7124), `c3` (7126); its word
  to `192(%rsp)`, then the tails' entries `e33` (7133), `e32` (7153), `eL` (7194).

Ghosts: the kit's (`PutKit`), the write's `a3` (`56`) and `a2`'s 8 bytes (`63`); `c2`'s word
(`64` to `66`) and state (`67`) from 7005 on; the read cell's word (`24` to `26`, `GetKit`) and
state (`27`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Write

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame (ghost 17) and the segment (ghost 20): `PutKit.rs`. -/
def rsC : List (Nat × Nat) := [(17, 2808), (20, 272)]

/-- The frame's words of `Cell`'s prologue: the segment, `a2`'s 8 bytes (`32`), `a3` (`48`). -/
def cellW : List Write := [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 40, 8, .var 63⟩, ⟨0, 56, 8, .var 56⟩]

/-- Before the first re-base `24(%rsp)` holds `a3`'s `u32`. -/
def cellWE : List Write := a3Word :: cellW

/-- From the first re-base `24(%rsp)` holds `a3`, a word. -/
def cellWS : List Write := ⟨0, 32, 8, .var 56⟩ :: cellW

/-- The segment's words the own tests read. -/
def segWC : List Write :=
  [⟨1, 224, 4, .var 40⟩, ⟨1, 228, 4, .var 41⟩, ⟨1, 232, 4, .var 42⟩, ⟨1, 236, 4, .var 43⟩,
    ⟨1, 72, 8, .var 45⟩, ⟨1, 80, 8, .var 46⟩]

/-- `c2`'s word at `528(%rsp)` (ghosts `64` to `66`). -/
def c2W : List Write := [⟨0, 536, 8, .var 64⟩, ⟨0, 544, 8, .var 65⟩, ⟨0, 552, 8, .var 66⟩]

/-- `c3`'s word at `192(%rsp)` (the read cell's ghosts `24` to `26`). -/
def c3W : List Write := [⟨0, 200, 8, .var 24⟩, ⟨0, 208, 8, .var 25⟩, ⟨0, 216, 8, .var 26⟩]

/-- Where `Cell`'s prologue writes: a callee's return slot, `24(%rsp)`, `192(%rsp)`,
`528(%rsp)`, the segment. -/
def cellDirty : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 32, 40), (0, 200, 224), (0, 536, 560), (1, 0, 272)]

/-- The 16-aligned frame words `vmovdqa` writes: `192(%rsp)`, `528(%rsp)`. -/
def cellOs : List Nat := [200, 536]

/-- A cut of `Cell`'s prologue at `i`. -/
def mkC (i : Nat) (r : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (born ro : List Nat := []) (ret : Nat := 0)
    (dirty : List (Nat × Nat × Nat) := cellDirty) : Cut2 where
  i := i
  rs := r
  regs := (.rsp, .ptr 0 8) :: regs ++ [(.r15, .var 15)]
  words := ws
  aliases := al
  bounds := cellOs.map fun o ↦ alignFactAt 0 o 16
  dirty := dirty
  born := born
  ro := ro
  ret := ret

/-- `a2`'s `u32` (R12, from 6627 on). -/
abbrev r12C : Sym := .un .trunc .W32 (.var 63)

/-! ## The event -/

/-- `.LBB520_1069`, the event to push: RDI the segment; `grow_one<Event>` returns at 6607. -/
def evS : Cut2 := mkC 6600 rsC [(.rdi, .ptr 1 0)] cellWE (ret := 6607)

/-- `.LBB520_1071`, the events' `Vec` with room: RBX the length (ghost 38). -/
def evR : Cut2 := mkC 6607 rsC [(.rbx, .var 38)] cellWE

/-- Directive 6612, the new event's 32 bytes (region 2, ghost 23) new, born. -/
def evSl : Cut2 :=
  mkC 6612 (rsC ++ [(23, 32)])
    [(.rbx, .var 38), (.rax, .var 39), (.rcx, .bin .shl .W64 (.var 38) (.lit 5)),
      (.rdi, .ptr 1 0)] cellWE [(mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5)), 2, 0)]
    (born := [2])

/-- `.LBB520_1072`, the event done: RDI the segment, RSI `a2`'s 8 bytes, R9 `a3`'s `u32`. -/
def pre2 : Cut2 :=
  mkC 6622 rsC [(.rdi, .ptr 1 0), (.rsi, .var 63), (.r9, .un (.bytes 0 4) .W64 (.var 56))]
    cellWE

/-! ## The slot of `a2` -/

/-- `.LBB520_1072` re-based: ECX, EDX the first own range; R9 `a3`; `over` returns at 6995. -/
def sl2 : Cut2 :=
  mkC 6622 rsC [(.rdi, .ptr 1 0), (.rsi, .var 63), (.rcx, .un (.bytes 0 4) .W64 (.var 40)),
    (.rdx, .un (.bytes 0 4) .W64 (.var 41)), (.r9, .var 56)] (cellWS ++ segWC) (ret := 6995)

/-- Directive 6642, the own page's slot (region 2, ghost 21): RDI the page table, RSI the page's
index (ghost 37), RAX the cell's offset (ghost 36), R8 the segment. -/
def pg2 : Cut2 :=
  mkC 6642 (rsC ++ [(21, 8)])
    [(.rdi, .var 45), (.rsi, .var 37), (.rax, .var 36), (.r8, .ptr 1 0), (.r12, r12C),
      (.r9, .var 56)] cellWS [(mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8)), 2, 0)]
    (ro := [2])

/-- Directive 6995, back from `over`: the cell (region 2, ghost 22) at RAX, born. -/
def ov2 : Cut2 :=
  mkC 6995 (rsC ++ [(22, 32)]) [(.rax, .ptr 2 0), (.r12, r12C)] cellWS (born := [2])
    (dirty := cellDirty ++ [(2, 0, 32)])

/-- `.LBB520_1143`, `a2`'s slot's cell (region 2, ghost 22) at RAX, born. -/
def c2 : Cut2 :=
  mkC 6999 (rsC ++ [(22, 32)]) [(.rdi, .ptr 1 0), (.rax, .ptr 2 0), (.r12, r12C),
    (.r9, .var 56)] cellWS (born := [2]) (dirty := cellDirty ++ [(2, 0, 32)])

/-- Directive 7005, `c2` read: its word at `528(%rsp)` (ghosts 24 to 26), its state in EBP
(ghost 27). -/
def rd2 : Cut2 :=
  mkC 7005 rsC [(.rdi, .ptr 1 0), (.rbp, .var 27), (.r12, r12C), (.r9, .var 56)]
    (cellWS ++ [⟨0, 536, 8, .var 24⟩, ⟨0, 544, 8, .var 25⟩, ⟨0, 552, 8, .var 26⟩])

/-! ## The slot of `a3` -/

/-- Directive 7005 re-based: ECX, EDX the first own range, EBP `c2`'s state (ghost 67); `over`
returns at 7124. -/
def a3t : Cut2 :=
  mkC 7005 rsC [(.rdi, .ptr 1 0), (.rcx, .un (.bytes 0 4) .W64 (.var 40)),
    (.rdx, .un (.bytes 0 4) .W64 (.var 41)), (.rbp, .var 67), (.r12, r12C), (.r9, .var 56)]
    (cellWS ++ c2W ++ segWC) (ret := 7124)

/-- Directive 7023, the own page's slot (region 2, ghost 21): RDX the page table, RCX the page's
index (ghost 37), RAX the cell's offset (ghost 36). -/
def pg3 : Cut2 :=
  mkC 7023 (rsC ++ [(21, 8)])
    [(.rdi, .ptr 1 0), (.rdx, .var 45), (.rcx, .var 37), (.rax, .var 36), (.rbp, .var 67),
      (.r12, r12C), (.r9, .var 56)] (cellWS ++ c2W)
    [(mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8)), 2, 0)] (ro := [2])

/-- Directive 7124, back from `over`: the cell (region 2, ghost 22) at RAX, born. -/
def ov3 : Cut2 :=
  mkC 7124 (rsC ++ [(22, 32)]) [(.rax, .ptr 2 0), (.rbp, .var 67), (.r12, r12C)]
    (cellWS ++ c2W) (born := [2]) (dirty := cellDirty ++ [(2, 0, 32)])

/-- `.LBB520_1171`, `a3`'s slot's cell (region 2, ghost 22) at RAX, born. -/
def c3 : Cut2 :=
  mkC 7126 (rsC ++ [(22, 32)]) [(.rdi, .ptr 1 0), (.rax, .ptr 2 0), (.rbp, .var 67),
    (.r12, r12C), (.r9, .var 56)] (cellWS ++ c2W) (born := [2])
    (dirty := cellDirty ++ [(2, 0, 32)])

/-- A tail's entry (`e33` 7133, `e32` 7153, `eL` 7194): `c2`'s word at `528(%rsp)`, `c3`'s at
`192(%rsp)`. -/
def tailCut (i : Nat) : Cut2 :=
  mkC i rsC [(.rdi, .ptr 1 0), (.r12, r12C), (.r9, .var 56)] (cellWS ++ c2W ++ c3W)

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write
