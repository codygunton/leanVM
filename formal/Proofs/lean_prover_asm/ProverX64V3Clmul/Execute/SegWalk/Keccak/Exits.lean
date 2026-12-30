module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.HintExits
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Contract
public meta import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.HeadWalk
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64): its error exits to the walk's

From each of the handler's error exits (`errExits`) the code copies the error at `errOff e` to the
result and goes on to the walk's error exit (10251):

- `.LBB520_1551` (9604, the error at `528(%rsp)`), through `.LBB520_1552` (9608): its first word
  from RCX, its `u32` at `8` from EAX (`ErrExitRegs`), the rest from the frame's `540..632`;
- `.LBB520_854` (9616, at `848(%rsp)`), through `.LBB520_1669` (9620): RAX and R14D, the rest
  from `860..952`;
- `.LBB520_1609` (10166, at `1536(%rsp)`): RAX and EBX, the rest from `1548..1640`;
- `.LBB520_1674` (10506, at `528(%rsp)`): RAX and ECX, the rest from `540..632`;
- 9637 (at `528(%rsp)`, after the `KeccakInput` fault's `ExecError::new`) and 10485 (at
  `1936(%rsp)`, after `{closure#20}`), both through `.LBB520_1576` (9814): all 104 bytes from the
  frame, 10485's through its scratch `944` and `1536..1640`;
- `.LBB520_1678` (10534, at `528(%rsp)`), through `.LBB520_1681` (10562): its first word from RBX,
  the rest from the frame (its words `8` to `24` reloaded, its bytes from `32` through the scratch
  `1536..1608`);
- `.LBB520_1681` (10562, at `528(%rsp)`, where `.LBB520_1679` goes after freeing the placed cells'
  block): its words `0` to `24` from RBX, R14, R12, R13, its bytes from `32` from `1536..1608`,
  which hold the error's (`ErrExitRegs`).

`exits_ok`: each is `Loop.ExitOk`, through its scratch (`exitScratch`). `fwOffs_free`: the
handler's frame writes miss the loop's kept bytes (`Loop.FwFree`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.Loop
open ProverX64V3Clmul.Execute.SegWalk.Arith (get_of_wordAt byteOf_trunc32)

@[expose] public section

/-- The exits' jumps: each copy's to `.LBB520_1616` (10251), `.LBB520_1551`'s fall into
`.LBB520_1552`, `.LBB520_854`'s into `.LBB520_1669`, 9637's and 10485's to `.LBB520_1576` (9643
and 10496 to 9814), `.LBB520_1678`'s to `.LBB520_1681` (10545 to 10562). -/
def exitJt : List (Nat × Nat) :=
  [(9615, 10251), (9627, 10251), (10176, 10251), (10516, 10251), (9643, 9814), (10496, 9814),
    (9818, 10251), (10545, 10562), (10574, 10251)]

/-- Each exit's scratch, ranges `(offset, bytes)` from `R`: 10485's copies at `944` and `1536`,
10534's at `1536`. -/
def exitScratch : Nat → List (Nat × Nat)
  | 10485 => [(944, 8), (1536, 104)]
  | 10534 => [(1536, 72)]
  | _ => []

end

set_option Elab.async false

sym_walk wk9604 := run code exitJt [10251] 9604 hSA
sym_walk wk9616 := run code exitJt [10251] 9616 hSA
sym_walk wk10166 := run code exitJt [10251] 10166 hSA
sym_walk wk10506 := run code exitJt [10251] 10506 hSA
sym_walk wk9637 := run code exitJt [10251] 9637 hSA
sym_walk wk10485 := run code exitJt [10251] 10485 hSA
sym_walk wk10534 := run code exitJt [10251] 10534 hSA
sym_walk wk10562 := run code exitJt [10251] 10562 hSA

public section

theorem wk9604_leaves : run code exitJt [10251] 9604 hSA = some [⟨[], wk9604.S0, .at 10251⟩] := by
  rw [wk9604]
theorem wk9616_leaves : run code exitJt [10251] 9616 hSA = some [⟨[], wk9616.S0, .at 10251⟩] := by
  rw [wk9616]
theorem wk10166_leaves :
    run code exitJt [10251] 10166 hSA = some [⟨[], wk10166.S0, .at 10251⟩] := by
  rw [wk10166]
theorem wk10506_leaves :
    run code exitJt [10251] 10506 hSA = some [⟨[], wk10506.S0, .at 10251⟩] := by
  rw [wk10506]
theorem wk9637_leaves : run code exitJt [10251] 9637 hSA = some [⟨[], wk9637.S0, .at 10251⟩] := by
  rw [wk9637]
theorem wk10485_leaves :
    run code exitJt [10251] 10485 hSA = some [⟨[], wk10485.S0, .at 10251⟩] := by
  rw [wk10485]
theorem wk10534_leaves :
    run code exitJt [10251] 10534 hSA = some [⟨[], wk10534.S0, .at 10251⟩] := by
  rw [wk10534]
theorem wk10562_leaves :
    run code exitJt [10251] 10562 hSA = some [⟨[], wk10562.S0, .at 10251⟩] := by
  rw [wk10562]

/-- **A leaf copying the error at `b` from registers**: the result's first word from `w`, its
`u32` at `8` from `v`, the rest from region `0`'s `b + 20` on; RSP and R15 kept. -/
abbrev RegExitAtS (S : SState) (w : Reg64) (v : Sym) (b : Nat) : Prop :=
  (∀ i < 8, findWrite 1 (0 + i) S.mem = some (.reg w, i)) ∧
    (∀ i < 4, findWrite 1 (8 + i) S.mem = some (v, i)) ∧
    WalkMem.copiesAt S.mem 1 12 92 (b + 8 + 12) = true ∧ writesWithin S [(1, 0, 104)] = true ∧
    S.reg .rsp = some (.ptr 0 8) ∧ S.reg .r15 = some (.reg .r15)

theorem wk9604_S0 : RegExitAtS wk9604.S0 .rcx (.un .trunc .W32 (.reg .rax)) 528 := by
  decide +kernel
theorem wk9616_S0 : RegExitAtS wk9616.S0 .rax (.un .trunc .W32 (.reg .r14)) 848 := by
  decide +kernel
theorem wk10166_S0 : RegExitAtS wk10166.S0 .rax (.un .trunc .W32 (.reg .rbx)) 1536 := by
  decide +kernel
theorem wk10506_S0 : RegExitAtS wk10506.S0 .rax (.un .trunc .W32 (.reg .rcx)) 528 := by
  decide +kernel
theorem wk9637_S0 :
    WalkMem.copiesAt wk9637.S0.mem 1 0 104 536 = true ∧
      writesWithin wk9637.S0 [(1, 0, 104)] = true ∧
      wk9637.S0.reg .rsp = some (.ptr 0 8) ∧ wk9637.S0.reg .r15 = some (.reg .r15) := by
  decide +kernel
theorem wk10485_S0 :
    WalkMem.copiesAt wk10485.S0.mem 1 0 104 1944 = true ∧
      writesWithin wk10485.S0 ((1, 0, 104) :: (exitScratch 10485).map scLim) = true ∧
      wk10485.S0.reg .rsp = some (.ptr 0 8) ∧ wk10485.S0.reg .r15 = some (.reg .r15) := by
  decide +kernel
theorem wk10534_S0 :
    (∀ i < 8, findWrite 1 (0 + i) wk10534.S0.mem = some (.reg .rbx, i)) ∧
      WalkMem.copiesAt wk10534.S0.mem 1 8 96 544 = true ∧
      writesWithin wk10534.S0 ((1, 0, 104) :: (exitScratch 10534).map scLim) = true ∧
      wk10534.S0.reg .rsp = some (.ptr 0 8) ∧ wk10534.S0.reg .r15 = some (.reg .r15) := by
  decide +kernel
theorem wk10562_S0 :
    (∀ i < 8, findWrite 1 (0 + i) wk10562.S0.mem = some (.reg .rbx, i)) ∧
      (∀ i < 8, findWrite 1 (8 + i) wk10562.S0.mem = some (.reg .r14, i)) ∧
      (∀ i < 8, findWrite 1 (16 + i) wk10562.S0.mem = some (.reg .r12, i)) ∧
      (∀ i < 8, findWrite 1 (24 + i) wk10562.S0.mem = some (.reg .r13, i)) ∧
      WalkMem.copiesAt wk10562.S0.mem 1 32 72 1544 = true ∧
      writesWithin wk10562.S0 [(1, 0, 104)] = true ∧
      wk10562.S0.reg .rsp = some (.ptr 0 8) ∧ wk10562.S0.reg .r15 = some (.reg .r15) := by
  decide +kernel

/-! ## The words copied from registers -/

section
variable [Kraken.Labels] {c : Ctx} {s : LS} {m m' : MachineData} {S : SState}

/-- **A result's word from a register**: a leaf writing the result's bytes `d` to `d + 8` from `w`,
`w` the word at `a`. -/
theorem res_wordAt (hm : Match (c.env m [] [] 0) S m') {d : Nat} {w : Reg64} {a : BitVec 64}
    (hax : ∀ i < 8, findWrite 1 (d + i) S.mem = some (.reg w, i)) (hd : d + 8 ≤ 104)
    (hw : WordAt m.dmem a 8 (reg m w).toNat) :
    ∀ i < 8, m'.dmem.get? (c.res + BitVec.ofNat 64 (d + i)) = m.dmem.get? (a + BitVec.ofNat 64 i) := by
  have hb1 : (c.env m [] [] 0).regions[1]? = some (c.res, walkResBytes) := rfl
  intro i hi
  rw [WalkMem.Match.reg_bytes hm hb1 (by exact hd) hax i hi, bytes_of_wordAt hw i hi]
  rfl

end

/-- Two offsets from `R`, added. -/
theorem off_add (R : BitVec 64) (a b : Nat) :
    R + BitVec.ofNat 64 a + BitVec.ofNat 64 b = R + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-! ## The exits -/

variable [Host] {E : RunCfg} {k : Nat}

/-- **An exit copying the error at `b` from registers** reaches the walk's error exit: its leaf
(`RegExitAtS`, its first word from `w`, its `u32` from the low half of `r`), the registers the
error's (`ErrExitRegs`' `WordAt`s). -/
theorem exit_regsAt (hE : E.Ok) (hpl : Placed code k) {e b : Nat} {w r : Reg64} {S : SState}
    (hb : errOff e = b) (hbF : b + 8 + 12 + 92 ≤ frameRegBytes)
    (hl : run code exitJt [10251] e hSA = some [⟨[], S, .at 10251⟩])
    (hS : RegExitAtS S w (.un .trunc .W32 (.reg r)) b)
    (hregs : ∀ (oc : OpCtx) (m : MachineData), ErrExitRegs oc e m →
      WordAt m.dmem (oc.R + BitVec.ofNat 64 b) 8 (reg m w).toNat ∧
        WordAt m.dmem (oc.R + BitVec.ofNat 64 (b + 8)) 4 ((reg m r).setWidth 32).toNat) :
    ExitOk E k e [] := by
  obtain ⟨hax, hw8, hcp, hww, hrsp, hr15⟩ := hS
  refine exit_of_leaf hE hpl [] hl hrsp hr15 hww fun c s oc m m' hR h hr hm ↦ ?_
  obtain ⟨h0, h8⟩ := hregs oc m hr
  rw [hR] at h0 h8
  rw [hb]
  exact res_regsAt (b := b) h hm hax hw8 hcp hbF h0 fun i hi ↦
    ((get_of_wordAt h8 hi).trans (congrArg some (byteOf_trunc32 _ i)).symm).symm

theorem exit_9604 (hE : E.Ok) (hpl : Placed code k) : ExitOk E k 9604 [] :=
  exit_regsAt hE hpl rfl (by decide) wk9604_leaves wk9604_S0 fun _ _ h ↦ h
theorem exit_9616 (hE : E.Ok) (hpl : Placed code k) : ExitOk E k 9616 [] :=
  exit_regsAt hE hpl rfl (by decide) wk9616_leaves wk9616_S0 fun _ _ h ↦ h
theorem exit_10166 (hE : E.Ok) (hpl : Placed code k) : ExitOk E k 10166 [] :=
  exit_regsAt hE hpl rfl (by decide) wk10166_leaves wk10166_S0 fun _ _ h ↦ h
theorem exit_10506 (hE : E.Ok) (hpl : Placed code k) : ExitOk E k 10506 [] :=
  exit_regsAt hE hpl rfl (by decide) wk10506_leaves wk10506_S0 fun _ _ h ↦ h

/-- **After the `KeccakInput` fault's `ExecError::new`** (9637), the error at `528(%rsp)` copied
through `.LBB520_1576`. -/
theorem exit_9637 (hE : E.Ok) (hpl : Placed code k) : ExitOk E k 9637 [] := by
  obtain ⟨hcp, hww, hrsp, hr15⟩ := wk9637_S0
  refine exit_of_leaf hE hpl [] wk9637_leaves hrsp hr15 hww fun c s oc m m' hR h hregs hm i hi ↦ ?_
  change _ = m.dmem.get? (c.R + BitVec.ofNat 64 528 + BitVec.ofNat 64 i)
  have := res_copyAt (b := 528) h hm (o := 0) (n := 104) hcp (by decide) (by decide) i hi
  rwa [Nat.zero_add] at this

/-- **After `{closure#20}`** (10485), the error at `1936(%rsp)` copied through `.LBB520_1576`,
through the scratch `944` and `1536..1640`. -/
theorem exit_10485 (hE : E.Ok) (hpl : Placed code k) : ExitOk E k 10485 (exitScratch 10485) := by
  obtain ⟨hcp, hww, hrsp, hr15⟩ := wk10485_S0
  refine exit_of_leaf hE hpl (exitScratch 10485) wk10485_leaves hrsp hr15 hww
    fun c s oc m m' hR h hregs hm i hi ↦ ?_
  change _ = m.dmem.get? (c.R + BitVec.ofNat 64 1936 + BitVec.ofNat 64 i)
  have := res_copyAt (b := 1936) h hm (o := 0) (n := 104) hcp (by decide) (by decide) i hi
  rwa [Nat.zero_add] at this

/-- **`.LBB520_1678`** (10534), the error at `528(%rsp)`, its first word in RBX, through
`.LBB520_1681` and the scratch `1536..1608`. -/
theorem exit_10534 (hE : E.Ok) (hpl : Placed code k) : ExitOk E k 10534 (exitScratch 10534) := by
  obtain ⟨hax, hcp, hww, hrsp, hr15⟩ := wk10534_S0
  refine exit_of_leaf hE hpl (exitScratch 10534) wk10534_leaves hrsp hr15 hww
    fun c s oc m m' hR h hregs hm i hi ↦ ?_
  change _ = m.dmem.get? (c.R + BitVec.ofNat 64 528 + BitVec.ofNat 64 i)
  have h0 : WordAt m.dmem (c.R + BitVec.ofNat 64 528) 8 (reg m .rbx).toNat := by
    rw [← hR]; exact hregs
  rcases Nat.lt_or_ge i 8 with h8 | h8
  · have := res_wordAt hm (d := 0) hax (by decide) h0 i h8
    rwa [Nat.zero_add] at this
  · have := res_copyAt (b := 528) h hm (o := 8) (n := 96) hcp (by decide) (by decide) (i - 8)
      (by have : errBytes = 104 := rfl; omega)
    rwa [show 8 + (i - 8) = i by omega] at this

/-- **`.LBB520_1681`** (10562), the error at `528(%rsp)`: its words `0` to `24` in RBX, R14, R12,
R13, its bytes from `32` at `1536..1608`. -/
theorem exit_10562 (hE : E.Ok) (hpl : Placed code k) : ExitOk E k 10562 [] := by
  obtain ⟨h0, h1, h2, h3, hcp, hww, hrsp, hr15⟩ := wk10562_S0
  refine exit_of_leaf hE hpl [] wk10562_leaves hrsp hr15 hww fun c s oc m m' hR h hregs hm i hi ↦ ?_
  change _ = m.dmem.get? (c.R + BitVec.ofNat 64 528 + BitVec.ofNat 64 i)
  obtain ⟨w0, w1, w2, w3, hcp'⟩ := hregs
  rw [hR] at w0 w1 w2 w3 hcp'
  have word : ∀ {d : Nat} {w : Reg64}, (∀ i < 8, findWrite 1 (d + i) wk10562.S0.mem =
      some (.reg w, i)) → d + 8 ≤ 32 →
      WordAt m.dmem (c.R + BitVec.ofNat 64 (528 + d)) 8 (reg m w).toNat →
      ∀ j < 8, m'.dmem.get? (c.res + BitVec.ofNat 64 (d + j)) =
        m.dmem.get? (c.R + BitVec.ofNat 64 528 + BitVec.ofNat 64 (d + j)) := by
    intro d w hax hd hw j hj
    rw [res_wordAt hm hax (by omega) hw j hj, off_add c.R (528 + d) j, off_add c.R 528 (d + j),
      Nat.add_assoc]
  rcases Nat.lt_or_ge i 32 with h32 | h32
  · rcases Nat.lt_or_ge i 8 with h8 | h8
    · have := word (d := 0) h0 (by decide) w0 i h8
      rwa [Nat.zero_add] at this
    rcases Nat.lt_or_ge i 16 with h16 | h16
    · have := word (d := 8) h1 (by decide) w1 (i - 8) (by omega)
      rwa [show 8 + (i - 8) = i by omega] at this
    rcases Nat.lt_or_ge i 24 with h24 | h24
    · have := word (d := 16) h2 (by decide) w2 (i - 16) (by omega)
      rwa [show 16 + (i - 16) = i by omega] at this
    · have := word (d := 24) h3 (by decide) w3 (i - 24) (by omega)
      rwa [show 24 + (i - 24) = i by omega] at this
  · have hE : errBytes = 104 := rfl
    have := res_copyAt (b := 1504) h hm (o := 32) (n := 72) hcp (by decide) (by decide) (i - 32)
      (by omega)
    rw [show 32 + (i - 32) = i by omega] at this
    rw [this, off_add c.R 1504 i, show 1504 + i = 1536 + (i - 32) by omega,
      ← off_add c.R 1536 (i - 32), hcp' (i - 32) (by omega), off_add c.R 560 (i - 32),
      show 560 + (i - 32) = 528 + i by omega, ← off_add c.R 528 i]

/-- **Every error exit of `KECCAK` reaches the walk's**, through its scratch. -/
theorem exits_ok (hE : E.Ok) (hpl : Placed code k) : ∀ e ∈ errExits, ExitOk E k e (exitScratch e) := by
  intro e he
  simp only [errExits, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [exit_9604 hE hpl, exit_9616 hE hpl, exit_9637 hE hpl, exit_10485 hE hpl, exit_10506 hE hpl,
    exit_10166 hE hpl, exit_10534 hE hpl, exit_10562 hE hpl]

end

/-- The handler's frame writes miss the loop's kept bytes (`Loop.KeepB`), so `op_post`'s `FwFree`
check passes. -/
theorem fwOffs_free : FwFree fwOffs = true := by decide

/-- The exits' scratch misses the loop's kept bytes. -/
theorem exitScratch_free : ∀ e ∈ errExits, FwFree (exitScratch e) = true := by decide

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Keccak.exits_ok

end ProverX64V3Clmul.Execute.SegWalk.Keccak
