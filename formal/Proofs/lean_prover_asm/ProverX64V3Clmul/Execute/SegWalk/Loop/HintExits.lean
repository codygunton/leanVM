module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Exits
public meta import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.HeadWalk
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Segment>`'s hint handlers (x86-64): their error exits to the walk's

Each copies the error at `192(%rsp)` to the result, then goes on to the walk's error exit (10251):

- `.LBB520_1567` (9716), `FrameAddress`'s and `CellAddress`'s, through `.LBB520_1552` (9608): its
  first word from RCX, its `u32` at `8` from EAX (`ErrExitRegs`), the rest from the frame's
  `204..296`;
- `.LBB520_1550` (9593), the allocations', the witness hints' and the bit and limb hints': its
  first word from RAX, its `u32` from EBX, the rest from the frame's `204..296`;
- `.LBB520_1602` (10079), `WitnessHeap`'s: its first word from RAX, its `u32` from EDX, the rest
  from the frame's `204..296`;
- `.LBB520_1586` (9580), the bit and limb hints': all 104 bytes from the frame;
- `.LBB520_1611` (10190), `BitDecomposeExp`'s and `DigitDecomposeExp`'s: all 104 bytes from the
  frame, from `hSX`, which knows `192(%rsp)` 16-aligned (`vmovaps`, `al200_ok`);
- `.LBB520_794` (9896), `AllocDyn`'s, the error at `848(%rsp)` (`errOff`), through
  `.LBB520_1556` (9901): its first word from RAX, its `u32` from R12D, the rest from the frame's
  `860..952` (`res_regsAt`, `res_copyAt`: `res_regs`, `res_copy` for an error at any offset);
- `.LBB520_1615` (10233), `PutKit`'s: all 104 bytes from the frame, its last 80 through the
  frame's scratch `528..608`, the exit's `ExitOk` scratch;
- `.LBB520_1580` (9849), the witness hints' after a failed `Stream::pop`: all 104 bytes from the
  frame;
- 9874 (in `.LBB520_1581`, after its `ExecError::new`), `AllocArm`'s: all 104 bytes from the frame;
- `.LBB520_1668` (10464), `Jump`'s, through `.LBB520_1669` (9620): its first word from RAX, its
  `u32` from R14D, the rest from the frame's `204..296`;
- `.LBB520_1600` (10053), `Jump`'s after a read's fault: all 104 bytes from the frame, from `hSX`
  (`vmovaps` from `192(%rsp)`).

`exit_9716`, `exit_9593`, `exit_9580`, `exit_10190`, `exit_9896`, `exit_10233`, `exit_9849`,
`exit_9874`, `exit_10464`, `exit_10053`, `exit_10079`: each is `ExitOk`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.Arith (RegExitS res_regs res_copy get_of_wordAt byteOf_trunc32)

@[expose] public section

/-- The exits' jumps: `.LBB520_1567`'s to `.LBB520_1552` (9720 to 9608), `.LBB520_1668`'s to
`.LBB520_1669` (10468 to 9620), and each copy's to `.LBB520_1616` (10251). -/
def hintExitJt : List (Nat × Nat) := [(9720, 9608), (9615, 10251), (9603, 10251), (9592, 10251),
  (10200, 10251), (9908, 10251), (9861, 10251), (9883, 10251), (10468, 9620), (9627, 10251),
  (10065, 10251), (10089, 10251)]

/-- `hSA` knowing `192(%rsp)` (region `0`'s `200`) 16-aligned. -/
def hSX : SState := handlerS [] [] [] [] [] [] [alignFactAt 0 200 16]

end

set_option Elab.async false

sym_walk wx9716 := run code hintExitJt [10251] 9716 hSA
sym_walk wx9593 := run code hintExitJt [10251] 9593 hSA
sym_walk wx9580 := run code hintExitJt [10251] 9580 hSA
sym_walk wx10190 := run code hintExitJt [10251] 10190 hSX
sym_walk wx9896 := run code hintExitJt [10251] 9896 hSA
sym_walk wx10233 := run code hintExitJt [10251] 10233 hSA
sym_walk wx9849 := run code hintExitJt [10251] 9849 hSA
sym_walk wx9874 := run code hintExitJt [10251] 9874 hSA
sym_walk wx10464 := run code hintExitJt [10251] 10464 hSA
sym_walk wx10053 := run code hintExitJt [10251] 10053 hSX
sym_walk wx10079 := run code hintExitJt [10251] 10079 hSA

public section

theorem wx9716_leaves : run code hintExitJt [10251] 9716 hSA = some [⟨[], wx9716.S0, .at 10251⟩] := by
  rw [wx9716]

theorem wx9593_leaves : run code hintExitJt [10251] 9593 hSA = some [⟨[], wx9593.S0, .at 10251⟩] := by
  rw [wx9593]

theorem wx9580_leaves : run code hintExitJt [10251] 9580 hSA = some [⟨[], wx9580.S0, .at 10251⟩] := by
  rw [wx9580]

theorem wx10190_leaves :
    run code hintExitJt [10251] 10190 hSX = some [⟨[], wx10190.S0, .at 10251⟩] := by
  rw [wx10190]

theorem wx9896_leaves :
    run code hintExitJt [10251] 9896 hSA = some [⟨[], wx9896.S0, .at 10251⟩] := by
  rw [wx9896]

theorem wx10233_leaves :
    run code hintExitJt [10251] 10233 hSA = some [⟨[], wx10233.S0, .at 10251⟩] := by
  rw [wx10233]

theorem wx9849_leaves : run code hintExitJt [10251] 9849 hSA = some [⟨[], wx9849.S0, .at 10251⟩] := by
  rw [wx9849]

theorem wx9874_leaves : run code hintExitJt [10251] 9874 hSA = some [⟨[], wx9874.S0, .at 10251⟩] := by
  rw [wx9874]

theorem wx10464_leaves :
    run code hintExitJt [10251] 10464 hSA = some [⟨[], wx10464.S0, .at 10251⟩] := by
  rw [wx10464]

theorem wx10053_leaves :
    run code hintExitJt [10251] 10053 hSX = some [⟨[], wx10053.S0, .at 10251⟩] := by
  rw [wx10053]

theorem wx10079_leaves :
    run code hintExitJt [10251] 10079 hSA = some [⟨[], wx10079.S0, .at 10251⟩] := by
  rw [wx10079]

theorem wx10464_S0 : RegExitS wx10464.S0 .rax (.un .trunc .W32 (.reg .r14)) := by decide +kernel
theorem wx10079_S0 : RegExitS wx10079.S0 .rax (.un .trunc .W32 (.reg .rdx)) := by decide +kernel
theorem wx10053_S0 : CopyS wx10053.S0 := by decide +kernel
theorem wx9849_S0 : CopyS wx9849.S0 := by decide +kernel
theorem wx9874_S0 : CopyS wx9874.S0 := by decide +kernel
theorem wx9716_S0 : RegExitS wx9716.S0 .rcx (.un .trunc .W32 (.reg .rax)) := by decide +kernel
theorem wx9593_S0 : RegExitS wx9593.S0 .rax (.un .trunc .W32 (.reg .rbx)) := by decide +kernel
theorem wx9580_S0 : CopyS wx9580.S0 := by decide +kernel
theorem wx10190_S0 : CopyS wx10190.S0 := by decide +kernel
theorem wx9896_S0 :
    (∀ i < 8, findWrite 1 (0 + i) wx9896.S0.mem = some (.reg .rax, i)) ∧
      (∀ i < 4, findWrite 1 (8 + i) wx9896.S0.mem = some (.un .trunc .W32 (.reg .r12), i)) ∧
      WalkMem.copiesAt wx9896.S0.mem 1 12 92 868 = true ∧
      writesWithin wx9896.S0 [(1, 0, 104)] = true ∧
      wx9896.S0.reg .rsp = some (.ptr 0 8) ∧ wx9896.S0.reg .r15 = some (.reg .r15) := by
  decide +kernel
theorem wx10233_S0 :
    WalkMem.copiesAt wx10233.S0.mem 1 0 104 200 = true ∧
      writesWithin wx10233.S0 ((1, 0, 104) :: [(528, 80)].map scLim) = true ∧
      wx10233.S0.reg .rsp = some (.ptr 0 8) ∧ wx10233.S0.reg .r15 = some (.reg .r15) := by
  decide +kernel

/-! ## An error at any offset -/

/-- `hSX`'s alignment bound: `R + 192` 16-aligned. -/
theorem al200_ok {R : BitVec 64} (h : R.toNat % 16 = 0) :
    ((R - 8#64 + BitVec.ofInt 64 ((200 : Nat) : Int)) &&& BitVec.ofNat 64 (16 - 1)).toNat < 1 := by
  have e : R - 8#64 + BitVec.ofInt 64 ((200 : Nat) : Int) = R + 192#64 := by
    rw [show BitVec.ofInt 64 ((200 : Nat) : Int) = 8#64 + 192#64 from rfl, ← BitVec.add_assoc,
      BitVec.sub_add_cancel]
  rw [e, BitVec.toNat_and, BitVec.toNat_add, show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 4 ∣ 2 ^ 64), Nat.add_mod,
    show R.toNat % 2 ^ 4 = 0 from h]
  decide

/-- The loop matches `hSX`. -/
theorem On.matchX [Kraken.Labels] {c : Ctx} {s : LS} {m : MachineData} (h : On c s m)
    {ret : BitVec 64} : Match (c.env m [] [] ret) hSX m :=
  h.handler_match (fun _ h ↦ absurd h List.not_mem_nil) (fun q hq ↦ by
      rw [List.mem_singleton.1 hq]
      show (BinOp.apply .and .W64 ((c.env m [] [] ret).base 0 + BitVec.ofInt 64 ((200 : Nat) : Int))
        (BitVec.ofNat 64 (16 - 1))).toNat < 1
      rw [c.env_base c.loopRegs_frame]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact al200_ok h.align)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil)

/-- `R + b + j` is the frame's offset `b + 8 + j` from `R - 8`. -/
theorem res_addrAt (c : Ctx) (b j : Nat) :
    c.R - 8#64 + BitVec.ofNat 64 (b + 8 + j) = c.R + BitVec.ofNat 64 b + BitVec.ofNat 64 j := by
  rw [show b + 8 + j = (b + j) + 8 by omega, c.slot_eq, Ctx.slot, BitVec.add_assoc,
    ← BitVec.ofNat_add]

section
variable [Kraken.Labels] {c : Ctx} {s : LS} {m m' : MachineData} {S : SState}

/-- **The frame's bytes copied** from region `0`'s `b + 8 + o` to the result's `o`: those of the
error at `b(%rsp)` (`Arith.res_copy` at `192`). -/
theorem res_copyAt (h : On c s m) (hm : Match (c.env m [] [] 0) S m') {b o n : Nat}
    (hcp : WalkMem.copiesAt S.mem 1 o n (b + 8 + o) = true) (hn : o + n ≤ 104)
    (hb : b + 8 + o + n ≤ frameRegBytes) :
    ∀ i < n, m'.dmem.get? (c.res + BitVec.ofNat 64 (o + i)) =
      m.dmem.get? (c.R + BitVec.ofNat 64 b + BitVec.ofNat 64 (o + i)) := by
  have hb1 : (c.env m [] [] 0).regions[1]? = some (c.res, walkResBytes) := rfl
  have hb0 : (c.env m [] [] 0).base 0 = c.R - 8#64 := Ctx.env_base c.loopRegs_frame
  have hmapF := (h.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).1
  have hcopy := WalkMem.Match.copy_bytes hm hcp hb1 (by exact hn) fun i (hi : i < n) ↦ by
    rw [hb0]; exact hmapF (b + 8 + o + i) (show b + 8 + o + i < frameRegBytes by omega)
  intro i hi
  rw [hcopy i hi, hb0, show b + 8 + o + i = b + 8 + (o + i) by omega, res_addrAt]
  rfl

/-- **The error at `b(%rsp)` copied from registers**: an exit's leaf writing the result's first
word from `w`, its `u32` at `8` from `v`, the rest from region `0`'s `b + 20` on; the error's
first word in `w`, its `u32` at `8` the bytes of `v` (`Arith.res_regs` at `192`). -/
theorem res_regsAt (h : On c s m) (hm : Match (c.env m [] [] 0) S m') {b : Nat} {w : Reg64}
    {v : Sym} (hax : ∀ i < 8, findWrite 1 (0 + i) S.mem = some (.reg w, i))
    (hw8 : ∀ i < 4, findWrite 1 (8 + i) S.mem = some (v, i))
    (hcp : WalkMem.copiesAt S.mem 1 12 92 (b + 8 + 12) = true)
    (hb : b + 8 + 12 + 92 ≤ frameRegBytes)
    (hb0 : WordAt m.dmem (c.R + BitVec.ofNat 64 b) 8 (reg m w).toNat)
    (hv : ∀ i < 4, some (Sym.byteOf (v.eval (c.env m [] [] 0)) i) =
      m.dmem.get? (c.R + BitVec.ofNat 64 (b + 8) + BitVec.ofNat 64 i)) :
    ∀ i < errBytes, m'.dmem.get? (c.res + BitVec.ofNat 64 i) =
      m.dmem.get? (c.R + BitVec.ofNat 64 b + BitVec.ofNat 64 i) := by
  have hb1 : (c.env m [] [] 0).regions[1]? = some (c.res, walkResBytes) := rfl
  intro i hi
  have hE : errBytes = 104 := rfl
  rcases Nat.lt_or_ge i 8 with h8 | h8
  · have e := WalkMem.Match.reg_bytes hm hb1 (d := 0) (n := 8) (by decide) hax i h8
    rw [Nat.zero_add] at e
    rw [e, bytes_of_wordAt hb0 i h8]
    rfl
  rcases Nat.lt_or_ge i 12 with h12 | h12
  · have e := hm.mem 1 c.res walkResBytes hb1 i (by have : walkResBytes = 104 := rfl; omega)
    rw [e, show i = 8 + (i - 8) by omega]
    unfold memByte
    rw [hw8 _ (by omega)]
    dsimp only
    rw [hv _ (by omega), BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add, show b + (8 + (i - 8)) = b + 8 + (i - 8) by omega]
  · have := res_copyAt h hm (b := b) (o := 12) (n := 92) hcp (by decide) hb (i - 12) (by omega)
    rwa [show 12 + (i - 12) = i by omega] at this

end

variable [Host] {E : RunCfg} {k : Nat}

/-- **`.LBB520_1567` reaches the walk's error exit.** -/
theorem exit_9716 (hE : E.Ok) (hpl : Placed code k) : ExitOk E k 9716 [] := by
  obtain ⟨-, -, -, hww, hrsp, hr15⟩ := wx9716_S0
  refine exit_of_leaf hE hpl [] wx9716_leaves hrsp hr15 hww fun c s oc m m' hR h hregs hm ↦ ?_
  obtain ⟨h192, h200⟩ := hregs
  rw [hR] at h192 h200
  exact res_regs h hm wx9716_S0 h192 fun i hi ↦
    ((get_of_wordAt h200 hi).trans (congrArg some (byteOf_trunc32 _ i)).symm).symm

/-- **`.LBB520_1550` reaches the walk's error exit.** -/
theorem exit_9593 (hE : E.Ok) (hpl : Placed code k) : ExitOk E k 9593 [] := by
  obtain ⟨-, -, -, hww, hrsp, hr15⟩ := wx9593_S0
  refine exit_of_leaf hE hpl [] wx9593_leaves hrsp hr15 hww fun c s oc m m' hR h hregs hm ↦ ?_
  obtain ⟨h192, h200⟩ := hregs
  rw [hR] at h192 h200
  exact res_regs h hm wx9593_S0 h192 fun i hi ↦
    ((get_of_wordAt h200 hi).trans (congrArg some (byteOf_trunc32 _ i)).symm).symm

/-- **`.LBB520_1602` reaches the walk's error exit.** -/
theorem exit_10079 (hE : E.Ok) (hpl : Placed code k) : ExitOk E k 10079 [] := by
  obtain ⟨-, -, -, hww, hrsp, hr15⟩ := wx10079_S0
  refine exit_of_leaf hE hpl [] wx10079_leaves hrsp hr15 hww fun c s oc m m' hR h hregs hm ↦ ?_
  obtain ⟨h192, h200⟩ := hregs
  rw [hR] at h192 h200
  exact res_regs h hm wx10079_S0 h192 fun i hi ↦
    ((get_of_wordAt h200 hi).trans (congrArg some (byteOf_trunc32 _ i)).symm).symm

/-- **`.LBB520_1586` reaches the walk's error exit.** -/
theorem exit_9580 (hE : E.Ok) (hpl : Placed code k) : ExitOk E k 9580 [] := by
  obtain ⟨hcp, hww, hrsp, hr15⟩ := wx9580_S0
  refine exit_of_leaf hE hpl [] wx9580_leaves hrsp hr15 hww fun c s oc m m' hR h hregs hm i hi ↦ ?_
  have := res_copy h hm (o := 0) (n := 104) hcp (by decide) i hi
  rwa [Nat.zero_add] at this

/-- **`.LBB520_794` reaches the walk's error exit**, the error at `848(%rsp)`. -/
theorem exit_9896 (hE : E.Ok) (hpl : Placed code k) : ExitOk E k 9896 [] := by
  obtain ⟨hax, hw8, hcp, hww, hrsp, hr15⟩ := wx9896_S0
  refine exit_of_leaf hE hpl [] wx9896_leaves hrsp hr15 hww fun c s oc m m' hR h hregs hm ↦ ?_
  obtain ⟨h848, h856⟩ := hregs
  rw [hR] at h848 h856
  exact res_regsAt (b := 848) h hm hax hw8 hcp (by decide) h848 fun i hi ↦
    ((get_of_wordAt h856 hi).trans (congrArg some (byteOf_trunc32 _ i)).symm).symm

/-- **`.LBB520_1611` reaches the walk's error exit.** -/
theorem exit_10190 (hE : E.Ok) (hpl : Placed code k) : ExitOk E k 10190 [] := by
  obtain ⟨hcp, hww, hrsp, hr15⟩ := wx10190_S0
  refine exit_of_leaf hE hpl [] wx10190_leaves hrsp hr15 hww (fun c s oc m m' hR h hregs hm i hi ↦ ?_)
    fun _ _ _ h ↦ h.matchX
  have := res_copy h hm (o := 0) (n := 104) hcp (by decide) i hi
  rwa [Nat.zero_add] at this

/-- **`.LBB520_1580` reaches the walk's error exit.** -/
theorem exit_9849 (hE : E.Ok) (hpl : Placed code k) : ExitOk E k 9849 [] := by
  obtain ⟨hcp, hww, hrsp, hr15⟩ := wx9849_S0
  refine exit_of_leaf hE hpl [] wx9849_leaves hrsp hr15 hww fun c s oc m m' hR h hregs hm i hi ↦ ?_
  have := res_copy h hm (o := 0) (n := 104) hcp (by decide) i hi
  rwa [Nat.zero_add] at this

/-- **9874 reaches the walk's error exit.** -/
theorem exit_9874 (hE : E.Ok) (hpl : Placed code k) : ExitOk E k 9874 [] := by
  obtain ⟨hcp, hww, hrsp, hr15⟩ := wx9874_S0
  refine exit_of_leaf hE hpl [] wx9874_leaves hrsp hr15 hww fun c s oc m m' hR h hregs hm i hi ↦ ?_
  have := res_copy h hm (o := 0) (n := 104) hcp (by decide) i hi
  rwa [Nat.zero_add] at this

/-- **`.LBB520_1668` reaches the walk's error exit**, through `.LBB520_1669`. -/
theorem exit_10464 (hE : E.Ok) (hpl : Placed code k) : ExitOk E k 10464 [] := by
  obtain ⟨-, -, -, hww, hrsp, hr15⟩ := wx10464_S0
  refine exit_of_leaf hE hpl [] wx10464_leaves hrsp hr15 hww fun c s oc m m' hR h hregs hm ↦ ?_
  obtain ⟨h192, h200⟩ := hregs
  rw [hR] at h192 h200
  exact res_regs h hm wx10464_S0 h192 fun i hi ↦
    ((get_of_wordAt h200 hi).trans (congrArg some (byteOf_trunc32 _ i)).symm).symm

/-- **`.LBB520_1600` reaches the walk's error exit.** -/
theorem exit_10053 (hE : E.Ok) (hpl : Placed code k) : ExitOk E k 10053 [] := by
  obtain ⟨hcp, hww, hrsp, hr15⟩ := wx10053_S0
  refine exit_of_leaf hE hpl [] wx10053_leaves hrsp hr15 hww (fun c s oc m m' hR h hregs hm i hi ↦ ?_)
    fun _ _ _ h ↦ h.matchX
  have := res_copy h hm (o := 0) (n := 104) hcp (by decide) i hi
  rwa [Nat.zero_add] at this

/-- **`.LBB520_1615` reaches the walk's error exit**, through the frame's `528..608`. -/
theorem exit_10233 (hE : E.Ok) (hpl : Placed code k) : ExitOk E k 10233 [(528, 80)] := by
  obtain ⟨hcp, hww, hrsp, hr15⟩ := wx10233_S0
  refine exit_of_leaf hE hpl [(528, 80)] wx10233_leaves hrsp hr15 hww
    fun c s oc m m' hR h hregs hm i hi ↦ ?_
  have := res_copy h hm (o := 0) (n := 104) hcp (by decide) i hi
  rwa [Nat.zero_add] at this

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.exit_9716
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.exit_9593
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.exit_9580
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.exit_10190
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.exit_9896
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.exit_10233
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.exit_9849
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.exit_9874
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.exit_10464
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.exit_10053
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.exit_10079

end ProverX64V3Clmul.Execute.SegWalk.Loop
