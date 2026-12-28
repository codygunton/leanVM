module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.OpLift
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Contract
public meta import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.HeadWalk
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64): its error exits to the walk's

From each of the handler's error exits (`errExits`) the code copies the error at `192(%rsp)` to
the result and goes on to the walk's error exit (10251). `.LBB520_1555` (9660, through
`.LBB520_1556`, 9901), `.LBB520_1583` (9884) and `.LBB520_1587` (9927) copy its first word from
RAX, its `u32` at `8` from R12D, from the word at `48(%rsp)`, from EBP (`ErrExitRegs`), the rest
from the frame's `204..296`; `.LBB520_1575` (9807) copies all 104 bytes from the frame.
`exits_ok`: each is `ExitOk`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.Loop

@[expose] public section

/-- The exits' jumps: `.LBB520_1555`'s to `.LBB520_1556` (9664 to 9901), and each copy's to
`.LBB520_1616` (10251). -/
def exitJt : List (Nat × Nat) :=
  [(9664, 9901), (9908, 10251), (9895, 10251), (9937, 10251), (9818, 10251)]

/-- **An exit's leaf copying from registers**: the result's first word `w`, its `u32` at `8` the
low bytes of `v`, its bytes `12` on from region `0`'s `212` (`204(%rsp)`); RSP and R15 kept. -/
abbrev RegExitS (S : SState) (w : Reg64) (v : Sym) : Prop :=
  (∀ i < 8, findWrite 1 (0 + i) S.mem = some (.reg w, i)) ∧
    (∀ i < 4, findWrite 1 (8 + i) S.mem = some (v, i)) ∧
    WalkMem.copiesAt S.mem 1 12 92 212 = true ∧ writesWithin S [(1, 0, 104)] = true ∧
    S.reg .rsp = some (.ptr 0 8) ∧ S.reg .r15 = some (.reg .r15)

end

set_option Elab.async false

sym_walk wx9660 := run code exitJt [10251] 9660 hSA
sym_walk wx9884 := run code exitJt [10251] 9884 hSA
sym_walk wx9927 := run code exitJt [10251] 9927 hSA
sym_walk wx9807 := run code exitJt [10251] 9807 hSA

public section

theorem wx9660_leaves : run code exitJt [10251] 9660 hSA = some [⟨[], wx9660.S0, .at 10251⟩] := by
  rw [wx9660]

theorem wx9884_leaves : run code exitJt [10251] 9884 hSA = some [⟨[], wx9884.S0, .at 10251⟩] := by
  rw [wx9884]

theorem wx9927_leaves : run code exitJt [10251] 9927 hSA = some [⟨[], wx9927.S0, .at 10251⟩] := by
  rw [wx9927]

theorem wx9807_leaves : run code exitJt [10251] 9807 hSA = some [⟨[], wx9807.S0, .at 10251⟩] := by
  rw [wx9807]

theorem wx9660_S0 : RegExitS wx9660.S0 .rax (.un .trunc .W32 (.reg .r12)) := by decide +kernel
theorem wx9884_S0 : RegExitS wx9884.S0 .rax (.un .trunc .W32 (.load 0 56 8)) := by decide +kernel
theorem wx9927_S0 : RegExitS wx9927.S0 .rax (.un .trunc .W32 (.reg .rbp)) := by decide +kernel
theorem wx9807_S0 : CopyS wx9807.S0 := by decide +kernel

/-! ## The bytes copied -/

/-- **A word's byte**: byte `i < n` of a word `v` of `n` bytes in memory is `v`'s. -/
theorem get_of_wordAt {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) {i : Nat}
    (hi : i < n) : d.get? (a + BitVec.ofNat 64 i) = some (UInt8.ofNat (v / 256 ^ i)) := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h.1 i hi)
  have hw := h.2
  unfold wordOf at hw
  have hd := digitSum_digit (fun i ↦ ((d.get? (a + BitVec.ofNat 64 i)).getD 0).toNat)
    (fun _ ↦ UInt8.toNat_lt _) n i hi
  rw [hw, hb] at hd
  simp only [Option.getD_some] at hd
  rw [hb, Option.some.injEq]
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', ← hd]

/-- A truncation to 32 bits: its byte `i` is the low `u32`'s. -/
theorem byteOf_trunc32 (x : BitVec 64) (i : Nat) :
    Sym.byteOf (UnOp.apply .trunc .W32 x) i = UInt8.ofNat ((x.setWidth 32).toNat / 256 ^ i) := by
  show UInt8.ofNat (((x.setWidth 32).setWidth 64).toNat / 2 ^ (8 * i)) = _
  rw [BitVec.toNat_setWidth (x := x.setWidth 32),
    Nat.mod_eq_of_lt (lt_trans (x.setWidth 32).isLt (by norm_num)), Nat.pow_mul]

/-- `R + 192 + j` is the frame's offset `200 + j` from `R - 8`. -/
theorem res_addr (c : Ctx) (j : Nat) :
    c.R - 8#64 + BitVec.ofNat 64 (200 + j) = c.R + 192#64 + BitVec.ofNat 64 j := by
  rw [show 200 + j = (192 + j) + 8 by omega, c.slot_eq, Ctx.slot, BitVec.add_assoc,
    ← BitVec.ofNat_add]

variable [Kraken.Labels] {c : Ctx} {s : LS} {m m' : MachineData} {S : SState}

/-- **The frame's bytes copied** from region `0`'s `200 + o` to the result's `o`: those of the
error at `192(%rsp)`. -/
theorem res_copy (h : On c s m) (hm : Match (c.env m [] [] 0) S m') {o n : Nat}
    (hcp : WalkMem.copiesAt S.mem 1 o n (200 + o) = true) (hn : o + n ≤ 104) :
    ∀ i < n, m'.dmem.get? (c.res + BitVec.ofNat 64 (o + i)) =
      m.dmem.get? (c.R + 192#64 + BitVec.ofNat 64 (o + i)) := by
  have hb1 : (c.env m [] [] 0).regions[1]? = some (c.res, walkResBytes) := rfl
  have hb0 : (c.env m [] [] 0).base 0 = c.R - 8#64 := Ctx.env_base c.loopRegs_frame
  have hmapF := (h.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).1
  have hcopy := WalkMem.Match.copy_bytes hm hcp hb1 (by exact hn) fun i (hi : i < n) ↦ by
    rw [hb0]; exact hmapF (200 + o + i) (show 200 + o + i < 2808 by omega)
  intro i hi
  rw [hcopy i hi, hb0, show 200 + o + i = 200 + (o + i) by omega, res_addr]
  rfl

/-- **The error copied from registers**: an exit's leaf (`RegExitS`, its first word from `w`, its
`u32` at `8` from `v`), the error's first word in `w`, its `u32` at `8` the bytes of `v`. -/
theorem res_regs (h : On c s m) (hm : Match (c.env m [] [] 0) S m') {w : Reg64} {v : Sym}
    (hS : RegExitS S w v) (h192 : WordAt m.dmem (c.R + 192#64) 8 (reg m w).toNat)
    (hv : ∀ i < 4, some (Sym.byteOf (v.eval (c.env m [] [] 0)) i) =
      m.dmem.get? (c.R + 200#64 + BitVec.ofNat 64 i)) :
    ∀ i < errBytes, m'.dmem.get? (c.res + BitVec.ofNat 64 i) =
      m.dmem.get? (c.R + 192#64 + BitVec.ofNat 64 i) := by
  obtain ⟨hax, hw8, hcp, -⟩ := hS
  have hb1 : (c.env m [] [] 0).regions[1]? = some (c.res, walkResBytes) := rfl
  intro i hi
  have hE : errBytes = 104 := rfl
  rcases Nat.lt_or_ge i 8 with h8 | h8
  · have e := WalkMem.Match.reg_bytes hm hb1 (d := 0) (n := 8) (by decide) hax i h8
    rw [Nat.zero_add] at e
    rw [e, bytes_of_wordAt h192 i h8]
    rfl
  rcases Nat.lt_or_ge i 12 with h12 | h12
  · have e := hm.mem 1 c.res walkResBytes hb1 i (by have : walkResBytes = 104 := rfl; omega)
    rw [e, show i = 8 + (i - 8) by omega]
    unfold memByte
    rw [hw8 _ (by omega)]
    dsimp only
    rw [hv _ (by omega), BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add, show 192 + (8 + (i - 8)) = 200 + (i - 8) by omega]
  · have := res_copy h hm (o := 12) (n := 92) hcp (by decide) (i - 12) (by omega)
    rwa [show 12 + (i - 12) = i by omega] at this

end

public section

variable [Host] {E : RunCfg} {k : Nat}

/-- **The handler's error exits reach the walk's.** -/
theorem exits_ok (hE : E.Ok) (hpl : Placed code k) : ∀ e ∈ errExits, ExitOk E k e [] := by
  intro e he
  simp only [errExits, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · obtain ⟨-, -, -, hww, hrsp, hr15⟩ := wx9660_S0
    refine exit_of_leaf hE hpl [] wx9660_leaves hrsp hr15 hww fun c s oc m m' hR h hregs hm ↦ ?_
    obtain ⟨h192, h200⟩ := hregs
    rw [hR] at h192 h200
    exact res_regs h hm wx9660_S0 h192 fun i hi ↦
      ((get_of_wordAt h200 hi).trans (congrArg some (byteOf_trunc32 _ i)).symm).symm
  · obtain ⟨-, -, -, hww, hrsp, hr15⟩ := wx9927_S0
    refine exit_of_leaf hE hpl [] wx9927_leaves hrsp hr15 hww fun c s oc m m' hR h hregs hm ↦ ?_
    obtain ⟨h192, h200⟩ := hregs
    rw [hR] at h192 h200
    exact res_regs h hm wx9927_S0 h192 fun i hi ↦
      ((get_of_wordAt h200 hi).trans (congrArg some (byteOf_trunc32 _ i)).symm).symm
  · obtain ⟨-, -, -, hww, hrsp, hr15⟩ := wx9884_S0
    refine exit_of_leaf hE hpl [] wx9884_leaves hrsp hr15 hww fun c s oc m m' hR h hregs hm ↦ ?_
    obtain ⟨h192, v, h200, h48⟩ := hregs
    rw [hR] at h192 h200 h48
    refine res_regs h hm wx9884_S0 h192 fun i hi ↦ ?_
    have hb0 : (c.env m [] [] 0).base 0 = c.R - 8#64 := Ctx.env_base c.loopRegs_frame
    have hm0 : (c.env m [] [] 0).mem0 = m.dmem := rfl
    have h48' : WordAt (c.env m [] [] 0).mem0 (c.R - 8#64 + BitVec.ofNat 64 56) 8 v := by
      rw [hm0, show (56 : Nat) = 48 + 8 from rfl, c.slot_eq]
      exact h48
    have hld : (c.env m [] [] 0).load 0 56 8 = BitVec.ofNat 64 v := LoopEnv.load_of_wordAt hb0 h48'
    have hv32 := lt_of_wordAt4 h200
    show some (Sym.byteOf (UnOp.apply .trunc .W32 ((c.env m [] [] 0).load 0 56 8)) i) = _
    rw [hld, byteOf_trunc32, get_of_wordAt h200 hi, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : v < 2 ^ 64), Nat.mod_eq_of_lt hv32]
  · obtain ⟨hcp, hww, hrsp, hr15⟩ := wx9807_S0
    refine exit_of_leaf hE hpl [] wx9807_leaves hrsp hr15 hww fun c s oc m m' hR h hregs hm i hi ↦ ?_
    have := res_copy h hm (o := 0) (n := 104) hcp (by decide) i hi
    rwa [Nat.zero_add] at this

end

#guard_axioms exits_ok

end ProverX64V3Clmul.Execute.SegWalk.Arith
