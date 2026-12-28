module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.States
public meta import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.States
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# `Segment::over` (x86-64): the overlay's probe, run by the symbolic executor

hashbrown's `find` for `c` in the overlay, on groups of 16 control bytes:

- `wGrp`, from a group (`.LBB522_1`, directive `37`): the group's bytes equal to XMM3's (`h2`,
  `grpMask`) and to XMM0's (all `EMPTY`, `emptyMask`); a match to the matching byte (`44`), else
  `c` absent on an `EMPTY` byte (`70`), else the next group;
- `wBit`, from a matching byte (`.LBB522_2`, `44`): its bucket (`tzcnt`) to the key's comparison
  (`51`);
- `wCmp`, from the comparison (`51`): the hit (`.LBB522_29`, `201`, RAX the bucket's end less 48),
  else the next matching byte, else as `wGrp` without a match, on the group in XMM1.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.Over

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentOver

@[expose] public section

/-- The lanes of the group in region 2. -/
def grpL : List Sym := [.load 2 0 8, .load 2 8 8]

/-- The group's bytes equal to XMM3's (`h2`): `VPMOVMSKB` of `VPCMPEQB`. -/
def grpMask : Sym := movmskB 16 (cmpeqBLanes 2 grpL (xL .mm3))

/-- The group's bytes equal to XMM0's (all `EMPTY` in the code). -/
def emptyMask : Sym := movmskB 16 (cmpeqBLanes 2 grpL (xL .mm0))

/-- XMM1's bytes equal to XMM0's. -/
def emptyMask1 : Sym := movmskB 16 (cmpeqBLanes 2 (xL .mm1) (xL .mm0))

/-- No byte of the group is `h2`. -/
def zX : SBool := .cmp .eq .W32 (.bin .and .W32 grpMask grpMask) (.lit 0)

/-- No byte of the group is `EMPTY`. -/
def zE : SBool := .cmp .eq .W32 (.bin .and .W32 emptyMask emptyMask) (.lit 0)

/-- No byte of XMM1 is `EMPTY`. -/
def zE1 : SBool := .cmp .eq .W32 (.bin .and .W32 emptyMask1 emptyMask1) (.lit 0)

/-- The bucket's key is the cell (ESI). -/
def zK : SBool := .cmp .eq .W32 (.load 2 0 4) (.reg .rsi)

/-- `R9 - 1` on 32 bits (`lea -1(%r9), %r10d`). -/
def r9m1 : Sym := .un .trunc .W32 (.bin .add .W64 (.reg .r9) (.lit 18446744073709551615))

/-- Its 16 bits `and` R9's (`andw %r9w, %r10w`). -/
def andLow : Sym := .bin .and .W16 r9m1 (.reg .r9)

/-- The matching bytes left after the lowest: `R9 & (R9 - 1)`, of 16 bits, nonzero. -/
def zB : SBool := (SBool.cmp .eq .W16 andLow (.lit 0)).not

/-- `R9` with its lowest set bit cleared. -/
def clrLow : Sym := .un .trunc .W32 (.bin .merge .W16 r9m1 andLow)

/-- The bucket of the lowest matching byte, `(R8 + tzcnt R9) & RCX`. -/
def bucketIdx : Sym :=
  .bin .and .W64 (.bin .add .W64 (.reg .r8) (.un .ctz .W32 (.reg .r9))) (.reg .rcx)

/-- `-48` times the bucket, as `neg; lea (%r10, %r10, 2); shl $4` leave it in R10. -/
def bucketOff : Sym :=
  .bin .shl .W64 (.bin .add .W64 (.un .neg .W64 bucketIdx)
    (.bin .mul .W64 (.un .neg .W64 bucketIdx) (.lit 2))) (.lit 4)

/-- The registers the probe's walks keep, but R8, R9, R10 and RDX. -/
def probeKept : List Reg64 := [.rax, .rbx, .rcx, .rsi, .rbp, .r11, .r12, .r13, .r14, .r15]

/-- Whether `S` holds each of `rs` as its atom. -/
def keepsAll (S : SState) (rs : List Reg64) : Bool := rs.all fun r ↦ S.reg r == some (.reg r)

/-- A probe walk's leaf: RSP at frame offset `0`, RDI the segment, no write, XMM0 and XMM3 their
atoms. -/
def base (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 8) && S.reg .rdi == some (.ptr 1 0) && S.mem == [] &&
    S.vreg .mm0 == some (xL .mm0) && S.vreg .mm3 == some (xL .mm3)

end

set_option Elab.async false

sym_walk wGrp := run code (jumpTable code) cuts 37 grpS
sym_walk wBit := run code (jumpTable code) cuts 44 segS
sym_walk wCmp := run code (jumpTable code) cuts 51 cmpS

public section

/-- `wGrp`'s leaves: `c` absent on an `EMPTY` byte, the next group, a matching byte. -/
theorem wGrp_eq : run code (jumpTable code) cuts 37 grpS = some
    [⟨[(zE.not, true), (zX, true)], wGrp.S0, .at 70⟩,
     ⟨[(zE.not, false), (zX, true)], wGrp.S1, .at 37⟩,
     ⟨[(zX, false)], wGrp.S2, .at 44⟩] := by
  rw [wGrp]
  decide +kernel

theorem wGrp_S0 : base wGrp.S0 = true ∧ keepsAll wGrp.S0 probeKept = true := by
  decide +kernel

theorem wGrp_S1 : base wGrp.S1 = true ∧
    wGrp.S1.reg .r8 = some (.bin .add .W64 (.lit 16) (.bin .add .W64 (.reg .rdx)
      (.bin .and .W64 (.reg .r8) (.reg .rcx)))) ∧
    wGrp.S1.reg .rdx = some (.bin .add .W64 (.lit 16) (.reg .rdx)) ∧
    keepsAll wGrp.S1 probeKept = true := by
  decide +kernel

theorem wGrp_S2 : base wGrp.S2 = true ∧
    wGrp.S2.reg .r8 = some (.bin .and .W64 (.reg .r8) (.reg .rcx)) ∧
    wGrp.S2.reg .r9 = some grpMask ∧ keepsAll wGrp.S2 (.rdx :: probeKept) = true ∧ wGrp.S2.vreg .mm1 = some grpL := by
  decide +kernel

/-- `wBit`'s leaf: the comparison, R10 the bucket's offset. -/
theorem wBit_eq : run code (jumpTable code) cuts 44 segS = some [⟨[], wBit.S0, .at 51⟩] := by
  rw [wBit]

theorem wBit_S0 : base wBit.S0 = true ∧ wBit.S0.reg .r10 = some bucketOff ∧
    keepsAll wBit.S0 (.r8 :: .r9 :: .rdx :: probeKept) = true ∧ wBit.S0.vreg .mm1 = some (xL .mm1) := by
  decide +kernel

/-- `wCmp`'s leaves: the hit, the next matching byte, `c` absent on an `EMPTY` byte of the group
(XMM1), the next group. -/
theorem wCmp_eq : run code (jumpTable code) cuts 51 cmpS = some
    [⟨[(zK, true)], wCmp.S0, .at 201⟩,
     ⟨[(zB, true), (zK, false)], wCmp.S1, .at 44⟩,
     ⟨[(zE1.not, true), (zB, false), (zK, false)], wCmp.S2, .at 70⟩,
     ⟨[(zE1.not, false), (zB, false), (zK, false)], wCmp.S3, .at 37⟩] := by
  rw [wCmp]
  decide +kernel

theorem wCmp_S0 : base wCmp.S0 = true ∧
    wCmp.S0.reg .rax = some (.bin .add .W64 (.reg .r10) (.reg .rax)) ∧
    keepsAll wCmp.S0 (probeKept.erase .rax) = true := by
  decide +kernel

theorem wCmp_S1 : base wCmp.S1 = true ∧ wCmp.S1.reg .r9 = some clrLow ∧
    keepsAll wCmp.S1 (.r8 :: .rdx :: probeKept) = true ∧ wCmp.S1.vreg .mm1 = some (xL .mm1) := by
  decide +kernel

theorem wCmp_S2 : base wCmp.S2 = true ∧ keepsAll wCmp.S2 probeKept = true := by
  decide +kernel

theorem wCmp_S3 : base wCmp.S3 = true ∧
    wCmp.S3.reg .r8 = some (.bin .add .W64 (.lit 16) (.bin .add .W64 (.reg .rdx) (.reg .r8))) ∧
    wCmp.S3.reg .rdx = some (.bin .add .W64 (.lit 16) (.reg .rdx)) ∧
    keepsAll wCmp.S3 probeKept = true := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.Over
