module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.WalkProbe
public meta import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.WalkProbe
import ProverAsm.Heavy

/-!
# `Segment::over` (x86-64): the seeds' probe, run by the symbolic executor

hashbrown's `find` for `c` in the seeds (40-byte buckets), the overlay's probe (`Over.WalkProbe`)
on another table, from `.LBB522_9` on (RAX the seeds' control bytes, RCX their mask, R8 the hash,
RDX zero, XMM0 all `EMPTY`, XMM3 `c`'s `h2`):

- `wSGrp`, from a group (`.LBB522_10`, directive `81`): as `wGrp`; a match to the matching byte
  (`88`), else `c` without a seed on an `EMPTY` byte (`.LBB522_16`, `133`), else the next group;
- `wSBit`, from a matching byte (`.LBB522_11`, `88`): its bucket (`tzcnt`), R10 `-5` times it, to
  the key's comparison (`94`);
- `wSCmp`, from the comparison (`94`): the seed found (`.LBB522_15`, `109`, its bucket's end at
  `RAX + 8 R10`), else the next matching byte, else as `wSGrp` without a match, on XMM1.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.Over

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentOver

@[expose] public section

/-- The seed's key is the cell (`cmpl -40(%rax,%r10,8), %esi`). -/
def zKS : SBool := .cmp .eq .W32 (.reg .rsi) (.load 2 0 4)

/-- `-5` times the bucket, as `neg; lea (%r10, %r10, 4)` leave it in R10. -/
def seedOff : Sym := .bin .add .W64 (.un .neg .W64 bucketIdx) (.bin .mul .W64 (.un .neg .W64 bucketIdx) (.lit 4))

end

set_option Elab.async false

sym_walk wSGrp := run code (jumpTable code) cuts 81 grpS
sym_walk wSBit := run code (jumpTable code) cuts 88 segS
sym_walk wSCmp := run code (jumpTable code) cuts 94 seedCmpS

public section

/-- `wSGrp`'s leaves: no seed on an `EMPTY` byte, the next group, a matching byte. -/
theorem wSGrp_eq : run code (jumpTable code) cuts 81 grpS = some
    [⟨[(zE.not, true), (zX, true)], wSGrp.S0, .at 133⟩,
     ⟨[(zE.not, false), (zX, true)], wSGrp.S1, .at 81⟩,
     ⟨[(zX, false)], wSGrp.S2, .at 88⟩] := by
  rw [wSGrp]
  decide +kernel

theorem wSGrp_S0 : base wSGrp.S0 = true ∧ keepsAll wSGrp.S0 probeKept = true := by
  decide +kernel

theorem wSGrp_S1 : base wSGrp.S1 = true ∧
    wSGrp.S1.reg .r8 = some (.bin .add .W64 (.lit 16) (.bin .add .W64 (.reg .rdx)
      (.bin .and .W64 (.reg .r8) (.reg .rcx)))) ∧
    wSGrp.S1.reg .rdx = some (.bin .add .W64 (.lit 16) (.reg .rdx)) ∧
    keepsAll wSGrp.S1 probeKept = true := by
  decide +kernel

theorem wSGrp_S2 : base wSGrp.S2 = true ∧
    wSGrp.S2.reg .r8 = some (.bin .and .W64 (.reg .r8) (.reg .rcx)) ∧
    wSGrp.S2.reg .r9 = some grpMask ∧ keepsAll wSGrp.S2 (.rdx :: probeKept) = true ∧
    wSGrp.S2.vreg .mm1 = some grpL := by
  decide +kernel

/-- `wSBit`'s leaf: the comparison, R10 `-5` times the bucket. -/
theorem wSBit_eq : run code (jumpTable code) cuts 88 segS = some [⟨[], wSBit.S0, .at 94⟩] := by
  rw [wSBit]

theorem wSBit_S0 : base wSBit.S0 = true ∧ wSBit.S0.reg .r10 = some seedOff ∧
    keepsAll wSBit.S0 (.r8 :: .r9 :: .rdx :: probeKept) = true ∧
    wSBit.S0.vreg .mm1 = some (xL .mm1) := by
  decide +kernel

/-- `wSCmp`'s leaves: the seed found, the next matching byte, no seed on an `EMPTY` byte of the
group (XMM1), the next group. -/
theorem wSCmp_eq : run code (jumpTable code) cuts 94 seedCmpS = some
    [⟨[(zKS, true)], wSCmp.S0, .at 109⟩,
     ⟨[(zB, true), (zKS, false)], wSCmp.S1, .at 88⟩,
     ⟨[(zE1.not, true), (zB, false), (zKS, false)], wSCmp.S2, .at 133⟩,
     ⟨[(zE1.not, false), (zB, false), (zKS, false)], wSCmp.S3, .at 81⟩] := by
  rw [wSCmp]
  decide +kernel

theorem wSCmp_S0 : base wSCmp.S0 = true ∧ keepsAll wSCmp.S0 (.r10 :: probeKept) = true := by
  decide +kernel

theorem wSCmp_S1 : base wSCmp.S1 = true ∧ wSCmp.S1.reg .r9 = some clrLow ∧
    keepsAll wSCmp.S1 (.r8 :: .rdx :: probeKept) = true ∧ wSCmp.S1.vreg .mm1 = some (xL .mm1) := by
  decide +kernel

theorem wSCmp_S2 : base wSCmp.S2 = true ∧ keepsAll wSCmp.S2 probeKept = true := by
  decide +kernel

theorem wSCmp_S3 : base wSCmp.S3 = true ∧
    wSCmp.S3.reg .r8 = some (.bin .add .W64 (.lit 16) (.bin .add .W64 (.reg .rdx) (.reg .r8))) ∧
    wSCmp.S3.reg .rdx = some (.bin .add .W64 (.lit 16) (.reg .rdx)) ∧
    keepsAll wSCmp.S3 probeKept = true := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.Over
