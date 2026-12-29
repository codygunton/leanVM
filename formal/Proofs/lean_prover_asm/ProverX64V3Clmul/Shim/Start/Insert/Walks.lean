module

public import ProverX64V3Clmul.Shim.Start.Insert.Cuts
public import ProverX64V3Clmul.Shim.Start.Insert.Sip
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.Start.Insert.Cuts

import ProverAsm.Heavy

/-!
# The hint map's `insert`: the walks

The walks from each cut (`Insert.Cuts`), run by the symbolic executor and checked by the kernel.
`wE`, from the entry, carries SipHash-1-3's 70 instructions (`sym_walk_shared`).
-/

namespace ProverX64V3Clmul.Shim.Start.Insert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Isa.IsaRHintInsert

set_option Elab.async false

@[expose] public section

sym_walk_shared wE := run code jumpTargets cuts entry.i entry.S

/-- **The walk's R8 at the probe's head** is `sipS` of the map's keys (header words 4 and 5) and
EDX. -/
theorem wE_r8 : wE.S1.reg .r8 = some (sipS (.load 2 32 8) (.load 2 40 8) key32) := by
  decide +kernel

sym_walk w95 := run code jumpTargets cuts c95.i c95.S

sym_walk w102 := run code jumpTargets cuts c102.i c102.S

sym_walk w116 := run code jumpTargets cuts c116.i c116.S

sym_walk w149 := run code jumpTargets cuts c149.i c149.S

sym_walk w198 := run code jumpTargets cuts c198.i c198.S

sym_walk w202 := run code jumpTargets cuts c202.i c202.S

sym_walk w153 := run code jumpTargets cuts c153.i c153.S

sym_walk w163 := run code jumpTargets cuts c163.i c163.S

/-! ## The leaves' conditions and the edges' ghosts -/

/-- All ones. -/
abbrev ones : Sym := .lit 18446744073709551615

/-- The group's lanes, region 5 at `c95`. -/
def grpL : List Sym := [.load 5 0 8, .load 5 8 8]

/-- The group's bytes equal to `h2` (XMM0). -/
def grpMsk : Sym := movmskB 16 (cmpeqBLanes 2 grpL [v 31, v 31])

/-- No byte of the group is `h2`. -/
def zX : SBool := .cmp .eq .W32 (.bin .and .W32 grpMsk grpMsk) (.lit 0)

/-- `growth_left` is zero. -/
def zG : SBool := .cmp .eq .W64 (.load 2 16 8) (.lit 0)

/-- The bucket's key is the key. -/
def zK : SBool := .cmp .eq .W32 key32 (.load 5 0 4)

/-- `R11 - 1`, on 32 bits. -/
def r29m1 : Sym := .un .trunc .W32 (.bin .add .W64 (v 29) (.lit 18446744073709551615))

/-- `R11 & (R11 - 1)` on 16 bits. -/
def andLow : Sym := .bin .and .W16 r29m1 (v 29)

/-- Matching bytes are left after the lowest. -/
def zB : SBool := (SBool.cmp .eq .W16 andLow (.lit 0)).not

/-- R11 with its lowest set bit cleared. -/
def clrLow : Sym := .un .trunc .W32 (.bin .merge .W16 r29m1 andLow)

/-- The key's base, 32 below `ctrl - 32 ((pos + tzcnt m) & mask)`. -/
def keyBase (pos m : Sym) : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (v 20)
    (.bin .shl .W64 (.bin .and .W64 (.bin .add .W64 pos (.un .ctz .W32 m)) (v 21)) (.lit 5))) (.lit 32)

/-- A slot is found already (R10 is `1`). -/
def c1 : SBool := .cmp .eq .W64 (v 24) (.lit 1)

/-- The group's special bytes (top bit set). -/
def spMsk : Sym := movmskB 16 [v 27, v 28]

/-- The group has no special byte. -/
def c3 : SBool := .cmp .eq .W32 (.bin .and .W32 spMsk spMsk) (.lit 0)

/-- The group's `EMPTY` bytes. -/
def emMsk : Sym := movmskB 16 (cmpeqBLanes 2 [v 27, v 28] [ones, ones])

/-- The group has an `EMPTY` byte. -/
def c2 : SBool := (SBool.cmp .eq .W32 (.bin .and .W32 emMsk emMsk) (.lit 0)).not

/-- The next group's position and stride. -/
def r8n : Sym := .bin .add .W64 (.lit 16) (.bin .add .W64 (v 23) (v 22))
def r9n : Sym := .bin .add .W64 (.lit 16) (v 23)

/-- The group at `ctrl + (x & mask)`. -/
def grpBase (x : Sym) : Sym := .bin .add .W64 (v 20) (.bin .and .W64 x (v 21))

/-- The group's first special byte's bucket. -/
def slotS : Sym := .bin .and .W64 (.bin .add .W64 (v 22) (.un .ctz .W32 spMsk)) (v 21)

/-- The slot's control byte, zero-extended. -/
def b8 : Sym := .un (.zext .W8) .W32 (.load 5 0 1)

/-- Its top bit. -/
def zS : SBool := .msb .W8 (.bin .and .W8 b8 b8)

/-- The first group's first special byte. -/
def sp0 : Sym := .un .ctz .W32 (movmskB 16 grpL)

/-- Whether the slot was `EMPTY`: the control byte's low bit. -/
def r8m : Sym := .un (.zext .W8) .W32 (.bin .merge .W8 (v 35) (.bin .and .W8 (v 35) (.lit 1)))

/-- The mirror's position less 16. -/
def r9m : Sym := .bin .and .W64 (.bin .add .W64 (v 25) (.lit 18446744073709551600)) (v 21)

/-- The hash, R8 at the probe's head. -/
def sipT : Sym := sipS (.load 2 32 8) (.load 2 40 8) key32

/-- The entry's edge to the probe's head. -/
noncomputable def σE : List (Nat × Sym) :=
  [(20, .load 2 0 8), (21, .load 2 8 8), (22, sipT), (23, (wE.S1.reg .r9).getD (.lit 0)),
    (24, (wE.S1.reg .r10).getD (.lit 0)), (25, (wE.S1.reg .rdi).getD (.lit 0)),
    (26, (wE.S1.reg .rcx).getD (.lit 0)),
    (30, .bin .add .W64 (.load 2 0 8) (.bin .and .W64 sipT (.load 2 8 8))),
    (31, vlaneAt ((wE.S1.vreg .mm0).getD []) 0)]

def σ95a : List (Nat × Sym) := [(22, .bin .and .W64 (v 22) (v 21)), (27, .load 5 0 8), (28, .load 5 8 8)]
def σ95b : List (Nat × Sym) := σ95a ++ [(29, grpMsk), (33, keyBase (.bin .and .W64 (v 22) (v 21)) grpMsk)]
def σ102 : List (Nat × Sym) := [(29, clrLow), (33, keyBase (v 22) clrLow)]
def σ116a : List (Nat × Sym) := [(34, .bin .add .W64 (v 20) (v 25))]
def σ116b : List (Nat × Sym) := [(22, r8n), (23, r9n), (24, .lit 1), (30, grpBase r8n)]
def σ116c : List (Nat × Sym) := [(22, r8n), (23, r9n), (24, .lit 0), (25, spMsk), (30, grpBase r8n)]
def σ116d : List (Nat × Sym) := [(25, slotS), (34, .bin .add .W64 (v 20) slotS)]
def σ116e : List (Nat × Sym) := [(22, r8n), (23, r9n), (24, .lit 1), (25, slotS), (30, grpBase r8n)]
def σ149 : List (Nat × Sym) := [(35, b8)]
def σ198 : List (Nat × Sym) := [(25, sp0), (34, .bin .add .W64 (v 20) sp0)]
def σ153 : List (Nat × Sym) :=
  [(36, r8m), (39, r9m), (40, .bin .add .W64 (.bin .add .W64 (v 20) r9m) (.lit 16)),
    (41, .bin .sub .W64 (.bin .sub .W64 (v 20) slot32) (.lit 32))]

/-- The exit walk's writes, newest first: `out`'s word, the bucket (the value's words from the
frame, then the key), the header's counts, the mirror's byte. -/
def memX : List Write :=
  [⟨1, 0, 8, .lit 18446744073709551615⟩, ⟨6, 24, 8, .load 0 32 8⟩, ⟨6, 16, 8, .load 0 24 8⟩,
    ⟨6, 12, 8, .load 0 20 8⟩, ⟨6, 4, 8, .load 0 12 8⟩, ⟨6, 0, 4, .un .trunc .W32 (v 3)⟩,
    ⟨2, 24, 8, .bin .sub .W64 (.load 2 24 8) (.lit 18446744073709551615)⟩,
    ⟨2, 16, 8, .bin .sub .W64 (.load 2 16 8) (v 36)⟩, ⟨5, 0, 1, .un .trunc .W8 (v 26)⟩]

/-- The exit's writes: the frame, `out`'s word, the header's counts, the mirror, the bucket. -/
def limX : List (Nat × Nat × Nat) := [(0, 0, 88), (1, 0, 8), (2, 16, 32), (5, 0, 1), (6, 0, 32)]

end

public section

/-! ## The leaves -/

theorem wE_eq : run code jumpTargets cuts entry.i entry.S =
    some [⟨[(zG, true)], wE.S0, .at 188⟩, ⟨[(zG, false)], wE.S1, .at 95⟩] := wE

theorem w95_eq : run code jumpTargets cuts c95.i c95.S =
    some [⟨[(zX, true)], w95.S0, .at 116⟩, ⟨[(zX, false)], w95.S0, .at 102⟩] := w95

theorem w102_eq : run code jumpTargets cuts c102.i c102.S =
    some [⟨[(zK, true)], w102.S0, .at 139⟩, ⟨[(zB, true), (zK, false)], w102.S1, .at 102⟩,
      ⟨[(zB, false), (zK, false)], w102.S1, .at 116⟩] := w102

theorem w116_eq : run code jumpTargets cuts c116.i c116.S =
    some [⟨[(c2, true), (c1, true)], w116.S0, .at 149⟩, ⟨[(c2, false), (c1, true)], w116.S1, .at 95⟩,
      ⟨[(c3, true), (c1, false)], w116.S2, .at 95⟩,
      ⟨[(c2, true), (c3, false), (c1, false)], w116.S3, .at 149⟩,
      ⟨[(c2, false), (c3, false), (c1, false)], w116.S4, .at 95⟩] := w116

theorem w149_eq : run code jumpTargets cuts c149.i c149.S =
    some [⟨[(zS.not, true)], w149.S0, .at 198⟩, ⟨[(zS.not, false)], w149.S0, .at 153⟩] := w149

theorem w198_eq : run code jumpTargets cuts c198.i c198.S = some [⟨[], w198.S0, .at 202⟩] := w198
theorem w202_eq : run code jumpTargets cuts c202.i c202.S = some [⟨[], w202.S0, .at 153⟩] := w202
theorem w153_eq : run code jumpTargets cuts c153.i c153.S = some [⟨[], w153.S0, .at 163⟩] := w153
theorem w163_eq : run code jumpTargets cuts c163.i c163.S = some [⟨[], w163.S0, .ret (.var 16)⟩] := w163

/-! ## The edges -/

theorem okE : edgeOk2 σE entry c95 5 wE.S1 [(0, 40, 88)] = true := by decide +kernel
theorem ok95a : edgeOk2 σ95a c95 c116 5 w95.S0 [] = true := by decide +kernel
theorem ok95b : edgeOk2 σ95b c95 c102 5 w95.S0 [] = true := by decide +kernel
theorem ok102a : edgeOk2 σ102 c102 c102 5 w102.S1 [] = true := by decide +kernel
theorem ok102b : edgeOk2 [] c102 c116 5 w102.S1 [] = true := by decide +kernel
theorem ok116a : edgeOk2 σ116a c116 c149 5 w116.S0 [] = true := by decide +kernel
theorem ok116b : edgeOk2 σ116b c116 c95 5 w116.S1 [] = true := by decide +kernel
theorem ok116c : edgeOk2 σ116c c116 c95 5 w116.S2 [] = true := by decide +kernel
theorem ok116d : edgeOk2 σ116d c116 c149 5 w116.S3 [] = true := by decide +kernel
theorem ok116e : edgeOk2 σ116e c116 c95 5 w116.S4 [] = true := by decide +kernel
theorem ok149a : edgeOk2 [] c149 c198 5 w149.S0 [] = true := by decide +kernel
theorem ok149b : edgeOk2 σ149 c149 c153 5 w149.S0 [] = true := by decide +kernel
theorem ok198 : edgeOk2 σ198 c198 c202 5 w198.S0 [] = true := by decide +kernel
theorem ok202 : edgeOk2 σ149 c202 c153 5 w202.S0 [] = true := by decide +kernel
theorem ok153 : edgeOk2 σ153 c153 c163 5 w153.S0 [(0, 16, 40), (5, 0, 1)] = true := by decide +kernel
theorem okX : exitOk frameSize c163.toCut w163.S0 (.var 16) limX = true := by decide +kernel

/-! ## The values the steps read -/

theorem wE_rcx : wE.S1.reg .rcx = some (.bin .shr .W64 sipT (.lit 57)) := by decide +kernel
theorem wE_mm0 : vlaneAt ((wE.S1.vreg .mm0).getD []) 0 =
    rep8 (mkUn .trunc .W8 (.un .trunc .W32 (.bin .shr .W64 sipT (.lit 57)))) := by decide +kernel
theorem wE_r9 : (wE.S1.reg .r9).getD (.lit 0) = .lit 0 := by decide +kernel
theorem wE_r10 : (wE.S1.reg .r10).getD (.lit 0) = .lit 0 := by decide +kernel
theorem w95_r8 : w95.S0.mem = [] := by decide +kernel
theorem w102_mem : w102.S0.mem = [] ∧ w102.S1.mem = [] := by decide +kernel
theorem w116_mem : w116.S0.mem = [] ∧ w116.S1.mem = [] ∧ w116.S2.mem = [] ∧ w116.S3.mem = [] ∧
    w116.S4.mem = [] := by decide +kernel
theorem w149_mem : w149.S0.mem = [] ∧ w198.S0.mem = [] ∧ w202.S0.mem = [] := by decide +kernel
/-- The exit's writes: `out`'s word, the bucket (the key, then the value's words from the frame),
the header's counts, the mirror's byte. -/
theorem w163_mem : w163.S0.mem = memX := by decide +kernel

theorem w153_mem : w153.S0.mem = [⟨5, 0, 1, .un .trunc .W8 (v 26)⟩, ⟨0, 24, 8, .load 3 8 8⟩,
    ⟨0, 16, 8, .load 3 0 8⟩, ⟨0, 32, 8, .load 3 16 8⟩] := by decide +kernel

end

#guard_axioms wE_r8


end ProverX64V3Clmul.Shim.Start.Insert
