module

public import ProverAsm.Layout.X64.Build.D2.Facts
public import ProverAsm.Commit.X64.Keep.Inv
import ProverAsm.Heavy
public meta import ProverAsm.Layout.X64.Build.D2.Cuts

/-!
# The pad tail's dispatch (D2): the start and the inline path (x86-64)

- `start_step`: from S2's end to the publication (`65537` words or more, two threads), to the inline loop, or, with no
word, to D2's end.
- `inline_run`: the inline loop, one `memset` a chunk, zeroes the rest.
-/

namespace ProverAsm.Layout.X64.Build.D2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverAsm.Layout.X64.Build.T
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

/-- D2's targets. -/
def tgtD : Nat → Option Tgt
  | 1066 => some { e := { B := c1066 } }
  | 1186 => some { e := { B := cMS } }
  | 1226 => some { e := { B := cMR, call := some "memset" } }
  | 1552 => some { e := { B := c1552 } }
  | _ => none

/-- No word is left. -/
abbrev zU : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 183) (.var 183)) (.lit 0)

/-- `65536` words or fewer. -/
abbrev fewU : SBool := .cmp .ult .W64 (.var 183) (.lit 65537)

/-- One thread. -/
abbrev oneU : SBool := .or (.cmp .ult .W64 (.bin .add .W64 (.var 85) (.var 84)) (.lit 1))
    (.cmp .eq .W64 (.bin .add .W64 (.var 85) (.var 84)) (.lit 1))

/-- The loop's task as the edge to its head gives it is `v`. -/
def taskIs (A : Cut2) (v : Sym) (lf : Leaf) : Bool := (σB { B := A } lf.S).lookup 260 == some v

def chkS (lf : Leaf) : Bool :=
  oldTo 260 c1038T tgtD lf && ((decide (lf.stop = .at 1552) && lf.conds.contains (zU, true)) ||
    (decide (lf.stop = .at 1186) && lf.conds.contains (zU, false) && taskIs cMS (.lit 0) lf) ||
    (decide (lf.stop = .at 1066) && lf.conds.contains (fewU, false) && lf.conds.contains (oneU, false)))

/-- The words from task `t`'s first on. -/
abbrev restU : Sym := .bin .sub .W64 (.var 183) (.bin .mul .W64 (.lit 65536) (.var 260))

/-- The task count from the `div`'s quotient and remainder. -/
abbrev ceilU : Sym := .bin .sub .W64 (.bin .sub .W64 (.var 261) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.var 262) (.lit 1)) (.lit 1) (.lit 0))

/-- A chunk's bytes. -/
abbrev bytesU : Sym := .bin .shl .W64 (.ite (.cmp .ult .W64 restU (.lit 65536)) restU (.lit 65536)) (.lit 3)

/-- A chunk's address. -/
abbrev atU : Sym := .bin .add .W64 (.var 182) (.bin .shl .W64 (.bin .mul .W64 (.lit 65536) (.var 260)) (.lit 3))

/-- A leaf of the loop's body: the chunk's `memset`, or an exit that the task's bound excludes. -/
def chkM (lf : Leaf) : Bool :=
  oldTo 260 cMS tgtD lf && ((decide (lf.stop = .call "memset" 1226) && lf.S.reg .rsp == some (.ptr 0 0) && lf.S.reg .rdi
      == some atU &&
      lf.S.reg .rdx == some bytesU && lf.S.reg .rsi == some (.lit 0) && (σB { B := cMR, call := some "memset" }
          lf.S).isEmpty) ||
    lf.conds.contains (.not (.cmp .ult .W64 (.var 260) ceilU), true) || lf.conds.contains (.cmp .eq .W64 (.var 183)
        (.bin .mul .W64 (.lit 65536) (.var 260)), true))

/-- `65536` words or a `32`-bit count. -/
abbrev smallU : SBool := .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.var 183) (.lit 65536)) (.lit 32)) (.lit 0)

/-- **The loop's body**: to a `div` of the length by `65536`, then as `chkM` says. -/
def bodyOk : Bool :=
  match run code jt cutsD2 1186 cMS.S with
  | some lv => lv.all fun lf ↦ lf.S.reg .rdx == some (.lit 0) && lf.S.reg .rcx == some (.lit 65536) && lf.S.mem.isEmpty
      &&
      ((decide (lf.stop = .stuck 1207) && lf.conds.contains (smallU, true) && lf.S.reg .rax == some
          (.un .trunc .W32 (.var 183)) &&
          walkT cMS cutsD2 limF false tgtD chkM 1208 (afterD lf.S)) ||
        (decide (lf.stop = .stuck 1198) && lf.S.reg .rax == some (.var 183) && walkT cMS cutsD2 limF false tgtD chkM
            1199 (afterD lf.S)))
  | none => false

/-- The next task. -/
abbrev nextU : Sym := .bin .add .W64 (.var 260) (.lit 1)

def chkR (lf : Leaf) : Bool :=
  oldTo 260 cMR tgtD lf && ((decide (lf.stop = .at 1552) && lf.conds.contains (.cmp .eq .W64 tasks2 nextU, true)) ||
    (decide (lf.stop = .at 1186) && lf.conds.contains (.cmp .eq .W64 tasks2 nextU, false) && taskIs cMS nextU lf))

theorem start_ok : walkT c1038T cutsD2 limF false tgtD chkS 1038 c1038T.S = true := by heavy_decide

theorem body_ok : bodyOk = true := by heavy_decide

theorem next_ok : walkT cMR cutsD2 limF false tgtD chkR 1226 cMR.S = true := by heavy_decide

theorem div1198 : ProverX64V3Clmul.Prove.CpuProveExecution.code[1198]? = some (divDir .W64 .rcx) := by heavy_decide

theorem div1207 : ProverX64V3Clmul.Prove.CpuProveExecution.code[1207]? = some (divDir .W32 .rcx) := by heavy_decide

/-- `⌈n / 65536⌉`. -/
def nT (n : Nat) : Nat := (n + 65535) / 65536

end

public section

/-! ## The values -/

section
variable [Kraken.Labels] {E : Env} {n t : Nat}

theorem tasks2_eval (h : E.vars 183 = BitVec.ofNat 64 n) (hn : n ≤ 2 ^ 61) : tasks2.eval E = BitVec.ofNat 64 (nT n) :=
    by
  have hs : shiftCount .W64 (BitVec.ofNat 64 16) = 16 := rfl
  show BinOp.apply .shr .W64 (BinOp.apply .add .W64 (E.vars 183) (BitVec.ofNat 64 65535)) (BitVec.ofNat 64 16) = _
  rw [h]
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  unfold nT
  simp only [Width.bits] at *
  omega

theorem z_eval (h : E.vars 183 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) : zU.eval E = decide (n = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.vars 183) (E.vars 183)) (BitVec.ofNat 64 0) = _
  rw [ProverX64V3Clmul.Mle.FillTab.and64_self, h]
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem few_eval (h : E.vars 183 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) : fewU.eval E = decide (n < 65537) := by
  show CmpOp.apply .ult .W64 (E.vars 183) (BitVec.ofNat 64 65537) = _
  rw [h]
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, BitVec.ult, decide_eq_true_iff, decide_eq_true_iff, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Width.bits]
  omega

theorem one_eval (h : oneU.eval E = false) : 2 ≤ (E.vars 85).toNat + (E.vars 84).toNat := by
  have h : (CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (E.vars 85) (E.vars 84)) (BitVec.ofNat 64 1) ||
    CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (E.vars 85) (E.vars 84)) (BitVec.ofNat 64 1)) = false := h
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, Bool.or_eq_false_iff, BitVec.ult, decide_eq_false_iff_not,
      beq_eq_false_iff_ne, ne_eq,
    ← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits] at h
  have := Nat.mod_le ((E.vars 85).toNat + (E.vars 84).toNat) (2 ^ 64)
  omega

theorem next_eval (h : E.vars 260 = BitVec.ofNat 64 t) : nextU.eval E = BitVec.ofNat 64 (t + 1) := by
  show BinOp.apply .add .W64 (E.vars 260) (BitVec.ofNat 64 1) = _
  rw [h]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add]

theorem last_eval (h : E.vars 183 = BitVec.ofNat 64 n) (hn : n ≤ 2 ^ 61) (ht : E.vars 260 = BitVec.ofNat 64 t)
    (htn : t < nT n) :
    (SBool.cmp .eq .W64 tasks2 nextU).eval E = decide (nT n = t + 1) := by
  show CmpOp.apply .eq .W64 (tasks2.eval E) (nextU.eval E) = _
  rw [tasks2_eval h hn, next_eval ht]
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  unfold nT at *
  omega

theorem lt_eval (hn : n ≤ 2 ^ 61) (ht : E.vars 260 = BitVec.ofNat 64 t) (htn : t < nT n)
    (hq : E.vars 261 = BitVec.ofNat 64 (n / 65536))
    (hr : E.vars 262 = BitVec.ofNat 64 (n % 65536)) : (SBool.not (.cmp .ult .W64 (.var 260) ceilU)).eval E = false := by
  have hc : ceilU.eval E = BitVec.ofNat 64 (nT n) := by
    show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (E.vars 261) (BitVec.ofNat 64 18446744073709551615))
      (if CmpOp.apply .ult .W64 (E.vars 262) (BitVec.ofNat 64 1) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
    rw [hq, hr]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.ult, BitVec.toNat_ofNat]
    unfold nT
    split <;> rename_i hr <;> apply BitVec.eq_of_toNat_eq <;>
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, decide_eq_true_eq, Width.bits] at hr ⊢ <;> omega
  show (!CmpOp.apply .ult .W64 (E.vars 260) (ceilU.eval E)) = false
  rw [hc, ht]
  simp only [CmpOp.apply, low_W64, Bool.not_eq_false']
  rw [BitVec.ult, decide_eq_true_iff, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  unfold nT at *
  simp only [Width.bits]
  omega

theorem rest_eval (h : E.vars 183 = BitVec.ofNat 64 n) (ht : E.vars 260 = BitVec.ofNat 64 t) (htn : 65536 * t < n) :
    restU.eval E = BitVec.ofNat 64 (n - 65536 * t) := by
  show BinOp.apply .sub .W64 (E.vars 183) (BinOp.apply .mul .W64 (BitVec.ofNat 64 65536) (E.vars 260)) = _
  rw [h, ht]
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
  omega

theorem eqn_eval (h : E.vars 183 = BitVec.ofNat 64 n) (ht : E.vars 260 = BitVec.ofNat 64 t) (hn : n ≤ 2 ^ 61)
    (htn : 65536 * t < n) :
    (SBool.cmp .eq .W64 (.var 183) (.bin .mul .W64 (.lit 65536) (.var 260))).eval E = false := by
  show CmpOp.apply .eq .W64 (E.vars 183) (BinOp.apply .mul .W64 (BitVec.ofNat 64 65536) (E.vars 260)) = _
  rw [h, ht]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  rw [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem bytes_eval (h : E.vars 183 = BitVec.ofNat 64 n) (ht : E.vars 260 = BitVec.ofNat 64 t) (hn : n ≤ 2 ^ 61)
    (htn : 65536 * t < n) :
    bytesU.eval E = BitVec.ofNat 64 (8 * min 65536 (n - 65536 * t)) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 3) = 3 := rfl
  show BinOp.apply .shl .W64 (if CmpOp.apply .ult .W64 (restU.eval E) (BitVec.ofNat 64 65536) then restU.eval E else
      BitVec.ofNat 64 65536)
    (BitVec.ofNat 64 3) = _
  rw [rest_eval h ht htn]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, hs, BitVec.ult, BitVec.toNat_ofNat]
  split <;> rename_i hc <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [decide_eq_true_eq, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits] at hc ⊢ <;>
        omega

theorem at_eval (ht : E.vars 260 = BitVec.ofNat 64 t) : atU.eval E = E.vars 182 + BitVec.ofNat 64 (8 * (65536 * t)) :=
    by
  have hs : shiftCount .W64 (BitVec.ofNat 64 3) = 3 := rfl
  show BinOp.apply .add .W64 (E.vars 182) (BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 65536)
      (E.vars 260)) (BitVec.ofNat 64 3)) = _
  rw [ht]
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
  omega

theorem small_eval (h : E.vars 183 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) (hc : smallU.eval E = true) : n < 2 ^ 32 := by
  have h' : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (E.vars 183) (BitVec.ofNat 64 65536))
      (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true := hc
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := rfl
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, hs, beq_iff_eq] at h'
  have := congrArg BitVec.toNat h'
  rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this
  simp only [Width.bits] at this
  have hle := Nat.left_le_or (n := n) (m := 65536 % 2 ^ 64)
  have : (n ||| 65536 % 2 ^ 64) < 2 ^ 32 := by
    rcases Nat.lt_or_ge (n ||| 65536 % 2 ^ 64) (2 ^ 32) with h1 | h1
    · exact h1
    · have := Nat.div_pos h1 (by decide : 0 < 2 ^ 32)
      omega
  omega

end

end

#guard_axioms ProverAsm.Layout.X64.Build.D2.body_ok

end ProverAsm.Layout.X64.Build.D2
