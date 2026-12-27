module

public import ProverX64V3Clmul.Ntt.Transform.HaSite
public import ProverX64V3Clmul.Ntt.Transform.PoJoin
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Ntt.Transform.Cuts
public meta import ProverX64V3Clmul.Ntt.Transform.PoJoin
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform
import ProverAsm.Heavy

/-!
# `transform`'s `hand_over`, the pool's path: the release of the pool's locks, and the return (1306 to 1437)

- `hand_join`: from the end of the wait (1306), the pool's words as `WaitEnd` says, to directive 1414. The pool is in
  RBX, and the dispatch lock's address at `96(%rsp)`. RBP is kept. In memory only the two locks and the payload's word
  are written (`Released`).
- `hand_clear`: from 1414 to 1418. The inline path of `hand_over` comes to 1414 too. The code clears `IN_TASK`.
- `hand_skip`: from 1160 to 1418, if the deep pass did the last layers: it handed the rows over.
- `hand_out`: from 1418 to the return. The code writes the result's 41 bytes from the frame's words (`endWords`), RDX
  and RBP's low byte, the defer flag, and pops the registers.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

@[expose] public section

/-- The walk's cuts: the end of the release, the payload's path (1351) and the other slow paths. -/
def hjCuts : List Nat := [1351, 1414, 1653, 1660, 1666, 1676, 1686, 1854, 1860]

sym_walk wJoinH := run AdditiveNttF64Transform.code jt hjCuts 1306 (joinS .rbx (.load 0 104 8))

/-- At 1414: region `0` the frame (RSP its offset `8`), `1` the `IN_TASK` byte, whose address is the frame's word at
`8`. -/
def clearS : SState := initRo [] [632, 1] [(.rsp, .ptr 0 8)] [] [] [(.load 0 8 8, 1, 0)]

sym_walk wClearH := run AdditiveNttF64Transform.code jt [1418] 1414 clearS

/-- **The walk's leaf** at 1418: `deep_start` in RDX, `IN_TASK` cleared. -/
def clearGood (lf : Leaf) : Bool :=
  decide (lf.stop = .at 1418) && decide (lf.S.reg .rsp = some (.ptr 0 8)) &&
    decide (lf.S.reg .rbp = some (.reg .rbp)) && decide (lf.S.reg .rdx = some (.load 0 64 8)) &&
    ProverX64V3Clmul.Trace.writesIn [1] lf.S && ProverX64V3Clmul.Runtime.wroteAt 1 0 1 (.lit 0) lf.S.mem

/-- The walk's memory at 1414. -/
def clearEnv [Kraken.Labels] (B it : BitVec 64) (d : MachineData) : Env :=
  { Env.ofMachine d [(B, 632), (it, 1)] with roRegions := [] }

/-- At 1160: region `0` the frame. -/
def skipS : SState := initRo [] [632] [(.rsp, .ptr 0 8)] [] [] []

sym_walk wSkipH := run AdditiveNttF64Transform.code jt [1165, 1418] 1160 skipS

/-- The ways to `hand_over`: `deep_start = 0`, or no layer is left. -/
def skipBad : List (SBool × Bool) :=
  [(.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0), true),
    (.and (.not (.cmp .ult .W64 (.load 0 32 8) (.reg .rdx))) (.not (.cmp .eq .W64 (.load 0 32 8) (.reg .rdx))), false)]

/-- **The walk's leaf** at 1418: nothing is written. -/
def skipGood (lf : Leaf) : Bool :=
  decide (lf.stop = .at 1418) && decide (lf.S.reg .rsp = some (.ptr 0 8)) &&
    decide (lf.S.reg .rbp = some (.reg .rbp)) && decide (lf.S.reg .rdx = some (.reg .rdx)) &&
    ProverX64V3Clmul.Trace.writesIn [] lf.S

/-- The walk's memory at 1160. -/
def skipEnv [Kraken.Labels] (B : BitVec 64) (d : MachineData) : Env :=
  { Env.ofMachine d [(B, 632)] with roRegions := [] }

/-- At 1418: region `0` the frame (RSP its offset `8`), `1` the result, whose address is the frame's word at `528`. -/
def endS : SState := initRo [] [632, 48] [(.rsp, .ptr 0 8)] [] [] [(.load 0 528 8, 1, 0)]

sym_walk wEndH := run AdditiveNttF64Transform.code jt [] 1418 endS

/-- The registers that the code pops, each with its word's offset in the frame. -/
def endRegs : List (Reg64 × Nat) := [(.rbx, 576), (.r12, 584), (.r13, 592), (.r14, 600), (.r15, 608), (.rbp, 616)]

/-- The result's words but `deep_start`, each with the offset of the frame's word that it is copied from. -/
def endWords : List (Nat × Nat) := [(0, 32), (8, 72), (16, 136), (32, 168)]

/-- **The walk's leaf**: the return, RSP above the return address, the registers popped, and the writes. -/
def endGood (lf : Leaf) : Bool :=
  decide (lf.stop = .ret (.load 0 624 8)) && decide (lf.S.reg .rsp = some (.ptr 0 632)) &&
    endRegs.all (fun y => decide (lf.S.reg y.1 = some (.load 0 y.2 8))) &&
    ProverX64V3Clmul.Trace.writesIn [1] lf.S && ProverX64V3Clmul.Runtime.wroteAt 1 24 8 (.reg .rdx) lf.S.mem &&
    ProverX64V3Clmul.Runtime.wroteAt 1 40 1 (.un .trunc .W8 (.reg .rbp)) lf.S.mem &&
    ProverX64V3Clmul.Runtime.keepsOff 1 48 [(0, 41)] lf.S.mem &&
    endWords.all fun y => ProverX64V3Clmul.Runtime.wroteAt 1 y.1 8 (.load 0 y.2 8) lf.S.mem

/-- The walk's memory at 1418. -/
def endEnv [Kraken.Labels] (B res : BitVec 64) (d : MachineData) : Env :=
  { Env.ofMachine d [(B, 632), (res, 48)] with roRegions := [] }

end

public section

/-- The byte that `movb` stores of a register whose low byte is a flag. -/
theorem trunc_byte {x : BitVec 64} {f : Bool} (h : x.toNat % 256 = if f then 1 else 0) :
    NativeRustcX64.Sym.byteOf (UnOp.apply .trunc .W8 x) 0 = if f then 1 else 0 := by
  have e : UnOp.apply .trunc .W8 x = BitVec.setWidth 64 (BitVec.setWidth 8 x) := rfl
  refine byte_flag ?_
  rw [e, BitVec.toNat_setWidth, BitVec.toNat_setWidth, ← h]
  show x.toNat % 2 ^ 8 % 2 ^ 64 % 256 = _
  omega

section
variable [Host] {k : Nat}

/-- **The release of the pool's locks after `hand_over`**, `B` the frame's base. -/
theorem hand_join (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {st : MachineState} {B p : BitVec 64}
    (hwf : (poEnv B p st.data).WFRo) (hpc : st.pc = Host.addrOf (k + 1306)) (hsp : rspOf st.data = B + 8#64)
    (hbx : reg st.data .rbx = p)
    (hlk : WordAt st.data.dmem (B + BitVec.ofNat 64 104) 8 (p + BitVec.ofNat 64 poolDispatchLock).toNat)
    (h : WaitEnd p st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 1414) ∧ rspOf st'.data = B + 8#64 ∧
      st'.data.df = st.data.df ∧ reg st'.data .rbp = reg st.data .rbp ∧ Released p st.data.dmem st'.data.dmem) st := by
  have load : (poEnv B p st.data).load 0 104 8 = p + BitVec.ofNat 64 poolDispatchLock := by
    rw [ProverX64V3Clmul.Trace.eval_load (env := poEnv B p st.data) (r := 0) (off := 104) hlk,
      ProverX64V3Clmul.Trace.ofNat_toNat']
  refine (join_run (rv := [(.rbp, .reg .rbp)]) (stop := 1414) hk wJoinH (by decide +kernel) hwf hpc hsp hbx load h).mono
    fun st' ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4 _ List.mem_cons_self, h5⟩

/-- **From 1414 to 1418**, `B` the frame's base, `it` `IN_TASK`'s byte: it is cleared, and RDX is the frame's word at
`64`. -/
theorem hand_clear (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {st : MachineState} {B it : BitVec 64}
    {v : Nat} (hwf : (clearEnv B it st.data).WFRo) (hpc : st.pc = Host.addrOf (k + 1414))
    (hsp : rspOf st.data = B + 8#64) (hit : WordAt st.data.dmem (B + BitVec.ofNat 64 8) 8 it.toNat)
    (hdx : WordAt st.data.dmem (B + BitVec.ofNat 64 64) 8 v) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 1418) ∧ rspOf st'.data = B + 8#64 ∧
      st'.data.df = st.data.df ∧ reg st'.data .rbp = reg st.data .rbp ∧ reg st'.data .rdx = BitVec.ofNat 64 v ∧
      Kept st.data.dmem st'.data.dmem ∧ SameOutside st.data.dmem st'.data.dmem (InRange it 1) ∧
      st'.data.dmem.get? it = some 0) st := by
  have hm0 : Match (clearEnv B it st.data) clearS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = B + BitVec.ofInt 64 8
      exact hsp
    · show (clearEnv B it st.data).load 0 8 8 = it + BitVec.ofInt 64 0
      rw [ProverX64V3Clmul.Trace.eval_load (env := clearEnv B it st.data) (r := 0) (off := 8) hit,
        ProverX64V3Clmul.Trace.ofNat_toNat', ProverX64V3Clmul.Trace.add_ofInt_zero]
  obtain ⟨lv, hw, hok⟩ : ∃ lv, run AdditiveNttF64Transform.code jt [1418] 1414 clearS = some lv ∧
      ProverX64V3Clmul.DispKit.leavesOk clearGood [] lv = true := ⟨_, wClearH, by decide +kernel⟩
  refine walk_cases hk hw hwf (ProverX64V3Clmul.DispKit.leavesOk_retOk hok) hpc hm0 fun lf hlf st' h' => ?_
  obtain ⟨hm, hcs, hpc'⟩ := h'
  have hg := ProverX64V3Clmul.DispKit.leaf_good hok (fun x hx => absurd hx List.not_mem_nil) hlf hcs
  simp only [clearGood, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨hstop, g1⟩, g2⟩, g3⟩, hwi⟩, w1⟩ := hg
  rw [hstop] at hpc'
  have hb1 : (clearEnv B it st.data).regions[1]? = some (it, 1) := rfl
  refine .done _ ⟨hpc', hm.regs .rsp _ g1, hm.df, hm.regs .rbp _ g2, (hm.regs .rdx _ g3).trans
    (ProverX64V3Clmul.Trace.eval_load (env := clearEnv B it st.data) (r := 0) (off := 64) hdx),
    fun q hq => hm.kept_ro hwf q hq, fun q hq => ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf hwi
      fun r hr b sz hb hin' => ?_, ?_⟩
  · obtain rfl := List.mem_singleton.mp hr
    rw [hb1] at hb; cases hb; exact hq hin'
  · have h := hm.mem 1 it 1 hb1 0 (by decide)
    unfold memByte at h
    have hf := ProverX64V3Clmul.Runtime.wroteAt_get w1 0 (by decide)
    rw [Nat.add_zero] at hf
    rw [hf, show it + BitVec.ofNat 64 0 = it from BitVec.add_zero _] at h
    exact h.trans (congrArg some (show NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 0) 0 = 0 by decide))

/-- **From 1160 to 1418 after a deep pass** (`0 < deep_start < N`): no register that the return reads changes, and
memory is the same. -/
theorem hand_skip (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {st : MachineState} {B : BitVec 64}
    {n : Nat} (hwf : (skipEnv B st.data).WFRo) (hpc : st.pc = Host.addrOf (k + 1160)) (hsp : rspOf st.data = B + 8#64)
    (hN : WordAt st.data.dmem (B + BitVec.ofNat 64 32) 8 n) (h64 : n < 2 ^ 64) (h0 : 0 < (reg st.data .rdx).toNat)
    (hlt : (reg st.data .rdx).toNat < n) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 1418) ∧ rspOf st'.data = B + 8#64 ∧
      st'.data.df = st.data.df ∧ reg st'.data .rbp = reg st.data .rbp ∧ reg st'.data .rdx = reg st.data .rdx ∧
      Kept st.data.dmem st'.data.dmem ∧ SameOutside st.data.dmem st'.data.dmem fun _ => False) st := by
  have hm0 : Match (skipEnv B st.data) skipS st.data := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = B + BitVec.ofInt 64 8
    exact hsp
  have ebad : ∀ x ∈ skipBad, x.1.eval (skipEnv B st.data) = !x.2 := by
    intro x hx
    simp only [skipBad, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .rdx) (reg st.data .rdx)) (BitVec.ofNat 64 0) =
        false
      rw [cmp_eq]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
      exact decide_eq_false fun e => by rw [e] at h0; exact absurd h0 (by decide)
    · show (!CmpOp.apply .ult .W64 ((skipEnv B st.data).load 0 32 8) (reg st.data .rdx) &&
        !CmpOp.apply .eq .W64 ((skipEnv B st.data).load 0 32 8) (reg st.data .rdx)) = true
      rw [ProverX64V3Clmul.Trace.eval_load (env := skipEnv B st.data) (r := 0) (off := 32) hN, cmp_ult, cmp_eq,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64, decide_eq_false (by omega), decide_eq_false fun e => by
          rw [← e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64] at hlt
          omega]
      rfl
  obtain ⟨lv, hw, hok⟩ : ∃ lv, run AdditiveNttF64Transform.code jt [1165, 1418] 1160 skipS = some lv ∧
      ProverX64V3Clmul.DispKit.leavesOk skipGood skipBad lv = true := ⟨_, wSkipH, by decide +kernel⟩
  refine walk_cases hk hw hwf (ProverX64V3Clmul.DispKit.leavesOk_retOk hok) hpc hm0 fun lf hlf st' h' => ?_
  obtain ⟨hm, hcs, hpc'⟩ := h'
  have hg := ProverX64V3Clmul.DispKit.leaf_good hok ebad hlf hcs
  simp only [skipGood, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨hstop, g1⟩, g2⟩, g3⟩, hwi⟩ := hg
  rw [hstop] at hpc'
  exact .done _ ⟨hpc', hm.regs .rsp _ g1, hm.df, hm.regs .rbp _ g2, hm.regs .rdx _ g3,
    fun q hq => hm.kept_ro hwf q hq, fun q _ => ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf hwi
      fun r hr => absurd hr List.not_mem_nil⟩

/-- **From 1418 to the return**, `B` the frame's base, `res` the result, `f` the defer flag. -/
theorem hand_out (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {st : MachineState} {B res : BitVec 64}
    {f : Bool} (hwf : (endEnv B res st.data).WFRo) (hpc : st.pc = Host.addrOf (k + 1418))
    (hsp : rspOf st.data = B + 8#64) (hres : WordAt st.data.dmem (B + BitVec.ofNat 64 528) 8 res.toNat)
    (hbp : (reg st.data .rbp).toNat % 256 = if f then 1 else 0) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Int64.ofBitVec ((endEnv B res st.data).load 0 624 8) ∧
      rspOf st'.data = B + BitVec.ofNat 64 632 ∧ st'.data.df = st.data.df ∧
      (∀ y ∈ endRegs, reg st'.data y.1 = (endEnv B res st.data).load 0 y.2 8) ∧
      Kept st.data.dmem st'.data.dmem ∧ SameOutside st.data.dmem st'.data.dmem (InRange res 41) ∧
      (∀ y ∈ endWords, WordAt st'.data.dmem (res + BitVec.ofNat 64 y.1) 8
        ((endEnv B res st.data).load 0 y.2 8).toNat) ∧
      WordAt st'.data.dmem (res + BitVec.ofNat 64 24) 8 (reg st.data .rdx).toNat ∧
      st'.data.dmem.get? (res + BitVec.ofNat 64 40) = some (if f then 1 else 0)) st := by
  have hm0 : Match (endEnv B res st.data) endS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = B + BitVec.ofInt 64 8
      exact hsp
    · show (endEnv B res st.data).load 0 528 8 = res + BitVec.ofInt 64 0
      rw [ProverX64V3Clmul.Trace.eval_load (env := endEnv B res st.data) (r := 0) (off := 528) hres,
        ProverX64V3Clmul.Trace.ofNat_toNat', ProverX64V3Clmul.Trace.add_ofInt_zero]
  obtain ⟨lv, hw, hok⟩ : ∃ lv, run AdditiveNttF64Transform.code jt [] 1418 endS = some lv ∧
      ProverX64V3Clmul.DispKit.leavesOk endGood [] lv = true := ⟨_, wEndH, by decide +kernel⟩
  refine walk_cases hk hw hwf (ProverX64V3Clmul.DispKit.leavesOk_retOk hok) hpc hm0 fun lf hlf st' h' => ?_
  obtain ⟨hm, hcs, hpc'⟩ := h'
  have hg := ProverX64V3Clmul.DispKit.leaf_good hok (fun x hx => absurd hx List.not_mem_nil) hlf hcs
  simp only [endGood, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨hstop, hrsp⟩, hrg⟩, hwi⟩, w24⟩, w40⟩, hk2⟩, hws⟩ := hg
  rw [hstop] at hpc'
  have hb1 : (endEnv B res st.data).regions[1]? = some (res, 48) := rfl
  refine .done _ ⟨hpc', (hm.regs .rsp _ hrsp).trans ?_, hm.df, fun y hy =>
    hm.regs y.1 _ (of_decide_eq_true (List.all_eq_true.mp hrg y hy)), fun q hq => hm.kept_ro hwf q hq, fun q hq => ?_,
    fun y hy => ?_, ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm.bytesAt_write hb1 (show 24 + 8 ≤ 48 by decide)
      (ProverX64V3Clmul.Runtime.wroteAt_get w24)), ?_⟩
  · show B + BitVec.ofInt 64 ((632 : Nat) : Int) = _
    rw [BitVec.ofInt_natCast]
  · by_cases hin : InRange res 48 q
    · obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (hwf.noWrap 1 res 48 hb1) hin
      have h41 : ¬ i < 41 := fun h => hq (ProverX64V3Clmul.Runtime.inRange_add (by decide) h)
      have := hm.mem 1 res 48 hb1 i hi
      unfold memByte at this
      rw [ProverX64V3Clmul.Runtime.keepsOff_none hk2 hi (by
        intro ab hab
        obtain rfl := List.mem_singleton.mp hab
        show ¬ (0 ≤ i ∧ i < 41)
        omega)] at this
      exact this
    · refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf hwi fun r hr b sz hb hin' => ?_
      obtain rfl := List.mem_singleton.mp hr
      rw [hb1] at hb; cases hb; exact hin hin'
  · have hle : y.1 + 8 ≤ 48 := (show ∀ y ∈ endWords, y.1 + 8 ≤ 48 by decide) y hy
    exact ProverX64V3Clmul.Trace.wordAt_of_bytesAt
      (hm.bytesAt_write hb1 hle (ProverX64V3Clmul.Runtime.wroteAt_get (List.all_eq_true.mp hws y hy)))
  · have h := hm.mem 1 res 48 hb1 40 (by decide)
    unfold memByte at h
    have hf := ProverX64V3Clmul.Runtime.wroteAt_get w40 0 (by decide)
    rw [Nat.add_zero] at hf
    rw [hf] at h
    exact h.trans (congrArg some (trunc_byte hbp))

end

end

#guard_axioms hand_join
#guard_axioms hand_clear
#guard_axioms hand_skip
#guard_axioms hand_out

end ProverX64V3Clmul.Ntt.Transform
