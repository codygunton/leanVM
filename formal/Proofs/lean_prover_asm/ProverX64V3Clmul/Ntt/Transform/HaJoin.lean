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
- `hand_end`: from 1414 to the return. The inline path of `hand_over` comes to 1414 too. The code clears `IN_TASK`,
  writes the result's 41 bytes from the frame's words (`endWords`) and RBP's low byte, the defer flag, and pops the
  registers.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

@[expose] public section

/-- The walk's cuts: the end of the release, the payload's path (1351) and the other slow paths. -/
def hjCuts : List Nat := [1351, 1414, 1653, 1660, 1666, 1676, 1686, 1854, 1860]

sym_walk wJoinH := run AdditiveNttF64Transform.code jt hjCuts 1306 (joinS .rbx (.load 0 104 8))

/-- At 1414: region `0` the frame (RSP its offset `8`), `1` the `IN_TASK` byte, `2` the result. The frame's words at
`8` and `528` are their addresses. -/
def endS : SState := initRo [] [632, 1, 48] [(.rsp, .ptr 0 8)] [] [] [(.load 0 8 8, 1, 0), (.load 0 528 8, 2, 0)]

sym_walk wEndH := run AdditiveNttF64Transform.code jt [] 1414 endS

/-- The registers that the code pops, each with its word's offset in the frame. -/
def endRegs : List (Reg64 × Nat) := [(.rbx, 576), (.r12, 584), (.r13, 592), (.r14, 600), (.r15, 608), (.rbp, 616)]

/-- The result's words, each with the offset of the frame's word that it is copied from. -/
def endWords : List (Nat × Nat) := [(0, 32), (8, 72), (16, 136), (24, 64), (32, 168)]

/-- **The walk's leaf**: the return, RSP above the return address, the registers popped, and the writes. -/
def endGood (lf : Leaf) : Bool :=
  decide (lf.stop = .ret (.load 0 624 8)) && decide (lf.S.reg .rsp = some (.ptr 0 632)) &&
    endRegs.all (fun y => decide (lf.S.reg y.1 = some (.load 0 y.2 8))) &&
    ProverX64V3Clmul.Trace.writesIn [1, 2] lf.S &&
    ProverX64V3Clmul.Runtime.wroteAt 1 0 1 (.lit 0) lf.S.mem &&
    ProverX64V3Clmul.Runtime.wroteAt 2 40 1 (.un .trunc .W8 (.reg .rbp)) lf.S.mem &&
    ProverX64V3Clmul.Runtime.keepsOff 2 48 [(0, 41)] lf.S.mem &&
    endWords.all fun y => ProverX64V3Clmul.Runtime.wroteAt 2 y.1 8 (.load 0 y.2 8) lf.S.mem

/-- The walk's memory at 1414. -/
def endEnv [Kraken.Labels] (B it res : BitVec 64) (d : MachineData) : Env :=
  { Env.ofMachine d [(B, 632), (it, 1), (res, 48)] with roRegions := [] }

end

public section

/-- The byte that `movb` stores of a register whose low byte is `0`. -/
theorem trunc_byte {x : BitVec 64} (h : x.toNat % 256 = 0) :
    NativeRustcX64.Sym.byteOf (UnOp.apply .trunc .W8 x) 0 = 0 := by
  have e : UnOp.apply .trunc .W8 x = BitVec.setWidth 64 (BitVec.setWidth 8 x) := rfl
  refine byte_flag (b := false) ?_
  rw [e, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  show x.toNat % 2 ^ 8 % 2 ^ 64 % 256 = 0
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

/-- **From 1414 to the return**, `B` the frame's base, `it` `IN_TASK`'s byte, `res` the result. The defer flag
is `0`. -/
theorem hand_end (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {st : MachineState} {B it res : BitVec 64}
    (hwf : (endEnv B it res st.data).WFRo) (hpc : st.pc = Host.addrOf (k + 1414)) (hsp : rspOf st.data = B + 8#64)
    (hit : WordAt st.data.dmem (B + BitVec.ofNat 64 8) 8 it.toNat)
    (hres : WordAt st.data.dmem (B + BitVec.ofNat 64 528) 8 res.toNat) (hbp : (reg st.data .rbp).toNat % 256 = 0) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Int64.ofBitVec ((endEnv B it res st.data).load 0 624 8) ∧
      rspOf st'.data = B + BitVec.ofNat 64 632 ∧ st'.data.df = st.data.df ∧
      (∀ y ∈ endRegs, reg st'.data y.1 = (endEnv B it res st.data).load 0 y.2 8) ∧
      Kept st.data.dmem st'.data.dmem ∧
      SameOutside st.data.dmem st'.data.dmem (fun q => InRange it 1 q ∨ InRange res 41 q) ∧
      st'.data.dmem.get? it = some 0 ∧
      (∀ y ∈ endWords, WordAt st'.data.dmem (res + BitVec.ofNat 64 y.1) 8
        ((endEnv B it res st.data).load 0 y.2 8).toNat) ∧
      st'.data.dmem.get? (res + BitVec.ofNat 64 40) = some 0) st := by
  have load : ∀ {o : Nat} {v : BitVec 64}, WordAt st.data.dmem (B + BitVec.ofNat 64 o) 8 v.toNat →
      (endEnv B it res st.data).load 0 o 8 = v := fun {o v} hw => by
    rw [ProverX64V3Clmul.Trace.eval_load (env := endEnv B it res st.data) (r := 0) (off := o) (v := v.toNat) hw,
      ProverX64V3Clmul.Trace.ofNat_toNat']
  have hm0 : Match (endEnv B it res st.data) endS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩
    · show reg st.data .rsp = B + BitVec.ofInt 64 8
      exact hsp
    · show (endEnv B it res st.data).load 0 8 8 = it + BitVec.ofInt 64 0
      rw [load hit, ProverX64V3Clmul.Trace.add_ofInt_zero]
    · show (endEnv B it res st.data).load 0 528 8 = res + BitVec.ofInt 64 0
      rw [load hres, ProverX64V3Clmul.Trace.add_ofInt_zero]
  obtain ⟨lv, hw, hok⟩ : ∃ lv, run AdditiveNttF64Transform.code jt [] 1414 endS = some lv ∧
      ProverX64V3Clmul.DispKit.leavesOk endGood [] lv = true := ⟨_, wEndH, by decide +kernel⟩
  refine walk_cases hk hw hwf (ProverX64V3Clmul.DispKit.leavesOk_retOk hok) hpc hm0 fun lf hlf st' h' => ?_
  obtain ⟨hm, hcs, hpc'⟩ := h'
  have hg := ProverX64V3Clmul.DispKit.leaf_good hok (fun x hx => absurd hx List.not_mem_nil) hlf hcs
  simp only [endGood, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨hstop, hrsp⟩, hrg⟩, hwi⟩, w1⟩, w40⟩, hk2⟩, hws⟩ := hg
  rw [hstop] at hpc'
  have hb1 : (endEnv B it res st.data).regions[1]? = some (it, 1) := rfl
  have hb2 : (endEnv B it res st.data).regions[2]? = some (res, 48) := rfl
  have one : ∀ {r o : Nat} {b : BitVec 64} {sz : Nat} {v : Sym}, (endEnv B it res st.data).regions[r]? = some (b, sz) →
      o + 1 ≤ sz → ProverX64V3Clmul.Runtime.wroteAt r o 1 v lf.S.mem = true →
      st'.data.dmem.get? (b + BitVec.ofNat 64 o) =
        some (NativeRustcX64.Sym.byteOf (v.eval (endEnv B it res st.data)) 0) := fun {r o b sz v} hb ho hw => by
    have h := hm.mem r b sz hb o (by omega)
    unfold memByte at h
    have hf := ProverX64V3Clmul.Runtime.wroteAt_get hw 0 (by decide)
    rw [Nat.add_zero] at hf
    rw [hf] at h
    exact h
  refine .done _ ⟨hpc', (hm.regs .rsp _ hrsp).trans ?_, hm.df, fun y hy =>
    hm.regs y.1 _ (of_decide_eq_true (List.all_eq_true.mp hrg y hy)), fun q hq => hm.kept_ro hwf q hq, fun q hq => ?_,
    ?_, fun y hy => ?_, (one hb2 (by decide) w40).trans (congrArg some (trunc_byte hbp))⟩
  · show B + BitVec.ofInt 64 ((632 : Nat) : Int) = _
    rw [BitVec.ofInt_natCast]
  · by_cases hin : InRange res 48 q
    · obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (hwf.noWrap 2 res 48 hb2) hin
      have h41 : ¬ i < 41 := fun h => hq (.inr (ProverX64V3Clmul.Runtime.inRange_add (by decide) h))
      have := hm.mem 2 res 48 hb2 i hi
      unfold memByte at this
      rw [ProverX64V3Clmul.Runtime.keepsOff_none hk2 hi (by
        intro ab hab
        obtain rfl := List.mem_singleton.mp hab
        show ¬ (0 ≤ i ∧ i < 41)
        omega)] at this
      exact this
    · refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf hwi fun r hr b sz hb hin' => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [hb1] at hb; cases hb; exact hq (.inl hin')
      · rw [hb2] at hb; cases hb; exact hin hin'
  · have h := one hb1 (by decide) w1
    rw [BitVec.add_zero] at h
    exact h.trans (congrArg some (show NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 0) 0 = 0 by decide))
  · have hle : y.1 + 8 ≤ 48 := (show ∀ y ∈ endWords, y.1 + 8 ≤ 48 by decide) y hy
    exact ProverX64V3Clmul.Trace.wordAt_of_bytesAt
      (hm.bytesAt_write hb2 hle (ProverX64V3Clmul.Runtime.wroteAt_get (List.all_eq_true.mp hws y hy)))

end

end

#guard_axioms hand_join
#guard_axioms hand_end

end ProverX64V3Clmul.Ntt.Transform
