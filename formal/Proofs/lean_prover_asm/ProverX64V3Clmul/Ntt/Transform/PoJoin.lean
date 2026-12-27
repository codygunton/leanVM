module

public import ProverX64V3Clmul.Ntt.Transform.PoLock
public import ProverX64V3Clmul.Runtime.DispKit.Walk
import ProverAsm.Heavy

/-!
# A dispatch of `transform`: the release of the pool's locks after the wait

After the wait the site takes the panic lock (`lock cmpxchg` at `pool + 544`), reads the poison byte and the payload
(`552`), which it clears, releases the panic lock and the dispatch lock (`xchg` of `0`), and goes on if there is no
payload. `join_run` runs this code for any site: the walk `lv` from `start` and its check are arguments. The dispatch
lock's address is the value `lk`: a word of the frame or a register.

The walk stops at the slow paths: a taken or contended lock, a panic in progress, the poison byte, a payload
(`joinBad`). The pool's words at the end of the wait exclude them. The memory is `poEnv`'s, as for the lock's walk.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

@[expose] public section

/-- At the end of the wait: region `0` the frame (RSP its offset `8`), `1` `POOL`'s 12 bytes, `2`
`GLOBAL_PANIC_COUNT` (both read-only), `3` the `Pool`, in the register `pR`; `lk` the dispatch lock's address. -/
def joinS (pR : Reg64) (lk : Sym) : SState :=
  initRo [1, 2] [632, 12, 8, 640] [(.rsp, .ptr 0 8), (pR, .ptr 3 0)] [(poolLabel, 1), (globalPanicCountLabel, 2)] []
    [(lk, 3, 536)]

/-- **The walk's good leaf**, at `stop`: RSP the frame, the registers `rv`, and in the `Pool` the two locks free and
the payload's first word `0`, nothing else written. -/
def joinGood (stop : Nat) (rv : List (Reg64 × Sym)) (lf : Leaf) : Bool :=
  decide (lf.stop = .at stop) && decide (lf.S.reg .rsp = some (.ptr 0 8)) &&
    rv.all (fun y => decide (lf.S.reg y.1 = some y.2)) && ProverX64V3Clmul.Trace.writesIn [3] lf.S &&
    ProverX64V3Clmul.Runtime.keepsOff 3 640 [(536, 540), (544, 548), (552, 560)] lf.S.mem &&
    ProverX64V3Clmul.Runtime.wroteAt 3 536 4 (.lit 0) lf.S.mem &&
    ProverX64V3Clmul.Runtime.wroteAt 3 544 4 (.lit 0) lf.S.mem &&
    ProverX64V3Clmul.Runtime.wroteAt 3 552 8 (.lit 0) lf.S.mem

/-- No payload. -/
def noPayload : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 3 552 8) (.load 3 552 8)) (.lit 0)

/-- The conditions of the slow paths: a panic in progress, the panic lock poisoned or taken, the dispatch lock
contended, a payload. -/
def joinBad : List (SBool × Bool) :=
  [(ProverX64V3Clmul.DispKit.cGpc 2, true), (ProverX64V3Clmul.DispKit.cGpc0 2, false),
    (ProverX64V3Clmul.DispKit.cPoison 3 548, true), (.cmp .eq .W32 (.lit 0) (.load 3 544 4), false),
    (.cmp .eq .W32 (.load 3 536 4) (.lit 2), true), (noPayload, false), (noPayload.not, true)]

section
variable [Kraken.Labels]

/-- **The pool's words at the end of the wait**, the pool at `p`: the dispatch lock taken, the panic lock free and not
poisoned, no payload, no thread panicking. -/
structure WaitEnd (p : BitVec 64) (d : DataMem) : Prop where
  lock : WordAt d (p + BitVec.ofNat 64 poolDispatchLock) 4 1
  panicLock : WordAt d (p + BitVec.ofNat 64 poolPanicLock) 4 0
  poison : WordAt d (p + BitVec.ofNat 64 (poolPanicLock + 4)) 1 0
  payload : WordAt d (p + BitVec.ofNat 64 poolPanicPayload) 8 0
  noPanic : NoPanic d

/-- **What the release does to memory**, from `d` to `d'`: it writes the two locks' words and the payload's first word,
all `0` at the end, and nothing else. -/
structure Released (p : BitVec 64) (d d' : DataMem) : Prop where
  kept : Kept d d'
  far : ∀ q, ¬ InRange p poolBytes q → d'.get? q = d.get? q
  pool : ∀ i < poolBytes, ¬ (536 ≤ i ∧ i < 540 ∨ 544 ≤ i ∧ i < 548 ∨ 552 ≤ i ∧ i < 560) →
    d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)
  lock : WordAt d' (p + BitVec.ofNat 64 poolDispatchLock) 4 0
  panicLock : WordAt d' (p + BitVec.ofNat 64 poolPanicLock) 4 0
  payload : WordAt d' (p + BitVec.ofNat 64 poolPanicPayload) 8 0

end

end

public section

section
variable [Kraken.Labels]

/-- The slow paths' conditions do not hold. -/
theorem joinBad_off {B p : BitVec 64} {d : MachineData} (h : WaitEnd p d.dmem) :
    ∀ x ∈ joinBad, x.1.eval (poEnv B p d) = !x.2 := by
  have hG : (poEnv B p d).load 2 0 8 = BitVec.ofNat 64 0 := ProverX64V3Clmul.Trace.eval_load (by
    show WordAt d.dmem (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0
    rw [BitVec.add_zero]
    exact h.noPanic)
  have hL : (poEnv B p d).load 3 536 4 = BitVec.ofNat 64 1 := ProverX64V3Clmul.Trace.eval_load h.lock
  have hP : (poEnv B p d).load 3 544 4 = BitVec.ofNat 64 0 := ProverX64V3Clmul.Trace.eval_load h.panicLock
  have hB : (poEnv B p d).load 3 548 1 = BitVec.ofNat 64 0 := ProverX64V3Clmul.Trace.eval_load h.poison
  have hN : (poEnv B p d).load 3 552 8 = BitVec.ofNat 64 0 := ProverX64V3Clmul.Trace.eval_load h.payload
  intro x hx
  simp only [joinBad, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64
      (BinOp.apply .shl .W64 ((poEnv B p d).load 2 0 8) (BitVec.ofNat 64 1))
      (BinOp.apply .shl .W64 ((poEnv B p d).load 2 0 8) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0)) = false
    rw [hG]
    decide
  · show CmpOp.apply .eq .W64 (BinOp.apply .and .W64
      (BinOp.apply .shl .W64 ((poEnv B p d).load 2 0 8) (BitVec.ofNat 64 1))
      (BinOp.apply .shl .W64 ((poEnv B p d).load 2 0 8) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0) = true
    rw [hG]
    decide
  · show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32 ((poEnv B p d).load 3 548 1))
      (UnOp.apply (.zext .W8) .W32 ((poEnv B p d).load 3 548 1))) (BitVec.ofNat 64 0)) = false
    rw [hB]
    decide
  · show CmpOp.apply .eq .W32 (BitVec.ofNat 64 0) ((poEnv B p d).load 3 544 4) = true
    rw [hP]
    decide
  · show CmpOp.apply .eq .W32 ((poEnv B p d).load 3 536 4) (BitVec.ofNat 64 2) = false
    rw [hL]
    decide
  · show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((poEnv B p d).load 3 552 8) ((poEnv B p d).load 3 552 8))
      (BitVec.ofNat 64 0) = true
    rw [hN]
    decide
  · show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((poEnv B p d).load 3 552 8) ((poEnv B p d).load 3 552 8))
      (BitVec.ofNat 64 0)) = false
    rw [hN]
    decide

end

section
variable [Host] {k : Nat}

/-- **The release of the pool's locks**, from the end of the wait (`start`) to `stop`: no slow path is taken. The
registers `rv` have their values over the state at the end of the wait. -/
theorem join_run (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {cuts : List Nat} {start stop : Nat}
    {pR : Reg64} {lk : Sym} {rv : List (Reg64 × Sym)} {lv : List Leaf}
    (hw : run AdditiveNttF64Transform.code jt cuts start (joinS pR lk) = some lv)
    (hok : ProverX64V3Clmul.DispKit.leavesOk (joinGood stop rv) joinBad lv = true) {st : MachineState}
    {B p : BitVec 64} (hwf : (poEnv B p st.data).WFRo) (hpc : st.pc = Host.addrOf (k + start))
    (hsp : rspOf st.data = B + 8#64) (hpR : reg st.data pR = p)
    (hlk : lk.eval (poEnv B p st.data) = p + BitVec.ofNat 64 poolDispatchLock) (h : WaitEnd p st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + stop) ∧ rspOf st'.data = B + 8#64 ∧
      st'.data.df = st.data.df ∧ (∀ y ∈ rv, reg st'.data y.1 = y.2.eval (poEnv B p st.data)) ∧
      Released p st.data.dmem st'.data.dmem) st := by
  have hm0 : Match (poEnv B p st.data) (joinS pR lk) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨rfl, rfl, trivial⟩ trivial
      ⟨?_, trivial⟩
    · show reg st.data .rsp = B + BitVec.ofInt 64 8
      exact hsp
    · show reg st.data pR = p + BitVec.ofInt 64 0
      rw [hpR, ProverX64V3Clmul.Trace.add_ofInt_zero]
    · show lk.eval (poEnv B p st.data) = p + BitVec.ofInt 64 536
      exact hlk
  refine walk_cases hk hw hwf (ProverX64V3Clmul.DispKit.leavesOk_retOk hok) hpc hm0 fun lf hlf st' h' => ?_
  obtain ⟨hm, hcs, hpc'⟩ := h'
  have hg := ProverX64V3Clmul.DispKit.leaf_good hok (joinBad_off h) hlf hcs
  simp only [joinGood, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨hstop, hrsp⟩, hrv⟩, hwi⟩, hpw⟩, w536⟩, w544⟩, w552⟩ := hg
  rw [hstop] at hpc'
  have hb3 : (poEnv B p st.data).regions[3]? = some (p, poolBytes) := rfl
  have hw0 : ∀ {o n : Nat}, o + n ≤ poolBytes → ProverX64V3Clmul.Runtime.wroteAt 3 o n (.lit 0) lf.S.mem = true →
      WordAt st'.data.dmem (p + BitVec.ofNat 64 o) n 0 := fun ho hw =>
    ProverX64V3Clmul.DispKit.wordAt_of_bytesAt' (x := BitVec.ofNat 64 0)
      (hm.bytesAt_write hb3 ho (ProverX64V3Clmul.Runtime.wroteAt_get hw)) (Nat.pow_pos (by decide))
  refine .done _ ⟨hpc', hm.regs .rsp _ hrsp, hm.df, fun y hy =>
    hm.regs y.1 _ (of_decide_eq_true (List.all_eq_true.mp hrv y hy)), fun q hq => hm.kept_ro hwf q hq, fun q hq => ?_,
    fun i hi hn => ?_, hw0 (by decide) w536, hw0 (by decide) w544, hw0 (by decide) w552⟩
  · refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf hwi fun r hr b sz hb hin => ?_
    rw [List.mem_singleton] at hr
    subst hr
    rw [hb3] at hb
    cases hb
    exact hq hin
  · have := hm.mem 3 p poolBytes hb3 i hi
    unfold memByte at this
    rw [ProverX64V3Clmul.Runtime.keepsOff_none hpw hi (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro ab (rfl | rfl | rfl) <;> simp only <;> omega)] at this
    exact this

end

end

#guard_axioms join_run

end ProverX64V3Clmul.Ntt.Transform
