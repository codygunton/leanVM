module

public import ProverX64V3Clmul.Pool.FinishCall.ExecOpen
public import ProverX64V3Clmul.Pool.FinishCall.Pub

/-!
# A dispatch of `segments::run`, from the end of its wait (x86-64)

`out_tail`: from `out`, where the pool's contract ends (`Pool::entry` closed, every worker that joined gone), the `Pool`
at `p` as the join reads it (`OutAt`), RBP `p`, R13 `0`, the dispatch lock's address in the frame: the panic lock taken
and released, no payload, the dispatch lock released without a wake, with RAX `IN_TASK`'s address (the frame's word at
`64`). Memory changes only in the `Pool`, there only at `OutOff`.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Trace (eval_load add_ofNat_zero add_ofInt_zero ofNat_toNat' get?_of_unwritten
  apart_symm)

@[expose] public section

/-- The `Pool`'s offsets that the join writes after the wait: both locks' futex words and the payload's first word. -/
def OutOff (i : Nat) : Prop := (536 ≤ i ∧ i < 540) ∨ (544 ≤ i ∧ i < 548) ∨ (552 ≤ i ∧ i < 560)

section
variable [Kraken.Labels]

/-- **The `Pool` at the end of the wait**, as the join reads it: the dispatch lock taken and not poisoned, the panic
lock free and not poisoned, no payload, the `Pool` data memory that does not wrap around, and no thread panicking. The
counts (`entry`, `exited`) are not read again. -/
structure OutAt (p : BitVec 64) (d : DataMem) : Prop where
  lock : WordAt d (p + BitVec.ofNat 64 poolDispatchLock) 4 1
  panicLock : WordAt d (p + BitVec.ofNat 64 poolPanicLock) 5 0
  payload : WordAt d (p + BitVec.ofNat 64 poolPanicPayload) 8 0
  mapped : Mapped d p poolBytes
  nw : NoWrap p poolBytes
  noPanic : NoPanic d
  panicNw : NoWrap (addrOf globalPanicCountLabel) 8

/-- The panic lock's futex word is free. -/
theorem OutAt.panicFutex {p : BitVec 64} {d : DataMem} (h : OutAt p d) :
    WordAt d (p + BitVec.ofNat 64 poolPanicLock) 4 0 := by
  have := WordAt.zero_sub h.panicLock (o := 0) (m := 4) (by decide)
  rwa [BitVec.add_zero] at this

/-- The panic lock is not poisoned: its poison byte, at `p + 548`, is `0`. -/
theorem OutAt.panicPoison {p : BitVec 64} {d : DataMem} (h : OutAt p d) :
    WordAt d (p + BitVec.ofNat 64 (poolPanicLock + 4)) 1 0 := by
  have := WordAt.zero_sub h.panicLock (o := 4) (m := 1) (by decide)
  rwa [add_off] at this

end

section
variable [Host]

/-- **The join after the wait** (`J.out` to `J.fin`): under `OutAt`, the dispatch lock's address in the frame at `J.lo`
and `IN_TASK`'s at `64`, the frame, the `Pool` and `GLOBAL_PANIC_COUNT` apart, to `J.fin` with RAX `IN_TASK`'s address;
memory changed only at `OutOff`, both locks free and no payload. -/
theorem out_tail {k : Nat} (hp : Placed Execute.SegmentsRun.code k) (J : OutCode) {S : Nat}
    {R p it : BitVec 64} (hF : FrameFit S R) {d : DataMem} (hj : OutAt p d)
    (hla : WordAt d (R + BitVec.ofNat 64 J.lo) 8 (p + BitVec.ofNat 64 poolDispatchLock).toNat)
    (hit : WordAt d (R + 64#64) 8 it.toNat) (hfm : Mapped d (R - 8#64) 2456)
    (hP : Apart (R - 8#64) 2456 p poolBytes)
    (hG : Apart (R - 8#64) 2456 (addrOf globalPanicCountLabel) 8)
    (hPG : Apart p poolBytes (addrOf globalPanicCountLabel) 8) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + J.out)) (hrsp : reg st.data .rsp = R) (hrbp : reg st.data .rbp = p)
    (hr13 : reg st.data .r13 = 0#64) (hd : st.data.dmem = d) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + J.fin) ∧ reg st'.data .rsp = R ∧
      reg st'.data .rax = it ∧ st'.data.df = st.data.df ∧ Kept d st'.data.dmem ∧
      SameOutside d st'.data.dmem (InRange p poolBytes) ∧
      (∀ i < poolBytes, ¬ OutOff i →
        st'.data.dmem.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) ∧
      WordAt st'.data.dmem (p + BitVec.ofNat 64 poolDispatchLock) 4 0 ∧
      WordAt st'.data.dmem (p + BitVec.ofNat 64 poolPanicLock) 4 0 ∧
      WordAt st'.data.dmem (p + BitVec.ofNat 64 poolPanicPayload) 8 0) st := by
  subst hd
  -- The walks' environment at a state of memory `st.data.dmem`.
  let envOf : MachineData → Env := fun m ↦ { Env.ofMachine m [(R - 8#64, 2456), (p, poolBytes),
    (addrOf globalPanicCountLabel, 8)] with roRegions := [2] }
  have hwfOf : ∀ m : MachineData, m.dmem = st.data.dmem → (envOf m).WFRo := fun m hm ↦ by
    refine Env.wf_of_ro (env := envOf m) ⟨⟨by show Mapped m.dmem _ _; rw [hm]; exact hfm, hF.noWrap⟩,
      ⟨by show Mapped m.dmem _ _; rw [hm]; exact hj.mapped, hj.nw⟩,
      ⟨by show Mapped m.dmem _ _; rw [hm]; exact hj.noPanic.1, hj.panicNw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr01 : r = 0 ∨ r = 1 := by
      simp only [envOf, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rcases hr01 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact hP
      · exact hG
    · rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact apart_symm hP
      · exact hPG
  -- The words the walks read, in memory `st.data.dmem`.
  have L : ∀ m : MachineData, m.dmem = st.data.dmem →
      (envOf m).load 1 544 4 = BitVec.ofNat 64 0 ∧ (envOf m).load 1 548 1 = BitVec.ofNat 64 0 ∧
      (envOf m).load 1 536 4 = BitVec.ofNat 64 1 ∧ (envOf m).load 1 552 8 = BitVec.ofNat 64 0 ∧
      (envOf m).load 2 0 8 = BitVec.ofNat 64 0 ∧
      (envOf m).load 0 (J.lo + 8) 8 = BitVec.ofNat 64 (p + BitVec.ofNat 64 poolDispatchLock).toNat ∧
      (envOf m).load 0 72 8 = BitVec.ofNat 64 it.toNat := fun m hm ↦ by
    have hw : ∀ {a : BitVec 64} {n v : Nat}, WordAt st.data.dmem a n v → WordAt (envOf m).mem0 a n v :=
      fun h ↦ by show WordAt m.dmem _ _ _; rw [hm]; exact h
    exact ⟨eval_load (hw hj.panicFutex),
      eval_load (hw hj.panicPoison), eval_load (hw hj.lock), eval_load (hw hj.payload),
      eval_load (hw (show WordAt _ (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0 by
                         rw [add_ofNat_zero]; exact hj.noPanic)),
      eval_load (hw (show WordAt _ (R - 8#64 + BitVec.ofNat 64 (J.lo + 8)) 8 _ by
                         rw [frame_addr]; exact hla)),
      eval_load (hw (show WordAt _ (R - 8#64 + BitVec.ofNat 64 (64 + 8)) 8 _ by
                         rw [frame_addr]; exact hit))⟩
  obtain ⟨L544, L548, L536, L552, Lg, L88, L72⟩ := L st.data rfl
  have hwf1 := hwfOf st.data rfl
  have hm0 : Match (envOf st.data) (joinS J.lo) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial
      ⟨?_, trivial⟩
    · show reg st.data .rsp = R - 8#64 + BitVec.ofInt 64 8
      rw [hrsp, rsp8]
    · show reg st.data .rbp = p + BitVec.ofInt 64 0
      rw [hrbp, add_ofInt_zero]
    · exact hr13
    · show (envOf st.data).load 0 (J.lo + 8) 8 = p + BitVec.ofInt 64 536
      rw [L88, ofNat_toNat']; rfl
  have c_pl : cPanicLock.eval (envOf st.data) = true := by
    simp only [cPanicLock, SBool.eval, Sym.eval, L544]; decide
  have c_g : cGpcJ.eval (envOf st.data) = false := by
    simp only [cGpcJ, SBool.eval, Sym.eval, Lg]; decide
  have c_pp : cPanicPoison.eval (envOf st.data) = false := by
    simp only [cPanicPoison, SBool.eval, Sym.eval, L548]; decide
  have c_l2 : cLock2.eval (envOf st.data) = false := by
    simp only [cLock2, SBool.eval, Sym.eval, L536]; decide
  have c_np : cNoPay.eval (envOf st.data) = true := by
    simp only [cNoPay, SBool.eval, Sym.eval, L552]; decide
  obtain ⟨hs5, hax5, hw5⟩ := J.b5_S
  obtain ⟨z536, z544, z552⟩ := J.zero
  have hb1 : (envOf st.data).regions[1]? = some (p, poolBytes) := rfl
  refine walk_then hp J.eq hwf1 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial⟩ hpc hm0 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc, -⟩, -⟩; rw [c_g] at hc; cases hc
  · rintro st' ⟨-, ⟨hc, -⟩, -⟩; rw [c_pp] at hc; cases hc
  · rintro st' ⟨-, ⟨hc, -⟩, -⟩; rw [c_g] at hc; cases hc
  · rintro st' ⟨-, ⟨hc, -⟩, -⟩; rw [c_g] at hc; cases hc
  · rintro st' ⟨-, ⟨hc, -⟩, -⟩; rw [c_l2] at hc; cases hc
  · rintro ⟨d2, pc2⟩ ⟨hm2, -, hpc2⟩
    have hwin := J.win
    have hz : ∀ {o n : Nat}, o + n ≤ poolBytes → n ≤ 8 → wroteAt 1 o n (.lit 0) J.b5.mem = true →
        WordAt d2.dmem (p + BitVec.ofNat 64 o) n 0 := fun hon hn hwr ↦
      ProverX64V3Clmul.Pool.Fixups.wordAt_of_write hm2 hb1 hon (wroteAt_get hwr) (x := 0) rfl
        (Nat.pow_pos (by decide)) hn
    refine .done _ ⟨hpc2, (hm2.regs .rsp _ hs5).trans (rsp8 R),
      (hm2.regs .rax _ hax5).trans (by show (envOf st.data).load 0 72 8 = it; rw [L72, ofNat_toNat']),
      hm2.df, fun q hq ↦ hm2.kept_ro hwf1 q hq, fun q hq ↦ ?_,
      fun i hi hJ ↦ ?_, hz (by decide) (by decide) z536, hz (by decide) (by decide) z544,
      hz (by decide) (by decide) z552⟩
    · rw [get?_of_unwritten hm2 hwf1 hw5 fun r hr b sz hb hin ↦ by
        rw [List.mem_singleton] at hr; subst hr; rw [hb1] at hb; cases hb; exact hq hin]
      rfl
    · have := hm2.mem 1 p poolBytes hb1 i hi
      unfold memByte at this
      rw [findWrite_none fun w hw hr ↦ by
        have := hwin w hw hr; unfold OutOff at hJ; omega] at this
      exact this
  · rintro st' ⟨-, ⟨hc, -⟩, -⟩; rw [c_np] at hc; cases hc
  · rintro st' ⟨-, ⟨hc, -⟩, -⟩; rw [c_pl] at hc; cases hc

end

end

end ProverX64V3Clmul.Pool.FinishCall
