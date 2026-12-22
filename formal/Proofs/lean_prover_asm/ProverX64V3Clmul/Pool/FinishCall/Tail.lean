module

public import ProverX64V3Clmul.Pool.FinishCall.ExecJoin
public import ProverX64V3Clmul.Pool.FinishCall.Pub

/-!
# The fixups' job's join in `segments::run` (x86-64)

`join_tail`: from `drain`'s return (`3776`), the `Pool` at `p` as the join reads it (`JoinAt`), RBP
`p`, R13 `0`, the frame's word at `80` the dispatch lock's address: `CLOSED` set, both locks taken
and released without a wake, no payload, to `L608` (`3849`) with RAX `IN_TASK`'s address (the
frame's word at `64`). Memory changes only in the `Pool`, there only at the join's offsets
(`JoinOff`), both locks' futex words and the payload `0` after.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Trace (eval_load add_ofNat_zero add_ofInt_zero ofNat_toNat' get?_of_unwritten
  apart_symm)

@[expose] public section

section
variable [Host]

/-- **The join** (`3776` to `L608`): under `JoinAt`, the dispatch lock's address in the frame at `80`
and `IN_TASK`'s at `64`, the frame, the `Pool` and `GLOBAL_PANIC_COUNT` apart, to `3849` with RAX
`IN_TASK`'s address; memory changed only at the `Pool`'s join offsets, both locks free and no
payload. -/
theorem join_tail {k : Nat} (hp : Placed Execute.SegmentsRun.code k) {S : Nat} {R p it : BitVec 64}
    (hF : FrameFit S R) {d : DataMem} (hj : JoinAt p d)
    (hla : WordAt d (R + 80#64) 8 (p + BitVec.ofNat 64 poolDispatchLock).toNat)
    (hit : WordAt d (R + 64#64) 8 it.toNat) (hfm : Mapped d (R - 8#64) 2456)
    (hP : Apart (R - 8#64) 2456 p poolBytes)
    (hG : Apart (R - 8#64) 2456 (addrOf globalPanicCountLabel) 8)
    (hPG : Apart p poolBytes (addrOf globalPanicCountLabel) 8) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 3776)) (hrsp : reg st.data .rsp = R) (hrbp : reg st.data .rbp = p)
    (hr13 : reg st.data .r13 = 0#64) (hd : st.data.dmem = d) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 3849) ∧ reg st'.data .rsp = R ∧
      reg st'.data .rax = it ∧ st'.data.df = st.data.df ∧ Kept d st'.data.dmem ∧
      SameOutside d st'.data.dmem (InRange p poolBytes) ∧
      (∀ i < poolBytes, ¬ JoinOff i →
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
      (envOf m).load 1 256 8 = BitVec.ofNat 64 0 ∧ (envOf m).load 1 384 8 = BitVec.ofNat 64 0 ∧
      (envOf m).load 1 544 4 = BitVec.ofNat 64 0 ∧ (envOf m).load 1 548 1 = BitVec.ofNat 64 0 ∧
      (envOf m).load 1 536 4 = BitVec.ofNat 64 1 ∧ (envOf m).load 1 552 8 = BitVec.ofNat 64 0 ∧
      (envOf m).load 2 0 8 = BitVec.ofNat 64 0 ∧
      (envOf m).load 0 88 8 = BitVec.ofNat 64 (p + BitVec.ofNat 64 poolDispatchLock).toNat ∧
      (envOf m).load 0 72 8 = BitVec.ofNat 64 it.toNat := fun m hm ↦ by
    have hw : ∀ {a : BitVec 64} {n v : Nat}, WordAt st.data.dmem a n v → WordAt (envOf m).mem0 a n v :=
      fun h ↦ by show WordAt m.dmem _ _ _; rw [hm]; exact h
    exact ⟨eval_load (hw hj.entry), eval_load (hw hj.exited), eval_load (hw hj.panicFutex),
      eval_load (hw hj.panicPoison), eval_load (hw hj.lock), eval_load (hw hj.payload),
      eval_load (hw (show WordAt _ (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0 by
                         rw [add_ofNat_zero]; exact hj.noPanic)),
      eval_load (hw (show WordAt _ (R - 8#64 + BitVec.ofNat 64 (80 + 8)) 8 _ by
                         rw [frame_addr]; exact hla)),
      eval_load (hw (show WordAt _ (R - 8#64 + BitVec.ofNat 64 (64 + 8)) 8 _ by
                         rw [frame_addr]; exact hit))⟩
  have hm0 : Match (envOf st.data) joinS st.data := by
    obtain ⟨-, -, -, -, -, -, -, h88, -⟩ := L st.data rfl
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial
      ⟨?_, trivial⟩
    · show reg st.data .rsp = R - 8#64 + BitVec.ofInt 64 8
      rw [hrsp, rsp8]
    · show reg st.data .rbp = p + BitVec.ofInt 64 0
      rw [hrbp, add_ofInt_zero]
    · exact hr13
    · show (envOf st.data).load 0 88 8 = p + BitVec.ofInt 64 536
      rw [h88, ofNat_toNat']; rfl
  obtain ⟨hs0, hbp0, h130, hax0, hmem0, hk0⟩ := jA_S
  refine walk_then hp jA_eq (hwfOf _ rfl) ⟨trivial, trivial⟩ hpc hm0 ⟨?_, trivial⟩
  rintro ⟨d1, pc1⟩ ⟨hm1, -, hpc1⟩
  have hd1 : d1.dmem = st.data.dmem := hm1.dmem_eq_ro (hwfOf _ rfl) hmem0
  obtain ⟨L256, L384, L544, L548, L536, L552, Lg, L88, L72⟩ := L d1 hd1
  have L256' := (L st.data rfl).1
  have hwf1 := hwfOf d1 hd1
  have hm1' : Match (envOf d1) joinS1 d1 := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial
      ⟨?_, trivial⟩
    · exact (hm1.regs .rsp _ hs0).trans (by
        show R - 8#64 + BitVec.ofInt 64 8 = R - 8#64 + BitVec.ofInt 64 8; rfl)
    · exact (hm1.regs .rbp _ hbp0).trans rfl
    · exact hm1.regs .r13 _ h130
    · exact (hm1.regs .rax _ hax0).trans (L256'.trans L256.symm)
    · show (envOf d1).load 0 88 8 = p + BitVec.ofInt 64 536
      rw [L88, ofNat_toNat']; rfl
  have c_exit : cExit.eval (envOf d1) = true := by
    simp only [cExit, SBool.eval, Sym.eval, L384, L256]; decide
  have c_pl : cPanicLock.eval (envOf d1) = true := by
    simp only [cPanicLock, SBool.eval, Sym.eval, L544]; decide
  have c_g : cGpcJ.eval (envOf d1) = false := by
    simp only [cGpcJ, SBool.eval, Sym.eval, Lg]; decide
  have c_pp : cPanicPoison.eval (envOf d1) = false := by
    simp only [cPanicPoison, SBool.eval, Sym.eval, L548]; decide
  have c_l2 : cLock2.eval (envOf d1) = false := by
    simp only [cLock2, SBool.eval, Sym.eval, L536]; decide
  have c_np : cNoPay.eval (envOf d1) = true := by
    simp only [cNoPay, SBool.eval, Sym.eval, L552]; decide
  obtain ⟨hs5, hax5, hmem5, hw5⟩ := jB_S5
  have hb1 : (envOf d1).regions[1]? = some (p, poolBytes) := rfl
  refine walk_then hp jB_eq hwf1 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial⟩ hpc1 hm1' ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc, -⟩, -⟩; rw [c_g] at hc; cases hc
  · rintro st' ⟨-, ⟨hc, -⟩, -⟩; rw [c_pp] at hc; cases hc
  · rintro st' ⟨-, ⟨hc, -⟩, -⟩; rw [c_g] at hc; cases hc
  · rintro st' ⟨-, ⟨hc, -⟩, -⟩; rw [c_g] at hc; cases hc
  · rintro st' ⟨-, ⟨hc, -⟩, -⟩; rw [c_l2] at hc; cases hc
  · rintro ⟨d2, pc2⟩ ⟨hm2, -, hpc2⟩
    have hwin : ∀ w ∈ jB.S5.mem, w.r = 1 → (536 ≤ w.off ∧ w.off + w.n ≤ 540) ∨
        (544 ≤ w.off ∧ w.off + w.n ≤ 548) ∨ (552 ≤ w.off ∧ w.off + w.n ≤ 560) ∨
        (256 ≤ w.off ∧ w.off + w.n ≤ 264) := by
      rw [hmem5]; decide
    have hz : ∀ {o n : Nat}, o + n ≤ poolBytes → n ≤ 8 → wroteAt 1 o n (.lit 0) jB.S5.mem = true →
        WordAt d2.dmem (p + BitVec.ofNat 64 o) n 0 := fun hon hn hwr ↦
      ProverX64V3Clmul.Pool.Fixups.wordAt_of_write hm2 hb1 hon (wroteAt_get hwr) (x := 0) rfl
        (Nat.pow_pos (by decide)) hn
    refine .done _ ⟨hpc2, (hm2.regs .rsp _ hs5).trans (rsp8 R),
      (hm2.regs .rax _ hax5).trans (by show (envOf d1).load 0 72 8 = it; rw [L72, ofNat_toNat']),
      hm2.df.trans (hm1.df), fun q hq ↦ hm2.kept_ro hwf1 q (by show (d1.dmem.get? q).isSome; rw [hd1]; exact hq), fun q hq ↦ ?_,
      fun i hi hJ ↦ ?_, hz (by decide) (by decide) (by rw [hmem5]; decide),
      hz (by decide) (by decide) (by rw [hmem5]; decide), hz (by decide) (by decide) (by rw [hmem5]; decide)⟩
    · rw [get?_of_unwritten hm2 hwf1 hw5 fun r hr b sz hb hin ↦ by
        rw [List.mem_singleton] at hr; subst hr; rw [hb1] at hb; cases hb; exact hq hin]
      show d1.dmem.get? q = _
      rw [hd1]
    · have := hm2.mem 1 p poolBytes hb1 i hi
      unfold memByte at this
      rw [findWrite_none fun w hw hr ↦ by
        have := hwin w hw hr; unfold JoinOff at hJ; omega] at this
      rw [this]
      show d1.dmem.get? _ = _
      rw [hd1]
  · rintro st' ⟨-, ⟨hc, -⟩, -⟩; rw [c_np] at hc; cases hc
  · rintro st' ⟨-, ⟨hc, -⟩, -⟩; rw [c_pl] at hc; cases hc
  · rintro st' ⟨-, ⟨hc, -⟩, -⟩; rw [c_exit] at hc; cases hc

end

end

end ProverX64V3Clmul.Pool.FinishCall
