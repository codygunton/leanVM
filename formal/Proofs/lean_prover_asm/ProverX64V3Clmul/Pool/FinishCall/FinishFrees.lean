module

public import ProverX64V3Clmul.Pool.FinishCall.Left
public import ProverX64V3Clmul.Pool.FinishCall.TailWalks
public meta import ProverX64V3Clmul.Pool.FinishCall.TailWalks

/-!
# `finish`'s end: the two frees after `RowSet::append` (x86-64)

From `RowSet::append`'s return (`4669`) to `L752` (`4679`), where `finish` ends: `free(parts)` unless there is no output
(`[R + 24] = [R + 104]`), then `free(buffer)` (`[R + 536]`) unless its capacity (`[R + 528]`) is `0`. `run_free` is a test of
`run` and the `free` that it guards, for any such pair in the frame at `R`. `finish_frees` runs both: `L752` with `Left`, the
two blocks freed.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Trace (apart_of_not_inRange eq_apply ofNat_toNat')
open ProverX64V3Clmul.Trace.Append (InLive slot frame_load fb_add8)
open ProverX64V3Clmul.Trace.Append.Body (XFree RsRt RHyp got_free_byte xd_push xd_free AppendRet)

@[expose] public section

/-- At a test: region 0 the frame from the return slot, region 1 `free`'s GOT slot, which holds `free`. -/
def freeS : SState :=
  (init [2456, 8] [(.rsp, .ptr 0 8)] [] [] [(.label "free@GOTPCREL", 1, 0)]).withKnownBytes 1 0 8 (.label "free")

/-- The buffer's capacity (the frame's word at `528`) is `0`. -/
def cNoBuf : SBool := .cmp .eq .W64 (.load 0 536 8) (.lit 0)

end

set_option Elab.async false

sym_walk tF1 := run code tjt tailCuts 4669 freeS
sym_walk tF2 := run code tjt tailCuts 4674 freeS

@[expose] public section

theorem tF1_eq : run code tjt tailCuts 4669 freeS = some
    [⟨[(cNone, true)], tF1.S0, .at 4674⟩, ⟨[(cNone, false)], tF1.S1, .call "free" 4674⟩] := by
  rw [tF1]; rfl

theorem tF2_eq : run code tjt tailCuts 4674 freeS = some
    [⟨[(cNoBuf, true)], tF2.S0, .at 4679⟩, ⟨[(cNoBuf, false)], tF2.S1, .call "free" 4679⟩] := by
  rw [tF2]; rfl

theorem tF_S : (tF1.S0.reg .rsp = some (.ptr 0 8) ∧ tF1.S0.mem = []) ∧
    (tF1.S1.reg .rsp = some (.ptr 0 0) ∧ tF1.S1.reg .rdi = some (.reg .rbx) ∧ tF1.S1.mem = [⟨0, 0, 8, .retAddr⟩]) ∧
    (tF2.S0.reg .rsp = some (.ptr 0 8) ∧ tF2.S0.mem = []) ∧
    (tF2.S1.reg .rsp = some (.ptr 0 0) ∧ tF2.S1.reg .rdi = some (.load 0 544 8) ∧
      tF2.S1.mem = [⟨0, 0, 8, .retAddr⟩]) := by
  decide +kernel

/-- The code's place after a test: at directive `j`, RSP the frame `R`, the direction flag clear. -/
structure AtR [Host] (k j : Nat) (R : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + j)
  rsp : reg st.data .rsp = R
  df : st.data.df = false

section
variable [Kraken.Labels]

/-- The environment at a test, the return address `ret`. -/
abbrev freeEnv (R : BitVec 64) (m : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine m [(R - 8#64, 2456), (gotAddr "free", 8)] (fun _ ↦ 0) ret

/-- **What a test and its `free` need of the frame at `R`**, a stack of `S` bytes below it: the frame's place, the runtime in
place, the frame and the stack data memory that is not the runtime's and in no live block, and off the runtime's GOT slots. -/
structure FreeAt (rt : Runtime) (S : Nat) (R : BitVec 64) (σ : RtState) (d : DataMem) : Prop where
  lo : S + 8 ≤ R.toNat
  hi : R.toNat + 2448 ≤ 2 ^ 64
  rt : RtAt rt σ d
  ok : ∀ q, callStk R S q ∨ InRange R 2448 q → (d.get? q).isSome ∧ ¬ σ.own q ∧ ¬ InLive σ q
  got : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ (callStk R S (gotAddr l + BitVec.ofNat 64 i) ∨
    InRange R 2448 (gotAddr l + BitVec.ofNat 64 i))


end

end

public section

theorem freeAt_split {S : Nat} {R q : BitVec 64} (hlo : S + 8 ≤ R.toNat) (hhi : R.toNat + 2448 ≤ 2 ^ 64) {n : Nat}
    (hn : n ≤ S + 2456) (h : InRange (R - BitVec.ofNat 64 (S + 8)) n q) : callStk R S q ∨ InRange R 2448 q := by
  have e1 : (R - BitVec.ofNat 64 (S + 8)).toNat = R.toNat - (S + 8) := KeccakGkr.toNat_sub_of_le hlo
  have := q.isLt
  unfold callStk InRange at *
  rw [BitVec.toNat_sub, e1] at h ⊢
  rw [BitVec.toNat_sub]
  omega

theorem freeAt_frame {S : Nat} {R q : BitVec 64} (hlo : S + 8 ≤ R.toNat) (hhi : R.toNat + 2448 ≤ 2 ^ 64)
    (h : InRange (R - 8#64) 2456 q) : callStk R S q ∨ InRange R 2448 q := by
  refine freeAt_split hlo hhi le_rfl ?_
  have e1 : (R - BitVec.ofNat 64 (S + 8)).toNat = R.toNat - (S + 8) := KeccakGkr.toNat_sub_of_le hlo
  have e2 : (R - 8#64).toNat = R.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have := q.isLt
  unfold InRange at *
  rw [BitVec.toNat_sub, e2] at h
  rw [BitVec.toNat_sub, e1]
  omega

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {R : BitVec 64} {σ : RtState} {d : DataMem}

/-- The header that `RsRt` asks for, in the frame. -/
theorem FreeAt.rhyp (h : FreeAt rt S R σ d) : RHyp S R (fun _ ↦ False) (R + 1000#64) := by
  have h1 := h.lo
  have h2 := h.hi
  have e1 : (R - BitVec.ofNat 64 (S + 8)).toNat = R.toNat - (S + 8) := KeccakGkr.toNat_sub_of_le h1
  have e3 : (R + 1000#64).toNat = R.toNat + 1000 := toNat_add_ofNat R 1000 (by omega)
  refine ⟨⟨h1, by omega⟩, fun l hl i hi hq ↦ h.got l hl i hi (freeAt_split h1 h2 (by omega) hq),
    fun l hl i hi hq ↦ h.got l hl i hi (.inr ?_), by unfold NoWrap; omega, fun q hq hl ↦ ?_, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
  · unfold InRange at *
    rw [BitVec.toNat_sub, e3] at hq
    rw [BitVec.toNat_sub]
    omega
  · change InRange (R + 1000#64) 24 q at hq
    unfold Trace.Append.Body.low at hl
    have := q.isLt
    unfold InRange at *
    rw [BitVec.toNat_sub, e3] at hq
    rw [BitVec.toNat_sub, e1] at hl
    omega

theorem FreeAt.rsRt (h : FreeAt rt S R σ d) (m0 : MachineData) : RsRt rt S m0 R (fun _ ↦ False) (R + 1000#64) σ d := by
  have h1 := h.lo
  have h2 := h.hi
  have e3 : (R + 1000#64).toNat = R.toNat + 1000 := toNat_add_ofNat R 1000 (by omega)
  refine ⟨h.rt, fun q hq ↦ h.ok q (freeAt_split h1 h2 (by omega) hq), fun q hq ↦ h.ok q (.inr ?_), fun _ h ↦ h.elim⟩
  change InRange (R + 1000#64) 24 q at hq
  have := q.isLt
  unfold InRange at *
  rw [BitVec.toNat_sub, e3] at hq
  rw [BitVec.toNat_sub]
  omega

end

/-- **A test of `run` and the `free` that it guards**: the walk from `pc0` tests `c`, true to `pc1`, false to `free(rdi)`
returning to `pc1`. With `P` (`c` true) memory is the same; else the live block `(p, n)` is given back (`XFree`). -/
theorem run_free [Host] {k : Nat} {rt : Runtime} {S : Nat} (hp : Placed code k) (hfree : FreeSpec rt S) {pc0 pc1 : Nat}
    {c : SBool} {rdiS : Sym} {S0 S1 : SState}
    (hw : run code tjt tailCuts pc0 freeS = some [⟨[(c, true)], S0, .at pc1⟩, ⟨[(c, false)], S1, .call "free" pc1⟩])
    (h0 : S0.reg .rsp = some (.ptr 0 8) ∧ S0.mem = [])
    (h1 : S1.reg .rsp = some (.ptr 0 0) ∧ S1.reg .rdi = some rdiS ∧ S1.mem = [⟨0, 0, 8, .retAddr⟩])
    {R : BitVec 64} {σ : RtState} {st : MachineState} (h : FreeAt rt S R σ st.data.dmem) (ha : AtR k pc0 R st)
    {P : Prop} [Decidable P] (hc : c.eval (freeEnv R st.data (Host.addrOf (k + pc1)).toBitVec) = decide P)
    {p : BitVec 64} {n : Nat} (hrdi : rdiS.eval (freeEnv R st.data (Host.addrOf (k + pc1)).toBitVec) = p)
    (hl : ¬ P → (p, n) ∈ σ.live) :
    Eventually (step1 Host.exe) (fun st' ↦ AtR k pc1 R st' ∧ ((P ∧ st'.data.dmem = st.data.dmem) ∨
      (¬ P ∧ ∃ σ1, XFree rt S R σ st.data.dmem σ1 st'.data.dmem (p, n)))) st := by
  have hlo := h.lo
  have hhi := h.hi
  have hy := h.rhyp
  have hr := h.rsRt st.data
  have hg := h.rt.2.2.1 "free" (by decide)
  have e8 : (R - 8#64).toNat = R.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  let env := freeEnv R st.data (Host.addrOf (k + pc1)).toBitVec
  have hap : Apart (R - 8#64) 2456 (gotAddr "free") 8 :=
    apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ h.got "free" (by decide) i hi (freeAt_frame hlo hhi hin)
  have hwf : env.WF := Env.wf_of ⟨⟨fun i hi ↦ (h.ok _ (freeAt_frame hlo hhi (inRange_add (by decide) hi))).1,
    by show (R - 8#64).toNat + 2456 ≤ 2 ^ 64; omega⟩, ⟨fun i hi ↦ hg.1.1 i hi, hg.2.1⟩, trivial⟩ (List.pairwise_pair.mpr hap)
  have hm0 : Match env freeS st.data := by
    have hm := match_ofMachine (m := st.data) (regions := [(R - 8#64, 2456), (gotAddr "free", 8)]) (vars := fun _ ↦ 0)
      (ret := (Host.addrOf (k + pc1)).toBitVec) (sregions := [2456, 8]) (known := [(.rsp, .ptr 0 8)]) (labels := [])
      (bounds := []) (aliases := [(.label "free@GOTPCREL", 1, 0)]) ⟨rfl, rfl, trivial⟩
      ⟨by show reg st.data .rsp = R - 8#64 + BitVec.ofInt 64 8; rw [ha.rsp, fb_add8], trivial⟩ trivial trivial
      ⟨(BitVec.add_zero _).symm, trivial⟩
    apply hm.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "free")
    intro i hi
    simpa only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval] using
      got_free_byte h.rt.2.2 hi
  refine walk_then hp hw hwf.toWFRo ⟨trivial, rfl, trivial⟩ ha.pc hm0 ⟨?_, ?_, trivial⟩
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    exact .done _ ⟨⟨hpc', (hm'.regs .rsp _ h0.1).trans (fb_add8 R), hm'.df.trans ha.df⟩,
      .inl ⟨of_decide_eq_true (hc.symm.trans hc1), hm'.dmem_eq hwf h0.2⟩⟩
  · rintro ⟨d1, pc1'⟩ ⟨hm1, ⟨hc1, -⟩, hpc1, hret1⟩
    have hP : ¬ P := of_decide_eq_false (hc.symm.trans hc1)
    have hrsp1 : rspOf d1 = R - 8#64 := (hm1.regs .rsp (.ptr 0 0) h1.1).trans (BitVec.add_zero _)
    exact xd_free hfree hy hr hpc1 hrsp1 (hm1.df.trans ha.df) (hm1.kept hwf) (xd_push hm1 hwf rfl h1.2.2)
      ((hm1.regs .rdi _ h1.2.1).trans hrdi) (hl hP) fun st2 σ1 g1 g2 _ g4 x _ ↦
        .done _ ⟨⟨g1.trans hret1, g2, g4⟩, .inr ⟨hP, σ1, x⟩⟩

namespace FinG

variable {F : FinG} {rt : Runtime} {σ1 σ2 σ' σ σE : RtState} {l1 l2 l : Nat → BitVec 64 × Nat}
  {m1 m2 d1 dS d dE : DataMem} {hh : VecHdr} {pp b : BitVec 64} {m : MachineData} {D : List (BitVec 64 × Nat)}

/-- The blocks that `finish` frees after `RowSet::append`: with an output, the count pass's buffer and the parts' array. -/
@[expose] def freed (F : FinG) (pp b : BitVec 64) : List (BitVec 64 × Nat) :=
  if F.L = 0 then [] else [(b, 8 * F.L), (pp, 24 * F.L)]

section
variable [Kraken.Labels]

/-- `run`'s frame after the append takes a `free`. -/
theorem Left.freeAt (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m) (w : F.Left rt l2 m2 σ' pp m D σ l d) :
    FreeAt rt F.Sap F.R σ d := by
  have h := H.pre
  have hsap := h.stack.sap
  have hF := h.stack.frame
  refine ⟨by have := hF.lo; omega, hF.hi, w.rt, fun q hq ↦ ?_, fun l hl i hi hq ↦ ?_⟩
  · rcases hq with hq | hq
    · exact w.stk q hq
    · have hi := H.idle_frame hq
      obtain ⟨e, h1, h2⟩ := w.idle q hi
      exact ⟨by rw [e]; exact hi.mapped, h1, h2⟩
  · refine (h.stk_off (q := gotAddr l + BitVec.ofNat 64 i) ?_).2.2.1 l hl i hi (BarFix.self _)
    rcases hq with hq | hq
    · exact h.callStk_stk hq
    · refine hF.win_stk (lo := 0) (n := 2448) (by decide) (by decide) ?_
      rw [BitVec.add_zero]
      exact hq

/-- A word of the frame that `finish` set before the call, after the append. -/
theorem Left.frameW (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m) (w : F.Left rt l2 m2 σ' pp m D σ l d) {o v : Nat}
    (ho : o + 8 ≤ 2448) (hw : WordAt m2 (F.R + BitVec.ofNat 64 o) 8 v) : WordAt d (F.R + BitVec.ofNat 64 o) 8 v :=
  (H.frameW ho hw).of_agree fun i hi ↦ (w.idle _ (H.idle_frame (inRange_word (by decide) (by omega)))).1

end

/-- **`finish` from `RowSet::append`'s return to its end `L752`** (`4669` to `4679`): the parts' array and the count pass's buffer
freed, unless there is no output; the rest is what the append left (`Left`). -/
theorem finish_frees [Host] {k : Nat} (hp : Placed code k) (hfree : FreeSpec rt F.Sap) (hF : F.FixOut rt σ1 l1 m1)
    (hC : F.CntOut rt σ1 l1 m1 σ2 l2 m2 b) (cl : F.Called k rt σ2 l2 m2 σ' pp m) {st : MachineState}
    (r : AppendRet rt F.Sap (F.callG m2 l2 σ' pp) m σ l st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtR k 4679 F.R st' ∧
      ∃ σE, F.Left rt l2 m2 σ' pp m (F.freed pp b) σE l st'.data.dmem) st := by
  obtain ⟨d1, dS, hh, H⟩ := cl.here
  have h := H.pre
  have w0 := H.left r
  obtain ⟨g1, g2, g3, g4⟩ := tF_S
  have hR : reg st.data .rsp = F.R := by
    show rspOf st.data = F.R
    rw [r.rsp, show rspOf m = F.R - 8#64 from H.cm.rsp, BitVec.sub_add_cancel]
  have hnw := h.steps.outNw
  have hbase := w0.frameW H (o := 24) (by decide) H.after.restPre.pf.wBase
  have hend := w0.frameW H (o := 104) (by decide) H.after.restPre.fix.wEnd
  have eE : (outA F.base F.L).toNat = F.base.toNat + 584 * F.L := toNat_add_ofNat _ _ hnw
  refine Eventually.bind (run_free hp hfree tF1_eq g1 g2 (P := F.L = 0) (p := pp) (n := 24 * F.L) (w0.freeAt H)
    ⟨r.pc.trans cl.ret, hR, r.df⟩ ?_ ?_ fun hL ↦ (w0.foreign _ (H.pp_foreign hL) List.not_mem_nil).1) fun st1 ⟨a1, h1⟩ ↦ ?_
  · show CmpOp.apply .eq .W64 ((freeEnv F.R st.data _).load 0 (24 + 8) 8) ((freeEnv F.R st.data _).load 0 (104 + 8) 8) = _
    rw [frame_load rfl rfl hbase, frame_load rfl rfl hend, eq_apply (BitVec.isLt _) (BitVec.isLt _)]
    refine decide_eq_decide.mpr ?_
    show F.base.toNat = (outA F.base F.L).toNat ↔ _
    rw [eE]
    omega
  · exact (r.regs .rbx rfl).trans H.cm.rbx
  -- The buffer, with what the first test left.
  have w1 : ∃ σE, F.Left rt l2 m2 σ' pp m (if F.L = 0 then [] else [(pp, 24 * F.L)]) σE l st1.data.dmem := by
    rcases h1 with ⟨hL, e⟩ | ⟨hL, σE, x⟩
    · rw [ite_eq_left hL, e]
      exact ⟨σ, w0⟩
    · rw [ite_eq_right hL]
      exact ⟨σE, w0.free H x (H.pp_foreign hL) List.not_mem_nil
        (.inl fun _ hq ho ↦ H.not_born ho (H.pp_born hL hq))⟩
  obtain ⟨σE, w1⟩ := w1
  have hcap := w1.frameW H (o := 528) (by decide) hC.bufCap
  have hbuf := w1.frameW H (o := 536) (by decide) hC.buf
  have hne : F.L ≠ 0 → (b, 8 * F.L) ∉ (if F.L = 0 then [] else [(pp, 24 * F.L)] : List (BitVec 64 × Nat)) := fun hL hm ↦ by
    rw [ite_eq_right hL, List.mem_singleton] at hm
    have : 8 * F.L = 24 * F.L := congrArg Prod.snd hm
    omega
  have hL55 := h.stack.L55
  refine (run_free hp hfree tF2_eq g3 g4 (P := F.L = 0) (p := b) (n := 8 * F.L) (w1.freeAt H) a1 ?_ ?_
    fun hL ↦ (w1.foreign _ (H.buf_foreign hF hC hL) (hne hL)).1).mono fun st2 ⟨a2, h2⟩ ↦ ⟨a2, ?_⟩
  · show CmpOp.apply .eq .W64 ((freeEnv F.R st1.data _).load 0 (528 + 8) 8) (BitVec.ofNat 64 0) = _
    rw [frame_load rfl rfl hcap, eq_apply (by omega) (by decide)]
  · show (freeEnv F.R st1.data _).load 0 (536 + 8) 8 = _
    rw [frame_load rfl rfl hbuf, ofNat_toNat']
  · rcases h2 with ⟨hL, e⟩ | ⟨hL, σG, x⟩
    · rw [ite_eq_left hL] at w1
      rw [freed, ite_eq_left hL, e]
      exact ⟨σE, w1⟩
    · have hn := hne hL
      rw [ite_eq_right hL] at w1 hn
      rw [freed, ite_eq_right hL]
      refine ⟨σG, w1.free H x (H.buf_foreign hF hC hL) hn (.inl fun q hq ho ↦ ho.1 (hF.reach.rtMem ?_))⟩
      have := (hC.bufLive hL).2.1 _ hq
      rwa [addr_of_sub'] at this

end FinG

end

end ProverX64V3Clmul.Pool.FinishCall

#guard_axioms ProverX64V3Clmul.Pool.FinishCall.tF1_eq
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.tF2_eq
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.tF_S
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.run_free
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.Left.freeAt
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.finish_frees
