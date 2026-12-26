module

public import ProverX64V3Clmul.Pool.FinishCall.Tail

/-!
# `finish` after the counts in `segments::run` (x86-64)

From `L731` (`4567`), where the counts leave it, to `L752` (`4679`): `IN_TASK` cleared, the steps
loop (`steps_loop`) for some output, the parts (`parts_spec`), `RowSet::append` and the frees
(`tail_spec`).

`RestPre` states what this takes at `L731`'s memory `C.d0`: the loop's (`SFix`) and the parts'
(`PFix`) hypotheses, `IN_TASK`'s byte off everything they read, `steps` at its start, the frame's
words the tail reads, the buffer's block; and `RowSet::append`'s precondition (`AppCall`) at every
call site the loop and the parts can leave (`SMem`, `PMem`), from any memory that differs from
`C.d0` in `IN_TASK` only.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Pool.Fixups (reg_of_keepsAll load_eval wordAt_of_write)
open ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Trace.Append (RowSetAppendSpec InLive)

@[expose] public section

/-- The loop's context from memory `d` on. -/
def SCtx.at (C : SCtx) (d : DataMem) : SCtx := { C with d0 := d }

section
variable [Kraken.Labels]

/-- `IN_TASK`'s byte at `it`: none of the bytes the loop reads, mapped, no GOT slot's. -/
structure RestPre.ItOff (C : SCtx) (it : BitVec 64) : Prop where
  itNe : ∀ q, (stk C.R C.S q ∨ InRange C.base (584 * C.L) q ∨
    (∃ j < C.L, InRange (C.ln j) (200 * C.nl j) q) ∨ InRange C.sv 24 q ∨ C.Born q) → q ≠ it
  itM : (C.d0.get? it).isSome
  itGot : GotApart it 1

/-- **What `finish` takes at `L731`** (`4567`), memory `C.d0`, `IN_TASK` at `it`, `WORKER_ID` at
`cell`, `SCRATCH` at the `@DTPOFF` `off`; `RowSet::append` with stacks `Sap`, `Sw`, `Sd`, `free`
with `Sf`; the `RowSet` `rows`; the buffer at `bp` of `nb` bytes and capacity `bc`. -/
structure RestPre (rt : Runtime) (C : SCtx) (it : BitVec 64) (Sa Sap Sw Sd Sf : Nat)
    (tbk cell : BitVec 64) (off : Nat) (rows bp : BitVec 64) (bc nb : Nat) : Prop where
  fix : SFix rt C
  pf : PFix C Sa
  itNe : ∀ q, (stk C.R C.S q ∨ InRange C.base (584 * C.L) q ∨
    (∃ j < C.L, InRange (C.ln j) (200 * C.nl j) q) ∨ InRange C.sv 24 q ∨ C.Born q) → q ≠ it
  itM : (C.d0.get? it).isSome
  itNw : NoWrap it 1
  itGot : GotApart it 1
  hdr : VecHdrAt C.d0 C.sv C.h0 C.len0
  cap63 : 200 * C.h0.cap.toNat < 2 ^ 63
  bytes : BytesAt C.d0 C.h0.ptr C.B0
  blen : C.B0.length ≤ 200 * C.h0.cap.toNat
  sap : Sap + 232 ≤ C.S
  sf : Sf + 8 ≤ C.S
  wRows : WordAt C.d0 (C.R + BitVec.ofNat 64 992) 8 rows.toNat
  wCap : WordAt C.d0 (C.R + BitVec.ofNat 64 528) 8 bc
  wBuf : WordAt C.d0 (C.R + BitVec.ofNat 64 536) 8 bp.toNat
  endNw : C.base.toNat + 584 * C.L < 2 ^ 64
  buf : bc ≠ 0 → (bp, nb) ∈ C.σ0.live ∧ (bp, nb) ∉ C.h0.block 200 ∧ 0 < nb ∧ ¬ C.Born bp
  bufOff : bc ≠ 0 → ∀ q, InRange bp nb q → ¬ InRange C.R 2448 q
  stkLive : ∀ q, stk C.R C.S q → ¬ InLive C.σ0 q
  call : ∀ d1 : DataMem, Kept C.d0 d1 → SameOutside C.d0 d1 (InRange it 1) → WordAt d1 it 1 0 →
    ∀ σ hh pp (m : MachineData), SMem rt (C.at d1) (C.at d1).lenE (C.at d1).BE σ hh m.dmem →
      (C.L ≠ 0 → PMem rt (C.at d1) σ hh pp C.L m.dmem) → (C.L = 0 → pp = BitVec.ofNat 64 8) →
      reg m .rsp = C.R → reg m .rbx = pp → (∀ q, stk C.R C.S q → ¬ InLive σ q) →
      AppCall rt C.S Sap Sw Sd tbk cell off C.R rows pp bp σ C.L bc nb m

end

/-! ## `IN_TASK` cleared -/

section
variable [Kraken.Labels] {rt : Runtime} {C : SCtx}

omit [Kraken.Labels] in
theorem born_at {d1 : DataMem} {it : BitVec 64} (hk : Kept C.d0 d1)
    (hs : SameOutside C.d0 d1 (InRange it 1)) (hm : (C.d0.get? it).isSome) (q : BitVec 64) :
    (C.at d1).Born q ↔ C.Born q := by
  have e : (d1.get? q).isNone = (C.d0.get? q).isNone := by
    by_cases hq : q = it
    · subst hq
      have := hk _ hm
      cases e1 : d1.get? q <;> cases e2 : C.d0.get? q <;> simp_all
    · rw [hs q fun h ↦ hq (eq_of_inRange_one h)]
  show (C.σ0.own q ∨ (d1.get? q).isNone ∨ InRegions (C.h0.block 200) q) ↔
    (C.σ0.own q ∨ (C.d0.get? q).isNone ∨ InRegions (C.h0.block 200) q)
  rw [e]

omit [Kraken.Labels] in
/-- A word off `IN_TASK` survives its clearing. -/
theorem word_at {d1 : DataMem} {it : BitVec 64} (hs : SameOutside C.d0 d1 (InRange it 1))
    {a : BitVec 64} {n v : Nat} (hne : ∀ i < n, a + BitVec.ofNat 64 i ≠ it) (hw : WordAt C.d0 a n v) :
    WordAt d1 a n v :=
  hw.of_agree fun i hi ↦ hs _ fun h ↦ hne i hi (eq_of_inRange_one h)

/-- **The loop's hypotheses after `IN_TASK`'s clearing**, `IN_TASK` none of the bytes they read. -/
theorem SFix.at {it : BitVec 64} (hf : SFix rt C) (itNe : ∀ q, (stk C.R C.S q ∨ InRange C.base (584 * C.L) q ∨
      (∃ j < C.L, InRange (C.ln j) (200 * C.nl j) q) ∨ InRange C.sv 24 q ∨ C.Born q) → q ≠ it)
    (itM : (C.d0.get? it).isSome) (itGot : GotApart it 1) {d1 : DataMem} (hk : Kept C.d0 d1)
    (hs : SameOutside C.d0 d1 (InRange it 1)) : SFix rt (C.at d1) := by
  have h : RestPre.ItOff C it := ⟨itNe, itM, itGot⟩
  have hF := hf.frame
  have hb := born_at hk hs h.itM
  have hc : ∀ q, (C.at d1).Chg q ↔ C.Chg q := fun q ↦ by
    show ((C.at d1).Born q ∨ _) ↔ (C.Born q ∨ _)
    rw [hb q]; rfl
  have hstkW : ∀ {o n v : Nat}, o + n ≤ 2448 → 0 < n → WordAt C.d0 (C.R + BitVec.ofNat 64 o) n v →
      WordAt d1 (C.R + BitVec.ofNat 64 o) n v := fun ho hn hw ↦
    word_at hs (fun i hi ↦ h.itNe _ (.inl (hF.win_stk ho hn (inRange_add (by omega) hi)))) hw
  have hout : ∀ {j o v : Nat}, j < C.L → o + 8 ≤ 584 → WordAt C.d0 (outA C.base j + BitVec.ofNat 64 o) 8 v →
      WordAt d1 (outA C.base j + BitVec.ofNat 64 o) 8 v := fun hj ho hw ↦
    word_at hs (fun i hi ↦ h.itNe _ (.inr (.inl (by
      rw [outA, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact inRange_add hf.o64 (by omega))))) hw
  have hsvW : ∀ {o v : Nat}, o + 8 ≤ 24 → WordAt C.d0 (C.sv + BitVec.ofNat 64 o) 8 v →
      WordAt d1 (C.sv + BitVec.ofNat 64 o) 8 v := fun ho hw ↦
    word_at hs (fun i hi ↦ h.itNe _ (.inr (.inr (.inr (.inl (by
      rw [add_ofNat_add_ofNat]; exact inRange_add (by decide) (by omega))))))) hw
  refine ⟨hF, hf.sr, hf.sm, fun q hq hb' ↦ hf.lowOk q hq ((hb q).mp hb'), hf.got,
    hstkW (o := 272) (by decide) (by decide) hf.wSv, hstkW (o := 104) (by decide) (by decide) hf.wEnd,
    hf.o64, hf.outNw, fun q hq ↦ ⟨fun hc' ↦ (hf.outOff q hq).1 ((hc q).mp hc'), (hf.outOff q hq).2⟩,
    fun j hj ↦ hout (o := 568) hj (by decide) (hf.outLn j hj),
    fun j hj ↦ hout (o := 576) hj (by decide) (hf.outNl j hj),
    fun j hj ↦ ⟨(hf.src j hj).1, fun q hq ↦ ⟨fun hc' ↦ ((hf.src j hj).2 q hq).1 ((hc q).mp hc'),
      ((hf.src j hj).2 q hq).2⟩⟩,
    hf.svNw, fun q hq ↦ ⟨fun hb' ↦ (hf.svOff q hq).1 ((hb q).mp hb'), (hf.svOff q hq).2⟩, hf.svGot,
    hf.B0len, RtAt.of_same hf.rt0 hk hs (fun q hq ho ↦ h.itNe q (.inr (.inr (.inr (.inr (.inl ho)))))
      (eq_of_inRange_one hq)) fun l hl i hi hq ↦ h.itGot l hl i hi (by
        rw [eq_of_inRange_one hq]
        have := inRange_add (a := it) (show 1 < 2 ^ 64 by decide) (show 0 < 1 by decide)
        rwa [BitVec.add_zero] at this),
    fun q hq ↦ hk q (hf.stkM q hq), fun i hi ↦ hk _ (hf.outM i hi),
    fun j hj i hi ↦ hk _ (hf.srcM j hj i hi),
    fun b hb' ↦ ⟨(hf.blk0 b hb').1, fun i hi ↦ hk _ ((hf.blk0 b hb').2.1 i hi), (hf.blk0 b hb').2.2⟩⟩

theorem RestPre.fixAt {it : BitVec 64} {Sa Sap Sw Sd Sf off : Nat} {tbk cell rows bp : BitVec 64} {bc nb : Nat}
    (h : RestPre rt C it Sa Sap Sw Sd Sf tbk cell off rows bp bc nb) {d1 : DataMem} (hk : Kept C.d0 d1)
    (hs : SameOutside C.d0 d1 (InRange it 1)) : SFix rt (C.at d1) :=
  h.fix.at h.itNe h.itM h.itGot hk hs

end


/-! ## From `L731` to `L752` -/

section
variable [Host] {k : Nat} {rt : Runtime} {C : SCtx}

open ProverX64V3Clmul.Trace (ofNat_toNat' add_ofInt_zero)

omit [Host] in
/-- The call's stack and return slot are the frame's stack. -/
theorem scr_stk [Kraken.Labels] {S : Nat} {R q : BitVec 64} {m : MachineData} (hF : FrameFit S R)
    (hrsp : rspOf m = R) (h : scratchRet m S q) : stk R S q := by
  have hlo := hF.lo
  have hhi := hF.hi
  have e1 : (R - BitVec.ofNat 64 S).toNat = R.toNat - S := KeccakGkr.toNat_sub_of_le (by omega)
  have e2 : (R - BitVec.ofNat 64 (S + 8)).toNat = R.toNat - (S + 8) := KeccakGkr.toNat_sub_of_le (by omega)
  have n1 : (R - BitVec.ofNat 64 S).toNat + (S + 8) ≤ 2 ^ 64 := by
    rw [e1]; exact Nat.le_trans (by omega : R.toNat - S + (S + 8) ≤ R.toNat + 2448) hhi
  have n2 : (R - BitVec.ofNat 64 (S + 8)).toNat + (S + 2456) ≤ 2 ^ 64 := by
    rw [e2]
    have e3 : R.toNat - (S + 8) + (S + 2456) = R.toNat + 2448 := by
      rw [show S + 2456 = S + 8 + 2448 from rfl, ← Nat.add_assoc, Nat.sub_add_cancel hlo]
    rw [e3]; exact hhi
  unfold scratchRet at h
  rw [hrsp] at h
  have h' := (ProverX64V3Clmul.Runtime.inRange_iff n1).mp h
  unfold stk
  refine (ProverX64V3Clmul.Runtime.inRange_iff n2).mpr ?_
  rw [e1] at h'
  rw [e2]
  clear n1 n2 e1 e2 h
  omega


/-- **The loop's memory at its start**, after `IN_TASK`'s clearing. -/
theorem smem_start {it : BitVec 64} {Sa Sap Sw Sd Sf off : Nat} {tbk cell rows bp : BitVec 64} {bc nb : Nat}
    (h : RestPre rt C it Sa Sap Sw Sd Sf tbk cell off rows bp bc nb) {d1 : DataMem} (hk1 : Kept C.d0 d1)
    (hs1 : SameOutside C.d0 d1 (InRange it 1)) :
    SMem rt (C.at d1) (C.len0 + lanesLen C.nl 0) (C.B0 ++ lanesBytes d1 C.ln C.nl 0) C.σ0 C.h0 d1 := by
  have hf := h.fix
  have hfix1 := h.fixAt hk1 hs1
  have hb := born_at hk1 hs1 h.itM
  have hsvW1 : ∀ {o v : Nat}, o + 8 ≤ 24 → WordAt C.d0 (C.sv + BitVec.ofNat 64 o) 8 v →
      WordAt d1 (C.sv + BitVec.ofNat 64 o) 8 v := fun ho hw ↦
    word_at hs1 (fun i hi ↦ by
      rw [add_ofNat_add_ofNat]
      exact h.itNe _ (.inr (.inr (.inr (.inl (inRange_add (by decide) (by omega))))))) hw
  have hdr0 : WordAt C.d0 (C.sv + BitVec.ofNat 64 0) 8 C.h0.cap.toNat := by
    rw [BitVec.add_zero]; exact h.hdr.1
  have hdr1 : VecHdrAt d1 C.sv C.h0 C.len0 := by
    refine ⟨?_, hsvW1 (o := 8) (by decide) h.hdr.2.1, hsvW1 (o := 16) (by decide) h.hdr.2.2.1, h.hdr.2.2.2⟩
    have := hsvW1 (o := 0) (by decide) hdr0
    rwa [BitVec.add_zero] at this
  refine ⟨hfix1.rt0, fun q ho ↦ (hb q).mpr (.inl ho), fun b hb' _ ↦ hb', hdr1, hfix1.blk0, h.cap63,
    fun q hq ↦ .inr (.inr hq), ?_, by simp only [lanesBytes, List.append_nil]; exact h.blen,
    fun q hq ↦ hq, fun q _ ↦ rfl, fun b hb ↦ .inl hb, rfl, rfl⟩
  show BytesAt d1 C.h0.ptr (C.B0 ++ [])
  rw [List.append_nil]
  refine fun i hi ↦ (hs1 _ fun hin ↦ ?_).trans (h.bytes i hi)
  have hq : InRegions (C.h0.block 200) (C.h0.ptr + BitVec.ofNat 64 i) := by
    unfold VecHdr.block
    have hc : C.h0.cap ≠ 0 := fun h0 ↦ by
      have := h.blen
      have : C.h0.cap.toNat = 0 := by rw [h0]; rfl
      omega
    simp only [hc, ↓reduceIte]
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    have := h.blen
    have := h.cap63
    have hnw := (hf.blk0 (C.h0.ptr, 200 * C.h0.cap.toNat) (by unfold VecHdr.block; simp only [hc, ↓reduceIte, List.mem_singleton])).2.2
    exact inRange_add (by unfold NoWrap at hnw; simp only at hnw; omega) (by simp only; omega)
  exact h.itNe _ (.inr (.inr (.inr (.inr (.inr (.inr hq)))))) (eq_of_inRange_one hin)

/-- **`IN_TASK` cleared** (`L731`, `4567`): with no output at `RowSet::append`'s call site (`L747`),
else at the steps loop's head (`L735`) for output `0`. -/
theorem rest_start (hp : Placed code k) {it : BitVec 64} {Sa Sap Sw Sd Sf off : Nat}
    {tbk cell rows bp : BitVec 64} {bc nb : Nat} (h : RestPre rt C it Sa Sap Sw Sd Sf tbk cell off rows bp bc nb)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 4567)) (hrsp : reg st.data .rsp = C.R)
    (hrax : reg st.data .rax = it) (hdf : st.data.df = false) (hd : st.data.dmem = C.d0) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ d1, Kept C.d0 d1 ∧ SameOutside C.d0 d1 (InRange it 1) ∧
      WordAt d1 it 1 0 ∧ st'.data.dmem = d1 ∧ st'.data.df = false ∧
      ((C.L = 0 ∧ st'.pc = Host.addrOf (k + 4663) ∧ reg st'.data .rsp = C.R ∧
          reg st'.data .rbx = BitVec.ofNat 64 8) ∨
        (0 < C.L ∧ StepsAt k rt (C.at d1) 0 st'))) st := by
  have hf := h.fix
  have hF := hf.frame
  have hlo := hF.lo
  have hhi := hF.hi
  have hend := h.endNw
  have hfm : Mapped st.data.dmem (C.R - 8#64) 2456 := fun i hi ↦ hd ▸ hf.stkM _ (hF.frame_stk hi)
  have hsvm : Mapped st.data.dmem C.sv 24 := hd ▸
    ProverX64V3Clmul.Trace.mapped_append (n' := 8) (ProverX64V3Clmul.Trace.mapped16 h.hdr.1.1 h.hdr.2.1.1)
      h.hdr.2.2.1.1
  have hitm : Mapped st.data.dmem it 1 := fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero, hd]; exact h.itM
  have hitSv : ∀ i < 24, C.sv + BitVec.ofNat 64 i ≠ it := fun i hi ↦
    h.itNe _ (.inr (.inr (.inr (.inl (inRange_add (by decide) hi)))))
  let env : Env := renv C.R st.data [(it, 1), (C.sv, 24)] [] (fun _ ↦ 0)
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨hfm, hF.noWrap⟩, ⟨hitm, h.itNw⟩, ⟨hsvm, hf.svNw⟩, trivial⟩
      (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_singleton _ _)))
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hF.apart Nat.one_pos fun i hi hstk ↦ h.itNe _ (.inl hstk) (by
          obtain rfl : i = 0 := by omega
          exact BitVec.add_zero _)
      · exact hF.apart (show 0 < 24 by decide) fun i hi ↦ (hf.svOff _ (inRange_add (by decide) hi)).2
    · intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      exact ProverX64V3Clmul.Trace.apart_of_not_inRange Nat.one_pos (show 0 < 24 by decide)
        fun i hi hin ↦ hitSv i hi (eq_of_inRange_one hin)
  have hsvW : WordAt st.data.dmem (C.R + BitVec.ofNat 64 272) 8 C.sv.toNat := hd ▸ hf.wSv
  have hm : Match env tail0S st.data := by
    have hal : (Sym.load 0 280 8).eval env = env.base 2 + BitVec.ofInt 64 0 := by
      show (Sym.load 0 (272 + 8) 8).eval _ = _
      rw [renv_word hsvW, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact (BitVec.add_zero _).symm
    exact match_ofMachine_ro (m := st.data) (regions := [(C.R - 8#64, 2456), (it, 1), (C.sv, 24)])
      (vars := fun _ ↦ 0) (ret := 0) (ro := []) (sregions := [2456, 1, 24])
      (known := [(.rsp, .ptr 0 8), (.rax, .ptr 1 0)]) (labels := []) (bounds := [])
      (aliases := [(.load 0 280 8, 2, 0)])
      ⟨rfl, rfl, rfl, trivial⟩ ⟨renv_rsp hrsp, hrax.trans (add_ofInt_zero it).symm, trivial⟩
      trivial trivial ⟨hal, trivial⟩
  have hbase' : (Sym.load 0 32 8).eval env = BitVec.ofNat 64 C.base.toNat :=
    renv_word (o := 24) (hd ▸ h.pf.wBase)
  have hbase : (Sym.load 0 32 8).eval env = C.base := by rw [hbase', ofNat_toNat']
  have hendW : (Sym.load 0 112 8).eval env = BitVec.ofNat 64 (C.base.toNat + 584 * C.L) := by
    show (Sym.load 0 (104 + 8) 8).eval _ = _
    rw [renv_word (hd ▸ hf.wEnd), outA, KeccakGkr.toNat_add_of_lt (by omega)]
  have c_none : cNone.eval env = decide (C.L = 0) := by
    show CmpOp.apply .eq .W64 ((Sym.load 0 32 8).eval env) ((Sym.load 0 112 8).eval env) = _
    rw [hendW, hbase', ProverX64V3Clmul.Trace.eq_apply C.base.isLt (by omega)]
    by_cases e : C.L = 0 <;> simp [e]
  obtain ⟨s0sp, s0bx, s0mem, s1sp, s1bx, s1r13, s1r15, s1mem⟩ := t0_S
  have hb1 : env.regions[1]? = some (it, 1) := rfl
  have post : ∀ {S' : SState} {m : MachineData}, Match env S' m → S'.mem = [⟨1, 0, 1, .lit 0⟩] →
      Kept C.d0 m.dmem ∧ SameOutside C.d0 m.dmem (InRange it 1) ∧ WordAt m.dmem it 1 0 := fun hm2 hmem ↦
    ⟨hd ▸ hm2.kept_ro hwf.toWFRo, hd ▸ same_of_writes hm2 hwf.toWFRo hb1 (by rw [hmem]; decide), by
      have := ProverX64V3Clmul.Pool.Fixups.wordAt_of_write hm2 (r := 1) (off := 0) (n := 1) (x := 0)
        (v := .lit 0) hb1 (by decide)
        (fun i hi ↦ by obtain rfl : i = 0 := (by omega); rw [hmem]; rfl) rfl (by decide) (by decide)
      rwa [BitVec.add_zero] at this⟩
  refine walk_then hp t0_eq hwf.toWFRo ⟨trivial, trivial, trivial⟩ hpc hm ⟨?_, ?_, trivial⟩
  · rintro st1 ⟨hm1, ⟨hc, -⟩, hpc1⟩
    rw [c_none] at hc
    obtain ⟨hk1, hs1, hz1⟩ := post hm1 s0mem
    exact .done _ ⟨_, hk1, hs1, hz1, rfl, hm1.df.trans hdf, .inl ⟨of_decide_eq_true hc, hpc1,
      (hm1.regs .rsp _ s0sp).trans ((renv_rsp hrsp).symm.trans hrsp), (hm1.regs .rbx _ s0bx).trans rfl⟩⟩
  · rintro st1 ⟨hm1, ⟨hc, -⟩, hpc1⟩
    rw [c_none] at hc
    have hL0 : C.L ≠ 0 := of_decide_eq_false hc
    obtain ⟨hk1, hs1, hz1⟩ := post hm1 s1mem
    set d1 := st1.data.dmem
    have hdr0 : WordAt C.d0 (C.sv + BitVec.ofNat 64 0) 8 C.h0.cap.toNat := by
      rw [BitVec.add_zero]; exact h.hdr.1
    have hl2 : ∀ {o v : Nat}, WordAt C.d0 (C.sv + BitVec.ofNat 64 o) 8 v →
        (Sym.load 2 o 8).eval env = BitVec.ofNat 64 v := fun hw ↦ load_eval (by
      show WordAt st.data.dmem (C.sv + BitVec.ofNat 64 _) 8 _
      rw [hd]; exact hw)
    refine .done _ ⟨d1, hk1, hs1, hz1, rfl, hm1.df.trans hdf, .inr ⟨Nat.pos_of_ne_zero hL0, hpc1,
      (hm1.regs .rsp _ s1sp).trans ((renv_rsp hrsp).symm.trans hrsp), ?_, hm1.df.trans hdf,
      C.σ0, C.h0, ?_, ?_, ?_⟩⟩
    · refine (hm1.regs .r15 _ s1r15).trans ?_
      rw [hbase]
      show C.base = C.base + BitVec.ofNat 64 (584 * 0)
      rw [Nat.mul_zero, BitVec.add_zero]
    · refine (hm1.regs .r13 _ s1r13).trans ?_
      rw [hl2 hdr0, ofNat_toNat']
    · exact (hm1.regs .rbx _ s1bx).trans (hl2 h.hdr.2.2.1)
    · exact smem_start h hk1 hs1

omit [Host] in
/-- **The stack in no live block of the loop's**: a live block is one of `L731`'s, none of which
holds a stack byte, or made of `Born` bytes, none of which is the stack's (`SMem.liveIn`). -/
theorem SMem.stkLive [Kraken.Labels] {it : BitVec 64} {Sa Sap Sw Sd Sf off : Nat} {tbk cell rows bp : BitVec 64}
    {bc nb : Nat} (h : RestPre rt C it Sa Sap Sw Sd Sf tbk cell off rows bp bc nb) {d1 : DataMem}
    (hk1 : Kept C.d0 d1) (hs1 : SameOutside C.d0 d1 (InRange it 1)) {σ : RtState} {hh : VecHdr}
    {len : Nat} {B : List UInt8} {d : DataMem} (hs : SMem rt (C.at d1) len B σ hh d) {q : BitVec 64}
    (hq : stk C.R C.S q) : ¬ InLive σ q := by
  rintro ⟨b, hb, hin⟩
  rcases hs.liveIn b hb with h0 | hborn
  · exact h.stkLive q hq ⟨b, h0, hin⟩
  · have := hborn _ hin
    rw [addr_of_sub'] at this
    exact (h.fixAt hk1 hs1).lowOk q hq this

omit [Host] in
/-- The frame is the stack's. -/
theorem frame_stk' {S : Nat} {R q : BitVec 64} (hF : FrameFit S R) (hq : InRange R 2448 q) : stk R S q :=
  hF.win_stk (lo := 0) (n := 2448) (by decide) (by decide) (by rwa [BitVec.add_zero])

/-- **At `RowSet::append`'s call site** from the loop's (and the parts') memory: `TailPre`. -/
theorem tail_pre {it : BitVec 64} {Sa Sap Sw Sd Sf off : Nat} {tbk cell rows bp : BitVec 64} {bc nb : Nat}
    (h : RestPre rt C it Sa Sap Sw Sd Sf tbk cell off rows bp bc nb) {d1 : DataMem} (hk1 : Kept C.d0 d1)
    (hs1 : SameOutside C.d0 d1 (InRange it 1)) (hz1 : WordAt d1 it 1 0) {σ : RtState} {hh : VecHdr}
    {pp : BitVec 64} {m : MachineData} (hs : SMem rt (C.at d1) (C.at d1).lenE (C.at d1).BE σ hh m.dmem)
    (hpm : C.L ≠ 0 → PMem rt (C.at d1) σ hh pp C.L m.dmem) (hp8 : C.L = 0 → pp = BitVec.ofNat 64 8)
    (hrsp : reg m .rsp = C.R) (hdf : m.df = false) (hrbx : reg m .rbx = pp) :
    TailPre rt C.S Sap Sw Sd Sf tbk cell off C.R rows C.base pp bp σ C.L bc nb m := by
  have hf := h.fix
  have hF := hf.frame
  have hlo := hF.lo
  have hhi := hF.hi
  have hfix1 := h.fixAt hk1 hs1
  have hb := born_at hk1 hs1 h.itM
  have hrspm : rspOf m = C.R := hrsp
  have hnb : ∀ q, stk C.R C.S q → ¬ σ.own q := fun q hq ho ↦ hfix1.lowOk q hq (hs.own q ho)
  have fw : ∀ {o v : Nat}, o + 8 ≤ 2448 → WordAt C.d0 (C.R + BitVec.ofNat 64 o) 8 v →
      WordAt m.dmem (C.R + BitVec.ofNat 64 o) 8 v := fun ho hw ↦
    hs.frame hfix1 ho (by decide) (word_at hs1 (fun i hi ↦
      h.itNe _ (.inl (hF.win_stk ho (by decide) (inRange_add (by decide) hi)))) hw)
  have hpOff : C.L ≠ 0 → ∀ q, InRange pp (24 * C.L) q → ¬ stk C.R C.S q := fun hL0 q hq hstk ↦ by
    obtain ⟨i, hi, rfl⟩ := parts_in hq
    exact hfix1.lowOk _ hstk ((hpm hL0).born i hi)
  refine ⟨hrsp, hdf, hrbx, by omega, hhi, h.sap, h.sf,
    ⟨⟨by rw [hrspm]; omega, by rw [hrspm]; omega, fun i hi ↦ hs.kept _ (hfix1.stkM _
        (scr_stk (S := C.S) hF hrspm (inRange_add (show C.S + 8 < 2 ^ 64 by omega) hi)))⟩,
      hs.rt.1, hs.rt.2.1, fun q hq ↦ hnb q (scr_stk hF hrspm hq), hs.rt.2.2,
      fun l hl i hi hq ↦ hfix1.got l hl i hi (scr_stk hF hrspm hq)⟩,
    fun i hi ↦ ⟨hs.kept _ (hfix1.stkM _ (frame_stk' hF (inRange_add (by decide) hi))),
      hnb _ (frame_stk' hF (inRange_add (by decide) hi))⟩,
    fun hL0 q hq ↦ ⟨fun hs' ↦ hpOff hL0 q hq (scr_stk hF hrspm hs'), fun hf' ↦ hpOff hL0 q hq (frame_stk' hF hf')⟩,
    h.bufOff, fun l hl i hi hq ↦ hfix1.got l hl i hi (hF.stk_of_frame hq),
    fw (by decide) h.wRows, fw (by decide) h.pf.wL, fw (by decide) h.pf.wBase, fw (by decide) hf.wEnd,
    h.pf.L55, h.endNw, fw (by decide) h.wCap, fw (by decide) h.wBuf,
    fun hL0 ↦ (hpm hL0).live, fun hb0 ↦ hs.live _ (h.buf hb0).1 (h.buf hb0).2.1, fun hL0 hb0 e ↦ ?_,
    h.call d1 hk1 hs1 hz1 σ hh pp m hs hpm hp8 hrsp hrbx fun q hq ↦ SMem.stkLive h hk1 hs1 hs hq⟩
  have hpb : pp = bp := congrArg Prod.fst e
  have h0 := (hpm hL0).born 0 (show 0 < 24 * C.L by omega)
  rw [BitVec.add_zero, hpb] at h0
  exact (h.buf hb0).2.2.2 ((hb bp).mp h0)

/-- **`finish` after the counts** (`L731`, `4567`, to `L752`, `4679`): `IN_TASK` cleared, the steps
loop, the parts, `RowSet::append` and the frees; or a stop. The loop's memory at the call site `m`
(`SMem`, `PMem`) and the tail's (`TailPost`) from it. -/
theorem rest_spec (hp : Placed code k) (hdk : DfKept) {it : BitVec 64} {Sa Sap Sw Sd Sf off : Nat}
    {tbk cell rows bp : BitVec 64} {bc nb : Nat} (h : RestPre rt C it Sa Sap Sw Sd Sf tbk cell off rows bp bc nb)
    (hres : ReserveSpecFor coreReserveSym 200 8 true rt C.Sr) (hcpy : MemcpySpec C.Sm)
    (halloc : RustAllocSpec rt Sa) (happ : RowSetAppendSpec rt Sap Sw Sd tbk cell off)
    (hfree : FreeSpec rt Sf)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 4567)) (hrsp : reg st.data .rsp = C.R)
    (hrax : reg st.data .rax = it) (hdf : st.data.df = false) (hd : st.data.dmem = C.d0) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ (st'.pc = Host.addrOf (k + 4679) ∧
      ∃ (d1 : DataMem) (σ : RtState) (hh : VecHdr) (pp : BitVec 64) (m : MachineData), Kept C.d0 d1 ∧ SameOutside C.d0 d1 (InRange it 1) ∧
        SMem rt (C.at d1) (C.at d1).lenE (C.at d1).BE σ hh m.dmem ∧
        (C.L ≠ 0 → PMem rt (C.at d1) σ hh pp C.L m.dmem) ∧
        TailPost rt C.S Sap Sw Sd tbk C.R pp bp σ C.L bc nb m st'.data)) st := by
  refine Eventually.bind (rest_start hp h hpc hrsp hrax hdf hd) fun st1 ⟨d1, hk1, hs1, hz1, hd1, hdf1, hbr⟩ ↦ ?_
  have hfix1 := h.fixAt hk1 hs1
  -- The tail from the call site.
  have tail : ∀ σ hh pp (s : MachineState), s.pc = Host.addrOf (k + 4663) →
      SMem rt (C.at d1) (C.at d1).lenE (C.at d1).BE σ hh s.data.dmem →
      (C.L ≠ 0 → PMem rt (C.at d1) σ hh pp C.L s.data.dmem) → (C.L = 0 → pp = BitVec.ofNat 64 8) →
      reg s.data .rsp = C.R → s.data.df = false → reg s.data .rbx = pp →
      Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ (st'.pc = Host.addrOf (k + 4679) ∧
        ∃ (d1 : DataMem) (σ : RtState) (hh : VecHdr) (pp : BitVec 64) (m : MachineData), Kept C.d0 d1 ∧ SameOutside C.d0 d1 (InRange it 1) ∧
          SMem rt (C.at d1) (C.at d1).lenE (C.at d1).BE σ hh m.dmem ∧
          (C.L ≠ 0 → PMem rt (C.at d1) σ hh pp C.L m.dmem) ∧
          TailPost rt C.S Sap Sw Sd tbk C.R pp bp σ C.L bc nb m st'.data)) s :=
    fun σ hh pp s hpc' hs hpm hp8 hrsp' hdf' hrbx ↦
      (tail_spec hp happ hfree (tail_pre h hk1 hs1 hz1 hs hpm hp8 hrsp' hdf' hrbx) hpc').mono fun s' hs' ↦
        hs'.imp id fun ⟨g1, g2⟩ ↦ ⟨g1, d1, σ, hh, pp, s.data, hk1, hs1, hs, hpm, g2⟩
  rcases hbr with ⟨hL0, hpc1, hrsp1, hrbx1⟩ | ⟨hL0, hat⟩
  · -- No output.
    have hs := smem_start h hk1 hs1
    have e1 : (C.at d1).lenE = C.len0 + lanesLen C.nl 0 := by
      show C.len0 + lanesLen C.nl C.L = _
      rw [hL0]
    have e2 : (C.at d1).BE = C.B0 ++ lanesBytes d1 C.ln C.nl 0 := by
      show C.B0 ++ lanesBytes d1 C.ln C.nl C.L = _
      rw [hL0]
    exact tail C.σ0 C.h0 _ st1 hpc1 (by rw [e1, e2, hd1]; exact hs) (fun h' ↦ absurd hL0 h') (fun _ ↦ rfl) hrsp1 hdf1 hrbx1
  · -- The steps loop and the parts.
    refine Eventually.bind (steps_loop hp hfix1 hres hcpy C.L 0 st1 (Nat.zero_add _) hL0 hat) fun st2 h2 ↦ ?_
    rcases h2 with hs2 | hd2
    · exact .done _ (.inl hs2)
    have pf1 : PFix (C.at d1) Sa := by
      have hF := h.fix.frame
      have fw : ∀ {o v : Nat}, o + 8 ≤ 2448 → WordAt C.d0 (C.R + BitVec.ofNat 64 o) 8 v →
          WordAt d1 (C.R + BitVec.ofNat 64 o) 8 v := fun ho hw ↦
        word_at hs1 (fun i hi ↦ h.itNe _ (.inl (hF.win_stk ho (by decide) (inRange_add (by decide) hi)))) hw
      exact ⟨fw (by decide) h.pf.wL, fw (by decide) h.pf.wBase, fw (by decide) h.pf.wMask, h.pf.L55, h.pf.sa⟩
    refine Eventually.bind (parts_spec hp hdk hfix1 pf1 halloc hL0 hd2) fun st3 h3 ↦ ?_
    rcases h3 with hs3 | ⟨hdf3, σ, hh, pp, hfe⟩
    · exact .done _ (.inl hs3)
    unfold FillEnd at hfe
    obtain ⟨hpc3, hrsp3, hrbx3, hpm⟩ := hfe
    exact tail σ hh pp st3 hpc3 hpm.sm (fun _ ↦ hpm) (fun h' ↦ absurd h' (Nat.pos_iff_ne_zero.mp hL0))
      hrsp3 hdf3 hrbx3

end

end

end ProverX64V3Clmul.Pool.FinishCall
