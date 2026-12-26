module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Head
public import ProverX64V3Clmul.Execute.SegRun.Worker.Walks

/-!
# The segment worker (x86-64): the entry's step and the return

- `Between.leaf`: `Between` after a leaf that writes only the frame below the entry's RSP;
- `entry_step`: from the entry, the return's cut (an empty range) or the first segment's head,
  its closures the environment's (`σEnt`'s loads of loads, `deref_eval`);
- `fin_step`: from the return's cut, the return as `WorkerPost` says.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region)
open ProverAsm.Model.Execute (Plan WalkState GPowTable)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

public section

variable {T : Type}

/-! ## Values -/

section
variable [Kraken.Labels]

/-- **A word read through a region**: `derefAt r a o` is the word at `a + o`. -/
theorem deref_eval (E : Env) (r : Nat) (a : Sym) (o : Nat) :
    (derefAt r a o).eval E = BitVec.ofNat 64 (wordOf E.mem0 (a.eval E + BitVec.ofNat 64 o) 8) := by
  show E.load r (o + (BinOp.apply .sub .W64 (a.eval E) (E.base r + BitVec.ofInt 64 0)).toNat) 8 = _
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
  congr 2
  simp only [BinOp.apply, low_W64, ext_W64, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm (BitVec.ofNat 64 o),
    ← BitVec.add_assoc, BitVec.add_comm (E.base r), BitVec.sub_add_cancel]

omit [Kraken.Labels] in
/-- A word of `x`'s bits, as a value. -/
theorem ofNat_word {d : DataMem} {a x : BitVec 64} (h : WordAt d a 8 x.toNat) :
    BitVec.ofNat 64 (wordOf d a 8) = x := by
  rw [h.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

/-! ## The frame's writes -/

section
variable [GPowTable T] [SharedGPowTable T] [Kraken.Labels] {c : Call T}

omit [GPowTable T] [SharedGPowTable T] in
/-- A byte the frame's range of a leaf writes is on the stack below the entry's RSP. -/
theorem frame_write (he : c.Entry) {env : Env}
    (h0 : env.regions[0]? = some (c.fr.base, frameSize + 8)) {a : BitVec 64}
    (ha : InLim env lim0 a) : scratch c.m0 (c.S + workerFrame) a ∧ InRange c.fr.base (workerFrame + 8) a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  simp only [lim0, List.mem_singleton] at hq
  subst hq
  rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨r1, r2, r3, r4⟩ := he.ok.rsp_toNat
  have r1' : c.S + workerFrame ≤ (rspOf c.m0).toNat := r1
  have r2' : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := r2
  have r3' : (rspOf c.m0 - BitVec.ofNat 64 (c.S + workerFrame)).toNat =
      (rspOf c.m0).toNat - (c.S + workerFrame) := r3
  have r4' : c.fr.base.toNat = (rspOf c.m0).toNat - workerFrame := r4
  have hF : frameSize = 2096 := rfl
  have hW : workerFrame = 2096 := rfl
  simp only [hF] at h1 h2
  unfold scratch
  refine ⟨?_, ?_⟩
  · rw [inRange_iff (by rw [r3']; omega), r3']; omega
  · rw [inRange_iff (by rw [r4']; omega), r4']; omega

/-- **`Between` after a leaf** that writes only the frame below the entry's RSP. -/
theorem Between.leaf (he : c.Entry) {cc : Nat} (hcc : cc ≤ max c.lo c.hi) {σ' : RtState}
    {bl : Nat → List Region} {d d' : MachineData} (hb : Between c cc σ' bl d)
    (hk : Kept d.dmem d'.dmem) {env : Env}
    (h0 : env.regions[0]? = some (c.fr.base, frameSize + 8))
    (hs : SameOutside d.dmem d'.dmem (InLim env lim0)) : Between c cc σ' bl d' :=
  hb.keep hk hs
    (fun a ha ↦ by
      obtain ⟨-, hr⟩ := frame_write he h0 ha
      obtain ⟨i, hi, rfl⟩ := inRange_addr hr
      exact he.ok.safe_frame hb.rt.own hi)
    (fun a ha ↦ hb.stack_foot he hcc (by
      have := (frame_write he h0 ha).1
      unfold scratch at this
      unfold scratchRet InRange at *
      omega))
    (fun a ha ↦ .inr (frame_write he h0 ha).1)
    fun a ha ↦ he.ok.mapped_scratchRet hb.kept (by
      show scratchRet c.m0 (c.S + workerFrame) a
      have := (frame_write he h0 ha).1
      unfold scratch at this
      unfold scratchRet InRange at *
      omega)

end

/-! ## The steps -/

variable [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

omit [GPowTable T] [SharedGPowTable T] in
/-- Region 0 of a worker's cut: the frame. -/
theorem region0 {B : Cut2} (hrs : B.rs.take 1 = [(17, frameSize + 8)])
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 frameSize c.Out H B P g st) :
    (B.envAt k g st.data).regions[0]? = some (c.fr.base, frameSize + 8) := by
  show (B.regions g)[0]? = _
  rw [Cut.regions_get]
  have : B.rs[0]? = some (17, frameSize + 8) := by
    rw [← List.getElem?_take_of_lt (j := 1) (by decide), hrs]; rfl
  rw [this, Option.map_some, hA.fixed.base_eq]
  rfl

/-- **The return**: from the return's cut, the return as `WorkerPost` says. -/
theorem fin_step (hp : Placed code k) (he : c.Entry) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out c.H fin (Pfin c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf c.m0 ∧
      rspOf st'.data = rspOf c.m0 + 8#64 ∧
      WorkerPost c.K c.rt c.S c.σ c.plan c.s c.p c.bs c.E c.pg c.n c.m0 st'.data) st := by
  obtain ⟨-, -, -, -, hokX⟩ := ok_fin
  obtain ⟨σ', bl, hb, hdf⟩ := hA.p
  have elo : c.lo = (reg c.m0 .rsi).toNat := rfl
  have ehi : c.hi = (reg c.m0 .rdx).toNat := rfl
  have h0 := region0 (B := fin) rfl hA
  refine At2.walk hp hA wFin ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (fin.envAt k g st.data)) := hpc
  obtain ⟨e1, e2, e3, -⟩ := hA.exit hm hpc (lim := lim0) hokX
  have hW : writesWithin wFin.S0 lim0 = true := by
    simp only [exitOk, Bool.and_eq_true] at hokX; exact hokX.2
  have hb' := hb.leaf he le_rfl (hm.kept_ro hA.wf) h0 (hm.sameOutside_within hA.wf hW)
  obtain ⟨tb0, tb, ht0, ht1, hst, hnew⟩ := hb'.table
  -- `TABLE`'s memory at the entry is its memory now
  have htab : ∀ q, c.TabW q → Hints.TableMem tb q := by
    rintro q ⟨tb2, ht2, hq⟩
    rw [← Hints.dlog_unique ht0 ht2 fun _ _ ↦ rfl] at hq
    rcases hq with hq | ⟨g, rfl, hq⟩
    · exact .inl hq
    · exact .inr ⟨g, hst rfl, hq⟩
  refine .done _ ⟨e1, e2, σ', bl, tb0, tb, ht0, ht1, hst,
    ⟨e3, hb'.rt.at'.1, hb'.rt.at'.2.1, ?_, ?_, hb'.rt.at'.2.2, hb'.rt.threads⟩,
    hm.df.trans hdf, ?_, (fun c' h1 h2 ↦ ⟨(hb'.done c' h1 (by omega)).1, fun k hk ↦ by
      rw [hk.2.symm.trans he.counts.2.2.1.2]; exact (hb'.done c' h1 (by omega)).2⟩), fun b ↦ ?_,
    fun b hb hn ↦ ?_, fun b hbt hb0 ↦ ?_, hb'.rt.hole,
    fun c' h1 h2 b hbc ↦ ?_, ?_⟩
  · refine hb'.frame.mono fun q h ↦ ?_
    rcases h with (h | h) | h | ⟨c', h1, h2, h⟩ | h
    · exact .inl h
    · exact .inr (.inr (.inr h))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (.inl (segW_workerW h1 (by omega) h))))
    · exact .inr (.inr (.inl (.inr (htab q h))))
  · intro q hq
    rcases hb'.rt.own q hq with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · intro q hq
    rcases hb'.rt.own q hq with h | h
    · exact .inl h
    · exact .inr h
  · rw [hb'.rt.live b, mem_doneBlocks, hnew]
    constructor
    · rintro ((⟨c', h1, h2, h⟩ | h) | h)
      · exact .inr (.inl ⟨c', h1, by omega, h⟩)
      · exact .inr (.inr h)
      · exact .inl h
    · rintro (h | ⟨c', h1, h2, h⟩ | h)
      · exact .inr h
      · exact .inl (.inl ⟨c', h1, by omega, h⟩)
      · exact .inl (.inr h)
  · rcases (hb'.rt.live b).mp hb with h | h
    · exact hb'.rt.handed b h
    · exact absurd h hn
  · -- the table's new blocks were not live at the entry: handed out from the entry, not live
    -- (a live block's bytes are mapped and none the runtime's, a handed byte is one or the other)
    have hbk : b ∈ doneBlocks bl c.lo (max c.lo c.hi) := by
      rw [mem_doneBlocks, hnew]; exact .inr hbt
    have hmem : b ∈ σ'.live := (hb'.rt.live b).mpr (.inl hbk)
    have hpos : 0 < b.2 := (hb'.rt.at'.2.1.2.2 b hmem).2.2.2.2.1
    have hla0 := he.rt.2.2.1
    have hh := hb'.rt.handed b hbk
    rcases (hh.2.2 0 hpos).1 with h | h | h
    · exact hla0.1 b hb0 0 hpos h
    · have := (hla0.2.2 b hb0).1 0 hpos
      rw [Option.isNone_iff_eq_none.mp h] at this
      exact absurd this (by decide)
    · exact h
  · -- an output's blocks are fresh (handed out from the entry) and apart from the table's
    have hbk : b ∈ doneBlocks bl c.lo (max c.lo c.hi) := mem_doneBlocks.mpr (.inl ⟨c', h1, by omega, hbc⟩)
    have hmem : b ∈ σ'.live := (hb'.rt.live b).mpr (.inl hbk)
    have hpos : 0 < b.2 := (hb'.rt.at'.2.1.2.2 b hmem).2.2.2.2.1
    have hself : InRange b.1 b.2 b.1 := by unfold InRange; simpa using hpos
    refine ⟨fun hb0 ↦ ?_, fun hbt ↦ ?_⟩
    · have hla0 := he.rt.2.2.1
      have hh := hb'.rt.handed b hbk
      rcases (hh.2.2 0 hpos).1 with h | h | h
      · exact hla0.1 b hb0 0 hpos h
      · have := (hla0.2.2 b hb0).1 0 hpos
        rw [Option.isNone_iff_eq_none.mp h] at this
        exact absurd this (by decide)
      · exact h
    · exact hb'.tabApart b.1 ⟨b, mem_segBlocks.mpr ⟨c', h1, by omega, hbc⟩, hself⟩
        ⟨b, by rw [hnew]; exact hbt, hself⟩
  · have hd := hb'.segDisj
    unfold segBlocks at hd
    rw [show max c.lo c.hi - c.lo = c.hi - c.lo by omega] at hd
    exact hd

omit [GPowTable T] [SharedGPowTable T] [Host] in
/-- The writes of a leaf an `edgeOk2` checks. -/
theorem edgeOk2_within {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {S : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOk2 σ A B p S lim = true) : writesWithin S lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

omit [GPowTable T] [SharedGPowTable T] in
/-- The entry's test `lo < hi`. -/
theorem cond_lt {E : Env} (h4 : E.vars Reg64.rsi.idx = reg c.m0 .rsi)
    (h3 : E.vars Reg64.rdx.idx = reg c.m0 .rdx) {b : Bool}
    (h : (SBool.not (.cmp .ult .W64 (.var Reg64.rsi.idx) (.var Reg64.rdx.idx))).eval E = b) :
    c.lo < c.hi ↔ b = false := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, h4, h3] at h
  subst h
  simp [BitVec.ult, Call.lo, Call.hi]

/-- **The entry's step**: an empty range to the return's cut, else the first segment's head. -/
theorem entry_step (hp : Placed code k) (he : c.Entry) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out c.H entry (Pe c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k c.m0 frameSize c.Out c.H head (Ph c) g' st') ∨
        ∃ g', At2 k c.m0 frameSize c.Out c.H fin (Pfin c) g' st') st := by
  have hd : st.data = c.m0 := hA.p
  obtain ⟨hokF, hcvF, -, -, -⟩ := ok_fin
  obtain ⟨hokH, hcvH, -, -⟩ := ok_heads
  have h0 := region0 (B := entry) rfl hA
  set E := entry.envAt k g st.data with hE
  have hmem : E.mem0 = c.m0.dmem := by rw [hE, ← hd]; rfl
  have h4 : E.vars Reg64.rsi.idx = reg c.m0 .rsi := hA.fixed.regs .rsi
  have h3 : E.vars Reg64.rdx.idx = reg c.m0 .rdx := hA.fixed.regs .rdx
  have hdf : st.data.df = false := by rw [hd]; exact he.df
  have hb0 := Between.start he
  have hlen : c.hi < c.bs.length := he.hi
  -- `Between` after the entry's leaf, which writes only the frame
  have after : ∀ {st' : MachineState} {S : SState} {lim : List (Nat × Nat × Nat)},
      Match E S st'.data → writesWithin S lim0 = true →
      Between c c.lo c.σ (fun _ ↦ []) st'.data := fun hm hW ↦ by
    have hs := hm.sameOutside_within hA.wf hW
    rw [hmem] at hs
    have hk := hm.kept_ro hA.wf
    rw [hmem] at hk
    exact hb0.leaf he (by omega) hk h0 hs
  refine At2.walk hp hA wEnt ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `lo ≥ hi`: the return
    have hm : Match E wEnt.S0 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + fin.i) := hpc
    have hge : ¬c.lo < c.hi := fun h ↦ absurd ((cond_lt h4 h3 hc.1).mp h) (by decide)
    have hb' := after (lim := lim0) hm (edgeOk2_within hokF)
    refine .done _ (.inr ⟨_, hA.next (B := fin) (σ := []) (p := 7) (lim := lim0) hm hpc hokF (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (fun q hq ↦ by cases hq) (covered_cov (fun _ _ ↦ rfl) hcvF fun _ h ↦ h)
      ⟨c.σ, fun _ ↦ [], by rw [Nat.max_eq_left (by omega)]; exact hb', hm.df.trans hdf⟩⟩)
  · -- `lo < hi`: the first segment's head
    have hm : Match E wEnt.S1 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + head0.i) := hpc
    have hlt : c.lo < c.hi := (cond_lt h4 h3 hc.1).mpr rfl
    have hb' := after (lim := lim0) hm (edgeOk2_within hokH)
    have ev := he.env
    have b1 : E.base 1 = c.E.env := by
      rw [Env.base_eq (show E.regions[1]? = some (g Reg64.rdi.idx, 8) from rfl),
        hA.fixed.regs .rdi]
      exact he.envReg
    have w8 : ∀ {a x : BitVec 64}, WordAt c.m0.dmem a 8 x.toNat →
        BitVec.ofNat 64 (wordOf E.mem0 a 8) = x := fun h ↦ by rw [hmem]; exact ofNat_word h
    have z : ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x := BitVec.add_zero
    have eMc : mcS.eval E = c.E.mc := by
      show E.load 1 0 8 = _
      rw [ProverX64V3Clmul.Pool.load_eq_wordOf, b1, z]; exact w8 ev.env
    have eDc : dcS.eval E = c.E.dc := by rw [dcS, deref_eval, eMc]; exact w8 ev.dc
    have eOp : opS.eval E = c.E.op := by rw [opS, deref_eval, eMc, z]; exact w8 ev.op
    have dw : ∀ {o : Nat} {x : BitVec 64}, WordAt c.m0.dmem (c.E.dc + BitVec.ofNat 64 o) 8 x.toNat →
        (dcW o).eval E = x := fun h ↦ by rw [dcW, deref_eval, eDc]; exact w8 h
    have eBp : (dcW 0).eval E = c.E.bp := dw (by rw [z]; exact ev.bp)
    have hlo : BitVec.ofNat 64 c.lo = reg c.m0 .rsi := by simp [Call.lo]
    have eBw : bwinS.eval E = c.E.bp + BitVec.ofNat 64 (8 * c.lo) := by
      simp only [bwinS, Sym.eval, BinOp.apply, low_W64, ext_W64, eBp, h4]
      rw [← hlo, mul8]
    have bnd : ∀ j (hj : j < c.bs.length), WordAt c.m0.dmem (c.E.bp + BitVec.ofNat 64 (8 * j)) 8
        (BitVec.ofNat 64 (c.bs.getD j 0)).toNat := fun j hj ↦ by
      have h := he.bounds j hj
      rw [getD_of_lt hj, toNat_of_word h]
      exact h
    have hg : Ghosts c (gOf σEnt E) c.lo :=
      { c26 := by show E.vars Reg64.rsi.idx = _; rw [h4, hlo]
        mc := eMc
        dc := eDc
        pr := dw ev.pr
        bw := eBw
        op := eOp
        plo := dw ev.plo
        sv := dw ev.sv
        cv := dw ev.cv
        bp := eBp
        len := by
          show (dcW 8).eval E = _
          rw [dcW, deref_eval, eDc, hmem, ev.len.2]
        pv := dw ev.pv
        ga := dw ev.ga
        pl := dw ev.pl
        a := by
          show (derefAt 1 bwinS 0).eval E = _
          rw [deref_eval, eBw, z]; exact w8 (bnd _ (by omega))
        b := by
          show (derefAt 1 bwinS 8).eval E = _
          rw [deref_eval, eBw, addr_add, show 8 * c.lo + 8 = 8 * (c.lo + 1) by omega]
          exact w8 (bnd _ (by omega))
        base := by
          show (derefAt 1 opS 0).eval E = _
          rw [deref_eval, eOp, z]; exact w8 ev.base }
    have h17 : gOf σEnt E 17 = c.fr.base := by
      show E.vars 17 = _
      exact hA.fixed.base_eq
    refine .done _ (.inl ⟨_, head_of_head0 he (hA.next (B := head0) (σ := σEnt) (p := 7) (lim := lim0) hm hpc hokH
      (fresh_head0 he hlt hb' hg h17) (aliases_head hg rfl fun _ ↦ rfl) (fun q hq ↦ by cases hq)
      (covered_cov (fun _ _ ↦ rfl) hcvH fun _ h ↦ h)
      ⟨c.lo, c.σ, fun _ ↦ [], le_rfl, hlt, hg, hb', hm.df.trans hdf⟩)⟩)

end

end ProverX64V3Clmul.Execute.SegRun.Worker
