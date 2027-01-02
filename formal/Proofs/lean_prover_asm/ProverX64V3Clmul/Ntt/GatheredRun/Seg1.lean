module

public import ProverX64V3Clmul.Ntt.GatheredRun.Seg0
public import ProverX64V3Clmul.Runtime.RegisterCall
public import ProverAsm.Runtime.X64.GotSlots
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `GatheredPass::run`'s job, segment 1: from `__tls_get_addr`'s return to the borrow or to the C library

`seg1` is `LocalJob.walk` at boundary `1`. The walk `w20` reads the scratch's state byte.

- The byte is `0`: the cell is at rest, so the code reaches the borrow (27), which is boundary `2`, with no call.
- The byte is `1`: the code calls `register`, whose tail call is `RtCallIn` at `__cxa_thread_atexit_impl`. Each return
  is boundary `2` (1593).

The two panics (1596, 1599) have no run: the borrow flag is `0`, and the state byte is `0` or `1`.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime.SegQuiet

set_option Elab.async false

@[expose] public section

/-- The environment of `w20`: the frame and the worker's cell. -/
def env20 (m0 : MachineData) (cell : BitVec 64) (d : MachineData) (ret : BitVec 64) : Env :=
  { Env.ofMachine d [(fr m0 0, 520), (cell, scratchCellBytes)] (ret := ret) with roRegions := [1] }

/-- **What `w20` leaves**: memory changed in the frame only, there the word below it (a call's return address) and the
cell's address at offset 152. -/
structure Left (D : Disp) {κ : SrcKind} (y : GJob κ) (m0 : MachineData) (cell : BitVec 64)
    (d d' : MachineData) : Prop where
  kept : Kept d.dmem d'.dmem
  same : SameOutside d.dmem d'.dmem (InRange (fr m0 0) 520)
  df : d'.df = d.df
  rbx : reg d' .rbx = cell
  word : WordAt d'.dmem (fr m0 152) 8 cell.toNat
  body : Body D y m0 d'

end

public section

section
variable [Host] {k : Nat} {D : Disp} {κ : SrcKind} {y : GJob κ} {c : Claim} {m0 d : MachineData} {cell : BitVec 64}

omit [Host] in
/-- The regions of `w20`: mapped, not wrapping, the frame apart from the cell. -/
theorem env20_wf (hN : 512 ≤ D.S) (hs : StackOk m0 D.S) (hst : ∀ q, scratchRet m0 D.S q → (d.dmem.get? q).isSome)
    (hcm : Mapped d.dmem cell scratchCellBytes) (hcn : NoWrap cell scratchCellBytes)
    (hap : ∀ q, InRange cell scratchCellBytes q → ¬ scratchRet m0 D.S q) (ret : BitVec 64) :
    (env20 m0 cell d ret).WFRo := by
  have hF := fr_toNat hs hN (o := 0) (by decide)
  have hsp := hs.2.1
  have hsN := hs.1
  have hfr : ∀ i < 520, scratchRet m0 D.S (fr m0 0 + BitVec.ofNat 64 i) := fun i hi => by
    rw [← fr_sub]
    exact fr_stk hs hN hi
  refine Env.wf_of_ro (env := env20 m0 cell d ret) ⟨⟨fun i hi => hst _ (hfr i hi), ?_⟩, ⟨hcm, hcn⟩, trivial⟩ ?_
  · unfold NoWrap
    rw [hF]
    omega
  · intro r r' b b' n n' hr hne h1 h2
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hr2' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    have hr0 : r = 0 := by
      simp only [env20, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    subst hr0
    obtain rfl : r' = 1 := by omega
    cases h1
    cases h2
    refine ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hin => ?_
    have e := hfr _ hin
    rw [BarFix.at_off] at e
    exact hap _ (ProverAsm.Runtime.inRange_ofLt hi) e

/-- A leaf of `w20` that writes the frame at the two places only. -/
theorem left_of {ret : BitVec 64} (hwf : (env20 m0 cell d ret).WFRo) (hB : Body D y m0 d)
    (hcell : cellS.eval (env20 m0 cell d ret) = cell) {S : SState} {d' : MachineData}
    (hm : Match (env20 m0 cell d ret) S d') (hbx : S.reg .rbx = some cellS) (h15 : S.reg .r15 = some (.reg .r15))
    (h12 : S.reg .r12 = some (.reg .r12)) (h13 : S.reg .r13 = some (.reg .r13))
    (hwi : ProverX64V3Clmul.Trace.writesIn [0] S = true)
    (hfw : ProverX64V3Clmul.Runtime.keepsOff 0 520 [(0, 8), (152, 160)] S.mem = true)
    (hw : ProverX64V3Clmul.Runtime.wroteAt 0 152 8 cellS S.mem = true) : Left D y m0 cell d d' := by
  have hb0 : (env20 m0 cell d ret).regions[0]? = some (fr m0 0, 520) := rfl
  refine ⟨hm.kept_ro hwf, fun q hq => ?_, hm.df, (hm.regs .rbx _ hbx).trans hcell, ?_,
    hB.move (hm.regs .r15 _ h15) (hm.regs .r12 _ h12) (hm.regs .r13 _ h13) fun o h8 ho hn => ?_⟩
  · refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf hwi fun r hr b sz hb hin => ?_
    obtain rfl := List.mem_singleton.mp hr
    rw [hb0] at hb
    cases hb
    exact hq hin
  · have e := ProverX64V3Clmul.Trace.wordAt_of_bytesAt
      (hm.bytesAt_write hb0 (o := 152) (by decide) (ProverX64V3Clmul.Runtime.wroteAt_get hw))
    rwa [hcell, ← fr_sub] at e
  · have e := hm.mem 0 (fr m0 0) 520 hb0 o ho
    unfold memByte at e
    rw [ProverX64V3Clmul.Runtime.keepsOff_none hfw ho (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro ab (rfl | rfl) <;> simp only <;> omega)] at e
    rw [fr_sub]
    exact e

/-- **The walk from `__tls_get_addr`'s return**, for a cell at rest: the borrow, or the call of `register`. -/
theorem tls_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 20)) (hrsp : rspOf st.data = fr m0 8) (hB : Body D y m0 st.data)
    (hcell : reg st.data .rax + addrOf scratchDtpoffLabel = cell)
    (hwf : (env20 m0 cell st.data (Host.addrOf (k + 1593)).toBitVec).WFRo) {line : BitVec 64 × Nat}
    (hline : ScratchAt st.data.dmem cell line) {Rd Wr : BitVec 64 → Prop}
    (hRd : ∀ q, InRange (fr m0 0) 520 q ∨ InRange cell scratchCellBytes q → Rd q)
    (hWr : ∀ q, InRange (fr m0 0) 520 q → Wr q) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s => Left D y m0 cell st.data s.data ∧
      ((s.pc = Host.addrOf (k + 27) ∧ rspOf s.data = fr m0 8) ∨
        (s.pc = Kraken.label! ProverX64V3Clmul.Runtime.Register.entryLabel ∧ retOf s.data = Host.addrOf (k + 1593) ∧
          rspOf s.data = fr m0 0))) st := by
  have hc : cellS.eval (env20 m0 cell st.data (Host.addrOf (k + 1593)).toBitVec) = cell := by
    show BinOp.apply .add .W64 (reg st.data .rax) (addrOf scratchDtpoffLabel) = _
    rw [ProverX64V3Clmul.Trace.add_apply]
    exact hcell
  have hc32 : cellS32.eval (env20 m0 cell st.data (Host.addrOf (k + 1593)).toBitVec) =
      cell + BitVec.ofInt 64 32 := by
    show BinOp.apply .add .W64 (reg st.data .rax)
      (BinOp.apply .add .W64 (addrOf scratchDtpoffLabel) (BitVec.ofNat 64 32)) = _
    rw [ProverX64V3Clmul.Trace.add_apply, ProverX64V3Clmul.Trace.add_apply, ← BitVec.add_assoc, hcell]
    rfl
  have hm0 : Match (env20 m0 cell st.data (Host.addrOf (k + 1593)).toBitVec) s20 st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩
    · show reg st.data .rsp = fr m0 0 + BitVec.ofInt 64 8
      exact hrsp.trans (fr_sub m0 8)
    · show cellS.eval (env20 m0 cell st.data (Host.addrOf (k + 1593)).toBitVec) = cell + BitVec.ofInt 64 0
      rw [hc, ProverX64V3Clmul.Trace.add_ofInt_zero]
    · exact hc32
  obtain ⟨hbor, -, -, -, ⟨s, hs, hs01⟩, -⟩ := hline
  have lb : (env20 m0 cell st.data (Host.addrOf (k + 1593)).toBitVec).load 1 0 8 = BitVec.ofNat 64 0 :=
    ProverX64V3Clmul.Trace.eval_load (by
    show WordAt st.data.dmem (cell + BitVec.ofNat 64 0) 8 0
    rw [BitVec.add_zero]
    exact hbor)
  have ls : (env20 m0 cell st.data (Host.addrOf (k + 1593)).toBitVec).load 1 32 1 = BitVec.ofNat 64 s :=
    ProverX64V3Clmul.Trace.eval_load hs
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := w20_register
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := w20_borrow
  refine walk_thenAcc hk w20 hwf ⟨trivial, rfl, trivial, trivial, trivial⟩ (fun r b n hb i hi => ?_)
    (fun r b n hb hr i hi => ?_) hpc hm0 ⟨?_, ?_, ?_, ?_, trivial⟩
  · rcases r with _ | _ | r
    · cases hb
      exact hRd _ (.inl (ProverAsm.Runtime.inRange_ofLt hi))
    · cases hb
      exact hRd _ (.inr (ProverAsm.Runtime.inRange_ofLt hi))
    · simp [env20, Env.ofMachine] at hb
  · rcases r with _ | _ | r
    · cases hb
      exact hWr _ (ProverAsm.Runtime.inRange_ofLt hi)
    · exact absurd (List.mem_cons_self : 1 ∈ [1]) hr
    · simp [env20, Env.ofMachine] at hb
  · -- the destroyed state: the byte is neither `0` nor `1`
    rintro st' ⟨-, ⟨hc1, hc2, -⟩, -⟩
    exfalso
    simp only [SBool.eval, Sym.eval] at hc1 hc2
    rw [ls] at hc1 hc2
    rcases hs01 with rfl | rfl
    · exact absurd hc2 (by decide)
    · exact absurd hc1 (by decide)
  · -- `register`
    rintro st' ⟨hm, -, hpc'⟩
    refine .done _ ⟨left_of hwf hB hc hm g3 g4 g5 g6 g7 g8 g9, .inr ⟨hpc'.1, hpc'.2, ?_⟩⟩
    exact (hm.regs .rsp _ g1).trans (ProverX64V3Clmul.Trace.add_ofInt_zero _)
  · -- the cell in use: its borrow flag is not `0`
    rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    exfalso
    simp only [SBool.eval, Sym.eval] at hc1
    rw [lb] at hc1
    exact absurd hc1 (by decide)
  · -- the borrow
    rintro st' ⟨hm, -, hpc'⟩
    refine .done _ ⟨left_of hwf hB hc hm b2 b3 b4 b5 b6 b7 b8, .inl ⟨hpc', ?_⟩⟩
    exact (hm.regs .rsp _ b1).trans (fr_sub m0 8).symm

/-- **Segment 1**: `LocalJob.walk` from `__tls_get_addr`'s return. -/
theorem seg1 (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) {kr : Nat}
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr) (h : Site D y) (habort : ∀ st, LibAbort st → Host.refuses → D.stop st) {A : Prop} (hA : ¬ A)
    {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat}
    {Rest : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop} (hn : 2 ≠ n c)
    {γ : Ghost} {st : MachineState} (hco : ClaimOf D.T D.job.tasks c) (hb : Bd k D y Rest c m0 1 (γ.tok c.worker) st)
    (hg : GhostOk D.rt D.T γ st.data.dmem) (hpl : Solid D γ st.data.dmem) :
    Eventually (RunStepIn Host.exe D.rt.loose (jRd D True (fun _ => y.R) y.W c m0 γ) (jWr D True y.W c m0 γ))
      (fun st₁ => SegPost D True A y.W Q n (Bd k D y Rest) c m0 1 γ st (fun _ => False) st₁ ∨
        RtCallIn (D.rt.at γ.rt) (D.tbs c.worker) (jRd D True (fun _ => y.R) y.W c m0 γ) (jWr D True y.W c m0 γ) D.stop st₁
          (SegPost D True A y.W Q n (Bd k D y Rest) c m0 1 γ st fun _ => False)) st := by
  obtain ⟨r, a⟩ := hb
  have hO := h.ok
  have hroom := h.room
  have hN : 512 ≤ D.S := by omega
  have hs0 : StackOk m0 D.S := r.pre.2.2.2.1
  have hloc : ∀ q, scratchRet m0 D.S q → D.Local q := fun q hq => LocalJob.scratch_local r.stk hco hq
  have hsm : ∀ q, scratchRet m0 D.S q → (st.data.dmem.get? q).isSome := fun q hq =>
    (hpl q (hO.loc q (hloc q hq)).2 fun h' => hO.loc_src (hloc q hq) (src_iff.2 h')).1
  have hfr : ∀ q, InRange (fr m0 0) 520 q → scratchRet m0 D.S q := fun q hq => by
    rw [← BarFix.at_off (fr m0 0) q, ← fr_sub]
    exact fr_stk hs0 hN hq
  obtain ⟨line, hline, htok⟩ := r.line
  have hcm := hline.2.2.2.2.2.2.2.2.1
  have hcn := hline.2.2.2.2.2.2.2.2.2
  have hwf := env20_wf (d := st.data) hN hs0 hsm hcm hcn (fun q hq hq' => hO.cell_loc hco.2.2 hq (hloc q hq'))
    (Host.addrOf (k + 1593)).toBitVec
  have hcell : reg st.data .rax + addrOf scratchDtpoffLabel = scratchCell (D.tbs c.worker) D.off := by
    have hd : BitVec.ofNat 64 D.off = addrOf scratchDtpoffLabel := h.dtp
    rw [a.rax, ← hd]
    exact rfl
  refine eventually_trans _ _ _ _ (toRun (tls_run hk a.pc a.rsp a.body hcell hwf hline
    (Rd := jRd D True (fun _ => y.R) y.W c m0 γ) (Wr := jWr D True y.W c m0 γ)
    (fun q hq => hq.elim (fun hq => .inr (.inr (.inr (.inl (hfr q hq)))))
      fun hq => .inr (.inr (.inr (.inr (.inl ⟨trivial, hq⟩)))))
    (fun q hq => .inr (.inl (hfr q hq))))) fun s ⟨hL, hs⟩ => ?_
  have hsame : SameOutside st.data.dmem s.data.dmem (scratchRet m0 D.S) := hL.same.mono hfr
  rcases hs with ⟨hpc, hsp⟩ | ⟨hpc, hret, hsp⟩
  · -- the borrow: boundary 2, no call
    have hq : QuietCall D m0 γ st.data.dmem D.rt.budget s.data := by
      refine QuietCall.of hO hco r.stk hs0 hg hpl hL.kept hsame (hL.df.trans a.df) (j := 504) ?_ (by omega)
      rw [hsp]
      unfold fr
      bv_omega
    refine .done _ (.inl (hq.here trivial hA hn ⟨r.move ⟨line, ?_, htok⟩ fun q hq' => ?_, .inr hpc, hsp,
      hL.df.trans a.df, hL.rbx, hL.word, hL.body⟩))
    · refine LocalJob.scratchAt_congr hline (fun q hq' => hsame q fun h' => hO.cell_loc hco.2.2 hq' (hloc q h')) ?_
      exact fun i hi => hL.kept _ (hline.2.2.2.2.2.2.2.1 i hi)
    · exact hsame q fun h' => (h.use hq').1 (hloc q h')
  · -- `register`, to the C library's entry
    have hrsp0 : rspOf s.data = rspOf m0 - BitVec.ofNat 64 512 := hsp.trans (fr_zero m0)
    have hq1 : QuietCall D m0 γ st.data.dmem (D.rt.budget + 56) s.data :=
      QuietCall.of hO hco r.stk hs0 hg hpl hL.kept hsame (hL.df.trans a.df) (j := 512) hrsp0 (by omega)
    have hpre : ProverX64V3Clmul.Runtime.Register.RegisterPre D.rt D.rt.budget γ.rt s.data :=
      ⟨hq1.pre, (by call_rule hq1.df), (RtPre.gotAt hq1.pre
        (List.singleton_sublist.mpr (show "__cxa_thread_atexit_impl" ∈ runtimeSyms by decide)) (areas := [])
        fun _ h => absurd h List.not_mem_nil).1, h.cxa⟩
    have hrun := ProverX64V3Clmul.Runtime.Register.register_call hkr hpre
      (Rd := jRd D True (fun _ => y.R) y.W c m0 γ) (Wr := jWr D True y.W c m0 γ)
      (fun q hq => ⟨.inr (.inr (.inr (.inl (hq1.sub q hq)))), .inr (.inl (hq1.sub q hq))⟩)
      fun i hi => .inl (.inr ⟨_, by simp [GJob.gotSyms], ProverAsm.Runtime.inRange_ofLt hi⟩)
    have es : (⟨s.data, Kraken.label! ProverX64V3Clmul.Runtime.Register.entryLabel⟩ : MachineState) = s := by
      show _ = (⟨s.data, s.pc⟩ : MachineState)
      rw [hpc]
    rw [es] at hrun
    refine (toRun hrun).monoR fun s2 hC => .inr ?_
    have hsp2 : rspOf s2.data = fr m0 0 := hC.rsp.trans hsp
    -- `register`'s 56 bytes are below the frame
    have h56 : ∀ q, InRange (rspOf s.data - 56#64) 56 q → scratchRet s.data 56 q := fun q hq => BarFix.toRet hq
    have hs2 : SameOutside st.data.dmem s2.data.dmem (scratchRet m0 D.S) := fun q hq => by
      refine (hC.same q fun h' => hq ?_).trans (hsame q hq)
      exact scratchRet_down hs0 hrsp0 (by omega) (h56 q h')
    have hq2 : QuietCall D m0 γ st.data.dmem D.rt.budget s2.data :=
      QuietCall.of hO hco r.stk hs0 hg hpl (fun q hq => hC.saved.2 q (hL.kept q hq)) hs2 hC.df (j := 512)
        (hsp2.trans (fr_zero m0)) (by omega)
    refine hq2.cxa trivial hA habort hn (Nat.le_refl _)
      (.of_sub (n := 512) r.pre.2.2.2.2.1 (hsp2.trans (fr_zero m0)) (by decide) hC.df) hC.pc hC.dso fun σ' st' hp hl h1 h2 h3 => ?_
    -- the frame is above `register`'s 56 bytes, and the C library's
    have hab : ∀ o, o < 520 → st'.data.dmem.get? (fr m0 o) = s.data.dmem.get? (fr m0 o) := fun o ho =>
      (hq2.stack hO hpl hp (fr_stk hs0 hN ho) (fr_above hs0 hN (by omega) hsp2 ho)).trans
        (hC.same _ (fr_above hs0 hN (by omega) hsp ho))
    have hreg : ∀ g, calleeSaved g = true → reg st'.data g = reg s.data g := fun g hg' =>
      (hp.1.1 g hg').trans (hC.saved.1 g hg')
    obtain ⟨-, hline'⟩ := hq2.line hO hco hpl hp hl hline htok
    refine ⟨r.move ⟨line, hline', htok⟩ fun q hq' => ?_, .inl (h1.trans (hC.ret.trans hret)), ?_, h3,
      (hreg .rbx rfl).trans hL.rbx, hL.word.of_agree fun i hi => ?_,
      hL.body.move (hreg .r15 rfl) (hreg .r12 rfl) (hreg .r13 rfl) fun o _ ho _ => hab o ho⟩
    · obtain ⟨g1, g2, g3, -⟩ := h.use hq'
      exact hq2.solid hpl hp g2 g3 g1
    · rw [h2, hsp2]
      exact fr_add m0 0 8
    · rw [fr_add]
      exact hab _ (by omega)

end

end

#guard_axioms seg1

end ProverX64V3Clmul.Ntt.GatheredRun
