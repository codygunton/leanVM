module

public import ProverAsm.Layout.X64.Build.D3.Job
public import ProverAsm.Layout.X64.Build.D3.Head
public import ProverAsm.Layout.X64.Build.Disp.End
public import ProverAsm.Runtime.ClaimTls
public import ProverX64V3Clmul.Runtime.Register
public import ProverAsm.Runtime.RtCuts
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Commit.X64.Mem
public import ProverAsm.Runtime.Realize
public import ProverAsm.Heavy
public import ProverAsm.Runtime.ThereOf
public import ProverAsm.Runtime.X64.LoneClaim
public import ProverAsm.Layout.X64.Build.D1Head
public import ProverX64V3Clmul.Pool.FinishCall.Window
public import ProverAsm.Runtime.ClaimAlloc

/-!
# The dispatch D3 of the build: the states before and after it, 1856 and 2009 (x86-64)

- `At3`: the state at 1856, as S3 leaves it.
- `End3`: the state at 2009: the runtime at `σ1` and the workers' lines at `l1`, the column `witness::run`'s, every
  other byte that the build may use as at 1856, but `IN_TASK`, which is set, and the frame's bytes `wr3`.
- `at3_head`, `head_facts`: from 1856 the code writes the job's environment and reaches the pool's test, with these
  facts there.
-/

namespace ProverAsm.Layout.X64.Build.D3

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build.Disp
open ProverAsm.Witness.X64.Tramp.Run (RunEnv run_claim)

@[expose] public section

/-- The frame's bytes that D3 writes (offset, size). -/
def wr3 : List (Nat × Nat) := headR ++ site3.frW

/-- **S3's end** (1856): the job's column `col` (`50` slots of `2 ^ nLog` words), its inputs at `inp` and the padding
lanes at `pad` (made only when a task is past the inputs). -/
structure At3 [Host] (cold : Option Nat) (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat)
    (pool wp cell : BitVec 64)
    (sc : Scratches) (a : BuildArgs)
    (it : BitVec 64) (m0 : MachineData) (l : Nat → BitVec 64 × Nat) (fr : List (BitVec 64 × Nat)) (Ex : BitVec 64 →
    Prop) (σ : RtState)
    (inp col pad : BitVec 64) (nInputs nLog padLen : Nat) (s : MachineState) : Prop where
  pc : s.pc = Host.addrOf (k + 1856)
  rsp : rspOf s.data = rspOf m0
  df : s.data.df = false
  rax : reg s.data .rax = rspOf m0 + 304#64
  rbx : (reg s.data .rbx).toNat = 2 ^ nLog / 512
  rbp : (reg s.data .rbp).toNat = 2 ^ nLog
  r12 : (reg s.data .r12).toNat = nInputs
  r15 : (reg s.data .r15).toNat = (nInputs + 511) / 512
  past : PastLAt cold rt S σ0 T pool wp cell sc a it m0 l fr Ex σ s.data
  taskW : WordAt s.data.dmem (rspOf m0 + 128#64) 8 it.toNat
  clear : WordAt s.data.dmem it 1 0
  colW : WordAt s.data.dmem (rspOf m0 + 1680#64) 8 col.toNat
  inpW : WordAt s.data.dmem (rspOf m0 + 912#64) 8 inp.toNat
  depth : WordAt s.data.dmem (rspOf m0 + 304#64) 8 12
  padW : WordAt s.data.dmem (rspOf m0 + 848#64) 8 pad.toNat
  lenW : WordAt s.data.dmem (rspOf m0 + 856#64) 8 padLen
  nine : 9 ≤ nLog
  colNoWrap : NoWrap col (8 * (50 * 2 ^ nLog))
  colB : ∀ q, InRange col (8 * (50 * 2 ^ nLog)) q → JobByte S σ0 T pool wp cell sc m0 l σ s.data q ∧
      LooseF σ0 T sc fr m0 q
  inpNoWrap : NoWrap inp (200 * nInputs)
  inpB : ∀ q, InRange inp (200 * nInputs) q → JobByte S σ0 T pool wp cell sc m0 l σ s.data q ∧ ¬ InRange (rspOf m0) 2888
      q ∧ q ≠ it ∧
    ¬ InRange col (8 * (50 * 2 ^ nLog)) q
  padB : (nInputs + 511) / 512 < 2 ^ nLog / 512 → padLen = 512 * 50 ∧ NoWrap pad (8 * padLen) ∧
    Apart col (8 * (50 * 2 ^ nLog)) pad (8 * padLen) ∧
    ∀ q, InRange pad (8 * padLen) q → JobByte S σ0 T pool wp cell sc m0 l σ s.data q ∧ LooseF σ0 T sc fr m0 q
  padNe : (nInputs + 511) / 512 < 2 ^ nLog / 512 → pad ≠ 0
  padIn : (env3 (rspOf m0) inp col pad nInputs nLog padLen).PadIn s.data.dmem

/-- **S4's start** (2009), from the state `s` at 1856. -/
structure End3 [Host] (cold : Option Nat) (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat)
    (pool wp cell : BitVec 64)
    (sc : Scratches) (a : BuildArgs)
    (it : BitVec 64) (m0 : MachineData) (l : Nat → BitVec 64 × Nat) (fr : List (BitVec 64 × Nat)) (Ex : BitVec 64 →
    Prop) (σ : RtState)
    (inp col : BitVec 64) (nInputs nLog : Nat) (s : MachineData) (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2009)
  rsp : rspOf st.data = rspOf m0
  df : st.data.df = false
  r13 : reg st.data .r13 = reg s .r13
  r14 : reg st.data .r14 = BitVec.ofNat 64 (wordOf s.dmem (rspOf m0 + 224#64) 8)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (wordOf s.dmem (rspOf m0 + 160#64) 8)
  past : PastLAt cold rt S σ0 T pool wp cell sc a it m0 l1 fr Ex σ1 st.data
  live : ∀ b ∈ σ.live, (∀ i < T, b ≠ lineBlock (l i)) → b ∈ σ1.live ∧ ∀ i < T, b ≠ lineBlock (l1 i)
  task : WordAt st.data.dmem it 1 1
  /-- `slots`' capacity word, that the head writes: no buffer to give back. -/
  tag : WordAt st.data.dmem (rspOf m0 + 2192#64) 8 (2 ^ 64 - 1)
  mapped : ∀ q, JobByte S σ0 T pool wp cell sc m0 l σ s q → (st.data.dmem.get? q).isSome
  same : ∀ q, JobByte S σ0 T pool wp cell sc m0 l σ s q → ¬ InRange col (8 * (50 * 2 ^ nLog)) q → q ≠ it →
    (∀ w ∈ wr3, ¬ InRange (rspOf m0 + BitVec.ofNat 64 w.1) w.2 q) → st.data.dmem.get? q = s.dmem.get? q
  column : ∀ q, InRange col (8 * (50 * 2 ^ nLog)) q →
    st.data.dmem.get? q = some (runVal ⟨nLog, 12⟩ col (decodeInputs inp nInputs s.dmem) q)

end

public section

variable [Host] {k : Nat} {rt₀ rt : Runtime} {S : Nat} {σ0 σ : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb
    : BitVec 64}
    {sc : Scratches} {a : BuildArgs}
  {m0 : MachineData} {l : Nat → BitVec 64 × Nat} {fr : List (BitVec 64 × Nat)} {Ex : BitVec 64 → Prop}
      {inp col pad : BitVec 64}
  {nInputs nLog padLen : Nat} {s : MachineState}

omit [Host] in
/-- **`IN_TASK`'s byte** is one that a job may use. -/
theorem inTask_job [Kraken.Labels] {d : MachineData} (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a
    m0)
    (hS8 : 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ d) :
    JobByte S σ0 T pool wp cell sc m0 l σ d (tb + addrOf inTaskDtpoffLabel) := by
  have hq : InRange (tb + addrOf inTaskDtpoffLabel) 1 (tb + addrOf inTaskDtpoffLabel) := by unfold InRange; simp
  obtain ⟨-, h2, h3⟩ := P.inTask h hS8 hq
  refine ⟨h3, fun hb ↦ (pool_byte h hb).2.2.2.1 hq, P.offRt (fun hx ↦ (frame_firm h hS8 (.inr hq)).2
      (loose_mono P.sub hx)) h2 fun hr ↦
    h.scratchPre _ hr ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right
        _ List.mem_cons_self))), hq⟩,
    fun hx ↦ Fragment.not_scratchRet_of_offStack h.rtPre.1 (h.read (List.mem_append_right _ List.mem_cons_self)).1 hq
        ?_⟩
  have h1 := h.rtPre.1.1
  have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  unfold scratchRet
  rw [Sym.inRange_iff (by rw [Fragment.sub_toNat h1]; omega), Fragment.sub_toNat h1]
  omega

omit [Host] in
theorem headR_frame : ∀ w ∈ headR, w.1 + w.2 ≤ 2888 := by decide

/-- **After the head the job's facts hold.** -/
theorem head_facts (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) {S'' Sd perf eff : Nat}
    (hS : S'' + 2728 ≤ Sd) (hlin : ProverAsm.Statement.Keccak.linearStack ≤ S'' + 1328)
    (A : At3 cold k rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ inp col pad nInputs nLog
        padLen s) {st : MachineState}
    (H : HeadEnd k (rspOf m0) (tb + addrOf inTaskDtpoffLabel) perf eff s.data st) :
    PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ st.data ∧
      RunOk S σ0 T pool wp cell sc m0 l σ S'' Sd (env3 (rspOf m0) inp col pad nInputs nLog padLen) st.data := by
  have hF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have P := A.past
  have hfr : ∀ {q}, InRange (rspOf m0) 2888 q → Fragment.InFrag m0 2888 q := fun hq ↦
    h.frame.inFrag_iff.2 (by have := (frame_iff h).1 hq; omega)
  have hitF : ¬ InRange (rspOf m0) 2888 (tb + addrOf inTaskDtpoffLabel) := fun hq ↦ it_notFrag h hS8 (hfr hq)
  have hself : InRange (tb + addrOf inTaskDtpoffLabel) 1 (tb + addrOf inTaskDtpoffLabel) := by unfold InRange; simp
  -- What the head writes.
  have hW : ∀ {q}, (∃ w ∈ headR, InRange (rspOf m0 + BitVec.ofNat 64 w.1) w.2 q) → InRange (rspOf m0) 2888 q :=
      fun ⟨w, hw, hq⟩ ↦
    BarFix.sub hq (headR_frame w hw) (by decide)
  have P1 : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ st.data := by
    refine P.write h (fun _ hq ↦ hq) P.tab H.kept
      (W := fun q ↦ q = tb + addrOf inTaskDtpoffLabel ∨ ∃ w ∈ headR, InRange (rspOf m0 + BitVec.ofNat 64 w.1) w.2 q)
      (fun q hq ↦ H.off q (fun hx ↦ hq (.inl hx)) fun w hw hx ↦ hq (.inr ⟨w, hw, hx⟩)) fun q hq ↦ ?_
    rcases hq with rfl | hq
    · obtain ⟨h1, h2, h3⟩ := P.inTask h hS8 hself
      exact ⟨h1, h2, h3, .inr (.inl hself)⟩
    · obtain ⟨h1, h2, h3⟩ := P.inFrag h hS8 (hfr (hW hq))
      exact ⟨h1, h2, h3, .inl (hfr (hW hq))⟩
  have jb : ∀ {q}, JobByte S σ0 T pool wp cell sc m0 l σ s.data q → JobByte S σ0 T pool wp cell sc m0 l σ st.data q :=
      fun hj ↦
    ⟨H.kept _ hj.mapped, hj.pool, hj.off, hj.stack⟩
  have loose : ∀ {q}, LooseF σ0 T sc fr m0 q → st.data.dmem.get? q = s.data.dmem.get? q := fun {q} hl ↦
    H.off q (fun hx ↦ (frame_firm h hS8 (.inr (hx ▸ hself))).2 (loose_mono P.sub hl)) fun w hw hx ↦
      (frame_firm h hS8 (.inl (hfr (hW ⟨w, hw, hx⟩)))).2 (loose_mono P.sub hl)
  have wd : ∀ {o v : Nat}, o + 8 ≤ 2888 → (∀ w ∈ headR, o + 8 ≤ w.1 ∨ w.1 + w.2 ≤ o) → WordAt s.data.dmem
      (rspOf m0 + BitVec.ofNat 64 o) 8 v →
      WordAt st.data.dmem (rspOf m0 + BitVec.ofNat 64 o) 8 v := fun {o v} ho hd hw ↦ hw.of_agree fun i hi ↦ by
    have hin : InRange (rspOf m0) 2888 (rspOf m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
        by rw [add_ofNat_add]; exact inR _ (by omega)
    refine H.off _ (fun hx ↦ hitF (hx ▸ hin)) fun w hw hx ↦ ?_
    have h1 := hd w hw
    have h2 := headR_frame w hw
    have h3 : 0 < w.2 := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0] at hx
      exact absurd hx (Nat.not_lt_zero _)
    rw [add_ofNat_add, Sym.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
      toNat_add_ofNat _ _ (by omega)] at hx
    omega
  have hinp : (BitVec.ofNat 64 (wordOf s.data.dmem (rspOf m0 + 912#64) 8)).toNat = inp.toNat := by
    rw [A.inpW.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hcol : (BitVec.ofNat 64 (wordOf s.data.dmem (rspOf m0 + 1680#64) 8)).toNat = col.toNat := by
    rw [A.colW.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨P1, run_facts h hS8 P1 A.nine ⟨fun w hw ↦ ?_, (congrArg BitVec.toNat H.rbx).trans A.rbx, A.colNoWrap,
    fun q hq ↦ ⟨jb (A.colB q hq).1, (A.colB q hq).2⟩, A.inpNoWrap, fun q hq ↦
        ⟨jb (A.inpB q hq).1, (A.inpB q hq).2.1, (A.inpB q hq).2.2.2⟩,
    fun hw ↦ ⟨(A.padB hw).1, (A.padB hw).2.1, (A.padB hw).2.2.1, fun q hq ↦ ⟨jb ((A.padB hw).2.2.2 q hq).1,
        ((A.padB hw).2.2.2 q hq).2⟩⟩, A.padNe,
    fun hw j hj i hi ↦ (A.padIn hw j hj i hi).of_agree fun b hb ↦ loose ((A.padB hw).2.2.2 _ ?_).2⟩ hS hlin rfl⟩
  · simp only [RunEnv.ws, env3, runWords, slotsWords, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      BitVec.add_assoc] at hw
    rcases hw with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl
    · exact H.data
    · exact H.w
    · exact A.r15 ▸ H.written
    · exact hinp ▸ H.inp
    · exact A.r12 ▸ H.nInputs
    · exact H.dp
    · exact wd (o := 304) (by decide) (by decide) A.depth
    · exact H.sl
    · exact H.cp
    · exact hcol ▸ H.col
    · exact A.rbp ▸ H.n
    · exact H.slots
    · exact H.pd
    · exact wd (o := 848) (by decide) (by decide) A.padW
    · exact wd (o := 856) (by decide) (by decide) A.lenW
    · exact H.cap
  · have h1 : j < 50 := hj
    rw [show padLen = 512 * 50 from (A.padB hw).1, add_ofNat_add]
    exact inR _ (by omega)

/-- **After the head** (1892 or 2003): the job's facts hold. -/
theorem at3_head (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {S'' Sd : Nat}
    (hS : S'' + 2728 ≤ Sd)
    (hlin : ProverAsm.Statement.Keccak.linearStack ≤ S'' + 1328)
    (A : At3 cold k rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ inp col pad nInputs nLog
        padLen
    s) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ perf eff, perf + eff = threadsOf cold T ∧ HeadEnd k (rspOf m0)
        (tb + addrOf inTaskDtpoffLabel) perf eff s.data st ∧
      PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ st.data ∧
      RunOk S σ0 T pool wp cell sc m0 l σ S'' Sd (env3 (rspOf m0) inp col pad nInputs nLog padLen) st.data) s := by
  have hF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have P := A.past
  obtain ⟨perf, eff, ht0, ht8, ht16, hTT, -⟩ := P.rt.2.2.1.topo
  have hfr : ∀ {q}, InRange (rspOf m0) 2888 q → Fragment.InFrag m0 2888 q := fun hq ↦
    h.frame.inFrag_iff.2 (by have := (frame_iff h).1 hq; omega)
  have hst : ∀ {q}, InRange (addrOf topologyLabel) 20 q → PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := fun hq ↦
      .inl (.inr (.inl hq))
  have hitF : ¬ InRange (rspOf m0) 2888 (tb + addrOf inTaskDtpoffLabel) := fun hq ↦ it_notFrag h hS8 (hfr hq)
  have hself : InRange (tb + addrOf inTaskDtpoffLabel) 1 (tb + addrOf inTaskDtpoffLabel) := by unfold InRange; simp
  refine (head_run (it := tb + addrOf inTaskDtpoffLabel) (F := rspOf m0) hp A.pc A.rsp A.rax (fun i hi ↦
      (P.inFrag h hS8 (hfr (inR _ hi))).2.2) hF
    (lab_ok h hS8 (q := (topologyLabel, 80, 20)) (by decide)).1 hitF
    (ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hx ↦
    (pool_byte h (hst (inR _ hi))).2.2.1 (hfr hx))
    (fun hx ↦ (pool_byte h (hst hx)).2.2.2.1 hself) A.taskW A.clear ht0 ht8 ht16).mono fun st H ↦
    ⟨perf, eff, hTT.symm, H, head_facts h hS8 hS hlin A H⟩

end

#guard_axioms at3_head

end ProverAsm.Layout.X64.Build.D3
