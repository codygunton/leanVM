module

public import ProverAsm.Layout.X64.Build.Disp.SitesOn
public import ProverAsm.Layout.X64.Build.D3.Job
public import ProverAsm.Layout.X64.Build.D3.Head
public import ProverAsm.Layout.X64.Build.Disp.Lone
public import ProverAsm.Layout.X64.Build.D1Head
public import ProverX64V3Clmul.Pool.FinishCall.Window

/-!
# The dispatch D3 of the build: from S3's end (1856) to S4's start (2009) (x86-64)

- `At3`: the state at 1856, as S3 leaves it.
- `End3`: the state at 2009: the runtime at `σ1` and the workers' lines at `l1`, the column `witness::run`'s, every
other byte that the build may use as at 1856, but `IN_TASK`, which is set, and the frame's bytes `wr3`.
- `run_site`: from the one to the other, or to a stop (a claim's `calloc` failed, `runCalls`), on both paths: the
dispatch (`Disp.site_run`), and the claim of all tasks on the build's own thread (`ClaimRunAlloc.lone`).
-/

namespace ProverAsm.Layout.X64.Build.D3

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build.Disp
open ProverAsm.Witness.X64.Tramp.Run (RunEnv run_claim runCalls runCalls_exits)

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
theorem at3_head (hp : PlacedBut 2010 ProverX64V3Clmul.Prove.CpuProveExecution.code k)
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

/-- **D3's test of `POOL`** (1892), from the state `s` at 1856: two threads or more, the job written, `IN_TASK` set. -/
@[expose] def Test3 (cold : Option Nat) (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat)
    (pool wp cell : BitVec 64)
    (sc : Scratches) (a : BuildArgs) (it : BitVec 64) (m0 : MachineData) (l : Nat → BitVec 64 × Nat)
    (fr : List (BitVec 64 × Nat)) (Ex : BitVec 64 → Prop) (σ : RtState) (S'' Sd : Nat) (e : RunEnv) (s : MachineData)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 1892) ∧ 2 ≤ threadsOf cold T ∧ ∃ perf eff, perf + eff = threadsOf cold T ∧
    HeadEnd k (rspOf m0) it perf eff s st ∧
    PastLAt cold rt S σ0 T pool wp cell sc a it m0 l fr Ex σ st.data ∧ RunOk S σ0 T pool wp cell sc m0 l σ S'' Sd e
        st.data

/-- **D3's dispatch opens** at `o`, with the job's facts `RunOk`; the run comes to the end of the wait (`JoinAt`) and from there to `Q`, or to a stop where a `calloc` of
a claim failed (`runCalls kR`). `s1` is the state at the test of `POOL`. -/
@[expose] def Open3 (i k kR : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (a : BuildArgs)
    (m0 : MachineData) (l : Nat → BitVec 64 × Nat) (σ : RtState) (S'' Sd : Nat) (e : RunEnv) (Q : MachineState → Prop) (o : MachineState) : Prop :=
  ∃ s1, ProverAsm.Runtime.X64.DispSite.AtOpen (site3At i) k rt σ0 T pool wp cell sc (entryM m0) a.taken (rspOf m0) l σ s1 o ∧
    (reg s1 .rbx).toNat = e.nBlocks ∧ RunOk S σ0 T pool wp cell sc m0 l σ S'' Sd e s1 ∧
    Eventually (step1 Host.exe) (fun w ↦ ClaimNull (runCalls kR) w ∨ ProverAsm.Runtime.X64.DispSite.JoinAt (site3At i) k rt T pool wp sc (rspOf m0) l σ Sd
      (forEachJob runTrampoline e.data (addrOf runVtableLabel) e.nBlocks) e.J e.eff (InRange e.col (8 * (e.slots * e.n))) s1 o w ∧
      Eventually (step1 Host.exe) Q w) o

/-- **D3's dispatch with the opening and the end of its wait**, with the pool ready: from the test of `POOL` or from the instruction after it (the code goes on
at `i`) to S4's
start, or to a stop where the allocator fails. `s1` is the state at the test, `s` the one at S3's end. -/
theorem disp_visits {i : Nat} (hok : SiteB (site3At i)) (hX : ∀ d, ((site3At i).on (List.set ProverX64V3Clmul.Prove.CpuProveExecution.code 2010 d)).Ok)
    (hp : PlacedBut 2010 ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    {kR kL kLin S'' Sd perf eff : Nat}
    (hpR : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin)
    (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hT : 2 ≤ T)
    (hbud : rt.budget ≤ S'') (hS : S'' + 2728 ≤ Sd) (hSd : Sd + 768 ≤ S)
    (hlin : ProverAsm.Statement.Keccak.linearStack ≤ S'' + 1328)
    (hd : DrainSpecMachine rt Sd cell sc.off) (hhu : HoleUnmapped m0.dmem)
    (A : At3 none k rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ inp col pad nInputs nLog
        padLen s) {s1 : MachineState}
    (H : HeadEnd k (rspOf m0) (tb + addrOf inTaskDtpoffLabel) perf eff s.data s1) :
    Eventually (step1 Host.exe) (Open3 i k kR rt S σ0 T pool wp cell sc a m0 l σ S'' Sd (env3 (rspOf m0) inp col pad nInputs nLog padLen) fun st ↦
      ∃ σ1 l1, End3 none k rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ inp col nInputs nLog s.data σ1 l1 st)
      ⟨s1.data, Host.addrOf (k + i)⟩ := by
  have hS8 : 8 ≤ S := by omega
  have hF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have hself : InRange (tb + addrOf inTaskDtpoffLabel) 1 (tb + addrOf inTaskDtpoffLabel) := by unfold InRange; simp
  have hfr : ∀ {q}, InRange (rspOf m0) 2888 q → Fragment.InFrag m0 2888 q := fun hq ↦
    h.frame.inFrag_iff.2 (by have := (frame_iff h).1 hq; omega)
  have hitF : ¬ InRange (rspOf m0) 2888 (tb + addrOf inTaskDtpoffLabel) := fun hq ↦ it_notFrag h hS8 (hfr hq)
  obtain ⟨P, K⟩ := head_facts h hS8 hS hlin A H
  generalize he : env3 (rspOf m0) inp col pad nInputs nLog padLen = e at K ⊢
  have hdata : e.data = rspOf m0 + 928#64 := by subst he; rfl
  have hslots : e.slots = 50 := by subst he; rfl
  have hen : e.n = 2 ^ nLog := by subst he; rfl
  have hsize : 8 * (e.slots * e.n) = 8 * (50 * 2 ^ nLog) := by rw [hslots, hen]
  have hcole : e.col = col := by subst he; rfl
  have hinpe : e.inp = inp := by subst he; rfl
  have hnine : e.nInputs = nInputs := by subst he; rfl
  have hshape : e.shape = ⟨nLog, 12⟩ := by subst he; rfl
  have hnb : e.nBlocks = 2 ^ nLog / 512 := by subst he; rfl
  have hColL : ∀ q, InRange e.col (8 * (e.slots * e.n)) q → LooseF σ0 T sc fr m0 q := fun q hq ↦ by
    rw [hsize, hcole] at hq
    exact (A.colB q hq).2
  have hrbx : (reg s1.data .rbx).toNat = e.nBlocks := by rw [H.rbx, A.rbx, hnb]
  have jb : ∀ {q}, JobByte S σ0 T pool wp cell sc m0 l σ s.data q → JobByte S σ0 T pool wp cell sc m0 l σ s1.data q :=
      fun hj ↦
    ⟨H.kept _ hj.mapped, hj.pool, hj.off, hj.stack⟩
  have hhead : ∀ {q}, q ≠ tb + addrOf inTaskDtpoffLabel → (∀ w ∈ wr3, ¬ InRange (rspOf m0 + BitVec.ofNat 64 w.1) w.2 q)
      →
      s1.data.dmem.get? q = s.data.dmem.get? q := fun hq hw ↦ H.off _ hq fun w hx ↦ hw w (List.mem_append_left _ hx)
  have hin1 : decodeInputs e.inp e.nInputs s1.data.dmem = decodeInputs inp nInputs s.data.dmem := by
    rw [hinpe, hnine]
    have hnw := A.inpNoWrap
    unfold NoWrap at hnw
    refine decodeInputs_congr inp (by omega) _ _ fun p hp ↦ H.off p (A.inpB p hp).2.2.1 fun w hw hx ↦
        (A.inpB p hp).2.1 ?_
    exact BarFix.sub hx (headR_frame w hw) (by decide)
  have hitJ := inTask_job h hS8 P
  have hitC : ¬ InRange e.col (8 * (e.slots * e.n)) (tb + addrOf inTaskDtpoffLabel) := fun hx ↦
    (frame_firm h hS8 (.inr hself)).2 (loose_mono P.sub (hColL _ hx))
  have hitW : ∀ {d : DataMem}, d.get? (tb + addrOf inTaskDtpoffLabel) = s1.data.dmem.get?
      (tb + addrOf inTaskDtpoffLabel) →
      WordAt d (tb + addrOf inTaskDtpoffLabel) 1 1 := fun hx ↦ H.task.of_agree fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rwa [BitVec.add_zero]
  have hfrB : ∀ {q}, InRange (rspOf m0) 2888 q → JobByte S σ0 T pool wp cell sc m0 l σ s1.data q := fun hq ↦
      .frame h hS8 P hq
  have hfrC : ∀ {q}, InRange (rspOf m0) 2888 q → ¬ InRange e.col (8 * (e.slots * e.n)) q := fun hq hx ↦
    (frame_firm h hS8 (.inl (hfr hq))).2 (loose_mono P.sub (hColL _ hx))
  have capB : ∀ i < 8, InRange (rspOf m0) 2888 (rspOf m0 + 2192#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [show rspOf m0 + 2192#64 + BitVec.ofNat 64 i = _ from add_ofNat_add _ 2192 i]
    exact inR _ (by omega)
  refine (site_visitsB hok hX hp h hT (tr := runTrampoline)
    (show (runVtableLabel, runTrampoline) ∈ buildJobVtables from by decide) (s := ⟨s1.data,
        Host.addrOf (k + i)⟩) P rfl H.rsp (H.df.trans A.df) (Sd := Sd)
    (by show Sd + 128 + 8 ≤ S; omega) (by omega) (claimNull_ok runCalls_exits) rfl
    (run_jobAt hpR hpL hpLin K hdata hslots hrbx hColL hbud hd (hhu.of_kept P.hole))).mono fun o ⟨O, ho⟩ ↦ ⟨s1.data, O, hrbx, K, ho.mono fun w hw ↦ hw.imp_right
    fun ⟨hw, hs⟩ ↦ ⟨hw, hs.mono fun st ⟨σ1, l1, E⟩ ↦ ?_⟩⟩
  have hline := E.lines fun i hi q hq hx ↦ (word_firm h hi (.inl hq)).2 (loose_mono P.sub (hColL q hx))
  have frw : ∀ {q}, (∀ w ∈ wr3, ¬ InRange (rspOf m0 + BitVec.ofNat 64 w.1) w.2 q) → ¬ FrW (site3At i) (rspOf m0) q :=
      fun hw ⟨x, hx, hin⟩ ↦
    hw x (List.mem_append_right _ hx) hin
  have wrel : ∀ o : Nat, o + 8 ≤ 2888 → (∀ w ∈ headR, o + 8 ≤ w.1 ∨ w.1 + w.2 ≤ o) →
      wordOf s1.data.dmem (rspOf m0 + BitVec.ofNat 64 o) 8 = wordOf s.data.dmem (rspOf m0 + BitVec.ofNat 64 o) 8 :=
          fun o ho hd ↦
    wordOf_congr fun i hi ↦ by
      have hin : InRange (rspOf m0) 2888 (rspOf m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
          by rw [add_ofNat_add]; exact inR _ (by omega)
      refine H.off _ (fun hx ↦ hitF (hx ▸ hin)) fun w hw hx ↦ ?_
      have h1 := hd w hw
      have h2 := headR_frame w hw
      have h3 : 0 < w.2 := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0] at hx
        exact absurd hx (Nat.not_lt_zero _)
      rw [add_ofNat_add, Sym.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by
          omega),
        toNat_add_ofNat _ _ (by omega)] at hx
      omega
  refine ⟨σ1, l1, E.pc, E.rsp, E.df, (E.regs (.r13, .kept) (by simp [site3At, site3])).trans H.r13, ?_, ?_, E.past,
    fun b hb hn ↦ ⟨E.live b hb hn, fun i hi ↦ by rw [hline i hi]; exact hn i hi⟩,
    hitW (E.same _ hitJ hitC fun hx ↦ hitF (frW_frame hok hx)),
    H.cap.of_agree fun i hi ↦ E.same _ (hfrB (capB i hi)) (hfrC (capB i hi)) fun ⟨x, hx, hin⟩ ↦ ?_, fun q hj ↦
        E.mapped q (jb hj),
    fun q hj hc hi hw ↦ (E.same q (jb hj) (by rwa [hsize, hcole]) (frw hw)).trans (hhead hi hw), fun q hq ↦ ?_⟩
  rotate_left 2
  · -- the site's own frame words are below the capacity word
    have hx2 : x.1 + x.2 ≤ 108 := by
      have : ∀ x ∈ site3.frW, x.1 + x.2 ≤ 108 := by decide
      exact this x hx
    rw [show rspOf m0 + 2192#64 + BitVec.ofNat 64 i = _ from add_ofNat_add _ 2192 i,
      Sym.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
          toNat_add_ofNat _ _ (by omega)] at hin
    omega
  rotate_left 1
  · refine (E.regs (.r14, .rel 224) (by simp [site3At, site3])).trans ?_
    show BitVec.ofNat 64 (wordOf s1.data.dmem (rspOf m0 + BitVec.ofNat 64 224) 8) = _
    rw [wrel 224 (by decide) (by decide)]
  · refine (E.regs (.r15, .rel 160) (by simp [site3At, site3])).trans ?_
    show BitVec.ofNat 64 (wordOf s1.data.dmem (rspOf m0 + BitVec.ofNat 64 160) 8) = _
    rw [wrel 160 (by decide) (by decide)]
  · rw [← hcole, ← hsize] at hq
    have hqJ : e.J q := .inl ⟨_, List.mem_singleton_self _, by rw [K.size]; exact hq⟩
    obtain ⟨m, m', hend, hag, hhole, hst'⟩ := E.ends
    rw [hst' q hqJ, run_column K hend hag (hhole q hqJ) hq, hin1, hshape, hcole]

/-- **D3's dispatch**, with the pool ready: from the test of `POOL` or from the instruction after it (the code goes on
at `i`) to S4's
start, or to a stop where the allocator fails. `s1` is the state at the test, `s` the one at S3's end. -/
theorem disp_2009 {i : Nat} (hok : SiteB (site3At i)) (hX : ∀ d, ((site3At i).on (List.set ProverX64V3Clmul.Prove.CpuProveExecution.code 2010 d)).Ok)
    (hp : PlacedBut 2010 ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    {kR kL kLin S'' Sd perf eff : Nat}
    (hpR : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin)
    (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hT : 2 ≤ T)
    (hbud : rt.budget ≤ S'') (hS : S'' + 2728 ≤ Sd) (hSd : Sd + 768 ≤ S)
    (hlin : ProverAsm.Statement.Keccak.linearStack ≤ S'' + 1328)
    (hd : DrainSpecMachine rt Sd cell sc.off) (hhu : HoleUnmapped m0.dmem)
    (A : At3 none k rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ inp col pad nInputs nLog
        padLen s) {s1 : MachineState}
    (H : HeadEnd k (rspOf m0) (tb + addrOf inTaskDtpoffLabel) perf eff s.data s1) :
    Eventually (step1 Host.exe) (fun st ↦ ClaimNull (runCalls kR) st ∨ ∃ σ1 l1, End3 none k rt S σ0 T pool wp cell sc a
        (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ inp col nInputs nLog s.data σ1 l1 st)
      ⟨s1.data, Host.addrOf (k + i)⟩ :=
  (disp_visits hok hX hp hpR hpL hpLin h hT hbud hS hSd hlin hd hhu A H).bind fun _ ⟨_, _, _, _, h⟩ ↦ h.bind fun _ h ↦
    h.elim (fun h ↦ .done _ (.inl h)) fun h ↦ h.2.mono fun _ h ↦ .inr h

/-- **D3 by its call or its dispatch**: to the inline call (2008) or to the opening (`Open3`), and from there as `run_site_at` says; from S3's end to S4's start, or to a stop where the allocator fails, or, with no pool, to the test of
`POOL`. `S''` bytes of stack serve the C
library's calls of a claim, `Sd`
bytes a claim; the hole is unmapped at the start; `kR`, `kL` and `kLin` place the trampoline, its closure `lanes` and
`positions::linear`. -/
theorem run_visits (hp : PlacedBut 2010 ProverX64V3Clmul.Prove.CpuProveExecution.code k) {kR kL kLin S'' Sd : Nat}
    (hpR : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin) (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc
    proveBuildLoc a m0)
    (hbud : rt.budget ≤ S'') (hS : S'' + 2728 ≤ Sd) (hSd : Sd + 768 ≤ S) (hlin : ProverAsm.Statement.Keccak.linearStack
    ≤ S'' + 1328)
    (hd : DrainSpecMachine rt Sd cell sc.off) (L : LoneLib rt (sc.tbs 0)) (hhu : HoleUnmapped m0.dmem)
    (A : At3 cold k rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ inp col pad nInputs nLog
        padLen
    s) :
    Eventually (step1 Host.exe) (fun v ↦
      ((∃ s1, (reg s1 .rbx).toNat = 2 ^ nLog / 512 ∧ InlAt k (rspOf m0) s1 v) ∧
        Eventually (step1 Host.exe) (fun st ↦ ClaimNull (runCalls kR) st ∨ ∃ σ1 l1, End3 cold k rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ inp col nInputs nLog s.data σ1 l1 st) v) ∨
      Open3 1892 k kR rt S σ0 T pool wp cell sc a m0 l σ S'' Sd (env3 (rspOf m0) inp col pad nInputs nLog padLen)
        (fun st ↦ ∃ σ1 l1, End3 cold k rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ inp col nInputs nLog s.data σ1 l1 st) v ∨
      cold ≠ none ∧ Test3 cold k rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel)
        m0 l fr Ex σ S'' Sd (env3 (rspOf m0) inp col pad nInputs nLog padLen) s.data v) s := by
  have hS8 : 8 ≤ S := by omega
  have hF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have hself : InRange (tb + addrOf inTaskDtpoffLabel) 1 (tb + addrOf inTaskDtpoffLabel) := by unfold InRange; simp
  have hfr : ∀ {q}, InRange (rspOf m0) 2888 q → Fragment.InFrag m0 2888 q := fun hq ↦
    h.frame.inFrag_iff.2 (by have := (frame_iff h).1 hq; omega)
  have hitF : ¬ InRange (rspOf m0) 2888 (tb + addrOf inTaskDtpoffLabel) := fun hq ↦ it_notFrag h hS8 (hfr hq)
  refine (at3_head hp h hS8 hS hlin A).bind fun s1 ⟨perf, eff, hTT, H, P, K⟩ ↦ ?_
  generalize he : env3 (rspOf m0) inp col pad nInputs nLog padLen = e at K ⊢
  have hdata : e.data = rspOf m0 + 928#64 := by subst he; rfl
  have hslots : e.slots = 50 := by subst he; rfl
  have hen : e.n = 2 ^ nLog := by subst he; rfl
  have hsize : 8 * (e.slots * e.n) = 8 * (50 * 2 ^ nLog) := by rw [hslots, hen]
  have hcole : e.col = col := by subst he; rfl
  have hinpe : e.inp = inp := by subst he; rfl
  have hnine : e.nInputs = nInputs := by subst he; rfl
  have hshape : e.shape = ⟨nLog, 12⟩ := by subst he; rfl
  have hnb : e.nBlocks = 2 ^ nLog / 512 := by subst he; rfl
  have hpos : 0 < e.nBlocks := by
    rw [hnb]
    exact Nat.div_pos (Nat.pow_le_pow_right (n := 2) (by decide) A.nine : 2 ^ 9 ≤ 2 ^ nLog) (by decide)
  have hColL : ∀ q, InRange e.col (8 * (e.slots * e.n)) q → LooseF σ0 T sc fr m0 q := fun q hq ↦ by
    rw [hsize, hcole] at hq
    exact (A.colB q hq).2
  have hrbx : (reg s1.data .rbx).toNat = e.nBlocks := by rw [H.rbx, A.rbx, hnb]
  have jb : ∀ {q}, JobByte S σ0 T pool wp cell sc m0 l σ s.data q → JobByte S σ0 T pool wp cell sc m0 l σ s1.data q :=
      fun hj ↦
    ⟨H.kept _ hj.mapped, hj.pool, hj.off, hj.stack⟩
  have hhead : ∀ {q}, q ≠ tb + addrOf inTaskDtpoffLabel → (∀ w ∈ wr3, ¬ InRange (rspOf m0 + BitVec.ofNat 64 w.1) w.2 q)
      →
      s1.data.dmem.get? q = s.data.dmem.get? q := fun hq hw ↦ H.off _ hq fun w hx ↦ hw w (List.mem_append_left _ hx)
  have hin1 : decodeInputs e.inp e.nInputs s1.data.dmem = decodeInputs inp nInputs s.data.dmem := by
    rw [hinpe, hnine]
    have hnw := A.inpNoWrap
    unfold NoWrap at hnw
    refine decodeInputs_congr inp (by omega) _ _ fun p hp ↦ H.off p (A.inpB p hp).2.2.1 fun w hw hx ↦
        (A.inpB p hp).2.1 ?_
    exact BarFix.sub hx (headR_frame w hw) (by decide)
  have hitJ := inTask_job h hS8 P
  have hitC : ¬ InRange e.col (8 * (e.slots * e.n)) (tb + addrOf inTaskDtpoffLabel) := fun hx ↦
    (frame_firm h hS8 (.inr hself)).2 (loose_mono P.sub (hColL _ hx))
  have hitW : ∀ {d : DataMem}, d.get? (tb + addrOf inTaskDtpoffLabel) = s1.data.dmem.get?
      (tb + addrOf inTaskDtpoffLabel) →
      WordAt d (tb + addrOf inTaskDtpoffLabel) 1 1 := fun hx ↦ H.task.of_agree fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rwa [BitVec.add_zero]
  have hfrB : ∀ {q}, InRange (rspOf m0) 2888 q → JobByte S σ0 T pool wp cell sc m0 l σ s1.data q := fun hq ↦
      .frame h hS8 P hq
  have hfrC : ∀ {q}, InRange (rspOf m0) 2888 q → ¬ InRange e.col (8 * (e.slots * e.n)) q := fun hq hx ↦
    (frame_firm h hS8 (.inl (hfr hq))).2 (loose_mono P.sub (hColL _ hx))
  have capB : ∀ i < 8, InRange (rspOf m0) 2888 (rspOf m0 + 2192#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [show rspOf m0 + 2192#64 + BitVec.ofNat 64 i = _ from add_ofNat_add _ 2192 i]
    exact inR _ (by omega)
  rcases H.pc with ⟨hpc, -⟩ | ⟨hpc, h2⟩
  · -- the trampoline on the build's own thread
    have h8 : 8 ≤ (rspOf m0).toNat := h.frame.1
    have e1 : (rspOf m0 - 8#64).toNat = (rspOf m0).toNat - 8 := Fragment.sub_toNat (n := 8) h8
    refine (inl_visits (F := rspOf m0) hp hpc H.rsp (fun i hi ↦ (P.inFrag h hS8 (h.frame.inFrag_iff.2 ?_)).2.2)
      (by unfold NoWrap; rw [e1]; omega)).mono fun v ⟨hv, hrun⟩ ↦ .inl ⟨⟨s1.data, by rw [hrbx, hnb], hv⟩, hrun.bind fun s2 I ↦ ?_⟩
    · rw [toNat_add_ofNat _ _ (by rw [e1]; omega), e1]; omega
    have P2 := P.entered h hS8 I.kept I.same
    have j2 : ∀ {q}, JobByte S σ0 T pool wp cell sc m0 l σ s1.data q → s2.data.dmem.get? q = s1.data.dmem.get? q :=
        fun {q} hj ↦
      I.same q fun hx ↦ hj.stack (by
        rw [Sym.inRange_iff (by rw [e1]; omega), e1] at hx
        omega)
    have K2 : RunOk S σ0 T pool wp cell sc m0 l σ S'' Sd e s2.data := K.move fun q hq ↦ j2 (K.byte q hq).1
    have hB := K2.ok.blocksOk K2.inv K2.cellOff
    have R := P2.loneRoom h hSd I.rsp
    have hent : s2 = ⟨s2.data, (forEachJob runTrampoline e.data (addrOf runVtableLabel) e.nBlocks).entry⟩ := by
      rw [show (forEachJob runTrampoline e.data (addrOf runVtableLabel) e.nBlocks).entry = s2.pc from I.pc.symm]
    have hpre : ClaimPre Sd (forEachJob runTrampoline e.data (addrOf runVtableLabel) e.nBlocks) cell (fun _ ↦ True)
        (fun _ ↦ False)
        (fun _ _ ↦ True) ⟨0, e.nBlocks, 0⟩ s2.data := by
      refine ⟨I.rdi.trans hdata.symm, by rw [I.rsi]; rfl, by rw [I.rdx]; exact hrbx,
        (P2.pre h (Sr := Sd) (by omega) I.rsp).1, ?_, fun _ _ hx ↦ hx,
        P2.rt.2.2.1.worker, trivial, trivial, I.df.trans (H.df.trans A.df)⟩
      have := h.2.1
      rw [I.rsp, e1]
      omega
    have C := run_claim (T := 1) (tbs := sc.tbs) (ids := False) (vt := addrOf runVtableLabel) (cell := cell) hpR hpL
        hpLin K2.ok hbud
      (fun p hp ↦ (K2.byte p hp).1.off.2.1) (stop := ClaimNull (runCalls kR)) (fun _ hx ↦ hx)
    have hW : ∀ c q, blocksW (bufsRanges e.bufs) c q → e.J q ∧ InRange e.col (8 * (e.slots * e.n)) q := fun c q hq ↦
        K2.writes hq
    rw [hent]
    refine (C.lone L R (P2.lone_bytes h hSd I.rsp (fun q hq ↦ (K2.byte q hq).1) (fun _ q _ hq ↦ .inl (.inr hq))
        (fun c q _ hq ↦ hW c q hq) hColL)
      (blocks_confined hB) (fun c c' _ _ ha q ⟨g, hg, hq⟩ ↦ ⟨fun ⟨g', hg', hq'⟩ ↦ ?_, hB.apart g q hq⟩)
      (fun c d _ hag hm ↦ RunEnv.inv_of_agree (fun hw ↦ (K2.ok.padOk hw).1) K2.inv (fun q hq ↦ hag q (.inl hq)) hm)
          (hhu.of_kept P2.hole) hpos hpre
        (one_le h) P2.tls
      fun w hw _ q hq ↦ ⟨fun hx ↦ ?_, fun hx ↦ (cell_byte h hw hq).2.1 ?_⟩).mono fun st hst ↦ hst.imp_right fun F ↦ ?_
    · simp only [List.mem_range'_1] at hg hg'
      exact hB.disjoint g g' q (by rcases ha with h | h <;> omega) hq hq'
    · exact (word_firm h hw (.inl hq)).2 (loose_mono P.sub (hColL q (hW _ q hx).2))
    · have h1 := h.rtPre.1.1
      have e2 : (rspOf m0 - 8#64 - BitVec.ofNat 64 Sd).toNat = (rspOf m0).toNat - 8 - Sd :=
          by rw [Fragment.sub_toNat (by omega), e1]
      unfold scratchRet at hx ⊢
      rw [I.rsp, Sym.inRange_iff (by rw [e2]; omega), e2] at hx
      rw [Sym.inRange_iff (by rw [Fragment.sub_toNat h1]; omega), Fragment.sub_toNat h1]
      omega
    obtain ⟨σ1, l1, P3, hlv, hby⟩ := P2.lone h hSd I.rsp (one_le h) F fun q hq ↦ hColL q (hW _ q hq).2
    have jb2 : ∀ {q}, JobByte S σ0 T pool wp cell sc m0 l σ s1.data q → JobByte S σ0 T pool wp cell sc m0 l σ s2.data
        q := fun hj ↦
      ⟨I.kept _ hj.mapped, hj.pool, hj.off, hj.stack⟩
    have keep : ∀ {q}, JobByte S σ0 T pool wp cell sc m0 l σ s1.data q → ¬ InRange e.col (8 * (e.slots * e.n)) q →
        st.data.dmem.get? q = s1.data.dmem.get? q := fun hj hc ↦ ((hby _ (jb2 hj)).2 fun hx ↦ hc (hW _ _ hx).2).trans
            (j2 hj)
    obtain ⟨bs, _, _, ⟨-, hQ⟩, -⟩ := F.run
    refine ⟨σ1, l1, ?_, ?_, F.df, ?_, ?_, ?_, P3, hlv, hitW (keep hitJ hitC),
      H.cap.of_agree fun i hi ↦ keep (hfrB (capB i hi)) (hfrC (capB i hi)), fun q hj ↦ (hby q (jb2 (jb hj))).1,
          fun q hj hc hi hw ↦ ?_,
      fun q hq ↦ ?_⟩
    · exact F.pc.trans I.ret
    · rw [F.rsp, I.rsp]; exact BitVec.sub_add_cancel ..
    · exact (F.regs .r13 rfl).trans ((I.regs .r13 (by simp)).trans H.r13)
    · exact (F.regs .r14 rfl).trans ((I.regs .r14 (by simp)).trans H.r14)
    · exact (F.regs .r15 rfl).trans ((I.regs .r15 (by simp)).trans H.r15)
    · exact (keep (jb hj) (by rwa [hsize, hcole])).trans (hhead hi hw)
    · rw [← hcole, ← hsize] at hq
      have hw : blocksW (bufsRanges e.bufs) ⟨0, e.nBlocks, 0⟩ q := by
        obtain ⟨t, ht, hx⟩ := (bufs_cover (p := q) K2.ok.bufsOk (n := e.nBlocks) fun b hb ↦ by
          obtain rfl := List.mem_singleton.1 hb; exact le_rfl).2 ⟨_, List.mem_singleton_self _, by
              rw [K2.size]; exact hq⟩
        exact ⟨t, List.mem_range'_1.2 ⟨Nat.zero_le _, by
            have := List.mem_range.1 ht; show t < 0 + (e.nBlocks - 0); omega⟩, hx⟩
      refine (hQ q hw).trans ?_
      rw [RunEnv.eff, get?_blocksEff hB.ok]
      refine (ite_eq_left hw).trans ?_
      rw [K.inputs fun q hq ↦ j2 (K.byte q hq).1, hin1, hshape, hcole]
  · -- the dispatch
    cases cold with
    | some n => exact .done _ (.inr (.inr ⟨nofun, hpc, by omega, perf, eff, hTT, H, P, K⟩))
    | none =>
    have hT : 2 ≤ T := by
      have : perf + eff = T := hTT
      omega
    have hx := disp_visits (i := 1892) site3_ok site3_on hp hpR hpL hpLin h hT hbud hS hSd hlin hd hhu A H
    rw [show (⟨s1.data, Host.addrOf (k + 1892)⟩ : MachineState) = s1 from by rw [← hpc], he] at hx
    exact hx.mono fun _ hx ↦ .inr (.inl hx)

/-- **D3**, from S3's end to S4's start, or to a stop where the allocator fails, or, with no pool, to the test of
`POOL`. `S''` bytes of stack serve the C
library's calls of a claim, `Sd`
bytes a claim; the hole is unmapped at the start; `kR`, `kL` and `kLin` place the trampoline, its closure `lanes` and
`positions::linear`. -/
theorem run_site_at (hp : PlacedBut 2010 ProverX64V3Clmul.Prove.CpuProveExecution.code k) {kR kL kLin S'' Sd : Nat}
    (hpR : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin) (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc
    proveBuildLoc a m0)
    (hbud : rt.budget ≤ S'') (hS : S'' + 2728 ≤ Sd) (hSd : Sd + 768 ≤ S) (hlin : ProverAsm.Statement.Keccak.linearStack
    ≤ S'' + 1328)
    (hd : DrainSpecMachine rt Sd cell sc.off) (L : LoneLib rt (sc.tbs 0)) (hhu : HoleUnmapped m0.dmem)
    (A : At3 cold k rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ inp col pad nInputs nLog
        padLen
    s) :
    Eventually (step1 Host.exe) (fun st ↦ ClaimNull (runCalls kR) st ∨ (∃ σ1 l1, End3 cold k rt S σ0 T pool wp cell sc a
        (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ
      inp col nInputs nLog s.data σ1 l1 st) ∨ cold ≠ none ∧ Test3 cold k rt S σ0 T pool wp cell sc a
          (tb + addrOf inTaskDtpoffLabel)
        m0 l fr Ex σ S'' Sd (env3 (rspOf m0) inp col pad nInputs nLog padLen) s.data st) s :=
  (run_visits hp hpR hpL hpLin h hbud hS hSd hlin hd L hhu A).bind fun _ hv ↦ by
    rcases hv with ⟨-, h⟩ | ⟨_, _, _, _, h⟩ | h
    · exact h.mono fun _ h ↦ h.imp_right .inl
    · exact h.bind fun _ h ↦ h.elim (fun h ↦ .done _ (.inl h)) fun h ↦ h.2.mono fun _ h ↦ .inr (.inl h)
    · exact .done _ (.inr (.inr h))

/-- **D3 with the pool ready**, from S3's end to S4's start, or to a stop where a `calloc` of a claim failed (`runCalls`). -/
theorem run_siteB (hp : PlacedBut 2010 ProverX64V3Clmul.Prove.CpuProveExecution.code k) {kR kL kLin S'' Sd : Nat}
    (hpR : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc
    proveBuildLoc a m0)
    (hbud : rt.budget ≤ S'') (hS : S'' + 2728 ≤ Sd) (hSd : Sd + 768 ≤ S) (hlin : ProverAsm.Statement.Keccak.linearStack
    ≤ S'' + 1328)
    (hd : DrainSpecMachine rt Sd cell sc.off) (L : LoneLib rt (sc.tbs 0)) (hhu : HoleUnmapped m0.dmem)
    (A : At3 none k rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ inp col pad nInputs nLog
        padLen
    s) :
    Eventually (step1 Host.exe) (fun st ↦ ClaimNull (runCalls kR) st ∨ ∃ σ1 l1, End3 none k rt S σ0 T pool wp cell sc a
        (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ
      inp col nInputs nLog s.data σ1 l1 st) s :=
  (run_site_at hp hpR hpL hpLin h hbud hS hSd hlin hd L hhu A).mono fun _ hx ↦
    hx.imp_right fun hx ↦ hx.resolve_right fun hx ↦ hx.1 rfl

/-- `run_siteB` where the function is placed. -/
theorem run_site (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) {kR kL kLin S'' Sd : Nat}
    (hpR : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc
    proveBuildLoc a m0)
    (hbud : rt.budget ≤ S'') (hS : S'' + 2728 ≤ Sd) (hSd : Sd + 768 ≤ S) (hlin : ProverAsm.Statement.Keccak.linearStack
    ≤ S'' + 1328)
    (hd : DrainSpecMachine rt Sd cell sc.off) (L : LoneLib rt (sc.tbs 0)) (hhu : HoleUnmapped m0.dmem)
    (A : At3 none k rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ inp col pad nInputs nLog
        padLen
    s) :
    Eventually (step1 Host.exe) (fun st ↦ ClaimNull (runCalls kR) st ∨ ∃ σ1 l1, End3 none k rt S σ0 T pool wp cell sc a
        (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ
      inp col nInputs nLog s.data σ1 l1 st) s :=
  run_siteB hp.but hpR hpL hpLin h hbud hS hSd hlin hd L hhu A

end

#guard_axioms at3_head
#guard_axioms run_visits
#guard_axioms run_site

end ProverAsm.Layout.X64.Build.D3
