import ProverAsm.Layout.X64.Build.S4.Start
import ProverAsm.Model.KeccakGkr.Stage.Adapter
import ProverX64V3Clmul.Runtime.SetupStopIn
import ProverAsm.Heavy

/-!
# C9.04: the committed column is written when the build goes on
-/

namespace Deployment.C9.Target

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.DispKit (Runs)
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.Disp
open ProverAsm.Layout.X64.Build.S3 (c1856 split_win split_size)
open ProverAsm.Model.Witness.Columns (Win qkeccakSlots_eq)
open ProverAsm.Layout.X64.Build.Back (src_byte srcL)
open ProverAsm.Model.KeccakGkr.Witness (writeCommitted)

/-- **The dispatch of the `run` job**, from the store that opens it (`opened`, directive 1921) to the end of the site's wait (`joined`, 1951), which the run reaches from there.

- At `opened` the pool holds the job: the closure at RSP+928, the vtable of `run`'s closure, whose call entry is `run`'s trampoline, and a task for each block.
- At `joined` the generation is one higher, and the wait is over.
- `m` is the view of `drain`'s call (`QuietOpen`): RDI is the pool, and it returns to 1934, the directive after the code's direct call of `drain`. In it the closure's environment `env` holds the steps' lanes, the column `b` and the shape (`env.Inv`).
- `DrainEnd`, from `m` to the memory at `joined`: some list of claims tiles the tasks, and the memory is that of their effects, in the list's order, outside what the pool and the runtime write. -/
private def WriterJoin [Host] (k : Nat) (rt : Runtime) (S T : Nat) (pool wp : BitVec 64) (sc : Scratches)
    (sh : ProverAsm.Model.KeccakGkr.Witness.Shape) (a : BuildArgs) (b : BitVec 64) (opened joined : MachineState) : Prop :=
  let f := rspOf opened.data
  let job := forEachJob runTrampoline (f + 928#64) (addrOf runVtableLabel) sh.nBlocks
  opened.pc = Host.addrOf (k + 1921) ∧ reg opened.data .rbp = pool ∧ JobAt pool job opened.data.dmem ∧
  joined.pc = Host.addrOf (k + 1951) ∧ rspOf joined.data = f ∧ Runs Host.exe opened joined ∧
  WordAt joined.data.dmem pool 8 ((wordOf opened.data.dmem pool 8 + 1) % 2 ^ 64) ∧ (∃ j, Waited pool j joined.data.dmem) ∧
  ProverX64V3Clmul.Prove.CpuProveExecution.code[1933]? = some (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label drainLabel) .after_current_instruction))))) ∧
  ∃ (env : ProverAsm.Witness.X64.Tramp.Run.RunEnv) (m : MachineData) (σ σ' : RtState) (lines lines' : Nat → BitVec 64 × Nat),
    env.data = f + 928#64 ∧ env.shape = sh ∧ env.col = b ∧ env.n = sh.n ∧ env.slots = sh.slots ∧
    env.nInputs = a.blocks.size ∧ env.inp = a.blocksBuf ∧ env.nBlocks = sh.nBlocks ∧ env.Inv m.dmem ∧
    reg m .rdi = pool ∧ rspOf m = f - 8#64 ∧ retOf m = Host.addrOf (k + 1934) ∧
    DrainEnd S T job 0 env.eff (LateFree σ wp T sc.tbs) rt σ sc.tbs sc.off lines m { m with dmem := joined.data.dmem } σ' lines'

/-- **C9.04: the committed column is written when the build goes on.** For every number of threads `T`. From the end of S3 (1856), the run goes to the end of D3 (2009), or to a failed allocation in a claim (`FailStop`). There every word of the
committed column `b` is the model's `write_committed` of the steps' lanes, the padding blocks' words among them, and every other byte of the committed stack is as at 1856.

On the way the run passes one of two places:
- the inline call of the trampoline (2008), as worker `0`, for all blocks: the site with one thread;
- the opening of the dispatch and then the end of its wait (`WriterJoin`): the site with the pool. The build reads the column only after this wait.

The start is S3's end, with its facts (`S3.PD`): C9.01 has the carve of the column at 1038. Between 1038 and 1856, by `D2.d2_run` the build fills the words after the last window, and by `S3.s3_run` it writes its frame (and `IN_TASK`), the table of the
windows and the padding lanes. No landed theorem says that the column's bytes keep their values there, and nothing here needs it: `run` writes them all.
`Sd` is the stack of a claim. The premises on the code and on the library are those of `D3.run_site`.
`writer_two` shows that the premises hold together with two threads; that they also hold where the code dispatches (513 blocks or more) is shown by a recorded run of a recursive proof, not in Lean.

**Open: the pooled case is shown by the real run only.** It is not stated here which worker runs which claim, nor that two workers run claims: the effect does not depend on a claim's worker. -/
def CommittedWriterReturn [Host] : Prop :=
  ∀ (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp cell tb : BitVec 64) (sc : Scratches) (a : BuildArgs)
    (m0 : MachineData) (g : Nat → BitVec 64) (st : MachineState) (kR kL kLin S'' Sd : Nat),
    Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k → BuildPre rt S σ T pool wp cell tb sc proveBuildLoc a m0 →
    Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR → Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL →
    Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin → rt.budget ≤ S'' → S'' + 2728 ≤ Sd → Sd + 768 ≤ S →
    ProverAsm.Statement.Keccak.linearStack ≤ S'' + 1328 →
    DrainSpecMachine rt Sd cell sc.off → LoneLib rt (sc.tbs 0) →
    AtT k m0 c1856 (S3.PD none rt S σ T pool wp cell sc a k tb m0) g st →
    let sh := ProverAsm.Model.KeccakGkr.Stage.toGkrShape (ProverAsm.Model.Orch.shape a.blocks.size)
    let n := sh.slots * sh.n
    let b := BitVec.ofNat 64 (wordOf st.data.dmem (rspOf st.data + 1680#64) 8)
    let finish := fun e : MachineState ↦ FailStop e ∨ e.pc = Host.addrOf (k + 2009) ∧
      (∀ i < n, WordAt e.data.dmem (b + BitVec.ofNat 64 (8 * i)) 8 ((writeCommitted sh a.blocks (fun _ ↦ 0) 0 (fun _ ↦ 0)) i).toNat) ∧
      (∀ q, InRange (g 95) (8 * (g 94).toNat) q → ¬ InRange b (8 * n) q → e.data.dmem.get? q = st.data.dmem.get? q)
    (∃ off, b = g 95 + BitVec.ofNat 64 (8 * off) ∧ off + n ≤ (g 94).toNat) ∧
    Eventually (step1 Host.exe) (fun site ↦
      (site.pc = Host.addrOf (k + 2008) ∧ reg site.data .rdi = rspOf site.data + 928#64 ∧
        reg site.data .rsi = 0#64 ∧ (reg site.data .rdx).toNat = sh.nBlocks ∧
        Eventually (step1 Host.exe) finish site) ∨
      (site.pc = Host.addrOf (k + 1921) ∧
        Eventually (step1 Host.exe) (fun joined ↦ FailStop joined ∨
          WriterJoin k rt Sd T pool wp sc sh a b site joined ∧
          Eventually (step1 Host.exe) finish joined) site)) st

private theorem call1933 :
    ProverX64V3Clmul.Prove.CpuProveExecution.code[1933]? = some (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label drainLabel) .after_current_instruction))))) := by decide +kernel

private theorem shape_at {n L : Nat} (h : ProverAsm.Model.Witness.Columns.nStepsLog n = L) :
    ProverAsm.Model.KeccakGkr.Stage.toGkrShape (ProverAsm.Model.Orch.shape n) = ⟨L, 12⟩ := by
  rw [← h, ProverAsm.Model.Witness.Columns.nStepsLog_eq]
  rfl

/-- A word of the column, from its bytes. -/
private theorem word_at {sh : ProverAsm.Model.KeccakGkr.Witness.Shape} {col : BitVec 64} {blocks : Array LeanVM.Semantics.KeccakState} {N i : Nat} {d : DataMem}
    (hfit : 8 * N ≤ 2 ^ 64) (hi : i < N) (hc : ∀ q, InRange col (8 * N) q → d.get? q = some (runVal sh col blocks q)) :
    WordAt d (col + BitVec.ofNat 64 (8 * i)) 8 ((writeCommitted sh blocks (fun _ ↦ 0) 0 (fun _ ↦ 0)) i).toNat := by
  refine ProverAsm.Runtime.wordAt_of_digits (UInt64.toNat_lt _) fun j hj ↦ ?_
  have hoff := toNat_add_ofNat_sub col (x := 8 * i + j) (by omega)
  have hin : InRange col (8 * N) (col + BitVec.ofNat 64 (8 * i + j)) := by
    unfold InRange; rw [hoff]; omega
  rw [add_ofNat_add, hc _ hin, runVal, wordByte, hoff, show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega, ProverAsm.Runtime.byteOf]
  rfl

theorem CommittedWriterReturn_holds [Host] : CommittedWriterReturn := by
  intro k rt S σ0 T pool wp cell tb sc a m0 g st kR kL kLin S'' Sd hp h hpR hpL hpLin hbud hS hSd hlin hd Lo hA
  obtain ⟨h, hL⟩ := h.held
  have hS8 : 8 ≤ S := by omega
  obtain ⟨L, σ, hR, hV, h3⟩ := S3.at3_of h hL hS8 hA
  have hsh := shape_at hR.log
  rw [hsh]
  intro sh n b finish
  have hF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have hn : n = 50 * 2 ^ L := by
    show 25 * (24 / 12) * 2 ^ L = _
    rfl
  have hb : b = g 204 := by
    show BitVec.ofNat 64 (wordOf st.data.dmem (rspOf st.data + 1680#64) 8) = _
    rw [h3.rsp, h3.colW.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨hB, B, wins, w1, w2, w3, w4, σ, ba, P, hbm, rfl, -⟩ := hV
  have hw3 : 50 * 2 ^ L ≤ (wins.getD 5 Win.empty).len := by
    rw [← hR.steps, ← show LeanVM.Protocol.Verifier.qkeccakSlots = 50 from qkeccakSlots_eq]; exact w3
  have hwin := (split_win w1 5).2
  rw [show (ProverAsm.Layout.X64.Build.bufs0 (g 94).toNat (ProverAsm.Layout.X64.Build.stepsOf a)).q.size = (g 94).toNat from Array.size_replicate ..] at hwin
  have hL0 := Nat.two_pow_pos L
  have hqm : (g 95, 8 * (g 94).toNat) ∈ blocksE g ba B := by
    have hsz : B.q.size = (g 94).toNat := split_size w1
    unfold blocksE BufAddrs.blocks
    rw [← hbm.q, ← hsz]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ List.mem_cons_self))))
  have h94 : 0 < 8 * (g 94).toNat := by omega
  have hqf := hbm.fresh _ hqm h94
  refine ⟨⟨_, hb.trans w4, by omega⟩, ?_⟩
  -- the steps' lanes
  have hinp : decodeInputs a.blocksBuf a.blocks.size st.data.dmem = a.blocks := by
    have hA2 := h.args.2.2.1.2.2.2 hL
    refine S4.decode_blocks hA2.2 fun i hi ↦ ?_
    have hin : InRange a.blocksBuf (200 * a.blocks.size) (a.blocksBuf + BitVec.ofNat 64 i) := inR _ hi
    obtain ⟨⟨cap, c1, c2, c3, c4, -⟩, -⟩ := hA2
    have hcap := h.args.2.2.2.1 hL
    have e : cap = a.blocksCap := (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt c1).2.symm.trans
      (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt hcap).2
    have hlt : (a.blocksBuf + BitVec.ofNat 64 i - a.blocksBuf).toNat < 200 * a.blocks.size := hin
    have h0 : a.blocksCap ≠ 0 := by omega
    have ht : (a.blocksBuf, 200 * a.blocksCap) ∈ a.taken := by simp [BuildArgs.taken, h0]
    have hin' : InRange a.blocksBuf (200 * a.blocksCap) (a.blocksBuf + BitVec.ofNat 64 i) := by
      show (_ - a.blocksBuf).toNat < _; omega
    have hm := (h.rtPre.2.2.1.2.2 _ (taken_live h ht)).1 i (by show i < 200 * a.blocksCap; omega)
    exact (src_byte h hS8 P (r := (a.blocksBuf, 200 * a.blocksCap))
      (by simp only [srcL, List.mem_append]; exact .inl (.inl (.inr ht))) hin' hm
      fun ⟨_, hx, _⟩ ↦ absurd hx List.not_mem_nil).same
  have hfin : ∀ {σ1 l1 e}, D3.End3 none k rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 sc.lines [] (fun _ ↦ False) σ
      a.blocksBuf (g 204) a.blocks.size L st.data σ1 l1 e → finish e := fun {σ1 l1 e} E ↦ by
    refine .inr ⟨E.pc, fun i hi ↦ ?_, fun q hq hc ↦ ?_⟩
    · rw [hb]
      have hcn := h3.colNoWrap
      unfold NoWrap at hcn
      exact word_at (N := 50 * 2 ^ L) (by omega) (hn ▸ hi) fun q hq ↦ (E.column q hq).trans (by rw [hinp])
    · rw [hb, hn] at hc
      have ho := (hbm.byte hqm hq).2.1
      obtain ⟨n1, n2⟩ := S4.loose_nf h hS8 (loose_own (sc := sc) (T := T) (a := a) ho)
      refine E.same q (JobByte.fresh h P hqf.1 (fun i hi ↦ fresh_ne h hqf h94 hi) hq (looseF_own ho)) hc
        (fun he ↦ n2 (by rw [he]; simp [InRange])) fun w hw hin ↦ n1 ?_
      have hle : w.1 + w.2 ≤ 2888 := (by decide : ∀ w ∈ D3.wr3, w.1 + w.2 ≤ 2888) w hw
      obtain ⟨j, hj, rfl⟩ := inRange_eq hin
      rw [add_ofNat_add]
      exact inR _ (by omega)
  refine (D3.run_visits hp hpR hpL hpLin h hbud hS hSd hlin hd Lo h.hole h3).mono fun v hv ↦ ?_
  rcases hv with ⟨⟨s1, hx, I⟩, hr⟩ | ⟨s1, O, hbx, K, hr⟩ | hv
  · exact .inl ⟨I.pc, by rw [I.rdi, I.rsp], I.rsi, by rw [I.rdx, hx]; rfl,
      hr.mono fun _ h ↦ h.elim (fun h ↦ .inl (ProverAsm.Witness.X64.Tramp.Run.runCalls_fail h)) fun ⟨_, _, h⟩ ↦ hfin h⟩
  · refine .inr ⟨O.pub.pc, (ProverX64V3Clmul.DispKit.eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) hr).mono fun w ⟨hw, hruns⟩ ↦ ?_⟩
    rcases hw with hw | ⟨⟨m, W, hgen⟩, hr⟩
    · exact .inl (ProverAsm.Witness.X64.Tramp.Run.runCalls_fail hw)
    refine .inr ⟨?_, hr.mono fun _ ⟨_, _, h⟩ ↦ hfin h⟩
    have hrsp : rspOf v.data = rspOf m0 := O.pub.rsp
    obtain ⟨σ1, l1, E⟩ := W.ends
    have hjob : JobAt pool (forEachJob runTrampoline (rspOf m0 + 928#64) (addrOf runVtableLabel) (2 ^ L / 512)) v.data.dmem := by
      have he := vt_entry h (v := (runVtableLabel, runTrampoline)) (by decide)
      refine ⟨fun h0 ↦ ?_, O.pub.data, O.pub.vtable, by
        have ht := O.pub.tasks
        rw [show (site3At 1892).tkVal s1 (rspOf m0) = reg s1 .rbx from rfl, hbx] at ht
        exact ht, ⟨he.1.of_agree fun i hi ↦ ?_, he.2⟩⟩
      · have := congrArg BitVec.toNat (show rspOf m0 + 928#64 = 0#64 from h0)
        rw [BitVec.toNat_add] at this
        simp only [BitVec.toNat_ofNat] at this
        omega
      · exact (O.fixed _ (.inr (.inr (.inl (inR _ hi))))).trans (congrArg (fun d : DataMem ↦ d.get? _) (entryM_dmem m0))
    refine ⟨O.pub.pc, O.pub.pR, by rw [hrsp]; exact hjob, W.pc, W.rsp.trans hrsp.symm, hruns, hgen, W.waited, call1933,
      D3.env3 (rspOf m0) a.blocksBuf (g 204) (g 209) a.blocks.size L (g 208).toNat, m, σ, σ1, sc.lines, l1,
      by rw [hrsp]; rfl, rfl, hb.symm, rfl, show 50 = 25 * (24 / 12) from rfl, rfl, rfl, rfl, (K.move (d := m) W.jview).inv, W.rdim, by rw [hrsp]; exact W.rspm, W.ret, ?_⟩
    rw [hrsp]
    exact E.val
  · exact absurd rfl hv.1

#guard_axioms CommittedWriterReturn_holds

end Deployment.C9.Target
