module

public import ProverX64V3Clmul.Shim.CpuForm.Kit
public meta import ProverX64V3Clmul.Shim.CpuProveCuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProve
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# `cpu::prove` on the one form: the entry's walk

`entry_step`: a rate outside `1..=4` returns `InvalidRate` with nothing changed (`Done`); else the call of
`execute_with` (`Form.ExecuteWithSpec`), its precondition from the function's (`exec_pre`), to the cut `afterExec` with
the state it leaves (`exec_post`) and the run's facts (`RunP`, `runP_of`) at the slot.
-/

namespace ProverX64V3Clmul.Shim.CpuForm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch ProverAsm.Contract.Prove
open LeanVM.Protocol.Verifier LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open LeanVM.Extraction LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Contract.Prove.Form (EnvVocab Leaves Source Freed RunShape)
open ProverAsm.Statement.Commit.X64 (InRegions RegionsApart)
open ProverX64V3Clmul.Prove.CpuProve (code)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub)
open ProverX64V3Clmul.Shim.CpuProve (afterExec base objs frameRs W0 g0 g0_reg base_toNat
  scratchRet_frame scratchRet_of_frame apart_frame entry_regions scratchRet_callee region0 region1 base0 word_toNat
  wordOf_at proveBytes_rate rate_spec)
open ProverX64V3Clmul.Shim.ExecuteWith (statics_byte)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt TableMem)
open ProverX64V3Clmul.Execute.ExecOnce (RegionIn)

set_option Elab.async false

@[expose] public section

variable {Trace Block : Type}

sym_walk wEntry := run code (jumpTable code) CpuProve.cuts CpuProve.entry.i CpuProve.entry.S

/-- **The run's facts**, `execute_with`'s result at the frame's region offset `off`: the rate in `1..=4`; the state
(`Now`) with the run's and the lanes' blocks handed out; `TOPOLOGY` initialized; a run that the model allows on the
pool's threads; the lanes' `Vec` the ghosts `20` to `22` (capacity, buffer, length), its lanes the run's; the run or
its error at `off`. -/
def RunP [Kraken.Labels] (V : EnvVocab) (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat) (E : V.Env)
    (dt : Option GPowHdr) (σ0 : RtState) (m0 : MachineData) (x : Input) (program : ProverAsm.Model.Shim.Program)
    (off : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  let a := base m0 + BitVec.ofNat 64 off
  1 ≤ (reg m0 .r9).toNat ∧ (reg m0 .r9).toNat ≤ 4 ∧
  ∃ σ1 E1 dt1 ebl kbl, Now V rt S E dt σ0 m0 σ1 E1 dt1 (ebl ++ kbl) d ∧ TopologyAt (V.threads E1) d.dmem ∧
    ∃ run : Except (EntryTypes Trace Block).ExecError (Execution (EntryTypes Trace Block)) × Blocks,
      ExecRel (V.threads E1) (planOf program) program.decoded.witness (x.input.word0, x.input.word1) run ∧
      (g 22).toNat ≤ (g 20).toNat ∧ 200 * (g 20).toNat < 2 ^ 63 ∧ XR.lanesAt d.dmem (g 21) (g 22).toNat run.2 ∧
      kbl = vecBlock 200 (g 20).toNat (g 21).toNat ∧
      match run.1 with
      | .ok e => fieldOf d.dmem a 0 ≠ 2 ^ 64 - 1 ∧ XR.execAt d.dmem a e ebl ∧ RunShape XR program e
      | .error e => fieldOf d.dmem a 0 = 2 ^ 64 - 1 ∧
        ResultAt (fun e : (EntryTypes Trace Block).ExecError ↦ e.pc)
          (fun e : (EntryTypes Trace Block).ExecError ↦ e.fault) (fun k ↦ fieldOf d.dmem a (k + 1))
          d.dmem (.error (.execution e)) ebl

/-- The function's return, its contract's. -/
def Done [Kraken.Labels] (V : EnvVocab) (C : Callees (EntryTypes Trace Block)) (rt : Runtime) (S : Nat) (σ0 : RtState)
    (E : V.Env) (dt : Option GPowHdr) (m0 : MachineData) (x : Input) (program : ProverAsm.Model.Shim.Program)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    Form.CpuProvePost V C rt S σ0 E dt x program (reg m0 .r9).toNat m0 st.data

section
variable [Host] {V : EnvVocab} {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {E : V.Env} {dt : Option GPowHdr}
  {m0 d : MachineData} {PW : ProverAsm.Model.Execute.Plan → Prop} {PR : ProgramRepr}
  {C : Callees (EntryTypes Trace Block)} {XR : ExecRepr Trace Block} {x : Input}
  {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}

/-- **`execute_with`'s precondition at the function's call of it**: nothing but the frame written since the entry. -/
theorem exec_pre (H : In V PR rt S σ0 E dt x PW program bl m0) (hS : Sc + CpuProve.frameSize ≤ S)
    (N : Now V rt S E dt σ0 m0 σ0 E dt [] d) (hrsp : rspOf d = base m0)
    (hkeep : ∀ a, ¬scratchRet m0 S a → d.dmem.get? a = m0.dmem.get? a)
    (hrdi : reg d .rdi = base m0 + BitVec.ofNat 64 384) (hrsi : reg d .rsi = reg m0 .rsi)
    (hrdx : reg d .rdx = reg m0 .rdx) (hrcx : reg d .rcx = reg m0 .rcx) (hr8 : reg d .r8 = reg m0 .r8)
    (hr9 : reg d .r9 = base m0 + BitVec.ofNat 64 8) (hv0 : fieldOf d.dmem (base m0 + BitVec.ofNat 64 8) 0 = 0)
    (hv2 : fieldOf d.dmem (base m0 + BitVec.ofNat 64 8) 2 = 0) :
    Form.ExecuteWithPre V PR rt Sc σ0 E dt x PW program bl d := by
  have hS1 : CpuProve.frameSize ≤ S := by omega
  have hfs : CpuProve.frameSize = 1024 := rfl
  obtain ⟨⟨hS0, hS0', -⟩, -⟩ := id H.rt
  have hbt := base_toNat (m0 := m0) (by omega)
  have hk : Kept m0.dmem d.dmem := N.leaves.post.1.2
  have hsi : (reg m0 .rsi, 216) ∈ objs m0 := List.mem_cons_of_mem _ List.mem_cons_self
  have h8m : (reg m0 .r8, 48) ∈ objs m0 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hsame : ∀ q, V.Reads E m0.dmem q → d.dmem.get? q = m0.dmem.get? q :=
    fun q hq ↦ hkeep q (H.off.1 q (.inl hq)).2.1
  have hwr : ∀ p, V.Writes E d.dmem p ↔ V.Writes E m0.dmem p := H.laws.writes_congr hsame
  have hby : ∀ p, V.Bytes E d.dmem p ↔ V.Bytes E m0.dmem p := H.laws.bytes_congr hsame
  have hcall : ∀ p, scratchRet d Sc p → scratchRet m0 S p := fun _ hp ↦ scratchRet_callee H.rt hS hrsp hp
  have hslot : ∀ p, InRange (base m0 + BitVec.ofNat 64 384) 296 p → scratchRet m0 S p :=
    fun _ h ↦ scratchRet_of_frame H.rt hS1 (o := 384) (n := 296) (by decide) h
  have hvec : ∀ p, InRange (base m0 + BitVec.ofNat 64 8) 24 p → scratchRet m0 S p :=
    fun _ h ↦ scratchRet_of_frame H.rt hS1 (o := 8) (n := 24) (by decide) h
  -- the callee's written objects are the frame's, the others the caller's
  have h2 : ∀ p, InRegions [(reg d .rdi, 296), (reg d .r9, 24)] p → scratchRet m0 S p := fun p ⟨r, hr, hp⟩ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [hrdi] at hp
      exact hslot p hp
    · rw [hr9] at hp
      exact hvec p hp
  have h4 : ∀ p, InRegions [(reg d .rdi, 296), (reg d .rsi, 216), (reg d .r8, 48), (reg d .r9, 24)] p →
      scratchRet m0 S p ∨ InRegions (objs m0) p := fun p ⟨r, hr, hp⟩ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · rw [hrdi] at hp
      exact .inl (hslot p hp)
    · rw [hrsi] at hp
      exact .inr ⟨_, hsi, hp⟩
    · rw [hr8] at hp
      exact .inr ⟨_, h8m, hp⟩
    · rw [hr9] at hp
      exact .inl (hvec p hp)
  have hoffO : ∀ q ∈ objs m0, ∀ i < q.2, ¬scratchRet m0 S (q.1 + BitVec.ofNat 64 i) :=
    fun q hq i hi ↦ ((H.objsOk q hq).2.2 i hi).2
  -- a range of the frame and a caller's object
  have hsp : ∀ {o n : Nat}, 0 < n → o + n ≤ CpuProve.frameSize + 8 → ∀ q ∈ objs m0, 0 < q.2 →
      Apart (base m0 + BitVec.ofNat 64 o) n q.1 q.2 := fun {o n} hn hon q hq h0 ↦ by
    have h := apart_frame H.rt hS1 h0 (hoffO q hq)
    unfold Apart at h ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  obtain ⟨hprog, hnd, hlive, hoffs, -, -, ⟨wbl, hwit, hwl, -, hwoff⟩, hlen, hpub⟩ := H.prog
  have off2 : ∀ {L : List HeapBlock}, (∀ b ∈ L, ∀ i < b.2, ¬scratchRet m0 S (b.1 + BitVec.ofNat 64 i)) →
      RegionsApart L [(reg d .rdi, 296), (reg d .r9, 24)] := fun hL p ⟨b, hb, hp⟩ hq ↦ by
    obtain ⟨i, hi, rfl⟩ := InRange.offset hp
    exact hL b hb i hi (h2 _ hq)
  have h16 : (rspOf d).toNat % 16 = 8 := by
    have h8 := H.reads.frame.1
    rw [hrsp, hbt]
    omega
  have hro : ∀ p, InRegions proveRo p → d.dmem.get? p = m0.dmem.get? p :=
    fun p hp ↦ hsame p (H.laws.ro_reads hp)
  have hobj : CallerObjs σ0 d Sc [(reg d .rdi, 296), (reg d .rsi, 216), (reg d .r8, 48), (reg d .r9, 24)] :=
    fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · rw [hrdi]
        exact frame_obj H hS N hrsp (o := 384) (n := 296) (by decide) (by decide) (by decide)
      · rw [hrsi]
        exact caller_obj H hS N hrsp hsi
      · rw [hr8]
        exact caller_obj H hS N hrsp h8m
      · rw [hr9]
        exact frame_obj H hS N hrsp (o := 8) (n := 24) (by decide) (by decide) (by decide)
  have hstk : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := rsp_sub hS0
  have hsc : (rspOf d - BitVec.ofNat 64 Sc).toNat = (rspOf m0).toNat - CpuProve.frameSize - Sc := by
    rw [hrsp, rsp_sub (by omega), hbt]
  have hin : ∀ {o n : Nat}, 0 < n → o + n ≤ CpuProve.frameSize + 8 → RegionIn (base m0 + BitVec.ofNat 64 o, n)
      (TranscriptTier.stackRegion m0 S) := fun hn hon ↦ by
    unfold RegionIn TranscriptTier.stackRegion
    simp only
    rw [hstk, toNat_add_ofNat _ _ (by omega), hbt]
    omega
  have hst : ∀ p, InRegions ProverX64V3Clmul.Execute.ExecOnce.staticRegions p → ¬scratchRet m0 S p := fun p hp ↦
    (statics_byte H.reads.statics hp).2.2.1 (by
      unfold NoWrap TranscriptTier.stackRegion
      simp only
      rw [hstk]
      omega)
  refine ⟨rtpre_callee H hS N hrsp, N.df, ⟨?_, hnd, hlive,
    fun b hb i hi ↦ ⟨fun h ↦ (hoffs b hb i hi).1 (hcall _ h), (hoffs b hb i hi).2⟩,
    off2 fun b hb i hi ↦ (hoffs b hb i hi).1, ?_, ⟨wbl, fun d' hd' ↦ ?_, hwl,
      off2 fun b hb i hi ↦ (hwoff b hb i hi).1, fun b hb i hi ↦ ⟨fun h ↦ (hwoff b hb i hi).1 (hcall _ h),
        fun h ↦ (hwoff b hb i hi).2.1 ((hwr _).mp h), (hwoff b hb i hi).2.2⟩⟩,
    by rw [hrcx]; exact hlen, fun j hj ↦ ?_⟩, by rw [hr9]; exact hv0, by rw [hr9]; exact hv2, hobj,
    ⟨fun r hr ↦ (hobj r hr).2.1, ?_⟩, fun l hl i hi h ↦ ?_, fun l hl i hi h ↦ ?_,
    { frame := ProveFrame.callee (n := CpuProve.frameSize) H.reads.frame hS0 hS hrsp h16 hro
      image := H.imageKeeps H.reads.image (fun _ _ _ h ↦ h) hcall hk hro
      frameOff := fun p hp ↦ ⟨fun h ↦ (H.reads.frameOff p hp).1 ((hwr p).mp h), (H.reads.frameOff p hp).2⟩
      plan := H.reads.plan
      statics := H.reads.statics.frame hk (fun p hp ↦ hkeep p (hst p hp)) (fun _ h ↦ .inl h) (fun _ h ↦ .inl h) ?_
        fun q hq ↦ ?_
      staticsOff := fun p hp ↦ ⟨fun h ↦ (H.reads.staticsOff p hp).1 ((hwr p).mp h), (H.reads.staticsOff p hp).2⟩
      stack := fun b hb ↦ ?_
      table := ProverX64V3Clmul.Hints.DlogTableAt.of_agree H.reads.table hk
        fun p hp ↦ hkeep p (H.reads.tableOff p hp).1
      tableOff := fun p hp ↦ ⟨fun h ↦ (H.reads.tableOff p hp).1 (hcall _ h),
        fun h ↦ (h4 p h).elim (H.reads.tableOff p hp).1 (H.reads.tableOff p hp).2.1,
        fun h ↦ (H.reads.tableOff p hp).2.2 ((hby p).mp h)⟩ },
    H.laws.state_keep H.state hsame hk N.leaves.hole,
    ⟨fun p hp ↦ ?_, fun p hp ↦ H.off.2 p ((hwr p).mp hp)⟩⟩
  · rw [hrsi]
    exact ProgramRepr.programAt_copy hprog (fun i hi ↦ hkeep _ (hoffO _ hsi i hi))
      fun b hb i hi ↦ hkeep _ (hoffs b hb i hi).1
  · rw [hrdx]
    exact hwit _ fun b hb i hi ↦ hkeep _ (hwoff b hb i hi).1
  · rw [hrdx]
    exact hwit d' fun b hb i hi ↦ (hd' b hb i hi).trans (hkeep _ (hwoff b hb i hi).1)
  · rw [hr8, ← hpub j hj]
    unfold fieldOf
    exact wordOf_congr fun t ht ↦ by
      rw [addr_add, hkeep _ (hoffO _ h8m _ (by simp only; omega))]
  · -- the objects pairwise apart
    have hp := H.disj.2
    simp only [objs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hp
    rw [hrdi, hrsi, hr8, hr9]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.Pairwise.nil, and_true, false_implies, implies_true]
    refine ⟨⟨hsp (by decide) (by decide) _ hsi (Nat.succ_pos _), hsp (by decide) (by decide) _ h8m (Nat.succ_pos _),
      ?_⟩, ⟨hp.2.1, (hsp (by decide) (by decide) _ hsi (Nat.succ_pos _)).symm⟩,
      (hsp (by decide) (by decide) _ h8m (Nat.succ_pos _)).symm⟩
    unfold Apart
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [hrdi] at h
    exact H.rt.2.2.2.2.2 l hl i hi (hslot _ h)
  · rw [hr9] at h
    exact H.rt.2.2.2.2.2 l hl i hi (hvec _ h)
  · unfold RegionIn TranscriptTier.stackRegion
    simp only
    rw [hstk, hsc]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [hrdi]
      exact .inl (hin (by decide) (by decide))
    · rw [hrsi]
      exact .inr (.inl hsi)
    · rw [hr8]
      exact .inr (.inl h8m)
    · rw [hr9]
      exact .inl (hin (by decide) (by decide))
  · have := H.reads.stack b hb
    unfold Apart at this ⊢
    rw [hstk] at this
    rw [hsc]
    omega
  · obtain ⟨h1, h3, h5⟩ := H.off.1 p ((hby p).mp hp)
    refine ⟨h1, fun h ↦ h3 (hcall _ h), fun ⟨r, hr, h⟩ ↦ ?_⟩
    rcases List.mem_append.mp hr with hr | hr
    · rcases h4 p ⟨r, hr, h⟩ with h | ⟨r', hr', h⟩
      · exact h3 h
      · exact h5 ⟨r', List.mem_append_left _ hr', h⟩
    · exact h5 ⟨r, List.mem_append_right _ hr, h⟩

/-- **The state after `execute_with`**, from what it leaves: its result and the `Vec` are the frame's. -/
theorem exec_post {σ1 : RtState} {E1 : V.Env} {dt1 : Option GPowHdr} {hd : List HeapBlock} {d2 : MachineData}
    (H : In V PR rt S σ0 E dt x PW program bl m0) (hS : Sc + CpuProve.frameSize ≤ S)
    (N : Now V rt S E dt σ0 m0 σ0 E dt [] d) (hrsp : rspOf d = base m0)
    (hkeep : ∀ a, ¬scratchRet m0 S a → d.dmem.get? a = m0.dmem.get? a)
    (hrdi : reg d .rdi = base m0 + BitVec.ofNat 64 384) (hr9 : reg d .r9 = base m0 + BitVec.ofNat 64 8)
    (L : Leaves V rt Sc σ0 σ1 E E1 dt dt1 (fun p ↦ InRange (reg d .rdi) 296 p ∨ InRange (reg d .r9) 24 p) [] hd d d2) :
    Now V rt S E dt σ0 m0 σ1 E1 dt1 hd d2 := by
  have hfs : CpuProve.frameSize = 1024 := rfl
  have hS1 : CpuProve.frameSize ≤ S := by omega
  have hsame : ∀ q, V.Reads E m0.dmem q → d.dmem.get? q = m0.dmem.get? q :=
    fun q hq ↦ hkeep q (H.off.1 q (.inl hq)).2.1
  have hfr : ∀ {o n : Nat}, o + n ≤ CpuProve.frameSize → ∀ p, InRange (base m0 + BitVec.ofNat 64 o) n p →
      InRange (reg m0 .rdi) 296 p ∨ scratch m0 S p := fun hon p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := InRange.offset hp
    rw [addr_add]
    exact (H.w0 hS1 (.inl (ProverAsm.Runtime.inRange_add (by omega)))).2
  have hlive : ∀ b, Freed V E [] b → 0 < b.2 → b ∈ σ0.live := fun b hb h0 ↦
    hb.elim (fun h ↦ absurd h List.not_mem_nil) fun h ↦ H.laws.lines_live H.state b h h0
  have hW : ∀ p, (InRange (reg d .rdi) 296 p ∨ InRange (reg d .r9) 24 p) →
      InRange (reg m0 .rdi) 296 p ∨ scratch m0 S p := fun p hp ↦ by
    rcases hp with hp | hp
    · rw [hrdi] at hp
      exact hfr (o := 384) (by decide) p hp
    · rw [hr9] at hp
      exact hfr (o := 8) (by decide) p hp
  have hsc : ∀ p, scratch d Sc p → scratch m0 S p := fun p hp ↦ (scratch_callee H.rt hS hrsp hp).1
  have htop : ∀ T, TopologyAt T m0.dmem → TopologyAt T d.dmem := fun T hT ↦
    H.laws.topology_keep (E := E) (d := m0.dmem) (d' := d.dmem) hsame hT
  have hs : Saved m0 { m0 with dmem := d2.dmem } := ⟨fun _ _ ↦ rfl, N.leaves.post.1.2.trans L.post.1.2⟩
  have hnone : ∀ b ∈ ([] : List HeapBlock), b ∈ ([] : List HeapBlock) := fun _ h ↦ h
  exact ⟨Leaves.trans (m := m0) (m1 := d) (m2 := d2) (n1 := { m0 with dmem := d.dmem })
    (m' := { m0 with dmem := d2.dmem }) (Gv := []) (Gv1 := []) (bl := []) H.laws N.leaves (Eq.refl d.dmem) L
    H.rt.2.2.1 hlive hnone hW hsc htop (Eq.refl d2.dmem) hs H.df, L.df⟩

/-- **What `execute_with` writes**: its result and the `Vec` in the frame, outer memory, or what was not data memory. -/
theorem exec_foot {σ1 : RtState} {E1 : V.Env} {dt1 : Option GPowHdr} {hd : List HeapBlock} {d2 : MachineData}
    (H : In V PR rt S σ0 E dt x PW program bl m0) (hS : Sc + CpuProve.frameSize ≤ S)
    (N : Now V rt S E dt σ0 m0 σ0 E dt [] d) (hrsp : rspOf d = base m0)
    (hkeep : ∀ a, ¬scratchRet m0 S a → d.dmem.get? a = m0.dmem.get? a)
    (N2 : Now V rt S E dt σ0 m0 σ1 E1 dt1 hd d2) {W : BitVec 64 → Prop} {a : BitVec 64}
    (h : σ0.own a ∨ scratch d Sc a ∨ (W a ∨ V.Writes E d.dmem a ∨ TableMem dt1 a ∨ InRegions [] a) ∨
      (d.dmem.get? a).isNone) : W a ∨ Out V E dt σ0 S m0 a ∨ Unm m0 a := by
  have hsame : ∀ q, V.Reads E m0.dmem q → d.dmem.get? q = m0.dmem.get? q :=
    fun q hq ↦ hkeep q (H.off.1 q (.inl hq)).2.1
  rcases h with h | h | (h | h | h | ⟨_, h, _⟩) | h
  · exact .inr (.inl (.inl h))
  · exact .inr (.inl (.inr (.inl (scratch_callee H.rt hS hrsp h).2)))
  · exact .inl h
  · exact .inr (.inl (.inr (.inr (.inl ((H.laws.writes_congr hsame a).mp h)))))
  · exact .inr (N2.table_out H h)
  · exact absurd h List.not_mem_nil
  · exact .inr (.inr (ProverAsm.Runtime.X64.FinishGrow.unm_of_kept N.leaves.post.1.2 h))

/-- **The run's facts at the cut**, from `execute_with`'s postcondition: the ghosts `20` to `22` are the `Vec`'s
words. -/
theorem runP_of {σ1 : RtState} {E1 : V.Env} {dt1 : Option GPowHdr} {ebl kbl : List HeapBlock} {d2 : MachineData}
    {env : Env} (H : In V PR rt S σ0 E dt x PW program bl m0) (hS1 : CpuProve.frameSize ≤ S)
    (hb0 : env.base 0 = base m0) (hρ : 1 ≤ (reg m0 .r9).toNat ∧ (reg m0 .r9).toNat ≤ 4)
    (N2 : Now V rt S E dt σ0 m0 σ1 E1 dt1 (ebl ++ kbl) d2) (htop : TopologyAt (V.threads E1) d2.dmem)
    {run : Except (EntryTypes Trace Block).ExecError (Execution (EntryTypes Trace Block)) × Blocks}
    (hrel : ExecRel (V.threads E1) (planOf program) program.decoded.witness (x.input.word0, x.input.word1) run)
    (hvec : XR.vecAt d2.dmem (base m0 + BitVec.ofNat 64 8) run.2 kbl)
    (hrun : match run.1 with
      | .ok e => fieldOf d2.dmem (base m0 + BitVec.ofNat 64 384) 0 ≠ 2 ^ 64 - 1 ∧
        XR.execAt d2.dmem (base m0 + BitVec.ofNat 64 384) e ebl ∧ RunShape XR program e
      | .error e => fieldOf d2.dmem (base m0 + BitVec.ofNat 64 384) 0 = 2 ^ 64 - 1 ∧
        ResultAt (fun e : (EntryTypes Trace Block).ExecError ↦ e.pc)
          (fun e : (EntryTypes Trace Block).ExecError ↦ e.fault)
          (fun k ↦ fieldOf d2.dmem (base m0 + BitVec.ofNat 64 384) (k + 1)) d2.dmem (.error (.execution e)) ebl) :
    RunP V XR rt S E dt σ0 m0 x program 384 (gC [] [] [(0, 8, 20), (0, 16, 21), (0, 24, 22)] env d2) d2 := by
  have hfs : CpuProve.frameSize = 1024 := rfl
  have hk2 : Kept m0.dmem d2.dmem := N2.leaves.post.1.2
  obtain ⟨hle, hcap, hlanes, hkbl⟩ := hvec
  have hf : ∀ j < 3, (word d2.dmem (base m0 + BitVec.ofNat 64 (8 + 8 * j))).toNat =
      fieldOf d2.dmem (base m0 + BitVec.ofNat 64 8) j := fun j hj ↦ by
    rw [word_toNat fun i hi ↦ hk2 _ (by
      rw [addr_add]; exact (ent_frame H hS1 (by omega)).1)]
    unfold fieldOf
    rw [addr_add]
  have h20 : (gC [] [] [(0, 8, 20), (0, 16, 21), (0, 24, 22)] env d2 20).toNat =
      fieldOf d2.dmem (base m0 + BitVec.ofNat 64 8) 0 := by
    show (word d2.dmem (env.base 0 + BitVec.ofNat 64 8)).toNat = _
    rw [hb0]
    exact hf 0 (by decide)
  have h21 : (gC [] [] [(0, 8, 20), (0, 16, 21), (0, 24, 22)] env d2 21).toNat =
      fieldOf d2.dmem (base m0 + BitVec.ofNat 64 8) 1 := by
    show (word d2.dmem (env.base 0 + BitVec.ofNat 64 16)).toNat = _
    rw [hb0]
    exact hf 1 (by decide)
  have h22 : (gC [] [] [(0, 8, 20), (0, 16, 21), (0, 24, 22)] env d2 22).toNat =
      fieldOf d2.dmem (base m0 + BitVec.ofNat 64 8) 2 := by
    show (word d2.dmem (env.base 0 + BitVec.ofNat 64 24)).toNat = _
    rw [hb0]
    exact hf 2 (by decide)
  rw [← h21, ← h22, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hlanes
  rw [← h20, ← h21] at hkbl
  rw [← h20, ← h22] at hle
  rw [← h20] at hcap
  exact ⟨hρ.1, hρ.2, σ1, E1, dt1, ebl, kbl, N2, htop, run, hrel, hle, hcap, hlanes, hkbl, hrun⟩

/-- **The entry's walk**: a rate outside `1..=4` returns `InvalidRate`; else the call of `execute_with`. -/
theorem entry_step {cell tb : BitVec 64} {off : Nat} (hp : Placed code k)
    (hex : Form.ExecuteWithSpec V PR XR rt Sc cell tb off x PW) (hon : V.On E cell tb off)
    (hS : Sc + CpuProve.frameSize ≤ S)
    (H : In V PR rt S σ0 E dt x PW program bl m0) :
    Eventually (step1 Host.exe) (fun st' ↦ Done V C rt S σ0 E dt m0 x program st' ∨ AtAllocFailure st' ∨
      ∃ g', At2 k m0 CpuProve.frameSize (Out V E dt σ0 S m0) CpuProve.NoH afterExec
        (RunP V XR rt S E dt σ0 m0 x program 384) g' st')
      ⟨m0, Host.addrOf k⟩ := by
  have hS1 : CpuProve.frameSize ≤ S := by omega
  have hA := entry_at (k := k) H hS1
  have hreg : (CpuProve.entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  have hrate : ∀ {b : Bool}, (SBool.cmp .ult .W64 (.bin .add .W64 (.var 9)
      (.lit 18446744073709551615)) (.lit 4)).eval (CpuProve.entry.envAt k (g0 m0) m0) = b →
      b = decide (1 ≤ (reg m0 .r9).toNat ∧ (reg m0 .r9).toNat ≤ 4) := fun h ↦ by
    have h9 : (CpuProve.entry.envAt k (g0 m0) m0).vars 9 = reg m0 .r9 := g0_reg .r9
    rw [← h]
    simp only [rate_spec, h9]
  refine At2.walk hp hA (cuts := CpuProve.cuts) (jt := jumpTable code) wEntry ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · -- a rate outside `1..=4`: `InvalidRate`
    intro st' ⟨hm, hc, hpc⟩
    have hc1 : (SBool.not _).eval (CpuProve.entry.envAt k (g0 m0) m0) = true := hc.1
    simp only [SBool.eval, Bool.not_eq_true'] at hc1
    have hρ := of_decide_eq_false (hrate hc1).symm
    obtain ⟨h1, h2, hL, -⟩ := exit_now H hS1 hA hreg hm hpc
      (lim := [(0, 0, CpuProve.frameSize), (1, 0, 16)]) (by decide +kernel) (by decide +kernel) H.now
    have hw := wordOf_at hm (region1 hreg) (off := 0) (v := .lit 9223372036854775808) (by decide)
      (by decide +kernel)
    refine .done _ (.inl ⟨h1, h2, σ0, E, dt, [], C, hL, fun q hq i hi ↦ ?_, fun h ↦ absurd h hρ, ?_⟩)
    · obtain rfl := List.mem_singleton.mp hq
      exact ((H.objsOk _ List.mem_cons_self).2.2 i hi).1
    · rw [proveBytes_rate hρ]
      exact ⟨hw, rfl⟩
  · -- the call of `execute_with`
    intro st1 ⟨hm, hc, hpc⟩
    have hc1 : (SBool.not _).eval (CpuProve.entry.envAt k (g0 m0) m0) = false := hc.1
    simp only [SBool.eval, Bool.not_eq_false'] at hc1
    have hρ := of_decide_eq_true (hrate hc1).symm
    have hfs : CpuProve.frameSize = 1024 := rfl
    have hb0 := base0 hreg
    have hptr : ∀ {r : Reg64} {o : Nat} {v : Sym}, v = .ptr 0 o →
        reg st1.data r = v.eval (CpuProve.entry.envAt k (g0 m0) m0) → reg st1.data r = base m0 + BitVec.ofNat 64 o :=
      fun hv h ↦ by
        subst hv
        rw [h]
        show (CpuProve.entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 _ = _
        rw [hb0]
        rfl
    have hrsp : rspOf st1.data = base m0 := by
      rw [show rspOf st1.data = reg st1.data .rsp from rfl,
        hptr (o := 0) rfl (hm.regs .rsp (.ptr 0 0) (by decide +kernel))]
      exact BitVec.add_zero _
    have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, CpuProve.frameSize)]) (by decide +kernel)
    have hkeep : ∀ a, ¬scratchRet m0 S a → st1.data.dmem.get? a = m0.dmem.get? a :=
      fun a ha ↦ keep_off H hS1 hreg hso1 (by decide) ha
    have N1 : Now V rt S E dt σ0 m0 σ0 E dt [] st1.data := H.now.walk H hS1 hm.df hk1
      (hso1.mono fun a h ↦ inLim_w0' H hS1 hreg (by decide) h)
    have hrdi : reg st1.data .rdi = base m0 + BitVec.ofNat 64 384 :=
      hptr rfl (hm.regs .rdi (.ptr 0 384) (by decide +kernel))
    have hr9 : reg st1.data .r9 = base m0 + BitVec.ofNat 64 8 :=
      hptr rfl (hm.regs .r9 (.ptr 0 8) (by decide +kernel))
    have hv : ∀ j < 3, j ≠ 1 → fieldOf st1.data.dmem (base m0 + BitVec.ofNat 64 8) j = 0 := fun j hj h1 ↦ by
      have h02 : j = 0 ∨ j = 2 := by omega
      unfold fieldOf
      rcases h02 with rfl | rfl
      · rw [addr_add, wordOf_at hm (region0 hreg) (off := 8 + 8 * 0) (v := .lit 0) (by decide) (by decide +kernel)]
        rfl
      · rw [addr_add, wordOf_at hm (region0 hreg) (off := 8 + 8 * 2) (v := .lit 0) (by decide) (by decide +kernel)]
        rfl
    have hPre : Form.ExecuteWithPre V PR rt Sc σ0 E dt x PW program bl st1.data :=
      exec_pre H hS N1 hrsp hkeep hrdi
        ((hm.regs .rsi (.var Reg64.rsi.idx) (by decide +kernel)).trans (g0_reg .rsi))
        ((hm.regs .rdx (.var Reg64.rdx.idx) (by decide +kernel)).trans (g0_reg .rdx))
        ((hm.regs .rcx (.var Reg64.rcx.idx) (by decide +kernel)).trans (g0_reg .rcx))
        ((hm.regs .r8 (.var Reg64.r8.idx) (by decide +kernel)).trans (g0_reg .r8)) hr9
        (hv 0 (by decide) (by decide)) (hv 2 (by decide) (by decide))
    refine Eventually.mono (At2.callS (Stp := AtAllocFailure) (H' := CpuProve.NoH) hA hm hpc
      (Pc := Form.ExecuteWithPre V PR rt Sc σ0 E dt x PW program bl)
      (Qc := Form.ExecuteWithPost V XR rt Sc σ0 E dt x program)
      (hex σ0 E dt program bl hon) hPre rfl
      (σ := []) (res := []) (resM := [(0, 8, 20), (0, 16, 21), (0, 24, 22)]) (p := 4)
      (lim := [(0, 0, CpuProve.frameSize)]) (clim := [(0, 8, 32), (0, 384, 680)]) (cp := [])
      (Rc := fun a ↦ Out V E dt σ0 S m0 a ∨ Unm m0 a)
      (B := afterExec) (P' := RunP V XR rt S E dt σ0 m0 x program 384) (by decide +kernel) ?_)
      fun st2 h ↦ h.elim (fun h ↦ .inr (.inr ⟨_, h⟩)) fun h ↦ .inr (.inl h)
    intro st2 hq
    obtain ⟨σ', E1, dt1, ebl, kbl, L, -, htop, run, hrel, hvec, hrun⟩ := hq
    have N2 := exec_post H hS N1 hrsp hkeep hrdi hr9 L
    refine ⟨⟨L.post.2.2.2.1.mono fun a h ↦ ?_, fun a h ↦ h, fun r b n hr i hi h ↦
        not_ent h ((regions_ent H hS1 hreg hr).2 i hi), L.post.1.2, L.post.1.1⟩,
      (fun c hc ↦ by cases hc), fresh2_none (by decide : afterExec.rs.length ≤ 4),
      (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
      fun a h ↦ .inl (covered_all (ex := exOf [] [(0, 8, 20), (0, 16, 21), (0, 24, 22)])
        (gC_gok _ _ _ _ _) (by decide +kernel) (h.elim id False.elim)),
      runP_of H hS1 hb0 hρ N2 htop hrel (hr9 ▸ hvec) (hrdi ▸ hrun)⟩
    -- the callee's footprint
    rcases exec_foot (W := fun p ↦ InRange (reg st1.data .rdi) 296 p ∨ InRange (reg st1.data .r9) 24 p)
      H hS N1 hrsp hkeep N2 h with (h | h) | h
    · rw [hrdi] at h
      exact .inl (inLim_frame H hS1 hreg (o := 384) (n := 296) (by decide) h (by decide) (by decide))
    · rw [hr9] at h
      exact .inl (inLim_frame H hS1 hreg (o := 8) (n := 24) (by decide) h (by decide) (by decide))
    · exact .inr (.inl h)

end

#guard_axioms exec_pre
#guard_axioms exec_post
#guard_axioms runP_of
#guard_axioms entry_step

end

end ProverX64V3Clmul.Shim.CpuForm
