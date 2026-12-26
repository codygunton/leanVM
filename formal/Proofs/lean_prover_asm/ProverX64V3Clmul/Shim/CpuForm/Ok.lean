module

public import ProverX64V3Clmul.Shim.CpuForm.Err
public import ProverAsm.Contract.Prove.DispatchFrame
public meta import ProverX64V3Clmul.Shim.CpuProveCuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProve
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# `cpu::prove` on the one form: the call of `prove_execution`, and the contract

- `Caller`: a byte that the caller holds and no call may write or take; `Now.caller`: it stays so;
- `pe_pre`: `prove_execution`'s precondition, from the state after `execute_with`;
- `okRun_step`: the run moved to `80(%rsp)`, the lanes' `Vec` to `376(%rsp)`, and the call, to `tail 67`;
- `cpu_prove_spec`: `Form.CpuProveSpec`.
-/

namespace ProverX64V3Clmul.Shim.CpuForm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch ProverAsm.Contract.Prove
open LeanVM.Protocol.Verifier LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open LeanVM.Extraction LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Contract.Prove.Form (EnvVocab Leaves Source Freed RunOf RunShape source_outer not_line_of_off)
open ProverAsm.Statement.Commit.X64 (InRegions RegionsApart)
open ProverX64V3Clmul.Prove.CpuProve (code)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub)
open ProverX64V3Clmul.Shim.CpuProve (okRun tail base objs frameRs base_toNat mk_regions region0 region1 base0
  scratchRet_of_frame scratchRet_callee apart_frame fieldOf_move leaf_copy frame_word inLim_res
  proveBytes_ok)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt TableMem)

set_option Elab.async false

@[expose] public section

variable {Trace Block : Type}

sym_walk wOkRun := run code (jumpTable code) CpuProve.cuts okRun.i okRun.S

/-- **A byte of the caller's** at the entry: data memory, not the runtime's, off the function's stack, written by no
dispatch, none of `TABLE`'s. -/
def Caller [Kraken.Labels] (V : EnvVocab) (E : V.Env) (dt : Option GPowHdr) (σ0 : RtState) (S : Nat) (m0 : MachineData)
    (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬scratchRet m0 S a ∧ ¬V.Writes E m0.dmem a ∧ ¬TableMem dt a

section
variable [Host] {V : EnvVocab} {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 σ1 : RtState} {E E1 : V.Env}
  {dt dt1 : Option GPowHdr} {m0 d : MachineData} {PW : ProverAsm.Model.Execute.Plan → Prop} {PR : ProgramRepr}
  {C : Callees (EntryTypes Trace Block)} {XR : ExecRepr Trace Block} {x : Input}
  {program : ProverAsm.Model.Shim.Program} {bl hd : List HeapBlock} {a : BitVec 64}

/-- The runtime may not take such a byte. -/
theorem Caller.not_src (h : Caller V E dt σ0 S m0 a) (hV : V.Laws) : ¬Source σ0 m0 (Freed V E []) a := fun hs ↦ by
  rcases source_outer hV hs with hs | hs | hs
  · exact h.2.1 hs
  · have h1 := h.1
    rw [Option.isNone_iff_eq_none.mp hs] at h1
    cases h1
  · exact h.2.2.2.1 hs

/-- A byte of the caller's objects is one. -/
theorem In.caller_objs (H : In V PR rt S σ0 E dt x PW program bl m0) {q : BitVec 64 × Nat} (hq : q ∈ objs m0) {i : Nat}
    (hi : i < q.2) : Caller V E dt σ0 S m0 (q.1 + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, ho⟩ := H.objsOk q hq
  obtain ⟨h1, h2, h3, h4⟩ := H.mine (.inr ⟨q, hq, ProverAsm.Runtime.inRange_add hi⟩)
  exact ⟨h1, h2, (ho i hi).2, fun h ↦ h3 (.inr h), h4⟩

/-- A byte of the program's blocks is one. -/
theorem In.caller_blk (H : In V PR rt S σ0 E dt x PW program bl m0) {b : HeapBlock} (hb : b ∈ bl) {i : Nat}
    (hi : i < b.2) : Caller V E dt σ0 S m0 (b.1 + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, hlive, hoffs, -⟩ := H.prog
  exact ⟨(H.rt.2.2.1.2.2 b (hlive b hb)).1 i hi, H.rt.2.2.1.1 b (hlive b hb) i hi, (hoffs b hb i hi).1,
    fun h ↦ (H.off.1 _ (.inr h)).2.2 ⟨b, List.mem_append_right _ hb, ProverAsm.Runtime.inRange_add hi⟩,
    (hoffs b hb i hi).2⟩

/-- A byte of the read-only data is one. -/
theorem In.caller_ro (H : In V PR rt S σ0 E dt x PW program bl m0) (h : InRegions proveRo a) :
    Caller V E dt σ0 S m0 a := by
  obtain ⟨h1, h2, -⟩ := H.off.1 a (.inl (H.laws.ro_reads h))
  exact ⟨H.laws.ro_mapped H.state h, h1, h2, (H.reads.frameOff a h).1, (H.reads.frameOff a h).2⟩

/-- `TABLE`'s bytes: the entry's, or from what the runtime may hand out. -/
theorem Now.table_cases (N : Now V rt S E dt σ0 m0 σ1 E1 dt1 hd d) (h : TableMem dt1 a) :
    TableMem dt a ∨ Source σ0 m0 (Freed V E []) a := by
  rcases h with h | ⟨g, rfl, b, hb, h⟩
  · exact .inl (.inl h)
  · cases dt with
    | none =>
      obtain ⟨i, hi, rfl⟩ := InRange.offset h
      exact .inr (N.leaves.tableSrc b hb i hi)
    | some g' =>
      have e : some g = some g' := N.leaves.step rfl
      exact .inl (.inr ⟨g, e.symm, b, hb, h⟩)

/-- **A byte of the caller's stays the caller's**: no dispatch writes it, `TABLE` and the runtime have none, and outside
the result it has the entry's value. -/
theorem Now.caller (N : Now V rt S E dt σ0 m0 σ1 E1 dt1 hd d) (H : In V PR rt S σ0 E dt x PW program bl m0)
    (h : Caller V E dt σ0 S m0 a) : ¬V.Writes E1 d.dmem a ∧ ¬TableMem dt1 a ∧ ¬σ1.own a ∧
      (¬InRange (reg m0 .rdi) 296 a → d.dmem.get? a = m0.dmem.get? a) := by
  have hns := h.not_src H.laws
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hun : ¬(m0.dmem.get? a).isNone := fun h ↦ by
    rw [Option.isNone_iff_eq_none.mp h] at h1
    cases h1
  have ht : ¬TableMem dt1 a := fun h ↦ (N.table_cases h).elim h5 hns
  refine ⟨fun h ↦ ?_, ht, fun h ↦ hns (N.leaves.own a h), fun hr ↦ N.leaves.post.2.2.2.1 a fun h ↦ ?_⟩
  · rcases N.leaves.writes a h with h | h | h | ⟨_, h, _⟩
    · exact h4 h
    · exact h2 h
    · exact hun h
    · exact absurd h List.not_mem_nil
  · rcases h with h | h | (h | h | h | ⟨_, h, _⟩) | h
    · exact h2 h
    · exact h3 (scratchRet_of_scratch h)
    · exact hr h
    · exact h4 h
    · exact ht h
    · exact absurd h List.not_mem_nil
    · exact hun h

/-- A program's block shares no byte with one that the runtime handed out. -/
theorem Now.blk_apart (N : Now V rt S E dt σ0 m0 σ1 E1 dt1 hd d) (H : In V PR rt S σ0 E dt x PW program bl m0)
    {b c : HeapBlock} (hb : b ∈ bl) (hc : c ∈ hd) (h1 : InRange b.1 b.2 a) (h2 : InRange c.1 c.2 a) : False := by
  obtain ⟨i, hi, rfl⟩ := InRange.offset h1
  obtain ⟨j, hj, e⟩ := InRange.offset h2
  exact (H.caller_blk hb hi).not_src H.laws (e ▸ (N.leaves.out.2 c hc).2.2 j hj)

/-- **`prove_execution`'s precondition**: the run at `80(%rsp)`, the lanes' `Vec` at `376(%rsp)`. -/
theorem pe_pre (H : In V PR rt S σ0 E dt x PW program bl m0) (hS : Sc + CpuProve.frameSize ≤ S)
    {ebl kbl : List HeapBlock} (N : Now V rt S E dt σ0 m0 σ1 E1 dt1 (ebl ++ kbl) d) (hrsp : rspOf d = base m0)
    (htop : TopologyAt (V.threads E1) d.dmem)
    {e : Execution (EntryTypes Trace Block)} {ks : Blocks} (hρ : 1 ≤ (reg m0 .r9).toNat ∧ (reg m0 .r9).toNat ≤ 4)
    (hexec : XR.execAt d.dmem (base m0 + BitVec.ofNat 64 88) e ebl) (hshape : RunShape XR program e)
    (hvec : XR.vecAt d.dmem (base m0 + BitVec.ofNat 64 384) ks kbl)
    (hrdi : reg d .rdi = reg m0 .rdi) (hrsi : reg d .rsi = reg m0 .rsi)
    (hrdx : reg d .rdx = base m0 + BitVec.ofNat 64 88) (hrcx : reg d .rcx = base m0 + BitVec.ofNat 64 384)
    (hr8 : reg d .r8 = reg m0 .r8) (hr9 : reg d .r9 = reg m0 .r9) :
    Form.ProveExecutionPre V PR XR rt Sc σ1 E1 dt1 x program bl e ks ebl kbl (reg m0 .r9).toNat d := by
  have hS1 : CpuProve.frameSize ≤ S := by omega
  have hfs : CpuProve.frameSize = 1024 := rfl
  obtain ⟨⟨hS0, hS0', -⟩, -⟩ := id H.rt
  have hbt := base_toNat (m0 := m0) (by omega)
  have hdi : (reg m0 .rdi, 296) ∈ objs m0 := List.mem_cons_self
  have hsi : (reg m0 .rsi, 216) ∈ objs m0 := List.mem_cons_of_mem _ List.mem_cons_self
  have h8m : (reg m0 .r8, 48) ∈ objs m0 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hcall : ∀ p, scratchRet d Sc p → scratchRet m0 S p := fun _ hp ↦ scratchRet_callee H.rt hS hrsp hp
  have hf1 : ∀ p, InRange (base m0 + BitVec.ofNat 64 88) 296 p → scratchRet m0 S p :=
    fun _ h ↦ scratchRet_of_frame H.rt hS1 (o := 88) (n := 296) (by decide) h
  have hf2 : ∀ p, InRange (base m0 + BitVec.ofNat 64 384) 24 p → scratchRet m0 S p :=
    fun _ h ↦ scratchRet_of_frame H.rt hS1 (o := 384) (n := 24) (by decide) h
  obtain ⟨hprog, hnd, hlive, hoffs, hres, -, -, -, hpub⟩ := H.prog
  have hdisj := H.disj.2
  simp only [objs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hdisj
  -- the written objects are the result and the frame's
  have hws : ∀ p, InRegions [(reg d .rdi, 296), (reg d .rdx, 296), (reg d .rcx, 24)] p →
      scratchRet m0 S p ∨ InRange (reg m0 .rdi) 296 p := fun p ⟨r, hr, hp⟩ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [hrdi] at hp
      exact .inr hp
    · rw [hrdx] at hp
      exact .inl (hf1 p hp)
    · rw [hrcx] at hp
      exact .inl (hf2 p hp)
  have hrs : ∀ p, InRegions ([(reg d .rdi, 296), (reg d .rdx, 296), (reg d .rcx, 24)] ++
      [(reg d .rsi, 216), (reg d .r8, 48)]) p → scratchRet m0 S p ∨ InRegions (objs m0) p := fun p ⟨r, hr, hp⟩ ↦ by
    rcases List.mem_append.mp hr with hr | hr
    · exact (hws p ⟨r, hr, hp⟩).imp_right fun h ↦ ⟨_, hdi, h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [hrsi] at hp
        exact .inr ⟨_, hsi, hp⟩
      · rw [hr8] at hp
        exact .inr ⟨_, h8m, hp⟩
  have src : ∀ b ∈ ebl ++ kbl, ∀ i < b.2, Source σ0 m0 (Freed V E []) (b.1 + BitVec.ofNat 64 i) :=
    fun b hb ↦ (N.leaves.out.2 b hb).2.2
  -- a byte of a block: the program's, or one that the runtime handed out
  have hblk : ∀ b ∈ bl ++ ebl ++ kbl, b ∈ bl ∨ b ∈ ebl ++ kbl := fun b hb ↦ by
    rw [List.append_assoc] at hb
    exact List.mem_append.mp hb
  have hpos : ∀ b ∈ bl, 0 < b.2 := fun b hb ↦ (H.rt.2.2.1.2.2 b (hlive b hb)).2.2.2.2.1
  have hnf : ∀ b ∈ bl, ¬Freed V E [] b := fun b hb h ↦ h.elim (fun h ↦ absurd h List.not_mem_nil)
    (not_line_of_off H.laws (d := m0.dmem) (hpos b hb) fun i hi ↦ (H.caller_blk hb hi).2.2.2.1)
  have hstay : ∀ b ∈ bl ++ ebl ++ kbl, ∀ i < b.2, ¬scratchRet m0 S (b.1 + BitVec.ofNat 64 i) := fun b hb i hi h ↦
    (hblk b hb).elim (fun hb ↦ (hoffs b hb i hi).1 h) fun hb ↦ H.not_src (.inl h) (src b hb i hi)
  have hro : ∀ p, InRegions proveRo p → d.dmem.get? p = m0.dmem.get? p := fun p hp ↦
    (N.caller H (H.caller_ro hp)).2.2.2 fun h ↦ (H.off.1 p (.inl (H.laws.ro_reads hp))).2.2
      ⟨_, List.mem_append_left _ hdi, h⟩
  have h16 : (rspOf d).toNat % 16 = 8 := by
    have h8 := H.reads.frame.1
    rw [hrsp, hbt]
    omega
  -- a caller's object past the result keeps its bytes
  have hobjk : ∀ q ∈ objs m0, Apart (reg m0 .rdi) 296 q.1 q.2 → ∀ i < q.2,
      d.dmem.get? (q.1 + BitVec.ofNat 64 i) = m0.dmem.get? (q.1 + BitVec.ofNat 64 i) := fun q hq hap i hi ↦
    (N.caller H (H.caller_objs hq hi)).2.2.2 fun h ↦ by
      have h1 := (H.objsOk _ hdi).2.1
      have h2 := (H.objsOk _ hq).2.1
      unfold NoWrap at h1 h2
      rw [inRange_iff h1, toNat_add_ofNat _ _ (by omega)] at h
      unfold Apart at hap
      dsimp only at h h1
      omega
  have hobj : CallerObjs σ1 d Sc ([(reg d .rdi, 296), (reg d .rdx, 296), (reg d .rcx, 24)] ++
      [(reg d .rsi, 216), (reg d .r8, 48)]) := fun q hq ↦ by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [hrdi]
      exact caller_obj H hS N hrsp hdi
    · rw [hrdx]
      exact frame_obj H hS N hrsp (o := 88) (n := 296) (by decide) (by decide) (by decide)
    · rw [hrcx]
      exact frame_obj H hS N hrsp (o := 384) (n := 24) (by decide) (by decide) (by decide)
    · rw [hrsi]
      exact caller_obj H hS N hrsp hsi
    · rw [hr8]
      exact caller_obj H hS N hrsp h8m
  -- a range of the frame and a caller's object
  have hsp : ∀ {o n : Nat}, 0 < n → o + n ≤ CpuProve.frameSize + 8 → ∀ q ∈ objs m0, 0 < q.2 →
      Apart (base m0 + BitVec.ofNat 64 o) n q.1 q.2 := fun {o n} hn hon q hq h0 ↦ by
    have h := apart_frame H.rt hS1 h0 fun i hi ↦ ((H.objsOk q hq).2.2 i hi).2
    unfold Apart at h ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hstk : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := rsp_sub hS0
  have hsc : (rspOf d - BitVec.ofNat 64 Sc).toNat = (rspOf m0).toNat - CpuProve.frameSize - Sc := by
    rw [hrsp, rsp_sub (by omega), hbt]
  -- a byte that a dispatch reads or writes is none of the function's or of its caller's objects
  have hbyt : ∀ p, V.Bytes E1 d.dmem p → V.Bytes E m0.dmem p ∨ σ0.own p ∨ (m0.dmem.get? p).isNone := fun p hp ↦ by
    rcases (N.leaves.bytes p hp).2.2 with h | h | h | ⟨_, h, _⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact absurd h List.not_mem_nil
  have hmine : ∀ p, V.Bytes E1 d.dmem p → ¬(scratchRet m0 S p ∨ InRegions (objs m0) p) := fun p hp h ↦ by
    obtain ⟨h1, h2, h3, -⟩ := H.mine h
    rcases hbyt p hp with h | h | h
    · exact h3 h
    · exact h2 h
    · rw [Option.isNone_iff_eq_none.mp h] at h1
      cases h1
  refine ⟨rtpre_callee H hS N hrsp, N.df,
    ProveFrame.callee (n := CpuProve.frameSize) H.reads.frame hS0 hS hrsp h16 hro,
    H.imageKeeps H.reads.image N.leaves.on hcall hro,
    fun p hp ↦ ⟨(N.caller H (H.caller_ro hp)).1, (N.caller H (H.caller_ro hp)).2.1⟩, ?_, by rw [hrdx]; exact hexec,
    hshape, by rw [hrcx]; exact hvec, ?_, fun b hb ↦ ?_, fun b hb i hi h ↦ hstay b hb i hi (hcall _ h), ?_,
    N.leaves.lines, fun j hj ↦ ?_, by rw [hr9], hρ.1, hρ.2, hobj, ⟨fun r hr ↦ (hobj r hr).2.1, ?_⟩, fun q hq ↦ ?_,
    fun b hb ↦ ?_, N.leaves.table, fun p hp ↦ ⟨fun h ↦ ?_, ?_, (N.leaves.tableOff p hp).1⟩, htop, N.leaves.state,
    ⟨fun p hp ↦ ⟨(N.leaves.bytes p hp).1, fun h ↦ hmine p hp (.inl (hcall _ h)), ?_⟩, fun p hp ↦ ?_⟩⟩
  · -- the program
    rw [hrsi]
    refine ProgramRepr.programAt_copy hprog (hobjk _ hsi hdisj.1.1) fun b hb i hi ↦
      (N.caller H (H.caller_blk hb hi)).2.2.2 fun h ↦ ?_
    exact hres _ ⟨b, hb, ProverAsm.Runtime.inRange_add hi⟩ ⟨_, List.mem_singleton_self _, h⟩
  · -- each block once
    rw [List.append_assoc]
    refine List.pairwise_append.mpr ⟨hnd, N.leaves.out.1, fun b hb c hc e ↦ ?_⟩
    exact N.blk_apart H hb hc (ProverAsm.Runtime.inRange_add (hpos b hb))
      (e ▸ ProverAsm.Runtime.inRange_add (hpos b hb))
  · exact (hblk b hb).elim (fun hb ↦ N.leaves.keeps b (hlive b hb) (hnf b hb)) fun hb ↦ (N.leaves.out.2 b hb).2.1
  · -- the blocks off the written objects
    rintro p ⟨b, hb, hp⟩ hq
    rcases hws p hq with h | h
    · obtain ⟨i, hi, rfl⟩ := InRange.offset hp
      exact hstay b hb i hi h
    · rcases hblk b hb with hb | hb
      · exact hres p ⟨b, hb, hp⟩ ⟨_, List.mem_singleton_self _, h⟩
      · obtain ⟨i, hi, rfl⟩ := InRange.offset hp
        exact H.not_src (.inr ⟨_, hdi, h⟩) (src b hb i hi)
  · -- the public input
    rw [hr8, ← hpub j hj]
    exact fieldOf_move (N := 48) (hobjk _ h8m hdisj.1.2) (by omega)
  · -- the objects pairwise apart
    rw [hrdi, hrsi, hrdx, hrcx, hr8]
    simp only [List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    refine ⟨⟨(hsp (by decide) (by decide) _ hdi (Nat.succ_pos _)).symm,
      (hsp (by decide) (by decide) _ hdi (Nat.succ_pos _)).symm, hdisj.1.1, hdisj.1.2⟩,
      ⟨?_, hsp (by decide) (by decide) _ hsi (Nat.succ_pos _), hsp (by decide) (by decide) _ h8m (Nat.succ_pos _)⟩,
      ⟨hsp (by decide) (by decide) _ hsi (Nat.succ_pos _), hsp (by decide) (by decide) _ h8m (Nat.succ_pos _)⟩,
      hdisj.2.1⟩
    unfold Apart
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  · -- off the GOT slots
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · rw [hrdi]
      exact H.got
    · rw [hrdx]
      exact fun l hl i hi h ↦ H.rt.2.2.2.2.2 l hl i hi (hf1 _ h)
    · rw [hrcx]
      exact fun l hl i hi h ↦ H.rt.2.2.2.2.2 l hl i hi (hf2 _ h)
  · -- no live block on the stack
    rcases N.leaves.live b hb with hb0 | hsrc
    · have := H.reads.stack b hb0
      unfold Apart at this ⊢
      rw [hstk] at this
      rw [hsc]
      omega
    · by_contra hn
      have hb2 := (N.leaves.post.2.2.1.2.2 b hb).2.2.2.2.1
      obtain ⟨p, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hb2 (Nat.succ_pos _) hn
      obtain ⟨j, hj, rfl⟩ := addr_of_range h1 h2
      refine H.not_src (.inl (hcall _ ?_)) (hsrc j hj)
      unfold scratchRet
      rw [inRange_iff (by rw [hsc]; omega)]
      exact ⟨h3, h4⟩
  · -- `TABLE` off the callee's stack
    exact (N.table_cases hp).elim (fun ht ↦ (H.reads.tableOff p ht).1 (hcall _ h)) (H.not_src (.inl (hcall _ h)))
  · -- `TABLE` off the objects and the blocks
    rintro ⟨r, hr, h⟩
    rcases List.mem_append.mp hr with hr | hr
    · have hm := hrs p ⟨r, hr, h⟩
      exact (N.table_cases hp).elim (H.mine hm).2.2.2 (H.not_src hm)
    · rcases hblk r hr with hr | hr
      · obtain ⟨i, hi, rfl⟩ := InRange.offset h
        exact (N.caller H (H.caller_blk hr hi)).2.1 hp
      · exact (N.leaves.tableOff p hp).2 ⟨r, hr, h⟩
  · -- a dispatch's bytes off the objects and the blocks
    rintro ⟨r, hr, h⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact hmine p hp (hrs p ⟨r, hr, h⟩)
    · rcases hblk r hr with hr | hr
      · obtain ⟨i, hi, rfl⟩ := InRange.offset h
        have hc := H.caller_blk hr hi
        rcases hbyt _ hp with h' | h' | h'
        · exact (H.off.1 _ h').2.2 ⟨r, List.mem_append_right _ hr, h⟩
        · exact hc.2.1 h'
        · have h1 := hc.1
          rw [Option.isNone_iff_eq_none.mp h'] at h1
          cases h1
      · exact (N.leaves.bytes p hp).2.1 ⟨r, hr, h⟩
  · -- a dispatch's writes off the GOT slots
    rcases N.leaves.writes p hp with h | h | h | ⟨_, h, _⟩
    · exact H.off.2 p h
    · exact PoolEnv.gotApart_fresh H.rt.2.2.2.2.1 (.inl h)
    · exact PoolEnv.gotApart_fresh H.rt.2.2.2.2.1 (.inr h)
    · exact absurd h List.not_mem_nil

/-- **The state after `prove_execution`**, from what it leaves. -/
theorem pe_post {σ2 : RtState} {E2 : V.Env} {dt2 : Option GPowHdr} {rbl : List HeapBlock} {d2 : MachineData}
    (H : In V PR rt S σ0 E dt x PW program bl m0) (hS : Sc + CpuProve.frameSize ≤ S)
    (N : Now V rt S E dt σ0 m0 σ1 E1 dt1 hd d) (hrsp : rspOf d = base m0)
    (htop : TopologyAt (V.threads E1) d.dmem) (hrdi : reg d .rdi = reg m0 .rdi)
    (hrdx : reg d .rdx = base m0 + BitVec.ofNat 64 88) (hrcx : reg d .rcx = base m0 + BitVec.ofNat 64 384)
    (L : Leaves V rt Sc σ1 σ2 E1 E2 dt1 dt2 (InRegions [(reg d .rdi, 296), (reg d .rdx, 296), (reg d .rcx, 24)])
      hd rbl d d2) : Now V rt S E dt σ0 m0 σ2 E2 dt2 rbl d2 := by
  have hS1 : CpuProve.frameSize ≤ S := by omega
  refine ⟨Leaves.trans (m := m0) (m1 := d) (m2 := d2) (n1 := { m0 with dmem := d.dmem })
    (m' := { m0 with dmem := d2.dmem }) (Gv := []) (Gv1 := hd) (bl := hd) H.laws N.leaves (Eq.refl d.dmem) L
    H.rt.2.2.1 (fun b hb h0 ↦ hb.elim (fun h ↦ absurd h List.not_mem_nil) fun h ↦ H.laws.lines_live H.state b h h0)
    (fun _ h ↦ h) (fun p ⟨r, hr, hp⟩ ↦ ?_) (fun p hp ↦ (scratch_callee H.rt hS hrsp hp).1)
    (fun T hT ↦ ?_) (Eq.refl d2.dmem) ⟨fun _ _ ↦ rfl, fun p h h0 ↦
      L.post.1.2 p (fun hr ↦ ?_) (N.leaves.post.1.2 p h h0)⟩ H.df, L.df⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [hrdi] at hp
      exact .inl hp
    · rw [hrdx] at hp
      exact .inr (scratch_of_frame H.rt hS1 (o := 88) (n := 296) (by decide) hp)
    · rw [hrcx] at hp
      exact .inr (scratch_of_frame H.rt hS1 (o := 384) (n := 24) (by decide) hp)
  · rw [← N.leaves.threads T hT]
    exact htop
  · -- the callee releases what the function might take, and that is mapped
    rcases N.src_trans (fun _ h ↦ h) (hr.imp_right .inr) with hs | hs | hs
    · exact h (.inl hs)
    · rw [Option.isNone_iff_eq_none.mp hs] at h0
      cases h0
    · exact h (.inr hs)

/-- **The call of `prove_execution`**: the run moved to `80(%rsp)`, the lanes' `Vec` to `376(%rsp)`, then
`prove_execution`'s contract to `tail 67`. -/
theorem okRun_step {cell tb : BitVec 64} {off : Nat} (hp : Placed code k)
    (hpe : Form.ProveExecutionSpec V PR C XR rt Sc cell tb off x) (hon : V.On E cell tb off)
    (hS : Sc + CpuProve.frameSize ≤ S) (H : In V PR rt S σ0 E dt x PW program bl m0) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtC V E dt σ0 S k m0 okRun (OkP V XR rt S E dt σ0 m0 x program)
      g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtC V E dt σ0 S k m0
      (tail 67) (FinP V C rt S σ0 E dt m0 x program) g' st') ∨ AtAllocFailure st') st := by
  have hS1 : CpuProve.frameSize ≤ S := by omega
  have hfs : CpuProve.frameSize = 1024 := rfl
  have hreg : (okRun.envAt k g st.data).regions = frameRs m0 := mk_regions hA
  refine At2.walk hp hA (cuts := CpuProve.cuts) (jt := jumpTable code) wOkRun ⟨rfl, trivial⟩ ?_
  refine ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  have hptr : ∀ {r : Reg64} {o : Nat}, wOkRun.S0.reg r = some (.ptr 0 o) →
      reg st1.data r = base m0 + BitVec.ofNat 64 o := fun h ↦ by
    show st1.data.regs.get64 _ = _
    rw [hm.regs _ _ h]
    show (okRun.envAt k g st.data).base 0 + BitVec.ofInt 64 _ = _
    rw [base0 hreg]
    rfl
  have hrsp : rspOf st1.data = base m0 := by
    rw [show rspOf st1.data = reg st1.data .rsp from rfl, hptr (o := 0) (by decide +kernel)]
    exact BitVec.add_zero _
  have hrdx : reg st1.data .rdx = base m0 + BitVec.ofNat 64 88 := hptr (by decide +kernel)
  have hrcx : reg st1.data .rcx = base m0 + BitVec.ofNat 64 384 := hptr (by decide +kernel)
  have hrdi : reg st1.data .rdi = reg m0 .rdi := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi (.ptr 1 0) (by decide +kernel)]
    show (okRun.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (region1 hreg)]
    exact BitVec.add_zero _
  have hvar : ∀ {r : Reg64} {j : Nat}, wOkRun.S0.reg r = some (.var j) →
      reg st1.data r = g j := fun h ↦ hm.regs _ _ h
  have hrsi : reg st1.data .rsi = reg m0 .rsi :=
    (hvar (j := Reg64.rsi.idx) (by decide +kernel)).trans (hA.fixed.regs .rsi)
  have hr8 : reg st1.data .r8 = reg m0 .r8 :=
    (hvar (j := Reg64.r8.idx) (by decide +kernel)).trans (hA.fixed.regs .r8)
  have hr9 : reg st1.data .r9 = reg m0 .r9 :=
    (hvar (j := Reg64.r9.idx) (by decide +kernel)).trans (hA.fixed.regs .r9)
  have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, CpuProve.frameSize)]) (by decide +kernel)
  -- The run, moved: `[80, 376)` of the frame holds `[672, 968)`.
  have hcopy : CpuProve.copyOk wOkRun.S0 0 88 0 680 296 = true := by decide +kernel
  have hmove : ∀ i < 296, st1.data.dmem.get? (base m0 + BitVec.ofNat 64 88 + BitVec.ofNat 64 i) =
      st.data.dmem.get? (base m0 + BitVec.ofNat 64 680 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [addr_add, addr_add]
    exact (leaf_copy hm (region0 hreg) (region0 hreg) (by omega) (by omega) hcopy hi).1
  have hdf : st1.data.df = false := by
    obtain ⟨-, -, σ1, E1, dt1, ebl, kbl, N, -⟩ := id hA.p.1
    exact hm.df.trans N.df
  have hR := hA.p.1.move H hdf (hm.kept_ro hA.wf)
    (hso1.mono fun a h ↦ inLim_scratch H.rt hS1 hreg (by decide) h) hmove
  have hniche : fieldOf st1.data.dmem (base m0 + BitVec.ofNat 64 88) 0 ≠ 2 ^ 64 - 1 := by
    rw [fieldOf_move (N := 296) hmove (by decide)]
    exact hA.p.2
  obtain ⟨hr1, hr4, σ1, E1, dt1, ebl, kbl, N, htop, ⟨run, ks⟩, hrel, hle, hcap, hlanes, hkbl, hrun⟩ := hR
  cases run with
  | error e => exact absurd hrun.1 hniche
  | ok e =>
  obtain ⟨-, hexec, hshape⟩ := hrun
  -- The lanes' `Vec` at `376(%rsp)`.
  have hv : ∀ j < 3, fieldOf st1.data.dmem (base m0 + BitVec.ofNat 64 384) j = (g (20 + j)).toNat :=
    fun j hj ↦ by
      unfold fieldOf
      rw [addr_add]
      have : ∀ t < 8, findWrite 0 (384 + 8 * j + t) wOkRun.S0.mem = some (.var (20 + j), t) := by
        interval_cases j <;> decide +kernel
      exact frame_word hreg hm (by omega) this
  have hvec : XR.vecAt st1.data.dmem (base m0 + BitVec.ofNat 64 384) ks kbl := by
    unfold ExecRepr.vecAt
    rw [hv 0 (by decide), hv 1 (by decide), hv 2 (by decide)]
    exact ⟨hle, hcap, by simpa using hlanes, hkbl⟩
  have hPre := pe_pre H hS N hrsp htop ⟨hr1, hr4⟩ hexec hshape hvec hrdi hrsi hrdx hrcx hr8 hr9
  refine Eventually.mono (At2.callS (Stp := AtAllocFailure) (H' := CpuProve.NoH) hA hm hpc
    (Pc := Form.ProveExecutionPre V PR XR rt Sc σ1 E1 dt1 x program bl e ks ebl kbl (reg m0 .r9).toNat)
    (Qc := Form.ProveExecutionPost V C rt Sc σ1 E1 dt1 x program e ks ebl kbl (reg m0 .r9).toNat)
    (hpe σ1 E1 dt1 program bl e ks ebl kbl (reg m0 .r9).toNat (N.leaves.on _ _ _ hon) hrel) hPre rfl
    (B := tail 67) (P' := FinP V C rt S σ0 E dt m0 x program) (σ := []) (res := []) (resM := []) (p := 4)
    (lim := [(0, 0, CpuProve.frameSize)]) (clim := [(0, 88, 384), (0, 384, 408), (1, 0, 296)]) (cp := [])
    (Rc := fun a ↦ Out V E dt σ0 S m0 a ∨ Unm m0 a) (by decide +kernel) ?_)
    fun st2 h ↦ h.elim (fun h ↦ .inl ⟨_, h⟩) .inr
  intro st2 hq
  obtain ⟨σ2, E2, dt2, rbl, L, -, hres⟩ := hq
  have N2 := pe_post H hS N hrsp htop hrdi hrdx hrcx L
  have hth : V.threads E2 = V.threads E1 := L.threads _ htop
  have hnw1 := ((frame_facts H hS1).1 (reg m0 .rdi, 296) (by simp [frameRs])).1
  refine ⟨⟨L.post.2.2.2.1.mono fun a h ↦ ?_, fun a h ↦ h, fun r b n hr i hi h ↦
      not_ent h ((regions_ent H hS1 hreg hr).2 i hi),
      H.kept_call L.post.1.2 fun p hr ↦ N.src_trans (fun _ h ↦ h) (hr.imp_right .inr), L.post.1.1⟩,
    (fun c hc ↦ by cases hc), fresh2_none (by decide : (tail 67).rs.length ≤ 4),
    (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
    fun a h ↦ .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by decide +kernel)
      (h.elim id False.elim)),
    σ2, E2, dt2, rbl, withRun C (.ok e, ks), N2, N2.slot H, fun _ ↦ ⟨_, by rw [hth]; exact hrel, rfl⟩, ?_⟩
  · -- the callee's writes
    rcases h with h | h | (⟨r, hr, h⟩ | h | h | ⟨b, hb, h⟩) | h
    · exact .inr (.inl (H.src_out (N.leaves.own a h)))
    · exact .inr (.inl (.inl (.inr (.inl (scratch_callee H.rt hS hrsp h).2))))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [hrdi] at h
        exact .inl (inLim_res hreg (by decide) hnw1 h)
      · rw [hrdx] at h
        exact .inl (inLim_frame H hS1 hreg (o := 88) (n := 296) (by decide) h (by decide) (by decide))
      · rw [hrcx] at h
        exact .inl (inLim_frame H hS1 hreg (o := 384) (n := 24) (by decide) h (by decide) (by decide))
    · rcases N.leaves.writes a h with h | h | h | ⟨_, h, _⟩
      · exact .inr (.inl (.inl (.inr (.inr (.inl h)))))
      · exact .inr (.inl (.inl (.inl h)))
      · exact .inr (.inl (.inr h))
      · exact absurd h List.not_mem_nil
    · exact .inr (.inl (N2.table_out H h))
    · obtain ⟨i, hi, rfl⟩ := InRange.offset h
      exact .inr (.inl (H.src_out ((N.leaves.out.2 b hb).2.2 i hi)))
    · exact .inr (.inl (H.src_out (N.unm_src h)))
  · rw [hrdi] at hres
    rw [proveBytes_ok (C := withRun C (.ok e, ks)) ⟨hr1, hr4⟩ rfl]
    exact hres

end

/-- **`cpu::prove`'s contract on the one form**, from `execute_with`'s, `prove_execution`'s, `memcpy`'s and `free`'s. -/
theorem cpu_prove_spec [Host] {V : EnvVocab} {k : Nat} (hp : Placed code k) (hV : V.Laws) (hI : V.ImageKeeps)
    (hW : V.Swaps) {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {XR : ExecRepr Trace Block} {rt : Runtime}
    {S Sc : Nat} {cell tb : BitVec 64} {off : Nat} {x : Input} {PW : ProverAsm.Model.Execute.Plan → Prop}
    (hex : Form.ExecuteWithSpec V PR XR rt Sc cell tb off x PW)
    (hpe : Form.ProveExecutionSpec V PR C XR rt Sc cell tb off x) (hmc : MemcpySpec Sc) (hfree : FreeSpec rt Sc)
    (hS : Sc + 1024 ≤ S) : Form.CpuProveSpec V PR C rt S cell tb off x PW := by
  intro σ0 E dt program bl ρ hon _ m0 hpre
  have hρ : (reg m0 .r9).toNat = ρ := hpre.2.2.2.1
  subst hρ
  have hS' : Sc + CpuProve.frameSize ≤ S := hS
  have hS1 : CpuProve.frameSize ≤ S := by omega
  have H := In.of_pre hV hI hpre
  rw [show Kraken.label! cpuProveLabel = Host.addrOf k from hp.label (j := 0) rfl]
  refine Eventually.bind (entry_step (C := C) (XR := XR) hp hex hon hS' H) fun st h ↦ ?_
  rcases h with h | h | ⟨g, h⟩
  · exact .done _ (.inl h)
  · exact .done _ (.inr h)
  refine Eventually.bind (afterExec_step hp hmc hS' H h) fun st h ↦ ?_
  obtain ⟨g, h⟩ := h
  refine Eventually.bind (afterCopy_step hp h) fun st h ↦ ?_
  rcases h with ⟨g, h⟩ | ⟨g, h⟩
  · refine Eventually.bind (okRun_step hp hpe hon hS' H h) fun st h ↦ ?_
    rcases h with ⟨g, h⟩ | h
    · exact Eventually.mono (tail_step hp hS1 H (.inl rfl) h) fun _ h ↦ .inl h
    · exact .done _ (.inr h)
  · refine Eventually.bind (errRun_step (C := C) hp hfree hW hS' H h) fun st h ↦ ?_
    rcases h with h | ⟨g, h⟩
    · exact .done _ (.inl h)
    · exact Eventually.mono (tail_step hp hS1 H (.inr rfl) h) fun _ h ↦ .inl h

#guard_axioms pe_pre
#guard_axioms pe_post
#guard_axioms okRun_step
#guard_axioms cpu_prove_spec

end

end ProverX64V3Clmul.Shim.CpuForm
