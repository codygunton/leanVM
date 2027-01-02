module

public import ProverX64V3Clmul.Execute.ExecOnce.EarlyNarrow
public import ProverAsm.Contract.Prove.FaultRun
public import ProverX64V3Clmul.Execute.ExecOnce.OnceTotal
public import ProverX64V3Clmul.Execute.ExecOnce.SegRunLanes
import ProverX64V3Clmul.Execute.ExecOnce.EarlyPost
import ProverAsm.Contract.Prove.ReadyVocab
import ProverAsm.Model.End.ReprBare
import ProverX64V3Clmul.Execute.WalkMem.BareFoot
import ProverAsm.Contract.Prove.HoldShared
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): from the entry to the return, for a run that fails

`OnceTotal.lean` is for a run whose serial walk halts. Here it fails with `e` (`RunFails`): the walk does, or the main frame is too large. A call of `execute_once` returns the error, or `None` if it has segments.

- `LostAt`: the one end that is no return and no stop. `execute_once` hands the lanes' `Vec` back, so after an error its pointer must be aligned and not null. Where the contracts of `segments::run` and `walk::<Mem>` say it
  (`L`: `SegRunInLanes`, `WalkMemInLanes`), there is no such end. Without that clause it is an end, though by reading the code never comes there;
- `walk_shared_err`: `walk_shared` with the error;
- `back_seg_fault`, `back_walk_fault`: from the call of `segments::run`, or of `walk::<Mem>`, to the return;
- **`once_known_fault`**: from the entry to the return;
- `back_seg_fault_fact`, `back_walk_fault_fact`, **`once_known_fault_fact`**: the same with `TOPOLOGY` set at a return with the error of the walk, also where the entry did not have it.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr callRepr_name callRepr_bare)

section
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks)
open ProverAsm.Model.Execute (Plan WalkState Stop ExecError)
open ProverAsm.Model.Hints (GPow babyTable)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt TableMem TableStep tableNew tableLabel tableBytes)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun (ErrAt ErrIs)
open LeanVM.Semantics (LeanIsaProgram)

@[expose] public section

/-- **`execute_once`'s run came back with an error, and the lanes' `Vec` has a null or unaligned pointer**: `st` is past the call of `segments::run` (1230) or of `walk::<Mem>` (1250) in the call of
`execute_once` from `m`, whose code is at `k`. The `Vec` is the caller's, at the R9 of `m`.
The call's result is in memory, at RSP + 208, and it is the run's error `e`: its `pc` and its fault. -/
def LostAt [Host] (k : Nat) (e : ExecError) (m : MachineData) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 1230) ∨ st.pc = Host.addrOf (k + 1250)) ∧ ErrIs st.data.dmem (rspOf st.data + 208#64) e ∧ ∃ hk n, VecHdrAt st.data.dmem (reg m .r9) hk n ∧ ¬ (hk.ptr ≠ 0 ∧ hk.ptr.toNat % 8 = 0)

end

/-- The error in memory is each one with its `pc` and code: memory has these two alone. -/
private theorem errIs_code {d : DataMem} {a : BitVec 64} {e e' : ExecError} (h : e'.pc = e.pc ∧ e'.fault.code = e.fault.code) (hi : ErrIs d a e') : ErrIs d a e := by
  obtain ⟨pc, f⟩ := e
  obtain ⟨pc', f'⟩ := e'
  obtain ⟨rfl, hc⟩ := h
  have ht : SegWalk.faultTag f' = SegWalk.faultTag f := by
    revert hc
    cases f <;> cases f' <;> simp [ProverAsm.Model.Execute.Fault.code, SegWalk.faultTag]
  exact ⟨hi.1.trans ht, hi.2⟩

variable [Host] {tb cell : BitVec 64} {off S T : Nat} {σs r : RtState} {ms m m' : MachineData} {w0 : DataMem} {H1 : BitVec 64 → Prop} {rt : Runtime} {K : MemWalkKit}
  {plan : Plan} {prog : LeanIsaProgram} {s : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {stop : Stop} {bl : List Region} {t : Option GPowHdr}

/-- **`walk::<Mem>`'s return with an error in the shared memory's words**: the step, and the error. The proof is `walk_shared`'s, whose statement leaves the error out. -/
private theorem walk_shared_err {e : ProverAsm.Model.Execute.ExecError} (hw : ProverAsm.Model.Execute.walk plan stop s.2.2 s.1 s.2.1 = .error e) (hpre : WalkMemPre K rt (S + 2448) r plan prog s es stop bl t m) (h1 : (onceVocab tb cell off σs ms w0).whole.Sh.At r m.dmem H1)
    (hT : TopologyAt T m.dmem) (hoff : ∀ q, HeldMem r H1 q → ¬ scratchRet m (S + segRunFrame) q ∧ ¬ WalkW m bl q)
    (h : WalkMemPost K rt (S + 2448) r plan prog s es stop bl m m') :
    ∃ r' H1' bl' eb, SegRunStep (onceVocab tb cell off σs ms w0).whole rt S r r' H1 H1' T bl (bl' ++ eb) m m' ∧
      ErrAt m'.dmem (reg m .rdi) eb ∧ ErrIs m'.dmem (reg m .rdi) e ∧ RunTaken m'.dmem (reg m .rcx) ∧
      ∃ (hm : MemHdrs) (y : ProverAsm.Model.Execute.Mem GPow) (hk : VecHdr) (n : Nat), MemFullAt m'.dmem (reg m .rdx) hm y ∧ VecHdrAt m'.dmem (reg m .r8) hk n ∧
        bl' = hm.blocks y ++ hk.block lanesBytes := by
  obtain ⟨⟨r', bl', eb, tn, t', hp, hdf, hown, hsw, hdj, hhand, htab, hres⟩, hhole⟩ := h
  have eS : S + 2448 + walkFrame = S + segRunFrame := by
    show S + 2448 + walkFrame = S + (2448 + walkFrame)
    omega
  rw [eS] at hp hhand
  obtain ⟨hr1, hkT⟩ := id h1
  obtain ⟨Ha, Hb, hra, ⟨t0, hta, hHb, hoffb⟩, hdis, hHab⟩ := id hr1
  obtain ⟨⟨M, hrs, hHa⟩, hoffa, -, -⟩ := id hra
  obtain ⟨ht1, ht2, rfl, ht4⟩ := htab t0 hta
  obtain ⟨hsave, hinv, hla', hsame, -, hgot', hth⟩ := id hp
  have hla := hpre.rt.2.2.1
  -- a block of the call's is written, and its bytes are not held
  have blW : ∀ {q}, InRegions bl q → WalkW m bl q := fun ⟨b, hb, hq⟩ ↦ ⟨b, List.mem_append_right _ hb, hq⟩
  have held : ∀ q, H1 q → (m.dmem.get? q).isSome ∧ ¬ r.own q ∧ ¬ InRegions bl q ∧ ¬ WalkW m bl q ∧ ¬ scratchRet m (S + segRunFrame) q := fun q hq ↦
    have h2 := (onceVocab tb cell off σs ms w0).whole.Sh.off h1 q hq
    ⟨h2.1, h2.2.1, fun hx ↦ (hoff q (.inl hq)).2 (blW hx), (hoff q (.inl hq)).2, (hoff q (.inl hq)).1⟩
  -- the bytes of the blocks that the call names
  have new : ∀ b ∈ bl' ++ eb ++ tableNew t0 t', ∀ q, InRange b.1 b.2 q → r.own q ∨ (m.dmem.get? q).isNone ∨ InRegions bl q := fun b hb q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    exact (hhand b hb).elim (fun hx ↦ .inr (.inr ⟨b, hx, hq⟩)) fun hx ↦ (hx.2.2 i hi).1
  have new_off : ∀ {q}, H1 q → ¬ (r.own q ∨ (m.dmem.get? q).isNone ∨ InRegions bl q) := fun {q} hq hx ↦ by
    obtain ⟨a1, a2, a3, -⟩ := held q hq
    exact hx.elim a2 fun hx ↦ hx.elim (fun hx ↦ isNone_absurd a1 hx) a3
  have tnew : ∀ {q}, InRegions (tableNew t0 t') q → r.own q ∨ (m.dmem.get? q).isNone ∨ InRegions bl q := fun {q} ⟨b, hb, hq⟩ ↦ new b (List.mem_append_right _ hb) q hq
  have src : ∀ {q}, r.own q ∨ (m.dmem.get? q).isNone ∨ InRegions bl q → Source r m (segRunFrees (onceVocab tb cell off σs ms w0).whole r H1 bl m) q := fun hq ↦
    hq.imp_right (·.imp_right fun ⟨b, hb, hx⟩ ↦ ⟨b, .inl hb, hx⟩)
  have inA : ∀ {q}, Ha q → H1 q := fun hq ↦ (hHab _).mpr (.inl hq)
  have inT : ∀ {q}, TableMem t0 q → H1 q := fun hq ↦ (hHab _).mpr (.inr ((hHb _).mpr hq))
  have aT : ∀ {q}, Ha q → ¬ TableMem t' q := fun {q} hq hx ↦
    (tableMem_step ht2 hx).elim (fun hx ↦ hdis q hq ((hHb q).mpr hx)) fun hx ↦ new_off (inA hq) (tnew hx)
  -- the ready state is as it was
  have sameA : ∀ q, Ha q → m'.dmem.get? q = m.dmem.get? q := fun q hq ↦ hsame q fun hx ↦ by
    obtain ⟨a1, a2, -, a4, a5⟩ := held q (inA hq)
    rcases hx with hx | hx | (hx | hx) | hx
    · exact a2 hx
    · exact a5 (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))
    · exact a4 hx
    · exact aT hq hx
    · exact isNone_absurd a1 hx
  have liveOld : ∀ b ∈ r.live, ∀ q, H1 q → InRange b.1 b.2 q → b ∈ r'.live := fun b hb q hq hin ↦
    (hsw b).mpr (.inl ⟨hb, fun hx ↦ (held q hq).2.2.1 ⟨b, hx, hin⟩⟩)
  have hra' : (readyShared tb cell off σs ms).At r' m'.dmem Ha := by
    refine (readyShared tb cell off σs ms).step hra hth hla' sameA (fun q hq hx ↦ new_off (inA hq) (hown q hx)) (fun b hb ⟨q, hq, hin⟩ ↦ liveOld b hb q (inA hq) hin) fun b hb ↦ ?_
    rcases (hsw b).mp hb with hb | hb
    · exact .inl hb.1
    · exact .inr fun ⟨q, hq, hin⟩ ↦ new_off (inA hq) (new b hb q hin)
  have hrt' : RtAt rt r' m'.dmem := ⟨hinv, hla', hgot'⟩
  have offT : ∀ q, TableMem t' q → (m'.dmem.get? q).isSome ∧ ¬ r'.own q ∧ GotApart q 1 := fun q hq ↦ by
    obtain ⟨c1, c2, c3, c4, c5⟩ := id ht1
    rcases hq with hq | ⟨g, rfl, b, hb, hin⟩
    · obtain ⟨i, hi, rfl⟩ := range_offset hq
      exact ⟨c1 i hi, c3 _ ⟨_, List.mem_singleton_self _, hq⟩, c4.at_byte hq⟩
    · obtain ⟨-, -, -, hbl, -⟩ := c5
      exact live_off hrt' (hbl b hb).1 hin
  let H1' : BitVec 64 → Prop := fun q ↦ Ha q ∨ TableMem t' q
  have hstate : (readyVocab tb cell off σs ms).Sh.At r' m'.dmem H1' := ⟨Ha, TableMem t', hra', ⟨t', ht1, fun _ ↦ Iff.rfl, offT⟩, fun q hq hx ↦ aT hq hx, fun _ ↦ Iff.rfl⟩
  have from' : ∀ {q}, H1' q → H1 q ∨ (r.own q ∨ (m.dmem.get? q).isNone ∨ InRegions bl q) := fun hq ↦
    hq.elim (fun hq ↦ .inl (inA hq)) fun hq ↦ (tableMem_step ht2 hq).imp inT tnew
  -- a built `TABLES`, the count and the pool
  have hkT' : TablesKept w0 r' m'.dmem H1' := by
    refine ⟨fun hb ↦ ?_, .of_state hstate (hkT.2.words.trans (hrs.wordsStay fun q hq ↦ sameA q ((hHa q).2 hq)))⟩
    obtain ⟨k1, k2⟩ := hkT.1 hb
    have eg : gPowBlocks m.dmem = gPowBlocks w0 := gPowBlocks_same fun i hi ↦ (k1 _ (.inl (inRange_offset hi))).2
    have tA : ∀ p, TablesMem w0 p → Ha p := fun p hp ↦ (hHa p).mpr (hp.symm.imp (fun hx ↦ hrs.tablesMem p (eg ▸ hx)) (stat_ready (l := (gPowTablesLabel, 56)) (by decide +kernel)))
    exact ⟨fun p hp ↦ ⟨.inl (tA p hp), (sameA p (tA p hp)).trans (k1 p hp).2⟩, fun b hb ↦
      ⟨liveOld b (k2 b hb).1 b.1 (k1 b.1 (.inr ⟨b, hb, inRange_self (k2 b hb).2⟩)).1 (inRange_self (k2 b hb).2), (k2 b hb).2⟩⟩
  -- a live block at the end that has a held byte
  have liveHeld : ∀ b ∈ r'.live, Meets H1' b → (b ∈ r.live ∧ Meets H1 b) ∨ ∀ q, InRange b.1 b.2 q → r.own q ∨ (m.dmem.get? q).isNone ∨ InRegions bl q :=
    fun b hb ⟨q, hq, hin⟩ ↦ by
      rcases (hsw b).mp hb with ⟨hb, hn⟩ | hb
      swap
      · exact .inr (new b hb)
      refine .inl ⟨hb, q, (from' hq).resolve_right fun hx ↦ ?_, hin⟩
      obtain ⟨i, hi, rfl⟩ := range_offset hin
      rcases hx with hx | hx | ⟨c, hc, hx⟩
      · exact hla.1 b hb i hi hx
      · exact isNone_absurd ((hla.2.2 b hb).1 i hi) hx
      · exact hn (liveApart_eq hla hb (hpre.live c hc).1 hin hx ▸ hc)
  have grow : ∀ q, HeldMem r' H1' q → HeldMem r H1 q ∨ Source r m (segRunFrees (onceVocab tb cell off σs ms w0).whole r H1 bl m) q := fun q hq ↦ by
    rcases hq with hq | ⟨b, hb, hm, hin⟩
    · exact (from' hq).imp .inl src
    · exact (liveHeld b hb hm).imp (fun hx ↦ .inr ⟨b, hx.1, hx.2, hin⟩) fun hx ↦ src (hx q hin)
  have wr : ∀ {q}, WalkW m bl q ∨ TableMem t' q → (WalkW m bl q ∨ HeldMem r H1 q ∨ ∃ b, segRunFrees (onceVocab tb cell off σs ms w0).whole r H1 bl m b ∧ InRange b.1 b.2 q) ∨
      r.own q ∨ (m.dmem.get? q).isNone := fun {q} hq ↦ by
    rcases hq with hq | hq
    · exact .inl (.inl hq)
    · rcases tableMem_step ht2 hq with hq | hq
      · exact .inl (.inr (.inl (.inl (inT hq))))
      · rcases tnew hq with hq | hq | hq
        · exact .inr (.inl hq)
        · exact .inr (.inr hq)
        · exact .inl (.inl (blW hq))
  refine ⟨r', H1', bl', eb, {
    step := {
      post := ⟨⟨hsave.1, fun q hq ↦ hsave.2 q fun hx ↦ hq (hx.imp_right fun ⟨b, hb, hin⟩ ↦ ⟨b, .inl hb, hin⟩)⟩, hinv, hla', fun q hq ↦ hsame q fun hx ↦ hq ?_, fun q hq ↦
        (hown q hq).imp_right (·.imp_right fun hx ↦ .inl (blW hx)), hgot'⟩
      own := fun q hq ↦ src (hown q hq)
      live := fun b hb ↦ ((hsw b).mp hb).imp (·.1) fun hx i hi ↦ src (new b hx _ (inRange_offset hi))
      keeps := fun b hb hn ↦ (hsw b).mpr (.inl ⟨hb, fun hx ↦ hn (.inl hx)⟩)
      df := hdf
      hole := hhole
      state := ⟨hstate, hkT'⟩
      grow := grow
      next := grow
      nextFrees := fun b hb ↦ (liveHeld b hb.1 hb.2).imp .inr fun hx i hi ↦ src (hx _ (inRange_offset hi)) }
    threads := ⟨congrFun hth.1 0, fun hu ↦ ⟨hth, fun hu' ↦ hu (ProverAsm.Runtime.WordAt.of_agree hu' fun i hi ↦ ?_)⟩⟩
    topo := ProverX64V3Clmul.Runtime.TopologyAt.of_agree hT fun i hi ↦ sameA _ ((hHa _).mpr (.inr (stat_ready (l := (topologyLabel, 24)) (by decide +kernel)
      (inRange_offset (by unfold topoBytes at hi; omega)))))
    out := ⟨?_, fun b hb ↦ ?_⟩
    apart := ⟨fun b hb ↦ hdj.1 b (List.mem_append_left _ hb), (List.pairwise_append.mp hdj.2).1⟩
    stack := fun b hb i hi hx ↦ ?_ }, ?_⟩
  · rcases hx with hx | hx | hx | hx
    · exact .inl hx
    · exact .inr (.inl hx)
    · rcases wr hx with hx | hx | hx
      · exact .inr (.inr (.inl hx))
      · exact .inl hx
      · exact .inr (.inr (.inr hx))
    · exact .inr (.inr (.inr hx))
  · rw [ProverAsm.Runtime.add_ofNat_add]
    exact (sameA _ ((hHa _).mpr (.inr (stat_ready (l := (poolLabel, 16)) (by decide +kernel) (inRange_offset (by show 8 + i < 16; omega)))))).symm
  · refine (List.pairwise_append.mp hdj.2).1.imp_of_mem fun {a b} ha hb hap e ↦ ?_
    subst e
    have := (hla'.2.2 a ((hsw a).mpr (.inr (List.mem_append_left _ ha)))).2.2.2.2.1
    unfold Apart at hap
    omega
  · have hl := (hsw b).mpr (.inr (List.mem_append_left _ hb))
    refine ⟨(hla'.2.2 b hl).2.2.2.2.1, hl, fun ⟨q, hq, hin⟩ ↦ ?_, fun i hi ↦ src (new b (List.mem_append_left _ hb) _ (inRange_offset hi))⟩
    have hn := new b (List.mem_append_left _ hb) q hin
    rcases hq with hq | hq
    · exact new_off (inA hq) hn
    · rcases tableMem_step ht2 hq with hq | ⟨c, hc, hx⟩
      · exact new_off (inT hq) hn
      · have hap := (List.pairwise_append.mp hdj.2).2.2 b hb c hc
        exact Fragment.not_apart (hdj.1 b (List.mem_append_left _ hb)) (hdj.1 c (List.mem_append_right _ hc)) hin hx hap
  · rcases hhand b (List.mem_append_left _ hb) with hb' | hb'
    · have := (hpre.wOk _ (blW ⟨b, hb', inRange_offset hi⟩)).2.1
      rw [eS] at this
      exact this hx
    · exact (hb'.2.2 i hi).2.2 hx
  · rw [hw] at hres
    exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.2⟩

end

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverAsm.Model.End
open ProverAsm.Model.Execute (WalkState Plan ExecError)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (run0 startMem)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld WalkW lanesBytes)
open LeanVM.Semantics (LeanIsaProgram)

public section

variable [Host] {tb cell : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData} {w0 w : DataMem} {Z : BitVec 64 → Prop} {σ0 σ r : RtState} {m0 m : MachineData}
  {rt : Runtime} {S k T : Nat} {H Hq : BitVec 64 → Prop} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool} {Stp : MachineState → Prop}
  {t : Option Hints.GPowHdr} {st : MachineState} {wb : List Region} {tp : Bool}

/-- `back_seg_fault_tight_from` with `TOPOLOGY` set at a return with the error. -/
theorem back_seg_fault_fact [CallShape] {L : Prop} {Block : Type} {e : ExecError} {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed code k)
    (h : ExecuteOncePre ((onceVocab tb cell off σs ms w0).whole.topoIf tp) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x program bl true m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0) (hP : ProgramLaws callRepr) (hC : LabsRo Z σ0 m0)
    (hf : FaultRun x program m1 e) (hout : SameOutside m.dmem w InTopo) (htop : ∀ q, InTopo q → HeldMem σ H q) (hT : tp = true → TopologyAt T w)
    (h2 : ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl true
      { m with dmem := w })
    (hlv : EntryLive (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hlb : EoLabs (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (b1 : (callVocab tb cell off σs ms w0 σ H m h.base.histPre w).Sh.At r st.data.dmem Hq)
    (hc : RealCall k (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })
      (program.decoded.compiled program.decoded.hints) program.decoded.witness wb x.prog x.input.word0 x.input.word1 rt S T (HeapByte Z σ0 m0)
      (fun R bl ↦ CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t st.data R bl ∧
        TightAt R (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams st.data) true r Hq t st)
    (hfree : FreeSpec rt (S + segRunFrame)) {Sf kr km : Nat} (hfs : FreeSpec rt Sf) (hSf : Sf + 64 ≤ S + segRunFrame)
    (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    (hseg : SegRunInAnd (fun d a b ↦ L → WalkMem.LanesOnErr d a b) Stp (onceVocab tb cell off σs ms w0).whole rt S (HeapByte Z σ0 m0)
      fun plan T s r t m1 R bl ↦ plan = (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 ∧ s = seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1 ∧ NoWrap (reg m1 .rsi) 48 ∧
        CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t m1 R bl ∧ TightAt R plan x.prog s.2.1.streams m1) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      OnceFactPost ((onceVocab tb cell off σs ms w0).whole.topoIf tp) TopologySet (faultRun e) (faultRepr Block) rt (S + segRunFrame + frameSize) σ H program true
        m st'.data) ∨ Stp st' ∨ (¬ L ∧ LostAt k e m st')) st := by
  obtain ⟨d0, pb, bl1, hd0, -, ⟨hk, hvk, g, P, st0, B0, F, rest, n1, n2, n3, hA, hm, hd, hrt, hb, rfl, hB, hN, hrest⟩, ⟨hpc, hret⟩, hpre, hsh⟩ := hc
  obtain ⟨hs2, hm2, hb0⟩ := back_facts h.base hout htop h2
  have he := (entry_of_shared h2 hsp hv hO hP callRepr_name).1
  have hbuf := hb0 hk 0 hvk
  rw [hbuf] at hb hpre hsh
  -- the shared memory at the call
  obtain ⟨⟨H1, h1, hla, h3, h4⟩, hx1, hx2⟩ := b1
  have hTn : tp = true → ∃ T, TopologyAt T st.data.dmem := fun e ↦ ⟨T, topo_at_call (h0 := h.base.histPre) (hT e) ⟨⟨H1, h1, hla, h3, h4⟩, hx1, hx2⟩⟩
  have hheld : ∀ q, HeldMem r H1 q → Hq q := fun q hq ↦ (h4.held q).2 (.inl hq)
  have est : st = ⟨st.data, Kraken.label! segRunLabel⟩ := by rw [← hpc]
  rw [est]
  have hnwp : NoWrap (reg st.data .rsi) 48 := by
    rw [hd.rsi]
    exact (he.ok.frame_clean.sub (show 600 + 48 ≤ frameSize + 8 by decide) (by decide)).1
  refine (hseg _ r H1 _ _ T _ _ t st.data ⟨hpre, ⟨rfl, rfl, hnwp, hsh⟩, h1, fun q hq ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩).bind fun st2 hst ↦ ?_
  · have hown : (view r Hq fun _ ↦ False).own q := .inr (.inl (.inl (hheld q hq)))
    exact he.ok.not_scratchRet_of_heapish (hrt.own q hown) (he.ok.scratch_sub hd.rsp hx)
  · exact (wOwn_call he hlv hrt hd hb q hx).1 (.inr (.inl (.inl (hheld q hq))))
  rcases hst with ⟨hpc2, hsp2, ⟨r', H1', bl', eb, hstep, res, hloops, hres⟩, hlan⟩ | hst
  swap
  · exact .done _ (.inr (.inl hst))
  rw [hret] at hpc2
  have hSer : startMem GPow (onePlan program) (x.input.word0, x.input.word1) = .ok m1 := hf.start
  have hstart : seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1 =
      (m1, run0 (onePlan program), #[]) := seedState_start hSer
  rcases res with e' | ⟨_ | y'⟩
  · -- the error is the serial walk's
    obtain ⟨hae, hie, htk, hM, y0, hk', n', hMf, hv', rfl⟩ := hres
    have hloops' := hloops
    rw [show (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }).mf = program.decoded.mainFrame from rfl,
      hstart] at hloops'
    replace hie := errIs_code (hf.seg_code hv hsp hloops') hie
    by_cases hal : hk'.ptr ≠ 0 ∧ hk'.ptr.toNat % 8 = 0
    swap
    · refine .done _ (.inr (.inr ⟨fun hL ↦ hal (((hlan hL).form hae).of_hdr hv'), .inl hpc2, ?_, hk', n', ?_, hal⟩))
      · rw [show rspOf st2.data + 208#64 = reg st.data .rdi by rw [hsp2, hd.rsp, hd.rdi, BitVec.add_assoc]; rfl]
        exact hie
      have hv2 := hv'
      rw [hd.r8] at hv2
      exact hv2
    exact (seg_post_err_topology (Block := Block) (Rel := faultRunAny e) (topoIf_stable (whole_stable _)) h hm2 hs2 rfl hpl he hlv hlb hC hfree hfs hSf hkr hkm
      (fun _ ↦ False.elim) hA hm hd hrt hb hB hN hrest (ExecVocab.topoIf_entry h1 hTn) hla h3 h4.topoIf rfl hstep.topoIf hpc2 hsp2 hMf hv' htk hae hie hal fun _ ↦ .inr rfl).mono fun _ ⟨a1, a2, a3, a4⟩ ↦ .inl ⟨a1, a2, .inl ⟨post_fault a3, a4⟩⟩
  · -- `Ok(false)`
    obtain ⟨rfl, ⟨z, es', hz⟩, ht0, ht1⟩ := hres
    rw [List.append_nil] at hstep
    exact (seg_post_none (Block := Block) (Rel := OnceRel.none (faultRunAny e)) (topoIf_stable (whole_stable _)) h hm2 hs2 rfl hpl he hlv hlb hC hfree hfs hSf hkr hkm
      (fun _ ↦ False.elim) hA hm hd hrt hb hB hN hrest (ExecVocab.topoIf_entry h1 hTn) hla h3 h4.topoIf rfl hstep.topoIf hpc2 hsp2 (heldRows_fixed _) hz ⟨ht0, ht1⟩ ⟨.inl ⟨rfl, rfl⟩, rfl⟩).mono fun _ ⟨a1, a2, a3⟩ ↦ .inl ⟨a1, a2, .inr (post_fault_none a3)⟩
  · -- `Ok(true)` is not possible
    obtain ⟨-, ⟨rows, hrows, -⟩, -⟩ := hres
    rw [show (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }).mf = program.decoded.mainFrame from rfl,
      hstart] at hrows
    exact absurd hrows (hf.seg_none hv hsp)

/-- **`back_seg_fault_tight` for each `tp`**: with `TOPOLOGY` set at the entry (`tp = true`) it is set at the return. `hT`: it is set after the dispatch. -/
theorem back_seg_fault_tight_from [CallShape] {L : Prop} {Block : Type} {e : ExecError} {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed code k)
    (h : ExecuteOncePre ((onceVocab tb cell off σs ms w0).whole.topoIf tp) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x program bl true m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0) (hP : ProgramLaws callRepr) (hC : LabsRo Z σ0 m0)
    (hf : FaultRun x program m1 e) (hout : SameOutside m.dmem w InTopo) (htop : ∀ q, InTopo q → HeldMem σ H q) (hT : tp = true → TopologyAt T w)
    (h2 : ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl true
      { m with dmem := w })
    (hlv : EntryLive (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hlb : EoLabs (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (b1 : (callVocab tb cell off σs ms w0 σ H m h.base.histPre w).Sh.At r st.data.dmem Hq)
    (hc : RealCall k (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })
      (program.decoded.compiled program.decoded.hints) program.decoded.witness wb x.prog x.input.word0 x.input.word1 rt S T (HeapByte Z σ0 m0)
      (fun R bl ↦ CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t st.data R bl ∧
        TightAt R (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams st.data) true r Hq t st)
    (hfree : FreeSpec rt (S + segRunFrame)) {Sf kr km : Nat} (hfs : FreeSpec rt Sf) (hSf : Sf + 64 ≤ S + segRunFrame)
    (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    (hseg : SegRunInAnd (fun d a b ↦ L → WalkMem.LanesOnErr d a b) Stp (onceVocab tb cell off σs ms w0).whole rt S (HeapByte Z σ0 m0)
      fun plan T s r t m1 R bl ↦ plan = (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 ∧ s = seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1 ∧ NoWrap (reg m1 .rsi) 48 ∧
        CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t m1 R bl ∧ TightAt R plan x.prog s.2.1.streams m1) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ExecuteOncePost ((onceVocab tb cell off σs ms w0).whole.topoIf tp) (faultRun e) (faultRepr Block) rt (S + segRunFrame + frameSize) σ H program true
        m st'.data) ∨ Stp st' ∨ (¬ L ∧ LostAt k e m st')) st :=
  (back_seg_fault_fact (tp := tp) hpl h hsp hv hO hP hC hf hout htop hT h2 hlv hlb b1 hc hfree hfs hSf hkr hkm hseg).mono fun _ ↦ Or.imp_left fun ⟨a1, a2, a3⟩ ↦ ⟨a1, a2, a3.post⟩


/-- **`back_seg_fault` where the contract of `segments::run` is only for calls with few shared reads** (`TightAt`). -/
theorem back_seg_fault_tight [CallShape] {L : Prop} {Block : Type} {e : ExecError} {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed code k)
    (h : ExecuteOncePre (onceVocab tb cell off σs ms w0).whole Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x program bl true m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0) (hP : ProgramLaws callRepr) (hC : LabsRo Z σ0 m0)
    (hf : FaultRun x program m1 e) (hout : SameOutside m.dmem w InTopo) (htop : ∀ q, InTopo q → HeldMem σ H q)
    (h2 : ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl true
      { m with dmem := w })
    (hlv : EntryLive (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hlb : EoLabs (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (b1 : (callVocab tb cell off σs ms w0 σ H m h.histPre w).Sh.At r st.data.dmem Hq)
    (hc : RealCall k (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })
      (program.decoded.compiled program.decoded.hints) program.decoded.witness wb x.prog x.input.word0 x.input.word1 rt S T (HeapByte Z σ0 m0)
      (fun R bl ↦ CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t st.data R bl ∧
        TightAt R (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams st.data) true r Hq t st)
    (hfree : FreeSpec rt (S + segRunFrame)) {Sf kr km : Nat} (hfs : FreeSpec rt Sf) (hSf : Sf + 64 ≤ S + segRunFrame)
    (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    (hseg : SegRunInAnd (fun d a b ↦ L → WalkMem.LanesOnErr d a b) Stp (onceVocab tb cell off σs ms w0).whole rt S (HeapByte Z σ0 m0)
      fun plan T s r t m1 R bl ↦ plan = (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 ∧ s = seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1 ∧ NoWrap (reg m1 .rsi) 48 ∧
        CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t m1 R bl ∧ TightAt R plan x.prog s.2.1.streams m1) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ExecuteOncePost (onceVocab tb cell off σs ms w0).whole (faultRun e) (faultRepr Block) rt (S + segRunFrame + frameSize) σ H program true
        m st'.data) ∨ Stp st' ∨ (¬ L ∧ LostAt k e m st')) st :=
  back_seg_fault_tight_from (tp := false) hpl h hsp hv hO hP hC hf hout htop nofun h2 hlv hlb b1 hc hfree hfs hSf hkr hkm hseg

/-- **From the call of `segments::run` to `execute_once`'s return**, for a run that fails (`back_seg` for one that halts). `h2`, `hlv`, `hlb`, `b1`, `hc`: what `seed_run` gives at the call;
`hC`, `hfree` to `hkm`: what the code past the call takes; `hseg`: the contract of the call. -/
theorem back_seg_fault [CallShape] {L : Prop} {Block : Type} {e : ExecError} {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed code k)
    (h : ExecuteOncePre (onceVocab tb cell off σs ms w0).whole Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x program bl true m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0) (hP : ProgramLaws callRepr) (hC : LabsRo Z σ0 m0)
    (hf : FaultRun x program m1 e) (hout : SameOutside m.dmem w InTopo) (htop : ∀ q, InTopo q → HeldMem σ H q)
    (h2 : ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl true
      { m with dmem := w })
    (hlv : EntryLive (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hlb : EoLabs (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (b1 : (callVocab tb cell off σs ms w0 σ H m h.histPre w).Sh.At r st.data.dmem Hq)
    (hc : RealCall k (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })
      (program.decoded.compiled program.decoded.hints) program.decoded.witness wb x.prog x.input.word0 x.input.word1 rt S T (HeapByte Z σ0 m0)
      (fun R bl ↦ CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t st.data R bl ∧
        TightAt R (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams st.data) true r Hq t st)
    (hfree : FreeSpec rt (S + segRunFrame)) {Sf kr km : Nat} (hfs : FreeSpec rt Sf) (hSf : Sf + 64 ≤ S + segRunFrame)
    (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    (hseg : SegRunInAnd (fun d a b ↦ L → WalkMem.LanesOnErr d a b) Stp (onceVocab tb cell off σs ms w0).whole rt S (HeapByte Z σ0 m0)
      fun plan T s r t m1 R bl ↦ plan = (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 ∧ s = seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1 ∧ NoWrap (reg m1 .rsi) 48 ∧
        CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t m1 R bl) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ExecuteOncePost (onceVocab tb cell off σs ms w0).whole (faultRun e) (faultRepr Block) rt (S + segRunFrame + frameSize) σ H program true
        m st'.data) ∨ Stp st' ∨ (¬ L ∧ LostAt k e m st')) st :=
  back_seg_fault_tight hpl h hsp hv hO hP hC hf hout htop h2 hlv hlb b1 hc hfree hfs hSf hkr hkm
    (fun R r H plan prog T s bl t m ⟨a, ⟨b1, b2, b3, b4, _⟩, c⟩ ↦ hseg R r H plan prog T s bl t m ⟨a, ⟨b1, b2, b3, b4⟩, c⟩)

/-- `back_walk_fault_from` with `TOPOLOGY` set at a return with the error. -/
theorem back_walk_fault_fact [CallShape] {L : Prop} {Dw : (BitVec 64 → Prop) → List Region → Prop} {Block : Type} {e : ExecError} {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed code k)
    (h : ExecuteOncePre ((onceVocab tb cell off σs ms w0).whole.topoIf tp) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x program bl false m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0) (hP : ProgramLaws callRepr) (hC : LabsRo Z σ0 m0)
    (hf : FaultRun x program m1 e) (hout : SameOutside m.dmem w InTopo) (htop : ∀ q, InTopo q → HeldMem σ H q) (hT : TopologyAt T w)
    (h2 : ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl false
      { m with dmem := w })
    (hlv : EntryLive (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hlb : EoLabs (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (b1 : (callVocab tb cell off σs ms w0 σ H m h.base.histPre w).Sh.At r st.data.dmem Hq)
    (hc : RealCall k (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })
      (program.decoded.compiled program.decoded.hints) program.decoded.witness wb x.prog x.input.word0 x.input.word1 rt S T (HeapByte Z σ0 m0)
      Dw false r Hq t st)
    (hfree : FreeSpec rt (S + segRunFrame)) {Sf kr km : Nat} (hfs : FreeSpec rt Sf) (hSf : Sf + 64 ≤ S + segRunFrame)
    (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km) (hwalk : ∀ R, WalkMemInFew (fun d a b ↦ L → WalkMem.LanesOnErr d a b) Stp R rt (S + 2448) (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      OnceFactPost ((onceVocab tb cell off σs ms w0).whole.topoIf tp) TopologySet (faultRun e) (faultRepr Block) rt (S + segRunFrame + frameSize) σ H program false
        m st'.data) ∨ Stp st' ∨ (¬ L ∧ LostAt k e m st')) st := by
  obtain ⟨d0, pb, bl1, hd0, -, ⟨hk, hvk, g, P, st0, B0, F, rest, n1, n2, n3, hA, hm, hd, hrt, hb, rfl, hB, hN, hrest⟩, ⟨hpc, hret⟩, -, hpre, hti⟩ := hc
  obtain ⟨hs2, hm2, hb0⟩ := back_facts h.base hout htop h2
  have he := (entry_of_shared h2 hsp hv hO hP callRepr_name).1
  rw [hb0 hk 0 hvk] at hb hpre
  -- the shared memory at the call; `TOPOLOGY` is `w`'s
  obtain ⟨⟨H1, h1, hla, h3, h4⟩, hx1, hx2⟩ := b1
  have hTn : TopologyAt T st.data.dmem := topo_at_call (h0 := h.base.histPre) hT ⟨⟨H1, h1, hla, h3, h4⟩, hx1, hx2⟩
  have hheld : ∀ q, HeldMem r H1 q → Hq q := fun q hq ↦ (h4.held q).2 (.inl hq)
  have hoff : ∀ q, HeldMem r H1 q → ¬ scratchRet st.data (S + segRunFrame) q ∧ ¬ WalkW st.data (F ++ onceBuf m) q := fun q hq ↦
    ⟨fun hx ↦ he.ok.not_scratchRet_of_heapish (hrt.own q (.inr (.inl (.inl (hheld q hq))))) (he.ok.scratch_sub hd.rsp hx),
      fun hx ↦ (wOwn_call he hlv hrt hd hb q hx).1 (.inr (.inl (.inl (hheld q hq))))⟩
  have est : st = ⟨st.data, Kraken.label! ProverX64V3Clmul.Execute.ExecuteMem.entryLabel⟩ := by rw [← hpc]
  rw [est]
  refine ((hwalk _) r _ _ _ t st.data ⟨hpre, hti (.of_sums (callRepr_bare h2.prog) (hsp.sums hv))⟩).bind fun st2 hst ↦ ?_
  rcases hst with ⟨hpc2, hsp2, hpost, hlan⟩ | hst
  swap
  · exact .done _ (.inr (.inl hst))
  rw [hret] at hpc2
  have hSer : startMem GPow (onePlan program) (x.input.word0, x.input.word1) = .ok m1 := hf.start
  have hstart : seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1 =
      (m1, run0 (onePlan program), #[]) := seedState_start hSer
  have hwn := ProverAsm.Model.Segments.walk_never (onePlan program) #[] m1 (run0 (onePlan program))
  rcases hw : (ProverAsm.Model.Execute.walk (onePlan program) .never #[] m1 (run0 (onePlan program)) : Except ProverAsm.Model.Execute.ExecError _) with e' | r0
  swap
  · rw [hw] at hwn
    cases ProverAsm.Model.Segments.Walk.det hwn hf.walk
  rw [hw] at hwn
  cases ProverAsm.Model.Segments.Walk.det hwn hf.walk
  have hw' : ProverAsm.Model.Execute.walk (onePlan program) .never
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1).2.2
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1).2.1 = .error e := by
    rw [hstart]
    exact hw
  obtain ⟨r', H1', bl', eb, hstep, hae, hie, htk, hM, y0, hk', n', hMf, hv', rfl⟩ := walk_shared_err hw' hpre h1 hTn hoff hpost
  have hform := fun hL : L ↦ ((hlan hL).form hae).of_hdr hv'
  rw [hd.rdx] at hMf
  rw [hd.rcx] at htk
  rw [hd.r8] at hv'
  rw [hd.rdi] at hae hie
  by_cases hal : hk'.ptr ≠ 0 ∧ hk'.ptr.toNat % 8 = 0
  swap
  · refine .done _ (.inr (.inr ⟨fun hL ↦ hal (hform hL), .inr hpc2, ?_, hk', n', hv', hal⟩))
    rw [hsp2, hd.rsp, BitVec.add_assoc]
    exact hie
  obtain ⟨Hq', hback⟩ := onceBack_hist (topoIf_stable (whole_stable _)) h hm2 rfl he hlv hd hrt hb (ExecVocab.topoIf_at h1 hTn) hla h3 h4.topoIf rfl hstep.topoIf
  exact (run_post_err_topology (Block := Block) (Rel := faultRunAny e) (topoIf_stable (whole_stable _)) h hm2 hs2 rfl hpl he hlb (xOff_pre h) (xRegs_pre h hC) hfree hfs hSf hkr hkm
    site_walk (.inr rfl) rfl (fun _ ↦ False.elim) hA hm hd hrt hb hB hN hrest ⟨H1, ExecVocab.topoIf_at h1 hTn, hla, h3, h4.topoIf⟩ hla hback hpc2 hsp2 ⟨T, hstep.topo⟩ hMf hv' htk hae hie hal fun _ ↦ .inr rfl).mono
      fun _ ⟨a1, a2, a3, a4⟩ ↦ .inl ⟨a1, a2, .inl ⟨post_fault a3, a4⟩⟩

/-- **`back_walk_fault` for each `tp`**: with `TOPOLOGY` set at the entry (`tp = true`) it is set at the return. -/
theorem back_walk_fault_from [CallShape] {L : Prop} {Dw : (BitVec 64 → Prop) → List Region → Prop} {Block : Type} {e : ExecError} {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed code k)
    (h : ExecuteOncePre ((onceVocab tb cell off σs ms w0).whole.topoIf tp) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x program bl false m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0) (hP : ProgramLaws callRepr) (hC : LabsRo Z σ0 m0)
    (hf : FaultRun x program m1 e) (hout : SameOutside m.dmem w InTopo) (htop : ∀ q, InTopo q → HeldMem σ H q) (hT : TopologyAt T w)
    (h2 : ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl false
      { m with dmem := w })
    (hlv : EntryLive (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hlb : EoLabs (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (b1 : (callVocab tb cell off σs ms w0 σ H m h.base.histPre w).Sh.At r st.data.dmem Hq)
    (hc : RealCall k (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })
      (program.decoded.compiled program.decoded.hints) program.decoded.witness wb x.prog x.input.word0 x.input.word1 rt S T (HeapByte Z σ0 m0)
      Dw false r Hq t st)
    (hfree : FreeSpec rt (S + segRunFrame)) {Sf kr km : Nat} (hfs : FreeSpec rt Sf) (hSf : Sf + 64 ≤ S + segRunFrame)
    (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km) (hwalk : ∀ R, WalkMemInFew (fun d a b ↦ L → WalkMem.LanesOnErr d a b) Stp R rt (S + 2448) (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ExecuteOncePost ((onceVocab tb cell off σs ms w0).whole.topoIf tp) (faultRun e) (faultRepr Block) rt (S + segRunFrame + frameSize) σ H program false
        m st'.data) ∨ Stp st' ∨ (¬ L ∧ LostAt k e m st')) st :=
  (back_walk_fault_fact (tp := tp) hpl h hsp hv hO hP hC hf hout htop hT h2 hlv hlb b1 hc hfree hfs hSf hkr hkm hwalk).mono fun _ ↦ Or.imp_left fun ⟨a1, a2, a3⟩ ↦ ⟨a1, a2, a3.post⟩


/-- **From the call of `walk::<Mem>` to `execute_once`'s return**, for a run that fails. The premises are `back_seg_fault`'s, with `hwalk`, the contract of the walk,
and `hT`, the threads that `PoolIn` names. -/
theorem back_walk_fault [CallShape] {L : Prop} {Dw : (BitVec 64 → Prop) → List Region → Prop} {Block : Type} {e : ExecError} {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed code k)
    (h : ExecuteOncePre (onceVocab tb cell off σs ms w0).whole Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x program bl false m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0) (hP : ProgramLaws callRepr) (hC : LabsRo Z σ0 m0)
    (hf : FaultRun x program m1 e) (hout : SameOutside m.dmem w InTopo) (htop : ∀ q, InTopo q → HeldMem σ H q) (hT : TopologyAt T w)
    (h2 : ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl false
      { m with dmem := w })
    (hlv : EntryLive (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hlb : EoLabs (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (b1 : (callVocab tb cell off σs ms w0 σ H m h.histPre w).Sh.At r st.data.dmem Hq)
    (hc : RealCall k (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })
      (program.decoded.compiled program.decoded.hints) program.decoded.witness wb x.prog x.input.word0 x.input.word1 rt S T (HeapByte Z σ0 m0)
      Dw false r Hq t st)
    (hfree : FreeSpec rt (S + segRunFrame)) {Sf kr km : Nat} (hfs : FreeSpec rt Sf) (hSf : Sf + 64 ≤ S + segRunFrame)
    (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km) (hwalk : ∀ R, WalkMemInFew (fun d a b ↦ L → WalkMem.LanesOnErr d a b) Stp R rt (S + 2448) (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ExecuteOncePost (onceVocab tb cell off σs ms w0).whole (faultRun e) (faultRepr Block) rt (S + segRunFrame + frameSize) σ H program false
        m st'.data) ∨ Stp st' ∨ (¬ L ∧ LostAt k e m st')) st :=
  back_walk_fault_from (tp := false) hpl h hsp hv hO hP hC hf hout htop hT h2 hlv hlb b1 hc hfree hfs hSf hkr hkm hwalk

/-- **`once_known_fault_tight_from` with what an error leaves of `TOPOLOGY`**: it is set, unless the main frame is too large (`TopologyIfFrame`). -/
theorem once_known_fault_fact [CallShape] {Ln : Prop} {Block : Type} {n St Sp Sd : Nat} {e : ExecError} (hpl : Placed code k)
    (h : ExecuteOncePre ((onceVocab tb cell off σs ms w0).whole.topoIf tp) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x program bl seg m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hf : RunFails x program e)
    (hO : OnceConsts Z σ0 m0) (hCl : LoopConsts Z σ0 m0) (hC : SegConsts Z σ0 m0) (hLab : LabsRo Z σ0 m0) (hP : ProgramLaws callRepr)
    (hlive : StackOffLive σ (rspOf m - BitVec.ofNat 64 (S + segRunFrame + frameSize)) (S + segRunFrame + frameSize + 8))
    (hvec : ∀ b ∈ σ.live, Apart b.1 b.2 (reg m .r9) 24)
    {Cs : MachineState → Prop} (hal : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Stp st) (hset : ProverX64V3Clmul.DispKit.SetupsFrom tp ms.dmem Stp Stp rt tb off) (hcs : ∀ st, Cs st → Stp st) (hst : StopsOk Cs)
    (hD : PlanSite Cs rt (planCall tb cell off σs ms w0 rt (S + segRunFrame) σ H program m h.base.histPre) σ tb cell off St Sp Sd)
    (hX : ∀ q, ImgRw tb q → H q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) (hXO : ∀ q, OwnThread tb cell off q → ImgRw tb q)
    (hI : ImageHere proveImage n σ tb off m) (hfmt : ∀ Sh, TwiceFormatSpec (plainRt rt Sh) (S + segRunFrame))
    (hnew : ∀ Sh, ProverX64V3Clmul.Execute.SegWalk.ExecErrorNewAllocSpec (plainRt rt Sh) (S + segRunFrame)) (hshort : ∀ Sh, ErrNewShort (plainRt rt Sh) (S + segRunFrame) Stp) (htls : TlsGetAddrSpec rt (S + segRunFrame) tb)
    (L : ∀ Sh, OnceLib (plainRt rt Sh) (S + segRunFrame)) (hte : Apart (addrOf Hints.tableLabel) Hints.tableBytes (gotAddr "__errno_location") 8)
    (henv : ∀ w, SameOutside m.dmem w InTopo →
      ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl seg { m with dmem := w } →
      EnvLookupP (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hvi : ∀ q, InRange (reg m .r9) 24 q → ¬ ProverAsm.Statement.TranscriptTier.InRegions proveImage.fixed q)
    (hfree : FreeSpec rt (S + segRunFrame)) {Sf kr km : Nat} (hfs : FreeSpec rt Sf) (hSf : Sf + 64 ≤ S + segRunFrame)
    (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    (hseg : SegRunInAnd (fun d a b ↦ Ln → WalkMem.LanesOnErr d a b) Stp (onceVocab tb cell off σs ms w0).whole rt S (HeapByte Z σ0 m0)
      fun plan T s r t m1 R bl ↦ plan = (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 ∧ s = seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1 ∧ NoWrap (reg m1 .rsi) 48 ∧
        CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t m1 R bl ∧ TightAt R plan x.prog s.2.1.streams m1) (hwalk : ∀ R, WalkMemInFew (fun d a b ↦ Ln → WalkMem.LanesOnErr d a b) Stp R rt (S + 2448) (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      OnceFactPost ((onceVocab tb cell off σs ms w0).whole.topoIf tp) (TopologyIfFrame program) (faultRun e) (faultRepr Block) rt (S + segRunFrame + frameSize) σ H program seg
        m st.data) ∨ Stp st ∨ (¬ Ln ∧ LostAt k e m st)) ⟨m, Host.addrOf k⟩ := by
  rcases hf with ⟨m1, hf⟩ | ⟨hl, rfl⟩
  swap
  · -- the main frame is too large: the error comes before the walk
    exact (early_call_of (Block := Block) (Rel := faultRunAny ⟨0, .outOfMemory⟩) (topoIf_stable (whole_stable _)) hpl h hsp hv hO hP callRepr_name (WalkMem.SitesShort.noLong (WalkMem.SitesLaw.short (callRepr_bare h.prog))) hl (L (onceVocab tb cell off σs ms w0).Sh).bcmp hfmt hshort fun _ ↦ .inr rfl).mono
      fun _ h ↦ h.imp (fun ⟨a1, a2, a3⟩ ↦ ⟨a1, a2, .inl ⟨post_fault a3, fun h ↦ absurd hl (Nat.not_le.2 h)⟩⟩) .inl
  have hnm : (program.decoded.witness.map (·.1)).Nodup := by
    obtain ⟨-, -, hwit, -⟩ := hsp.context hv
    rw [hwit]
    exact hv.2.2.2.2
  have htop : ∀ q, InTopo q → HeldMem σ H q := fun q hq ↦ .inl (hX q (stat_image (.inl ⟨(topologyLabel, 24), by decide +kernel, hq⟩))).1
  -- the witness's columns are in the blocks that hold it
  obtain ⟨-, wbl, hw, hwb⟩ := (h.base.hist (whole_stable _)).inputs
  have hwl : ∀ b ∈ wbl, b ∈ (view σ (HeldMem σ H) fun _ ↦ False).live ∧ b ∉ onceBuf m := fun b hb ↦ by
    obtain ⟨q1, q2, q3⟩ := hwb b hb
    have h0 := (h.rt.2.2.1.2.2 b q1).2.2.2.2.1
    exact ⟨mem_view.mpr ⟨q1, q2⟩, fun hx ↦ (q3 0 h0).2 ⟨b, List.mem_append_right _ hx, inRange_offset h0⟩⟩
  have hws : ∀ V w, (∀ q, ¬ HeldMem σ H q → w.get? q = m.dmem.get? q) → WitSrc wbl w program.decoded.witness
      (witWe (onceCall V rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })) := fun V w keep ↦
    witSrc_in (c := onceCall V rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }) (fun b hb ↦ (h.rt.2.2.1.2.2 b (hwb b hb).1).2.2.2.2.2)
      fun d' hd' ↦ hw d' fun b hb i hi ↦ (hd' b hb i hi).trans (keep _ fun hx ↦ (hwb b hb).2.1 ⟨_, hx, inRange_offset hi⟩)
  refine (seed_run_at hpl h.base hsp hv hO hCl hC hP hlive hvec hwl hws hf.frame hnm
    ⟨hal, fun hu hc ↦ hset.topo (Bool.eq_false_iff.2 fun e ↦ (ExecVocab.topoIf_set h.shared.1 e).elim fun _ ht ↦ not_topoCold ht hc) hu, hset.pool⟩ hcs hst hD hX hXO hI hfmt hnew htls L hte henv hvi).bind fun st hst ↦ ?_
  rcases hst with hst | ⟨w, T, r, t, Hq, hout, hT, b1, -, h2, hlv, hlb, hc⟩
  · exact .done _ (.inr (.inl hst))
  cases seg with
  | true => exact (back_seg_fault_fact hpl h hsp hv hO hP hLab hf hout htop (fun _ ↦ hT) h2 hlv hlb b1 hc hfree hfs hSf hkr hkm hseg).mono fun _ ↦ Or.imp_left fun ⟨a1, a2, a3⟩ ↦ ⟨a1, a2, a3.mono fun _ h _ ↦ h⟩
  | false => exact (back_walk_fault_fact hpl h hsp hv hO hP hLab hf hout htop hT h2 hlv hlb b1 hc hfree hfs hSf hkr hkm hwalk).mono fun _ ↦ Or.imp_left fun ⟨a1, a2, a3⟩ ↦ ⟨a1, a2, a3.mono fun _ h _ ↦ h⟩

/-- **`once_known_fault_tight` for each `tp`**: with `TOPOLOGY` set at the entry (`tp = true`) no stop of its setup is asked, and it is set at the return. `hset`: the setups' stops, as far as this run can call them. -/
theorem once_known_fault_tight_from [CallShape] {Ln : Prop} {Block : Type} {n St Sp Sd : Nat} {e : ExecError} (hpl : Placed code k)
    (h : ExecuteOncePre ((onceVocab tb cell off σs ms w0).whole.topoIf tp) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x program bl seg m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hf : RunFails x program e)
    (hO : OnceConsts Z σ0 m0) (hCl : LoopConsts Z σ0 m0) (hC : SegConsts Z σ0 m0) (hLab : LabsRo Z σ0 m0) (hP : ProgramLaws callRepr)
    (hlive : StackOffLive σ (rspOf m - BitVec.ofNat 64 (S + segRunFrame + frameSize)) (S + segRunFrame + frameSize + 8))
    (hvec : ∀ b ∈ σ.live, Apart b.1 b.2 (reg m .r9) 24)
    {Cs : MachineState → Prop} (hal : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Stp st) (hset : ProverX64V3Clmul.DispKit.SetupsFrom tp ms.dmem Stp Stp rt tb off) (hcs : ∀ st, Cs st → Stp st) (hst : StopsOk Cs)
    (hD : PlanSite Cs rt (planCall tb cell off σs ms w0 rt (S + segRunFrame) σ H program m h.base.histPre) σ tb cell off St Sp Sd)
    (hX : ∀ q, ImgRw tb q → H q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) (hXO : ∀ q, OwnThread tb cell off q → ImgRw tb q)
    (hI : ImageHere proveImage n σ tb off m) (hfmt : ∀ Sh, TwiceFormatSpec (plainRt rt Sh) (S + segRunFrame))
    (hnew : ∀ Sh, ProverX64V3Clmul.Execute.SegWalk.ExecErrorNewAllocSpec (plainRt rt Sh) (S + segRunFrame)) (hshort : ∀ Sh, ErrNewShort (plainRt rt Sh) (S + segRunFrame) Stp) (htls : TlsGetAddrSpec rt (S + segRunFrame) tb)
    (L : ∀ Sh, OnceLib (plainRt rt Sh) (S + segRunFrame)) (hte : Apart (addrOf Hints.tableLabel) Hints.tableBytes (gotAddr "__errno_location") 8)
    (henv : ∀ w, SameOutside m.dmem w InTopo →
      ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl seg { m with dmem := w } →
      EnvLookupP (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hvi : ∀ q, InRange (reg m .r9) 24 q → ¬ ProverAsm.Statement.TranscriptTier.InRegions proveImage.fixed q)
    (hfree : FreeSpec rt (S + segRunFrame)) {Sf kr km : Nat} (hfs : FreeSpec rt Sf) (hSf : Sf + 64 ≤ S + segRunFrame)
    (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    (hseg : SegRunInAnd (fun d a b ↦ Ln → WalkMem.LanesOnErr d a b) Stp (onceVocab tb cell off σs ms w0).whole rt S (HeapByte Z σ0 m0)
      fun plan T s r t m1 R bl ↦ plan = (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 ∧ s = seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1 ∧ NoWrap (reg m1 .rsi) 48 ∧
        CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t m1 R bl ∧ TightAt R plan x.prog s.2.1.streams m1) (hwalk : ∀ R, WalkMemInFew (fun d a b ↦ Ln → WalkMem.LanesOnErr d a b) Stp R rt (S + 2448) (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ExecuteOncePost ((onceVocab tb cell off σs ms w0).whole.topoIf tp) (faultRun e) (faultRepr Block) rt (S + segRunFrame + frameSize) σ H program seg
        m st.data) ∨ Stp st ∨ (¬ Ln ∧ LostAt k e m st)) ⟨m, Host.addrOf k⟩ :=
  (once_known_fault_fact (tp := tp) hpl h hsp hv hf hO hCl hC hLab hP hlive hvec hal hset hcs hst hD hX hXO hI hfmt hnew hshort htls L hte henv hvi hfree hfs hSf hkr hkm hseg hwalk).mono fun _ ↦ Or.imp_left fun ⟨a1, a2, a3⟩ ↦ ⟨a1, a2, a3.post⟩


/-- **`once_known_fault_tight`, where the ends of the two setups are asked only if the pool is not set up at the call** (`hset`). `hal`: `Stp` has a failed allocation. -/
theorem once_known_fault_tight_uninit [CallShape] {Ln : Prop} {Block : Type} {n St Sp Sd : Nat} {e : ExecError} (hpl : Placed code k)
    (h : ExecuteOncePre (onceVocab tb cell off σs ms w0).whole Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x program bl seg m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hf : RunFails x program e)
    (hO : OnceConsts Z σ0 m0) (hCl : LoopConsts Z σ0 m0) (hC : SegConsts Z σ0 m0) (hLab : LabsRo Z σ0 m0) (hP : ProgramLaws callRepr)
    (hlive : StackOffLive σ (rspOf m - BitVec.ofNat 64 (S + segRunFrame + frameSize)) (S + segRunFrame + frameSize + 8))
    (hvec : ∀ b ∈ σ.live, Apart b.1 b.2 (reg m .r9) 24)
    {Cs : MachineState → Prop} (hal : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Stp st) (hset : PoolUninit ms.dmem → ProverX64V3Clmul.DispKit.SetupStops Stp rt tb off) (hcs : ∀ st, Cs st → Stp st) (hst : StopsOk Cs)
    (hD : PlanSite Cs rt (planCall tb cell off σs ms w0 rt (S + segRunFrame) σ H program m h.histPre) σ tb cell off St Sp Sd)
    (hX : ∀ q, ImgRw tb q → H q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) (hXO : ∀ q, OwnThread tb cell off q → ImgRw tb q)
    (hI : ImageHere proveImage n σ tb off m) (hfmt : ∀ Sh, TwiceFormatSpec (plainRt rt Sh) (S + segRunFrame))
    (hnew : ∀ Sh, ProverX64V3Clmul.Execute.SegWalk.ExecErrorNewAllocSpec (plainRt rt Sh) (S + segRunFrame)) (hshort : ∀ Sh, ErrNewShort (plainRt rt Sh) (S + segRunFrame) Stp) (htls : TlsGetAddrSpec rt (S + segRunFrame) tb)
    (L : ∀ Sh, OnceLib (plainRt rt Sh) (S + segRunFrame)) (hte : Apart (addrOf Hints.tableLabel) Hints.tableBytes (gotAddr "__errno_location") 8)
    (henv : ∀ w, SameOutside m.dmem w InTopo →
      ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl seg { m with dmem := w } →
      EnvLookupP (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hvi : ∀ q, InRange (reg m .r9) 24 q → ¬ ProverAsm.Statement.TranscriptTier.InRegions proveImage.fixed q)
    (hfree : FreeSpec rt (S + segRunFrame)) {Sf kr km : Nat} (hfs : FreeSpec rt Sf) (hSf : Sf + 64 ≤ S + segRunFrame)
    (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    (hseg : SegRunInAnd (fun d a b ↦ Ln → WalkMem.LanesOnErr d a b) Stp (onceVocab tb cell off σs ms w0).whole rt S (HeapByte Z σ0 m0)
      fun plan T s r t m1 R bl ↦ plan = (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 ∧ s = seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1 ∧ NoWrap (reg m1 .rsi) 48 ∧
        CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t m1 R bl ∧ TightAt R plan x.prog s.2.1.streams m1) (hwalk : ∀ R, WalkMemInFew (fun d a b ↦ Ln → WalkMem.LanesOnErr d a b) Stp R rt (S + 2448) (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ExecuteOncePost (onceVocab tb cell off σs ms w0).whole (faultRun e) (faultRepr Block) rt (S + segRunFrame + frameSize) σ H program seg
        m st.data) ∨ Stp st ∨ (¬ Ln ∧ LostAt k e m st)) ⟨m, Host.addrOf k⟩ :=
  once_known_fault_tight_from (tp := false) hpl h hsp hv hf hO hCl hC hLab hP hlive hvec hal (.of_stops hset) hcs hst hD hX hXO hI hfmt hnew hshort htls L hte henv hvi hfree hfs hSf hkr hkm hseg hwalk

/-- **`once_known_fault` where the contract of `segments::run` is only for calls with few shared reads** (`TightAt`). -/
theorem once_known_fault_tight [CallShape] {Ln : Prop} {Block : Type} {n St Sp Sd : Nat} {e : ExecError} (hpl : Placed code k)
    (h : ExecuteOncePre (onceVocab tb cell off σs ms w0).whole Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x program bl seg m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hf : RunFails x program e)
    (hO : OnceConsts Z σ0 m0) (hCl : LoopConsts Z σ0 m0) (hC : SegConsts Z σ0 m0) (hLab : LabsRo Z σ0 m0) (hP : ProgramLaws callRepr)
    (hlive : StackOffLive σ (rspOf m - BitVec.ofNat 64 (S + segRunFrame + frameSize)) (S + segRunFrame + frameSize + 8))
    (hvec : ∀ b ∈ σ.live, Apart b.1 b.2 (reg m .r9) 24)
    {Cs : MachineState → Prop} (hset : ProverX64V3Clmul.DispKit.SetupStops Stp rt tb off) (hcs : ∀ st, Cs st → Stp st) (hst : StopsOk Cs)
    (hD : PlanSite Cs rt (planCall tb cell off σs ms w0 rt (S + segRunFrame) σ H program m h.histPre) σ tb cell off St Sp Sd)
    (hX : ∀ q, ImgRw tb q → H q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) (hXO : ∀ q, OwnThread tb cell off q → ImgRw tb q)
    (hI : ImageHere proveImage n σ tb off m) (hfmt : ∀ Sh, TwiceFormatSpec (plainRt rt Sh) (S + segRunFrame))
    (hnew : ∀ Sh, ProverX64V3Clmul.Execute.SegWalk.ExecErrorNewAllocSpec (plainRt rt Sh) (S + segRunFrame)) (hshort : ∀ Sh, ErrNewShort (plainRt rt Sh) (S + segRunFrame) Stp) (htls : TlsGetAddrSpec rt (S + segRunFrame) tb)
    (L : ∀ Sh, OnceLib (plainRt rt Sh) (S + segRunFrame)) (hte : Apart (addrOf Hints.tableLabel) Hints.tableBytes (gotAddr "__errno_location") 8)
    (henv : ∀ w, SameOutside m.dmem w InTopo →
      ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl seg { m with dmem := w } →
      EnvLookupP (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hvi : ∀ q, InRange (reg m .r9) 24 q → ¬ ProverAsm.Statement.TranscriptTier.InRegions proveImage.fixed q)
    (hfree : FreeSpec rt (S + segRunFrame)) {Sf kr km : Nat} (hfs : FreeSpec rt Sf) (hSf : Sf + 64 ≤ S + segRunFrame)
    (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    (hseg : SegRunInAnd (fun d a b ↦ Ln → WalkMem.LanesOnErr d a b) Stp (onceVocab tb cell off σs ms w0).whole rt S (HeapByte Z σ0 m0)
      fun plan T s r t m1 R bl ↦ plan = (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 ∧ s = seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1 ∧ NoWrap (reg m1 .rsi) 48 ∧
        CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t m1 R bl ∧ TightAt R plan x.prog s.2.1.streams m1) (hwalk : ∀ R, WalkMemInFew (fun d a b ↦ Ln → WalkMem.LanesOnErr d a b) Stp R rt (S + 2448) (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ExecuteOncePost (onceVocab tb cell off σs ms w0).whole (faultRun e) (faultRepr Block) rt (S + segRunFrame + frameSize) σ H program seg
        m st.data) ∨ Stp st ∨ (¬ Ln ∧ LostAt k e m st)) ⟨m, Host.addrOf k⟩ :=
  once_known_fault_tight_uninit hpl h hsp hv hf hO hCl hC hLab hP hlive hvec hset.alloc (fun _ ↦ hset) hcs hst hD hX hXO hI hfmt hnew hshort htls L hte henv hvi hfree hfs hSf hkr hkm hseg hwalk

/-- **A call of `execute_once` on the input of a run that fails**: from the entry it returns with the error, or with `None` if it has segments; or it ends in `Stp`, or without the clause `Ln`
of the interpreters' contracts in `LostAt`. `hal`: `Stp` has each allocation failure's entry. The premises are `seed_run`'s, those of the code past the call, and the contracts of the two interpreters (`hseg`, `hwalk`). -/
theorem once_known_fault [CallShape] {Ln : Prop} {Block : Type} {n St Sp Sd : Nat} {e : ExecError} (hpl : Placed code k)
    (h : ExecuteOncePre (onceVocab tb cell off σs ms w0).whole Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x program bl seg m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hf : RunFails x program e)
    (hO : OnceConsts Z σ0 m0) (hCl : LoopConsts Z σ0 m0) (hC : SegConsts Z σ0 m0) (hLab : LabsRo Z σ0 m0) (hP : ProgramLaws callRepr)
    (hlive : StackOffLive σ (rspOf m - BitVec.ofNat 64 (S + segRunFrame + frameSize)) (S + segRunFrame + frameSize + 8))
    (hvec : ∀ b ∈ σ.live, Apart b.1 b.2 (reg m .r9) 24)
    {Cs : MachineState → Prop} (hset : ProverX64V3Clmul.DispKit.SetupStops Stp rt tb off) (hcs : ∀ st, Cs st → Stp st) (hal : ∀ st, ProverAsm.Statement.AtAllocFailure st → Stp st) (hst : StopsOk Cs)
    (hD : PlanSite Cs rt (planCall tb cell off σs ms w0 rt (S + segRunFrame) σ H program m h.histPre) σ tb cell off St Sp Sd)
    (hX : ∀ q, ImgRw tb q → H q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) (hXO : ∀ q, OwnThread tb cell off q → ImgRw tb q)
    (hI : ImageHere proveImage n σ tb off m) (hfmt : ∀ Sh, TwiceFormatSpec (plainRt rt Sh) (S + segRunFrame))
    (hnew : ∀ Sh, ProverX64V3Clmul.Execute.SegWalk.ExecErrorNewAllocSpec (plainRt rt Sh) (S + segRunFrame)) (htls : TlsGetAddrSpec rt (S + segRunFrame) tb)
    (L : ∀ Sh, OnceLib (plainRt rt Sh) (S + segRunFrame)) (hte : Apart (addrOf Hints.tableLabel) Hints.tableBytes (gotAddr "__errno_location") 8)
    (henv : ∀ w, SameOutside m.dmem w InTopo →
      ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl seg { m with dmem := w } →
      EnvLookupP (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hvi : ∀ q, InRange (reg m .r9) 24 q → ¬ ProverAsm.Statement.TranscriptTier.InRegions proveImage.fixed q)
    (hfree : FreeSpec rt (S + segRunFrame)) {Sf kr km : Nat} (hfs : FreeSpec rt Sf) (hSf : Sf + 64 ≤ S + segRunFrame)
    (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    (hseg : SegRunInAnd (fun d a b ↦ Ln → WalkMem.LanesOnErr d a b) Stp (onceVocab tb cell off σs ms w0).whole rt S (HeapByte Z σ0 m0)
      fun plan T s r t m1 R bl ↦ plan = (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 ∧ s = seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1 ∧ NoWrap (reg m1 .rsi) 48 ∧
        CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t m1 R bl) (hwalk : ∀ R, WalkMemInAnd (fun d a b ↦ Ln → WalkMem.LanesOnErr d a b) Stp (fixedKit R rowsHeld) rt (S + 2448) (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ExecuteOncePost (onceVocab tb cell off σs ms w0).whole (faultRun e) (faultRepr Block) rt (S + segRunFrame + frameSize) σ H program seg
        m st.data) ∨ Stp st ∨ (¬ Ln ∧ LostAt k e m st)) ⟨m, Host.addrOf k⟩ :=
  once_known_fault_tight hpl h hsp hv hf hO hCl hC hLab hP hlive hvec hset hcs hst hD hX hXO hI hfmt hnew (fun Sh ↦ .of_alloc (hnew Sh) hal) htls L hte henv hvi hfree hfs hSf hkr hkm
    (fun R r H plan prog T s bl t m ⟨a, ⟨b1, b2, b3, b4, _⟩, c⟩ ↦ hseg R r H plan prog T s bl t m ⟨a, ⟨b1, b2, b3, b4⟩, c⟩) fun R ↦ (hwalk R).few

end

#guard_axioms back_seg_fault
#guard_axioms back_seg_fault_tight
#guard_axioms back_walk_fault
#guard_axioms once_known_fault
#guard_axioms once_known_fault_fact
#guard_axioms once_known_fault_tight_uninit
#guard_axioms once_known_fault_tight
#guard_axioms once_known_fault_tight_from

end ProverX64V3Clmul.Execute.ExecOnce
