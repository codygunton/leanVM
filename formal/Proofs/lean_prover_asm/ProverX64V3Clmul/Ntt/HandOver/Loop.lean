module

public import ProverX64V3Clmul.Ntt.HandOver.Call
public import ProverX64V3Clmul.KeccakGkr.Blocks

/-!
# `hand_over`'s task loop: the tasks

`task_step`: from the head of task `t` to the sink's call (`to_sink`), then the call
(`call_step`). `loop`: the tasks from `t` to the claim's last, by the tasks left, to the loop's exit.
-/

namespace ProverX64V3Clmul.Ntt.HandOver

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters

public section

section
variable [Host] {Stp : MachineState → Prop} {x : Ctx} {code : List Directive} {k : Nat}

/-- **A task**, from its head. -/
theorem task_step (h : x.Ok) (hsink : SinkSpecR Stp x.rt x.Ss x.s x.j x.J x.H)
    (hz : x.chunk = 0 → ∀ st, AtStop st → Stp st) (C : HoCode code x.L) (hp : Placed code k) {G : BitVec 64 → Prop}
    {σ : RtState} {t : Nat} {st : MachineState} (hd : Head x G σ t st.data)
    (hpc : st.pc = Host.addrOf (k + x.L.head)) (hR : x.ReadyE t) :
    Eventually (step1 Host.exe) (Out Stp x k t) st := by
  refine (to_sink (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) (fun _ _ h ↦ Kraken.Effects.AllAcc.step1 h) C hp
    ⟨fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial⟩ h.num h.frNw
    (fun i hi ↦ hd.acc.kept _ (h.frSafe i hi).not_rtMem (h.frSafe i hi).2.2.1) (h.words hd.keep)
    (h.headEnv_wf hd.acc.kept) (by have := hd.hi; have := h.stop_le; omega) hd.rc hd.rsp hd.re hpc).bind
    fun st' h' ↦ ?_
  rcases h' with ⟨h0, hs⟩ | ⟨hc0, hst⟩
  · exact .done _ (.inl (hz h0 _ hs))
  · exact call_step h hsink C hp hd hR hc0 hst

/-- **The task loop**, by the tasks left: from the head of task `t` to the loop's exit or a stop
entry. -/
theorem loop (h : x.Ok) (hsink : SinkSpecR Stp x.rt x.Ss x.s x.j x.J x.H)
    (hz : x.chunk = 0 → ∀ st, AtStop st → Stp st) (C : HoCode code x.L) (hp : Placed code k) :
    ∀ n t (G : BitVec 64 → Prop) (σ : RtState) (st : MachineState), x.c.stop - t ≤ n → Head x G σ t st.data →
      st.pc = Host.addrOf (k + x.L.head) → x.ReadyE t →
      Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
        (st'.pc = Host.addrOf (k + x.L.exit) ∧ Exit x st'.data)) st
  | 0, _, _, _, _, hn, hd, _, _ => absurd hd.hi (by omega)
  | n + 1, t, _, _, st, hn, hd, hpc, hR =>
    (task_step h hsink hz C hp hd hpc hR).bind fun st' h' ↦ by
      rcases h' with hs | ⟨hpc', G', σ', hd'⟩ | hf
      · exact .done _ (.inl hs)
      · exact loop h hsink hz C hp n (t + 1) G' σ' st' (by omega) hd' hpc' (h.readyE_succ hd.lo hd.hi hR)
      · exact .done _ (.inr hf)


/-- A byte of a live block holds no byte of the runtime's GOT slots. -/
theorem gotApart_live {rt : Runtime} {σ : RtState} {d : DataMem} (hrt : RtAt rt σ d) {b : BitVec 64 × Nat}
    (hb : b ∈ σ.live) {p : BitVec 64} (hp : InRange b.1 b.2 p) : GotApart p 1 :=
  ProverX64V3Clmul.Runtime.GotApart.mono (hrt.2.2.2.1 b hb) fun q hq ↦ by rw [inRange_one.mp hq]; exact hp

/-- **What the loop did**, from what its exit keeps (`Exit.acc`, `Exit.keep`): memory the calls'
effects up to `Same` but for `Stk` and the memory the runtime could change outside the blocks it
handed out and still live; the runtime stepped (`RtStep`, the workers' scratches kept); the job's
heap in place (`JobHeap`); its blocks the start's or new (`HeapOld`'s shape); each block live and new since the
start in the heap or a line (`NewLiveIn` with the heap as `extra`), and the start's heap kept. -/
theorem Ctx.Ok.exit_post (h : x.Ok) {G : BitVec 64 → Prop} {σ : RtState} {mm : MachineData}
    (acc : Acc x.rt x.Stk x.σ0 x.T x.lines x.lines x.m0 x.j x.J x.H G σ mm.dmem (x.E x.c.stop))
    (hkeep : ∀ p, x.Keep p → mm.dmem.get? p = x.m0.dmem.get? p) :
    (∃ d, x.j.Same d (x.E x.c.stop) ∧ SameOutside d mm.dmem (fun p ↦ x.Stk p ∨
      (RtMem x.σ0 x.T x.lines x.m0.dmem p ∧ ¬ NewLive x.σ0 σ x.T x.lines x.lines p))) ∧
    RtStep x.rt x.T x.tbs x.off x.σ0 x.lines σ x.lines x.m0 mm ∧
    JobHeap σ x.T x.tbs x.off x.lines x.H mm.dmem ∧
    (∀ b ∈ x.H mm.dmem, b ∈ x.H x.m0.dmem ∨ b ∉ x.σ0.live) ∧
    NewLiveIn x.σ0 σ x.T x.lines x.lines (x.H mm.dmem) ∧ ∀ b ∈ x.H x.m0.dmem, b ∈ x.H mm.dmem := by
  obtain ⟨d, hd, ho⟩ := acc.rel
  have hk : KeptOff (RtMem x.σ0 x.T x.lines x.m0.dmem) x.m0.dmem mm.dmem := acc.kept
  have hso : SameOutside x.m0.dmem mm.dmem (fun p ↦ ¬ x.Keep p) := fun p hp' ↦ hkeep p (not_not.mp hp')
  refine ⟨⟨d, hd, fun p hp' ↦ ho p fun hg ↦ hp' (acc.sub p hg)⟩,
    ⟨acc.rtAt, fun i hi ↦ ⟨?_, fun hpos ↦ acc.linesLive i hi hpos, (h.tls i hi).2.2.1,
      fun p hp' ↦ ⟨acc.safe_not_own (h.cell_safe hi hp'), ((h.tls i hi).2.2.2.1 p hp').2⟩, acc.tls_rest h.tls hi⟩,
      fun i hi _ hp' ↦ .inr (.inr ⟨i, hi, hp'⟩), acc.keeps, acc.own, acc.newMem, acc.threads⟩,
    fun b hb ↦ ⟨acc.heapLive b hb, fun p hin ↦ ⟨(live_not_rtMem acc.rtAt (acc.heapLive b hb) hin).1,
      gotApart_live acc.rtAt (acc.heapLive b hb) hin, fun i hi hsc ↦ ?_⟩⟩,
    fun b hb ↦ (acc.heapOld b hb).elim .inl fun h' ↦ h'.elim .inr fun ⟨i, hi, he, hne⟩ ↦ absurd he (hne i hi),
    fun b hb hn ↦ hn.elim (acc.newInH b hb) .inr, acc.heapMono⟩
  · exact (h.tls i hi).1.of_inScratch (fun p hp' hm ↦ by
      -- The cell is none of the runtime's memory; the line is live, so mapped.
      rcases hp' with hc | hl
      · exact hk p (h.cell_safe hi hc).not_rtMem hm
      · have hpos : 0 < (x.lines i).2 := by
          rcases Nat.eq_zero_or_pos (x.lines i).2 with h0 | h0
          · exfalso; unfold InRange lineBlock at hl; simp [h0] at hl
          · exact h0
        exact (live_not_rtMem acc.rtAt (acc.linesLive i hi hpos) hl).2) hso fun j hj _ hn ↦
      hn (.inr ⟨i, hi, inRange_add' hj⟩)
  · rcases acc.heapOld b hb with hbm | hbs | ⟨j, hj, he, hne⟩
    · exact ((h.heap b hbm).2 p hin).2.2 i hi hsc
    · rcases hsc with hc | hl'
      · exact acc.safe_not_heap (h.cell_safe hi hc) b hb hin
      · have hpos : 0 < (x.lines i).2 := by
          rcases Nat.eq_zero_or_pos (x.lines i).2 with h0 | h0
          · exfalso; unfold InRange lineBlock at hl'; simp [h0] at hl'
          · exact h0
        have hli := acc.linesLive i hi hpos
        have hl0 := (h.tls i hi).2.1 hpos
        have hla := acc.rtAt.2.1
        have hbl := acc.heapLive b hb
        have hne : b ≠ lineBlock (x.lines i) := fun he ↦ hbs (he ▸ hl0)
        exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' (hla.2.2 _ hbl).2.1 (hla.2.2 _ hli).2.1
          (ProverX64V3Clmul.KeccakGkr.apart_of_pairwise hla.2.1 hbl hli hne) hin hl'
    · exact absurd he (hne j hj)

end

end

end ProverX64V3Clmul.Ntt.HandOver
