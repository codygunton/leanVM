module

public import ProverAsm.Whir.Rec.Weights.FoldCalls
public import ProverAsm.Whir.Rec.Rounds.Send
public import ProverAsm.Whir.Rec.Rounds.Pre
public import ProverAsm.Whir.Rec.Rounds.Back
import ProverAsm.Whir.Rec.OpenLater.Back
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The last level's sumcheck: the state between two calls (x86-64)

- `wroteT`: the ranges of the frame that the sumcheck writes.
- `Way`: what each point has: the call's `CallKept` with the held blocks listed, the frame and the blocks `X` as at the start, the transcript.
- `Way.step`, `Way.grow`: across a walk or a call, and across a call that adds to the proof.
- `malloc_mid`, `span_call`: a call of `malloc`, and the drop of a `tracing` span of no subscriber.
-/

namespace ProverAsm.Whir.Rec.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights ProverAsm.Whir.Rec.Rounds
open ProverAsm.Model.Transcript (ProverState Holds)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ranges of the frame that the sumcheck writes. -/
def wroteT : List (Nat × Nat) :=
  [(8, 24), (48, 64), (88, 112), (120, 136), (224, 240), (288, 312), (560, 576), (960, 968), (992, 1000), (1168, 1216), (1504, 1512), (1536, 1544), (3136, 3232)]

section
variable [Kraken.Labels]

/-- **A point of the sumcheck**, RSP `f` bytes below the entry's. `P`: the blocks of the tables; `X`: the blocks that it does not touch; `mA`: the state at its start. -/
structure Way (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 mA : MachineData) (X : List (BitVec 64 × Nat)) (f : Nat)
    (P : List (BitVec 64 × Nat)) (ps : ProverState) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (pb : PsBufs) (sp : Sponge) (m : MachineData) : Prop where
  kept : CallKept rt S σ T pool wp tb cell sc f (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines (P ++ (X ++ pb.blocks)) m
  frame : FrSame m0 recFrame frN wroteT mA.dmem m.dmem
  os : OwnSame X mA.dmem m.dmem
  holds : Holds ps.fs sp
  state : ProverStateAt m.dmem a.ps sp ps.proof ps.openings pb

end

end

public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 mA m m' : MachineData} {lines lines'' : Nat → BitVec 64 × Nat} {X P P' own1 own' : List (BitVec 64 × Nat)} {f f' : Nat} {ps ps' : ProverState} {pb : PsBufs} {sp sp' : Sponge} {L : List (Nat × Nat)}

/-- **A step that leaves the transcript.** -/
theorem Way.step (h : Way rt S σ T pool wp tb cell sc a m0 mA X f P ps σ' lines pb sp m)
    (M : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m.dmem own1 f' σ'' lines'' (P' ++ (X ++ pb.blocks)) L m') (hX : ∀ b ∈ X ++ pb.blocks, b ∈ own1) (hL : within L wroteT = true) :
    Way rt S σ T pool wp tb cell sc a m0 mA X f' P' ps σ'' lines'' pb sp m' := by
  refine ⟨M.kept, (h.frame.trans M.frame).mono (List.all_eq_true.mpr fun r hr ↦ ?_), h.os.trans (M.same.sub fun b hb ↦ hX b (List.mem_append_left _ hb)), h.holds, ?_⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨r, hr, by simp⟩))
    · exact List.all_eq_true.mp hL r hr
  · exact Eqs.proverState (Eqs.ofOwn M.held (.inr ⟨_, List.mem_cons_self, rfl, Nat.le_refl _⟩)) M.same (fun b hb ↦ hX b (List.mem_append_right _ hb)) h.state

omit [Host] in
/-- **The state after a call** that keeps the held blocks and the `ProverState`. -/
theorem mid_of [Kraken.Labels] {own own2 : List (BitVec 64 × Nat)} (hk : CallKept rt S σ T pool wp tb cell sc f' (a.owned ++ a.psBufs.blocks) a.ps m0 σ'' lines'' own2 m')
    (hf : FrSame m0 recFrame (recFrame + 8 + 8) L m.dmem m'.dmem) (hs : OwnSame ((a.ps, proverStateBytes) :: own) m.dmem m'.dmem) (h1 : ∀ b ∈ own1, b ∈ own) (h2 : ∀ b ∈ own1, b ∈ own2) :
    Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m.dmem own1 f' σ'' lines'' own2 L m' :=
  ⟨⟨hk, hf, hs.sub fun b hb ↦ List.mem_cons_of_mem _ (h1 b hb), h2⟩, fun q hq ↦ hs _ List.mem_cons_self q hq⟩

/-- The transcript's blocks are held, at different addresses. -/
theorem Way.names (h : Way rt S σ T pool wp tb cell sc a m0 mA X f P ps σ' lines pb sp m) : (∀ b ∈ pb.blocks, b ∈ P ++ (X ++ pb.blocks)) ∧ (pb.blocks.map (·.1)).Nodup := by
  have hm : ∀ b ∈ pb.blocks, b ∈ P ++ (X ++ pb.blocks) := fun b hb ↦ by simp [hb]
  exact ⟨hm, map_nodup h.kept.own h.kept.la hm (List.nodup_append.mp (List.nodup_append.mp (own_nodup h.kept.own h.kept.la)).2.1).2.1⟩

/-- **A point after a call that adds to the proof.** -/
theorem Way.grow {n : Nat} (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (h : Way rt S σ T pool wp tb cell sc a m0 mA X (recFrame + 8) P ps σ' lines pb sp m)
    (hn : n + (recFrame + 8) ≤ S) (hne : ps'.proof ≠ []) (ho : ps'.openings = ps.openings) (hh : Holds ps'.fs sp') (hrdi : reg m .rdi = a.ps)
    (hpost : ProverAsm.Statement.TranscriptTier.ProofGrown rt n σ' (reg m .rdi) (ProverAsm.Whir.Rec.heapOf pb) (fun _ ↦ False) sp' ps'.proof ps.openings m m') (hsp : rspOf m' = rspOf m + 8#64) :
    ∃ σ2 pb', Way rt S σ T pool wp tb cell sc a m0 mA X recFrame P ps' σ2 lines pb' sp' m' ∧ FrSame m0 recFrame frN [] m.dmem m'.dmem ∧ OwnSame (P ++ X) m.dmem m'.dmem ∧
      ∀ r, calleeSaved r = true → reg m' r = reg m r := by
  have hfr : recFrame = 7816 := rfl
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨σ2, v, hk2, hf2, hs2, hsv2, hbl2, hst2⟩ := grown_back H hAr h.kept (by omega) hn h.state (fun b hb ↦ by simp [hb]) hne hrdi hpost (ProverAsm.Whir.Rec.OpenLater.rsp_ret h.kept.rsp hsp)
  obtain ⟨rest, hsp1, -⟩ := ProverAsm.Whir.Rec.Kit.blocks_split h.state
  set old := (ProverAsm.Whir.Rec.hdrOf pb.proof).block 1 with hold
  have hnd := own_nodup h.kept.own h.kept.la
  have hnd2 := own_nodup hk2.own hk2.la
  obtain ⟨-, n2, n3⟩ := List.nodup_append.mp hnd2
  rw [hsp1, List.drop_left] at hbl2
  have e1 : P ++ (X ++ pb.blocks) = (P ++ X) ++ (old ++ rest) := by rw [hsp1, List.append_assoc]
  have e2 : P ++ (X ++ (ProverAsm.Whir.Rec.withProof pb v).blocks) = (P ++ X) ++ (v.block 1 ++ rest) := by rw [hbl2, List.append_assoc]
  rw [e1] at hnd
  obtain ⟨r1, r2⟩ := regrown (own' := without (P ++ (X ++ pb.blocks)) old ++ v.block 1) hnd (fun b ↦ by rw [List.mem_append, mem_without, e1]) n2 (fun b hb hb' ↦ by
    by_contra hc
    exact n3 b (mem_without.mpr ⟨e1 ▸ hb', hc⟩) b hb rfl)
  have hk2' := kept_sub (own' := P ++ (X ++ (ProverAsm.Whir.Rec.withProof pb v).blocks)) hk2 (fun b hb ↦ r1 b (e2 ▸ hb)) (e2 ▸ r2)
  have hX : OwnSame (P ++ X) m.dmem m'.dmem := hs2.sub fun b hb ↦ mem_without.mpr ⟨by rw [e1]; exact List.mem_append_left _ hb, fun hc ↦ (List.nodup_append.mp hnd).2.2 b hb b (List.mem_append_left _ hc) rfl⟩
  exact ⟨σ2, _, ⟨hk2', (h.frame.trans (hf2.mono (L' := wroteT) (by decide))).mono (by decide), h.os.trans (hX.sub fun b hb ↦ List.mem_append_right _ hb), hh, ho ▸ hst2⟩, hf2, hX, hsv2⟩

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {d1 : DataMem} {own own1 : List (BitVec 64 × Nat)} {lines : Nat → BitVec 64 × Nat} {k kd : Nat} {st s0 : MachineState} {L : List (Nat × Nat)} {R : MachineState → Prop}

/-- **A call of `malloc`** at directive `i`, for `n` bytes. -/
theorem malloc_mid (hmal : MallocSpec rt Sr) (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hSr : Sr + (recFrame + 8) ≤ S) {i : Nat}
    (hi : (i, some "malloc@GOTPCREL") ∈ callsIn recCode 0 recCode.length)
    (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 (recFrame + 8) σ' lines own L st.data) (hpc : st.pc = Kraken.label! "malloc") (hret : retOf st.data = Host.addrOf (k + (i + 1)))
    (hr : Reaches s0 st) {n : Nat} (hn : 0 < n) (hdi : (reg st.data .rdi).toNat = n)
    (refused : ∀ st' σ'', Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ'' lines own L st'.data → st'.pc = Host.addrOf (k + (i + 1)) → reg st'.data .rax = 0 →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Reaches s0 st' → (∀ st'', Reaches st' st'' → RefusedExit st'' → StageStop (recStage k) s0 st'') → Eventually (step1 Host.exe) R st')
    (cont : ∀ st' σ'', Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ'' lines ((reg st'.data .rax, n) :: own) L st'.data → st'.pc = Host.addrOf (k + (i + 1)) → reg st'.data .rax ≠ 0 →
      (reg st'.data .rax, n) ∉ own → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hk := hM.kept
  refine lib_step (hmal σ') hpc ⟨hk.rtPre H (by omega) hSr, by rw [hdi]; exact hn, hk.rule H (by decide) (by omega)⟩ hr fun st2 hpc2 hsp2 hq2 hr12 hr2 ↦ ?_
  obtain ⟨⟨σ2, hal⟩, hdf2⟩ := hq2
  rw [hdi] at hal
  obtain ⟨hf2, hs2, hsv2, hcase⟩ := alloc_back H hAr hk (by decide) hSr hal hdf2 (ProverAsm.Whir.Rec.OpenLater.rsp_ret hk.rsp hsp2)
  have hf := hM.frame.trans hf2
  rw [List.append_nil] at hf
  have hs := hM.same.trans (hs2.sub fun b hb ↦ List.mem_cons_of_mem _ (hM.sub b hb))
  have hps : ∀ q, InRange ps proverStateBytes q → st2.data.dmem.get? q = d1.get? q := fun q hq ↦ (hs2 _ List.mem_cons_self q hq).trans (hM.state q hq)
  rcases hcase with ⟨h0, hk2⟩ | ⟨h0, -, hno, hk2⟩
  · exact refused st2 σ2 ⟨⟨hk2, hf, hs, hM.sub⟩, hps⟩ (hpc2.trans hret) h0 hsv2 hr2 fun st'' h1 h2 ↦ rec_lib (fails := (· = 0)) hi rfl hr hpc hret hr12 hpc2 hsp2 h0 h1 h2
  · refine cont st2 σ2 ⟨⟨hk2, hf, hs, fun b hb ↦ List.mem_cons_of_mem _ (hM.sub b hb)⟩, hps⟩ (hpc2.trans hret) h0 hno hsv2 hr2


/-- **The drop of a span of no subscriber**, from the call with its address `fr m0 o`. -/
theorem span_call (hpd : Placed spanCode kd) (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : 40 + (recFrame + 8) ≤ S) {o : Nat} (ho : o + 8 ≤ recFrame)
    (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 (recFrame + 8) σ' lines own L st.data) (hdi : reg st.data .rdi = fr m0 o) (w : FrWord m0 o 2 st.data) (hpc : st.pc = Kraken.label! spanL) (hr : Reaches s0 st)
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines own L st'.data → st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have hst : StackOk st.data 40 := (hM.kept.rtPre H (by omega) (Sr := 40) (by omega)).1
  obtain ⟨n1, n2⟩ := frame_nat H hM.kept (by omega) (o := o) (by omega)
  have hrs := H.rsp
  have hsubr : (rspOf st.data - BitVec.ofNat 64 40).toNat = (rspOf m0).toNat - (recFrame + 8) - 40 := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), n2]
  have hsp := span_spec hpd hst (by rw [hdi]; exact w) (by rw [hdi]; unfold NoWrap; omega) (by rw [hdi]; unfold Apart; omega)
  rw [show (⟨st.data, Kraken.label! spanL⟩ : MachineState) = st from by rw [← hpc]] at hsp
  exact (eventually_reaches hsp).bind fun s2 ⟨hQ, hr12⟩ ↦ cont s2 (hM.quiet H hAr (by omega) hQ) hQ.pc hQ.saved.1 (hr.trans hr12)

end

#guard_axioms Way.grow
#guard_axioms malloc_mid
#guard_axioms span_call

end

end ProverAsm.Whir.Rec.Tail
