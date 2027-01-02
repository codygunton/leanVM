module

public import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.OnceOk
public import ProverX64V3Clmul.Execute.ExecOnce.TopoRestart
public import ProverAsm.Contract.Prove.HistEnd
public import ProverAsm.Contract.Prove.RunRepr
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the contract's postcondition of a run that ended

The function is walked at the vocabulary with the history (`histVocab`), after the run with `TOPOLOGY` set up (`topoShared`).

- `RestOk`: what the run left beside the function's blocks: the runtime, and where the other live blocks come from;
- **`once_post_ok`**: `OkRet`, the function's return, is `ExecuteOncePost` with the run in the slot and its lanes in the `Vec`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Model.End ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input)
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem (MemHdrs RowsHdr okBlocks rowSetBlocks lanesBytes runExec)
open ProverX64V3Clmul.Execute.SegRun (inRange_addr)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Orch (Execution)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit)

@[expose] public section

/-- **`execute_once` has returned**: the callee's clauses against the entry (`saved`, `same`); the blocks `rb` of the result and `keep` of the caller's `Vec` are the
function's; the `Vec`, `R` and `keep` as at the run's end `d1`. -/
structure OnceRet [Host] (c : Call) (X R : BitVec 64 → Prop) (Lr : Others) (keep rb : List Region) (d1 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = retOf c.m0
  rsp : rspOf st.data = rspOf c.m0 + 8#64
  saved : SavedRel (relX c X) c.m0 st.data
  same : SameOutside c.m0.dmem st.data.dmem fun a ↦
    (InRange c.fr.base frameSize a ∨ InRange c.res 296 a ∨ InRange c.vec 24 a) ∨ c.fr.Heapish a ∨ (c.fr.Out a ∨ X a) ∨ Unm c.m0 a
  df : st.data.df = false
  rt : ∃ σ', RtX c X Lr σ' (rb ++ keep) st.data
  kept : ∀ a, InRange c.vec 24 a ∨ R a ∨ InRegions keep a → st.data.dmem.get? a = d1.dmem.get? a

/-- **What the run left beside the function's blocks**, for the entry `m` with the runtime at `σ` and the shared memory `H`: the runtime that owns the shared
memory `Sh`; each live block of the entry but the `Vec`'s buffer; no block of other bytes than the function could get. -/
structure RestOk [Kraken.Labels] (rt : Runtime) (Sh : Shared) (σ : RtState) (H : BitVec 64 → Prop) (m : MachineData) (Lr : Others) : Prop where
  rt : Lr.rt = sharedRt rt Sh (fun _ ↦ False) fun _ ↦ True
  keeps : ∀ b ∈ (view σ H fun _ ↦ False).live, b ∉ onceBuf m → b ∈ Lr.bl
  live : ∀ b ∈ Lr.bl, b ∈ (view σ H fun _ ↦ False).live ∨
    ∀ i < b.2, Source (view σ H fun _ ↦ False) m (· ∈ onceBuf m) (b.1 + BitVec.ofNat 64 i)

end

public section

/-- A vector's header, as the contract reads it. -/
theorem fieldOf_hdr {d : DataMem} {a : BitVec 64} {h : VecHdr} {n : Nat} (hv : VecHdrAt d a h n) :
    fieldOf d a 0 = h.cap.toNat ∧ fieldOf d a 1 = h.ptr.toNat ∧ fieldOf d a 2 = n := by
  refine ⟨?_, hv.2.1.2, hv.2.2.1.2⟩
  have := hv.1.2
  unfold fieldOf
  rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
  exact this

/-- The two parts of a function's stack: its frame, `F` bytes, and `n` bytes for its callees. -/
theorem scratch_parts {m : MachineData} {n F : Nat} (h : n + F ≤ (rspOf m).toNat) {a : BitVec 64}
    (ha : InRange (rspOf m - BitVec.ofNat 64 F) F a ∨ InRange (rspOf m - BitVec.ofNat 64 (n + F)) n a) : scratch m (n + F) a := by
  have hr := (rspOf m).isLt
  have e1 : (rspOf m - BitVec.ofNat 64 F).toNat = (rspOf m).toNat - F := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e2 : (rspOf m - BitVec.ofNat 64 (n + F)).toNat = (rspOf m).toNat - (n + F) := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  show InRange _ _ a
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e2]
  rcases ha with ha | ha
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e1] at ha
    omega
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e2] at ha
    omega

/-- Live blocks that are apart start at different addresses. -/
theorem starts_ne {σ : RtState} {d : DataMem} {bl : List Region} (hla : LiveApart σ d) (hl : ∀ b ∈ bl, b ∈ σ.live) (hn : bl.Nodup) :
    bl.Pairwise fun b b' ↦ b.1 ≠ b'.1 := by
  refine hn.imp_of_mem fun {b b'} hb hb' hne e ↦ hne ?_
  have h1 := inRange_self (a := b.1) (hla.2.2 b (hl b hb)).2.2.2.2.1
  have h2 := inRange_self (a := b'.1) (hla.2.2 b' (hl b' hb')).2.2.2.2.1
  exact liveApart_eq hla (hl b hb) (hl b' hb') h1 (e ▸ h2)

variable [Host] {V : ExecVocab} {Z R : BitVec 64 → Prop} {σz σ : RtState} {mz m : MachineData} {PR : ProgramRepr} {rt : Runtime} {So : Nat}
  {H : BitVec 64 → Prop} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool} {Lr : Others} {hm : MemHdrs}
  {y : Mem GPow} {r : ProverAsm.Model.Execute.Run} {pcs : Nat} {rh : List RowsHdr} {hc hk : VecHdr} {es : List Emit} {d1 : MachineData}
  {st : MachineState} {Block : Type}

/-- **The entry that the walk goes on from** after a dispatch: `e`, the memory of the entry `m` but for held bytes. -/
theorem retOf_entry (h : ExecuteOncePre V Z σz mz PR rt (So + frameSize) σ H x program bl seg m) {e : DataMem}
    (hs2 : ∀ q, ¬ HeldMem σ H q → e.get? q = m.dmem.get? q) : retOf { m with dmem := e } = retOf m :=
  ProverX64V3Clmul.Runtime.retOf_congr rfl fun j hj ↦ hs2 _ fun hh ↦ (h.shared.2 _ hh).1 (by
    obtain ⟨s1, s2, -⟩ := h.rt.1
    unfold scratchRet InRange
    unfold frameSize at *
    bv_omega)

/-- **`execute_once` returned**: `ExecuteOncePost`, the slot holding `o` in the blocks `rb` and the `Vec` the lanes `ks`. The walk's entry memory `e` is the call's but for
held bytes (`hm2`, `hs2`). -/
theorem once_post {Rel : OnceRel RunTrace Block} (hV : VStable V)
    (h : ExecuteOncePre V Z σz mz PR rt (So + frameSize) σ H x program bl seg m) {V' : ExecVocab} {e : DataMem}
    (hm2 : ∀ q, (e.get? q).isSome = (m.dmem.get? q).isSome) (hs2 : ∀ q, ¬ HeldMem σ H q → e.get? q = m.dmem.get? q) {rb : List Region}
    (hret : OnceRet (onceCall V' rt So σ (HeldMem σ H) program { m with dmem := e }) (InRegions (onceBuf m)) R Lr (hk.block lanesBytes) rb d1 st)
    (hLr : RestOk rt (topoShared (histVocab V hV σ H m (· ∈ onceBuf m) h.histPre)) σ (HeldMem σ H) m Lr)
    {ks : ProverAsm.Model.Orch.Blocks} {n : Nat} (hv : VecHdrAt d1.dmem (reg m .r9) hk n)
    (hks : LanesAt d1.dmem hk.ptr n ks) {o : Except (EntryTypes RunTrace Block).ExecError (Option (Execution (EntryTypes RunTrace Block)))}
    (hR : Rel program seg o ks) (ho : OnceSlot (runRepr Block) st.data.dmem (reg m .rdi) rb o) :
    ExecuteOncePost V Rel (runRepr Block) rt (So + frameSize) σ H program seg m st.data := by
  obtain ⟨σ', hrt⟩ := hret.rt
  have hstk := h.rt.1
  -- the frame and the callees' stack, below the return address
  have ha : ∀ a, InRange (rspOf m - BitVec.ofNat 64 frameSize) frameSize a ∨ InRange (rspOf m - BitVec.ofNat 64 (So + frameSize)) So a →
      scratch m (So + frameSize) a := fun _ ha ↦ scratch_parts hstk.1 ha
  have hun : ∀ {p}, (e.get? p).isNone → (m.dmem.get? p).isNone := fun {p} hp ↦ by rw [← none_of_some (hm2 p)]; exact hp
  have heap : ∀ p, (onceCall V' rt So σ (HeldMem σ H) program { m with dmem := e }).fr.Heapish p ∨ InRegions (onceBuf m) p →
      Source (view σ (HeldMem σ H) fun _ ↦ False) m (· ∈ onceBuf m) p := fun p hp ↦ by
    rcases hp with (hp | hp) | hp
    · exact .inl hp
    · exact .inr (.inl (hun hp))
    · exact .inr (.inr hp)
  have hpost : RtPostRel (sharedRt rt (topoShared (histVocab V hV σ H m (· ∈ onceBuf m) h.histPre)) (fun _ ↦ False) fun _ ↦ True) (So + frameSize)
      (view σ (HeldMem σ H) fun _ ↦ False) σ'
      (fun p ↦ (InRange (reg m .rdi) 296 p ∨ InRange (reg m .r9) 24 p ∨ InRegions (onceBuf m) p)) (InRegions (onceBuf m)) m st.data := by
    have hat := hrt.at'
    rw [hLr.rt] at hat
    have hsv := rtPostFree_saved hret.saved (σ := view σ (HeldMem σ H) fun _ ↦ False) (G := InRegions (onceBuf m)) fun _ hp ↦ hp
    refine ⟨⟨hsv.1, fun p hp hx ↦ hsv.2 p hp ((hm2 p).trans hx)⟩, hat.1, hat.2.1, fun a ha' ↦ (hret.same a fun hx ↦ ha' ?_).trans
      (hs2 a fun hx ↦ ha' (.inl (.inr (.inl (.inl hx))))), fun p hp ↦ ?_, hat.2.2, hrt.threads⟩
    · rcases hx with (hx | hx | hx) | hx | (hx | hx) | hx
      · exact .inr (.inl (ha a (.inl hx)))
      · exact .inr (.inr (.inl (.inl hx)))
      · exact .inr (.inr (.inl (.inr (.inl hx))))
      · exact hx.elim .inl fun hx ↦ .inr (.inr (.inr (hun hx)))
      · exact hx.elim .inl fun hx ↦ .inr (.inl (ha a (.inr hx)))
      · exact .inr (.inr (.inl (.inr (.inr hx))))
      · exact .inr (.inr (.inr (hun hx)))
    · rcases heap p (hrt.own p hp) with hx | hx | hx
      · exact .inl hx
      · exact .inr (.inl hx)
      · exact .inr (.inr (.inr (.inr hx)))
  obtain ⟨r', H', hstep, hbl, -, -, T, hT⟩ := hist_end h.histPre
    (Sh := topoShared (histVocab V hV σ H m (· ∈ onceBuf m) h.histPre))
    (W := fun p ↦ InRange (reg m .rdi) 296 p ∨ InRange (reg m .r9) 24 p ∨ ∃ b ∈ onceBuf m, InRange b.1 b.2 p)
    (fun h ↦ h.1) hpost (fun p hp ↦ .inl hp) (fun p hp ↦ hp) (fun p hp ↦ heap p (hrt.own p hp))
    (fun b hb ↦ by
      rcases (hrt.live b).mp hb with hx | hx
      · exact .inr fun i hi ↦ heap _ (hrt.src b hx i hi)
      · exact hLr.live b hx)
    (fun b hb hn ↦ (hrt.live b).mpr (.inr (hLr.keeps b hb hn))) hret.df (fun p hp hn ↦ hrt.hole p hp (by
      show (e.get? p).isNone
      rw [none_of_some (hm2 p)]
      exact hn))
  have hblk : ∀ b ∈ rb ++ hk.block lanesBytes, 0 < b.2 ∧ b ∈ σ'.live := fun b hb ↦
    have h1 := (hrt.live b).mpr (.inl hb)
    ⟨(hrt.at'.2.1.2.2 b h1).2.2.2.2.1, h1⟩
  -- the `Vec` and its lanes, as at the run's end
  have hv' : VecHdrAt st.data.dmem (reg m .r9) hk n := by
    have hs : ∀ i < 24, st.data.dmem.get? (reg m .r9 + BitVec.ofNat 64 i) = d1.dmem.get? (reg m .r9 + BitVec.ofNat 64 i) :=
      fun i hi ↦ hret.kept _ (.inl (inRange_off0 hi))
    refine ⟨WalkMem.WordAt.of_shift hv.1 fun i hi ↦ hs i (by omega), WalkMem.WordAt.of_shift hv.2.1 fun i hi ↦ ?_,
      WalkMem.WordAt.of_shift hv.2.2.1 fun i hi ↦ ?_, hv.2.2.2⟩
    · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
      exact hs _ (by omega)
    · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]
      exact hs _ (by omega)
  obtain ⟨f0, f1, f2⟩ := fieldOf_hdr hv'
  refine ⟨r', H', hstep, o, ks, rb, hk.block lanesBytes, hR, ⟨?_, ?_, ?_, ?_⟩, ⟨hrt.nodup, fun b hb ↦ ?_⟩, ho, fun _ ↦ ⟨T, hT⟩⟩
  · rw [f0, f2]; exact hv.2.2.2
  · rw [f0]
    by_cases h0 : hk.cap = 0
    · rw [h0]; decide
    · have hb : (hk.ptr, lanesBytes * hk.cap.toNat) ∈ rb ++ hk.block lanesBytes := List.mem_append_right _ (by
        unfold VecHdr.block
        rw [ite_eq_right h0]
        exact List.mem_singleton_self _)
      exact Nat.lt_trans (hrt.at'.2.1.2.2 _ (hblk _ hb).2).2.2.2.1 (by decide)
  · rw [f1, f2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine (runRepr Block).lanesAt_frame hks fun i hi ↦ hret.kept _ (.inr (.inr ?_))
    have hle := hv.2.2.2
    have h0 : hk.cap ≠ 0 := fun e ↦ by
      rw [e] at hle
      have : (0 : BitVec 64).toNat = 0 := rfl
      omega
    refine ⟨(hk.ptr, lanesBytes * hk.cap.toNat), ?_, inRange_off0 ?_⟩
    · unfold VecHdr.block
      rw [ite_eq_right h0]
      exact List.mem_singleton_self _
    · show i < 200 * hk.cap.toNat
      omega
  · rw [f0, f1]
    unfold ProverAsm.Model.End.vecBlock VecHdr.block
    by_cases h0 : hk.cap = 0
    · rw [ite_eq_left h0, h0]; rfl
    · rw [ite_eq_right h0, ite_eq_right fun e ↦ h0 (BitVec.eq_of_toNat_eq (by simpa using e)), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · obtain ⟨p1, p2⟩ := hblk b hb
    exact ⟨p1, (hbl b p2).1, (hbl b p2).2.1, fun i hi ↦ (hbl b p2).2.2 i hi (heap _ (hrt.src b hb i hi))⟩

/-- **`execute_once` returned a run**: `ExecuteOncePost`, the slot holding `runExec` and the `Vec` the lanes `ks`. The walk's entry memory `e` is the call's but for
held bytes (`hm2`, `hs2`). -/
theorem once_post_ok {Rel : OnceRel RunTrace Block} (hV : VStable V)
    (h : ExecuteOncePre V Z σz mz PR rt (So + frameSize) σ H x program bl seg m) {V' : ExecVocab} {e : DataMem}
    (hm2 : ∀ q, (e.get? q).isSome = (m.dmem.get? q).isSome) (hs2 : ∀ q, ¬ HeldMem σ H q → e.get? q = m.dmem.get? q)
    (hret : OkRet Block (onceCall V' rt So σ (HeldMem σ H) program { m with dmem := e }) (InRegions (onceBuf m)) R Lr (hk.block lanesBytes) hm y r pcs rh hc es d1 st)
    (hLr : RestOk rt (topoShared (histVocab V hV σ H m (· ∈ onceBuf m) h.histPre)) σ (HeldMem σ H) m Lr)
    {ks : ProverAsm.Model.Orch.Blocks} {n : Nat} (hv : VecHdrAt d1.dmem (reg m .r9) hk n)
    (hks : LanesAt d1.dmem hk.ptr n ks)
    (hR : Rel program seg (.ok (some (runExec y r.steps pcs r.bytecodeCount (cntMax y r pcs) es))) ks) :
    ExecuteOncePost V Rel (runRepr Block) rt (So + frameSize) σ H program seg m st.data := by
  obtain ⟨σ', hrt⟩ := hret.rt
  have hrun := hret.run
  have hc0 : fieldOf st.data.dmem (reg m .rdi) 0 = hm.runPtrs.pagesCap := by
    have := (ProverAsm.Bus.X64.wordAt_of_usizeAt hrun.pagesCap).2
    unfold fieldOf
    rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
    exact this
  have hc63 := hrun.cap63
  refine once_post hV h hm2 hs2 ⟨hret.pc, hret.rsp, hret.saved, hret.same, hret.df, hret.rt, fun a ha ↦ hret.kept a ha⟩ hLr hv hks hR ⟨?_, ?_, hm.runPtrs, hrun,
    hret.blocks.symm, starts_ne hrt.at'.2.1 (fun b hb ↦ (hrt.live b).mpr (.inl (List.mem_append_left _ hb))) (List.nodup_append.mp hrt.nodup).1⟩
  · rw [hc0]
    omega
  · rw [hc0]
    omega

#guard_axioms once_post_ok

end

end ProverX64V3Clmul.Execute.ExecOnce
