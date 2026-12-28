module

public import ProverX64V3Clmul.Execute.ExecOnce.OnceReal
public import ProverX64V3Clmul.Execute.ExecOnce.EntrySeed
import ProverAsm.Contract.Prove.HoldShared
import ProverAsm.Model.End.WitnessName
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): from the entry to the interpreter's precondition, for the pinned layout

The program and the witness are laid out as the pinned build does (`shimRepr`), and the caller's `Vec<Lanes>` is empty.

- `elems_same`: the witness's elements' blocks depend on the elements' bytes and blocks only;
- `entrySeg_elems`: `EntrySeg`, the witness's blocks its elements' (`elemsBlocks`);
- **`seed_run`**: from the entry to the call of `segments::run` or `walk::<Mem>`, with its precondition at the real
  runtime, or a stop.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (Input ValidInput SliceAt)
open ProverAsm.Statement.TranscriptTier (Region VecHdr VecHdrAt InRegions)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Execute
open ProverAsm.Model.End
open ProverAsm.Model.End.Repr (shimRepr)
open ProverX64V3Clmul.DispKit (ColdStop)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open LeanVM.Parameters (E)

public section

/-- **The elements' blocks** are the same in a memory with the same bytes in the elements and in these blocks. -/
theorem elems_same {d d' : DataMem} {w : BitVec 64} {wit : List (String × List (List E))}
    (h : SliceAt 48 8 shimRepr.witnessElem d w.toNat wit)
    (hs : ∀ i < wit.length, ∀ b ∈ (w + BitVec.ofNat 64 (48 * i), 48) :: elemBlocks d (w + BitVec.ofNat 64 (48 * i)),
      ∀ j < b.2, d'.get? (b.1 + BitVec.ofNat 64 j) = d.get? (b.1 + BitVec.ofNat 64 j)) :
    elemsBlocks d' w 0 wit.length = elemsBlocks d w 0 wit.length := by
  unfold elemsBlocks
  rw [List.flatMap_def, List.flatMap_def, List.map_congr_left fun j hj ↦ ?_]
  have hj' : j < wit.length := by
    have := (List.mem_range'_1.mp hj).2
    omega
  exact ProverAsm.Model.End.Repr.elemBlocks_congr (elem_at h hj') (hs j hj')

variable [Host] {V : ExecVocab} {tb cell : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData} {w0 : DataMem}
  {Z : BitVec 64 → Prop} {σ0 σ : RtState} {m0 m : MachineData} {rt : Runtime} {S n : Nat} {H : BitVec 64 → Prop}
  {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool} {k St Sp Sd : Nat}
  {Stp : MachineState → Prop}

/-- **What the calls take of the entry**, the witness's blocks its elements'. `hel`: these blocks are live and none of
the shared memory's. -/
theorem entrySeg_elems (h : ExecuteOncePre V Z σ0 m0 shimRepr rt (S + frameSize) σ H x program bl seg m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0)
    (hCl : LoopConsts Z σ0 m0) (hC : SegConsts Z σ0 m0) (hP : ProgramLaws shimRepr)
    (hlive : StackOffLive σ (rspOf m - BitVec.ofNat 64 (S + frameSize)) (S + frameSize + 8))
    (hvec : ∀ b ∈ σ.live, Apart b.1 b.2 (reg m .r9) 24) (hcap : VecHdrAt m.dmem (reg m .r9) ⟨0, 8⟩ 0)
    (hel : ∀ b ∈ elemsBlocks m.dmem (reg m .rdx) 0 program.decoded.witness.length,
      b ∈ (view σ H fun _ ↦ False).live) :
    ∃ lq ops, EntrySeg (onceCall V rt S σ H program m) (program.decoded.compiled program.decoded.hints)
      program.decoded.witness (elemsBlocks m.dmem (reg m .rdx) 0 program.decoded.witness.length) ⟨0, 8⟩ lq ops := by
  have hn : (onceCall V rt S σ H program m).n = program.decoded.witness.length := List.length_map _
  have hbl : bl = programBlocks m.dmem (reg m .rsi) := h.prog.2.2
  have hq : EntryReads (onceCall V rt S σ H program m) [] :=
    { live := fun b hb ↦ ⟨by
        rcases List.mem_append.mp hb with hb | hb
        · have hb : b ∈ bl := hbl ▸ hb
          exact mem_view.mpr ⟨h.blLive b hb, h.inputs.1 b hb⟩
        · exact hel b (hn ▸ hb), List.not_mem_nil⟩
      got := h.progGot
      image := fun p ⟨r, hr, hp⟩ hx ↦ by
        refine (h.reads p ⟨(reg m .rsi, 216), by simp [onceRd], hx⟩).elim (hC.off r hr p hp) fun ⟨l, hl, hin⟩ ↦ ?_
        obtain ⟨i, hi, rfl⟩ := range_offset hin
        exact h.progGot l hl i hi hx
      lanes := fun b hb ↦ absurd hb List.not_mem_nil }
  obtain ⟨ctrl, N, ops, -, hS⟩ := entrySeg_seed hP (entry_of_shared h hsp hv hO hP shimRepr_name).1
    ⟨fun b hb ↦ hlive b (mem_view.mp hb).1, fun b hb ↦ hvec b (mem_view.mp hb).1⟩ (entryRo_of h hC)
    (loopRo_of_shared h hCl) (segImage_of h hC) hq h.prog rfl h.slice hcap
  exact ⟨_, ops, hn ▸ hS⟩

/-- **From the entry of `execute_once` to the interpreter's precondition**, or a stop in `Stp`: with the flag `seg` at
the call of `segments::run`, else at that of `walk::<Mem>`. `W T`: what a dispatch of `T` threads writes. -/
theorem seed_run {W : Nat → BitVec 64 → Prop} (hpl : Placed code k)
    (h : ExecuteOncePre (onceVocab tb cell off σs ms w0).whole Z σ0 m0 shimRepr rt (S + segRunFrame + frameSize) σ H x
      program bl seg m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0)
    (hCl : LoopConsts Z σ0 m0) (hC : SegConsts Z σ0 m0) (hP : ProgramLaws shimRepr)
    (hlive : StackOffLive σ (rspOf m - BitVec.ofNat 64 (S + segRunFrame + frameSize)) (S + segRunFrame + frameSize + 8))
    (hvec : ∀ b ∈ σ.live, Apart b.1 b.2 (reg m .r9) 24) (hcap : VecHdrAt m.dmem (reg m .r9) ⟨0, 8⟩ 0)
    (hel : ∀ b ∈ elemsBlocks m.dmem (reg m .rdx) 0 program.decoded.witness.length,
      b ∈ (view σ (HeldMem σ H) fun _ ↦ False).live)
    (hmf : program.decoded.mainFrame < maxCells) (hnm : (program.decoded.witness.map (·.1)).Nodup)
    (hStp : ∀ st, ColdStop st → Stp st) (hst : StopsOk Stp)
    (hD : PlanSite Stp rt (planCall tb cell off σs ms w0 rt (S + segRunFrame) σ H program m h.histPre) σ tb cell off
      St Sp Sd)
    (hX : ∀ q, ImgRw tb q → H q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q)
    (hXO : ∀ q, OwnThread tb cell off q → ImgRw tb q) (hI : ImageHere proveImage n σ tb off m)
    (hfmt : ∀ Sh, TwiceFormatSpec (plainRt rt Sh) (S + segRunFrame))
    (hnew : ∀ Sh, ExecErrorNewAllocSpec (plainRt rt Sh) (S + segRunFrame))
    (htls : TlsGetAddrSpec rt (S + segRunFrame) tb)
    (L : ∀ Sh, OnceLib (plainRt rt Sh) (S + segRunFrame))
    (hte : Apart (addrOf Hints.tableLabel) Hints.tableBytes (gotAddr "__errno_location") 8)
    (henv : ∀ V w, EnvLookupP (onceCall V rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hW : ∀ T p, W T p → HeapByte Z σ0 m0 p) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ ∃ (w : DataMem) (T : Nat) (r : RtState) (t : Option Hints.GPowHdr)
      (Hq : BitVec 64 → Prop), SameOutside m.dmem w InTopo ∧
        (callVocab tb cell off σs ms w0 σ H m h.histPre w).Sh.At r st.data.dmem Hq ∧
        programBlocks w (reg m .rsi) = programBlocks m.dmem (reg m .rsi) ∧
        RealCall k (onceCall (callVocab tb cell off σs ms w0 σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H)
            program { m with dmem := w }) (program.decoded.compiled program.decoded.hints) program.decoded.witness
          (elemsBlocks m.dmem (reg m .rdx) 0 program.decoded.witness.length) x.prog x.input.word0 x.input.word1 rt S T
          (W T) seg r t st) ⟨m, Host.addrOf k⟩ := by
  -- a byte of the entry that is in a block, or in a caller's object, is none of `TOPOLOGY`'s
  have htop : ∀ q, InTopo q → HeldMem σ H q := fun q hq ↦
    .inl (hX q (stat_image (.inl ⟨(topologyLabel, 24), by decide +kernel, hq⟩))).1
  refine (calls_of_entry (fun _ hk wb ↦ hk = ⟨0, 8⟩ ∧
      wb = elemsBlocks m.dmem (reg m .rdx) 0 program.decoded.witness.length) hpl h hsp hv hO hP shimRepr_name
    (fun V w hout h2 ↦ ?_) hmf hnm hStp hst hD hX hXO hI hfmt hnew htls L hte henv).mono fun st a ↦ a.imp_right
      fun ⟨w, T, hk, wb, h2, hT, _, hout, ⟨_, e⟩, a⟩ ↦ ?_
  · have keep : ∀ q, ¬ HeldMem σ H q → w.get? q = m.dmem.get? q := fun q hq ↦ hout q fun hx ↦ hq (htop q hx)
    have hlen : ∀ i < program.decoded.witness.length, ∀ b ∈ (reg m .rdx + BitVec.ofNat 64 (48 * i), 48) ::
        elemBlocks m.dmem (reg m .rdx + BitVec.ofNat 64 (48 * i)), ∀ j < b.2,
        w.get? (b.1 + BitVec.ofNat 64 j) = m.dmem.get? (b.1 + BitVec.ofNat 64 j) := fun i hi b hb j hj ↦ by
      refine keep _ fun hx ↦ ?_
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (names_of (h.preVocab hX) shimRepr_name hi).1.1.2.2.2 j hj (.inr (.inl (.inl hx)))
      · have hb' := hel b (List.mem_flatMap.mpr ⟨i, List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩, hb⟩)
        exact (mem_view.mp hb').2 ⟨_, hx, inRange_add hj⟩
    have e := elems_same h.slice hlen
    have hr9 := obj_area (h.preVocab hX) (o := (reg m .r9, 24)) (by simp [onceWr]) (Nat.succ_pos _)
    have hcap' : VecHdrAt w (reg m .r9) ⟨0, 8⟩ 0 := Hints.VecHdrAt.of_agree hcap fun q hq ↦ by
      obtain ⟨j, hj, rfl⟩ := range_exists hq
      exact keep _ fun hx ↦ hr9.2.2.2 j hj (.inr (.inl (.inl hx)))
    obtain ⟨lq, ops, hS⟩ := entrySeg_elems h2 hsp hv hO hCl hC hP hlive hvec hcap' (by
      show ∀ b ∈ elemsBlocks w (reg m .rdx) 0 program.decoded.witness.length, _
      rw [e]
      exact hel)
    refine ⟨⟨0, 8⟩, _, lq, ops, ⟨rfl, rfl⟩, ?_⟩
    rw [← e]
    exact hS
  · obtain ⟨r, t, Hq, b1, b2⟩ := calls_real hT (topoRo_of h2 hC (hW T)) a
    exact ⟨w, T, r, t, Hq, hout, b1, h2.prog.2.2.symm.trans h.prog.2.2, e ▸ b2⟩

end

#guard_axioms elems_same
#guard_axioms entrySeg_elems
#guard_axioms seed_run

end ProverX64V3Clmul.Execute.ExecOnce
