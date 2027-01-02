module

public import ProverX64V3Clmul.Execute.ExecOnce.ProveFront
public import ProverAsm.Contract.Prove.CutsMask
public import ProverX64V3Clmul.Runtime.FirstOutSetups
import ProverX64V3Clmul.Execute.ExecOnce.ExitUnmask
import ProverAsm.Heavy

/-!
# The facts of a call of Prove at a host with the same labels (x86-64)

Most of what is said of a state speaks of labels and of memory. So it holds at each host with the same labels and the same addresses (`SameLabels`), such as the host that stands still (`standHost`).

- `legalCall_there`: a legal call at the first host is one at the other;
- `buildStart_back`, `earlyBack_back`, `lateBack_back`, `frontStop_back`: what `front_on_trace` names at the other host holds at the first. Where such a fact speaks of the code, of a contract or of a possible run, the first host's own is a premise.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open ProverX64V3Clmul.DispKit (Runs RunsBy setupIn_labels)
open ProverX64V3Clmul.Execute.SegRun.Top (SegMode)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim (EntryBase EntryHyp)

public section

variable {H H' : Host} (hs : SameLabels H H')
include hs

set_option hygiene false in
/-- The fact `h` at the other host, or at the first. -/
local macro "move" h:ident : tactic => `(tactic| first | exact $h | (rw [hs.inst] at $h:ident; exact $h) | (rw [hs.inst]; exact $h))

/-! ## The call -/

private theorem content_there {σ : RtState} {d : DataMem} (hk : ∀ k, @NativeRustcX64.Placed H' ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp.code k → @NativeRustcX64.Placed H ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp.code k) (h : @ProverX64V3Clmul.Shim.StaticsContent H σ d) : @ProverX64V3Clmul.Shim.StaticsContent H' σ d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun k hk' ↦ ?_, ?_, ?_, ?_, ?_⟩
  · move h1
  · move h2
  · move h3
  · move h4
  · move h5
  · move h6
  · move h7
  · have h := h8 k (hk k hk')
    unfold ProverX64V3Clmul.Shim.DecodeOp.TableAt ProverX64V3Clmul.Shim.DecodeOp.tab at h ⊢
    simp only [hs.addr]
    move h
  · move h9
  · move h10
  · move h11
  · move h12

private theorem entryBase_there {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} (h : @EntryBase H b x R) : @EntryBase H' b x R := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  refine @EntryBase.mk H' _ _ _ h1 h2 h3 h4 h5 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h15 ?_ ?_
  · unfold ProverX64V3Clmul.Shim.JumpTableAt at h6 ⊢
    simp only [hs.addr]
    move h6
  · move h7
  · move h8
  · move h9
  · move h10
  · move h11
  · move h12
  · move h13
  · move h14
  · move h16
  · move h17

/-- **A legal call at the first host is one at the other.** `hk`: where one function is placed at the other host, it is at the first. -/
theorem legalCall_there {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off : Nat} {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr}
    (hk : ∀ k, @NativeRustcX64.Placed H' ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp.code k → @NativeRustcX64.Placed H ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp.code k) (I : @LegalCall H b x R tb cell off M t) : @LegalCall H' b x R tb cell off M t := by
  obtain ⟨⟨a1, a2, h1, gb, h2, h3, h4⟩, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12⟩ := I
  have st : @ProverX64V3Clmul.Shim.StartStatics H' b.σ₀ b.m0.dmem _ _ := ⟨content_there hs hk h1, gb, fun d' hd ↦ content_there hs hk (h2 d' (by move hd)), by move h3, by move h4⟩
  refine @LegalCall.mk H' _ _ _ _ _ _ _ _ (@EntryHyp.mk H' _ _ _ (entryBase_there hs a1) ?_ st) ?_ i3 ?_ ?_ i6 ?_ i8 ?_ ?_ i11 i12
  · move a2
  · move i2
  · move i4
  · move i5
  · move i7
  · move i9
  · move i10

/-! ## The build's start -/

private theorem wide_back {S : Nat} {σ : RtState} {tb : BitVec 64} {off : Nat} {m : MachineData} (h : @WideImage H' S σ tb off m) : @WideImage H S σ tb off m := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [imageList_same hs] at h4 h5
  apply @WideImage.mk H
  · move h1
  · move h2
  · move h3
  · exact h4
  · exact h5

private theorem warmList_eq : @warmList H' = @warmList H := by
  funext tb
  unfold warmList
  rw [hs.inst]

private theorem rest_back {S : Nat} {σ : RtState} {tb : BitVec 64} {off : Nat} {a : BuildArgs} {m : MachineData} (h : @BuildRest H' S σ tb off a m) : @BuildRest H S σ tb off a m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rw [warmList_eq hs] at h4
  rw [imageList_same hs] at h5
  apply @BuildRest.mk H
  · exact wide_back hs h1
  · move h2
  · move h3
  · move h4
  · move h5
  · move h6
  · move h7
  · move h8

private theorem entry_back {rt : Runtime} {S : Nat} {σ : RtState} {tb : BitVec 64} {off : Nat} {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData}
    (h : @ProverAsm.Contract.Prove.Handoff.Entry H' rt S σ tb off x pi κ img steps hold a m) : @ProverAsm.Contract.Prove.Handoff.Entry H rt S σ tb off x pi κ img steps hold a m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39⟩ := h
  apply @ProverAsm.Contract.Prove.Handoff.Entry.mk H
  case rows => exact h1
  case layout => exact h2
  case admitted => exact h3
  case args => exact h4
  case argsStable => exact h5
  case layoutOff => exact h6
  case counts => exact h7
  case spanBound => exact h8
  case bytecodeCounts => exact h9
  case bytecodeCountSize => exact h10
  case liveIn => exact h11
  case rate => exact h12
  case seed => move h13
  case seedBounds => exact h14
  case seedOff => move h15
  case frame => move h16
  case stackOffLive => move h17
  case align => exact h18
  case df => exact h19
  case runtime => move h20
  case dispatcher => exact h21
  case link => move h22
  case file => move h23
  case fillsPlaced => move h24
  case powersConst => move h25
  case loader => move h26
  case image =>
    unfold ImageOff at h27 ⊢
    move h27
  case imageOffFrame => move h28
  case hole => move h29
  case tables => move h30
  case inTask => move h31
  case owned => move h32
  case holdOff => move h33
  case programOwned => move h34
  case tablesOwned => move h35
  case frameOff => move h36
  case regions => move h37
  case inputsOff => move h38
  case dispatch =>
    unfold ProverAsm.Contract.Prove.Handoff.DispatchAt PoolPlacementAt at h39 ⊢
    dsimp only at h39 ⊢
    move h39

private theorem loaded_back {Z : BitVec 64 → Prop} {σ0 : RtState} {m0 : MachineData} {tb : BitVec 64} {off : Nat} (c : @WorkerPlaced H) (h : @ExecLoaded H' Z σ0 m0 tb off) : @ExecLoaded H Z σ0 m0 tb off := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := h
  apply @ExecLoaded.mk H
  · move h1
  · move h2
  · move h3
  · move h4
  · move h5
  · exact h6
  · move h7
  · move h8
  · exact c

private theorem ready_back {Z : BitVec 64 → Prop} {σ0 σ : RtState} {m0 m : MachineData} {tb : BitVec 64} {off : Nat} {M : BitVec 64 → Prop} (h : @ReadyFrom H' Z σ0 m0 σ tb off M m) : @ReadyFrom H Z σ0 m0 σ tb off M m := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  apply @ReadyFrom.mk H
  · move h1
  · move h2
  · move h3
  · move h4

private theorem from_back {Z : BitVec 64 → Prop} {σ0 σ : RtState} {m0 m : MachineData} {tb : BitVec 64} {S : Nat} {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {a : BuildArgs} (h : @BuildFrom H' Z σ0 m0 S σ tb M t a m) : @BuildFrom H Z σ0 m0 S σ tb M t a m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  apply @BuildFrom.mk H
  · exact h1
  · exact h2
  · move h3
  · move h4
  · move h5
  · move h6
  · move h7

/-- **The build's start at the other host is one at the first.** -/
theorem buildStart_back {b : ProverX64V3Clmul.Shim.Ctx} {tb : BitVec 64} {off cd : Nat} {x : ProverAsm.Statement.Input} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {q s : MachineState} {σ : RtState} {M M' : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {hold : List (BitVec 64 × Nat)}
    {a : BuildArgs} (c : @WorkerPlaced H) (h : @BuildStart H' b (@sharedMem (@instLabelsOfHost H') tb M' t) tb off cd x κ img steps q s σ M hold a) : @BuildStart H b (@sharedMem (@instLabelsOfHost H) tb M' t) tb off cd x κ img steps q s σ M hold a := by
  obtain ⟨h1, h2, h3, h4, h5, Z, R, K, σ0, m0, n, unit, cap, buf, u, g1, g2, g3, g4, g5, g6⟩ := h
  refine ⟨h1.trans (hs.addr _), h2.trans (hs.addr _), entry_back hs h3, rest_back hs h4, ?_, Z, R, K, σ0, m0, n, unit, cap, buf, u, loaded_back hs c g1, ?_, ?_, ready_back hs g4, from_back hs g5, ?_⟩
  · move h5
  · move g2
  · move g3
  · move g6

/-! ## The returns -/

private theorem kept_back {σ : RtState} {tb : BitVec 64} {off : Nat} {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {m : MachineData} (h : @KeptState H' σ tb off M t m) : @KeptState H σ tb off M t m := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := h
  apply @KeptState.mk H
  · move a1
  · move a2
  · exact a3
  · move a4
  · exact a5
  · move a6
  · move a7
  · move a8
  · move a9
  · move a10
  · move a11
  · move a12

private theorem keptByte_eq : @KeptByte H' = @KeptByte H := by
  funext σ tb M t q
  unfold KeptByte
  rw [hs.inst]

private theorem lateByte_eq : @LateByte H' = @LateByte H := by
  funext b tb M t q
  unfold LateByte
  rw [hs.inst]

section
variable {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb : BitVec 64} {off : Nat} {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {st : MachineState}

/-- **Prove's return with an early error at the other host is one at the first.** `I`, `hxo`: the premises of the call there. -/
theorem earlyBack_back (I : @LegalCall H b x R tb (tb + @addrOf (@instLabelsOfHost H) workerIdDtpoffLabel) off M t) (hxo : @ExecOnlyAt (@instLabelsOfHost H) b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (h : @EarlyBack H' Block C₀ b tb off M x st) : @EarlyBack H Block C₀ b tb off M x st := by
  obtain ⟨h1, σ, t', h2, h3, h4, h5, -⟩ := h
  rw [hs.inst] at h2 h4
  have h4 := kept_back hs h4
  refine @EarlyBack.mk H _ _ _ _ _ _ _ _ ?_ ⟨σ, t', h2, h3, h4, h5, @KeptState.laterCalls H _ _ _ _ _ _ _ _ _ _ _ h4 I hxo h2.2.1 h2.2.2⟩
  unfold ReturnK at h1 ⊢
  move h1

/-- **Prove's return with status 18 at the other host is one at the first.** -/
theorem lateBack_back {program : ProverAsm.Model.Shim.Program} {y : WalkState GPow} {es : List Emit} (I : @LegalCall H b x R tb (tb + @addrOf (@instLabelsOfHost H) workerIdDtpoffLabel) off M t)
    (hxo : @ExecOnlyAt (@instLabelsOfHost H) b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (h : @LateBack H' Block b tb off M t x program y es st) : @LateBack H Block b tb off M t x program y es st := by
  obtain ⟨h1, h2, h3, h4, σ, M', t', ⟨g1, g2, g3, g4, g5⟩, -⟩ := h
  unfold LateReturn at h2
  rw [lateByte_eq hs] at h2 g2 g5
  rw [keptByte_eq hs] at g4
  rw [hs.inst] at g1
  have g3 := kept_back hs g3
  refine @LateBack.mk H _ _ _ _ _ _ _ _ _ _ _ h1 ?_ h3 h4 ⟨σ, M', t', @LateKept.mk H _ _ _ _ _ _ _ _ _ g1 g2 g3 ?_ g5, @KeptState.laterCalls H _ _ _ _ _ _ _ _ _ _ _ g3 I hxo g1.2.1 g1.2.2⟩
  · unfold LateReturn
    move h2
  · move g4

end

/-! ## The stops -/

private theorem abort_back {st : MachineState} (hr : @Host.refuses H' → @Host.refuses H) (h : @AllocAbort H' st) : @AllocAbort H st := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, hr h3⟩
  · move h1
  · move h2

private theorem stops_back {md : SegMode} {st : MachineState} (hr : @Host.refuses H' → @Host.refuses H) (h : @SegMode.Stops H' md (@JoinStop H') st) : @SegMode.Stops H md (@JoinStop H) st := by
  have j : ∀ st, @JoinStop H' st → @JoinStop H st := fun st h ↦ by
    unfold JoinStop at h ⊢
    move h
  cases md with
  | any => exact j _ h
  | limit a => exact h.imp (abort_back hs hr) fun h ↦ ⟨h.1, j _ h.2⟩
  | alloc => exact abort_back hs hr h

/-- **A stop before the build's start at the other host is a stop of `RunStop` at the first.** `hrun`: a possible run of the other host is one of the first. `hT`, `hP`: the setups' contracts at the first. -/
theorem frontStop_back {md : SegMode} {Et Ep : MachineState → Prop} {b : ProverX64V3Clmul.Shim.Ctx} {tb : BitVec 64} {off cd : Nat} {st : MachineState} (hr : @Host.refuses H' → @Host.refuses H)
    (hrun : ∀ (E : MachineState → Prop) a b, @RunsBy H' (@Host.exe H') E a b → @RunsBy H (@Host.exe H) E a b) (hT : ∀ S, b.rt.budget ≤ S → @TopologyInitSpec H b.rt S tb) (hP : ∀ S, b.rt.budget ≤ S → @PoolInitSpec H b.rt S tb off)
    (h : @FrontStop H' md Et Ep (@AllocCause H') b tb off cd st) : @RunStop H md Et Ep (@AllocCause H) (@Runs H (@Host.exe H) ⟨b.m0, @Host.addrOf H b.k⟩) b tb off cd st := by
  cases h with
  | alloc h => exact @RunStop.alloc H _ _ _ _ _ _ _ _ _ _ (.inl (abort_back hs hr h))
  | setup h =>
    refine @RunStop.setup H _ _ _ _ _ _ _ _ _ _ ?_
    rcases h with ⟨S, h1, -, σ, h2, m, h3, h4, h5⟩ | ⟨S, h1, -, σ, T, h2, m, h3, h4, h5⟩
    · refine .inl ⟨S, h1, hT S h1, σ, h2, m, ?_, ?_, ?_⟩
      · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h3
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, (setupIn_labels hs.inst).1 a8⟩
        · move a1
        · move a2
        · move a3
        · move a4
        · move a5
        · move a6
        · move a7
      · have h := hrun _ _ _ h4
        rw [hs.addr] at h
        move h
      · have h := hrun _ _ _ h5
        unfold ProverX64V3Clmul.DispKit.TopoInitPost at h ⊢
        move h
    · refine .inr ⟨S, h1, hP S h1, σ, T, h2, m, ?_, ?_, ?_⟩
      · move h3
      · have h := hrun _ _ _ h4
        rw [hs.addr] at h
        move h
      · have h := hrun _ _ _ h5
        move h
  | segment h => exact @RunStop.segment H _ _ _ _ _ _ _ _ _ _ (stops_back hs hr h)
  | @layout d at_ h =>
    have g := hrun _ _ _ at_
    rw [hs.addr, hs.addr] at g
    refine @RunStop.layout H _ _ _ _ _ _ _ _ _ _ _ g ?_
    obtain ⟨σ, ⟨h1, m, h2, h3, h4⟩, h5⟩ := h
    refine ⟨σ, ⟨?_, m, ?_, ?_, ?_⟩, abort_back hs hr h5⟩
    · move h1
    · obtain ⟨h2, h6, h7⟩ := h2
      refine ⟨?_, h6.trans (hs.addr _), h7⟩
      move h2
    · have h := hrun _ _ _ h3
      rw [hs.addr] at h
      move h
    · have h := hrun _ _ _ h4
      move h

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.legalCall_there
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.buildStart_back
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.earlyBack_back
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.lateBack_back
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.frontStop_back
