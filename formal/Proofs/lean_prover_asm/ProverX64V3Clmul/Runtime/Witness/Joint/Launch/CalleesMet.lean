import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.WalkSerial
import ProverX64V3Clmul.Execute.OpHandlersTarget
import ProverAsm.Heavy

/-!
# C6.12 and C6.16: the calls of `Stream::pop` and of `keccak_input`

At the state of `serial_hint_met`, with the registers of a call from the walk's frame:

- **`pop_met`**: the premises of `Stream::pop`'s two contracts, for a pop that succeeds (two values) and for one that fails (three values are asked, the entry has two);
- **`keccak_input_met`**: the premises of `keccak_input`'s contract, for the 17 cells that lie in the frame.

These calls are built, not reached: the walk's memory is that of the state, and the registers are ours.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Launch

open NativeRustcX64 ProverAsm.Runtime
open LeanVM.Parameters
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.WalkMem

section
variable [Host] {x : WalkMem.Ctx} {s : LS} {L : Nat} {m : MachineData}

/-- The machine at a call from the walk's frame, with the three arguments. -/
def callMachine (x : WalkMem.Ctx) (m : MachineData) (a b c : BitVec 64) : MachineData :=
  { m with regs := { m.regs with rsp := ⟨x.R - 8#64⟩, rdi := ⟨a⟩, rsi := ⟨b⟩, rdx := ⟨c⟩ } }

/-- The callees' precondition on the loop's memory. -/
theorem call_pre (h : On x s L m) (a b c : BitVec 64) : MemCallPre x.rt x.S s.σ x.ma s.hm s.mem s.tb (callMachine x m a b c) :=
  h.memCallPre (m := callMachine x m a b c) rfl h.df (fun _ h ↦ h) (W := fun _ ↦ False) (fun _ _ ↦ rfl) fun _ h ↦ h.elim

/-- The call of `Stream::pop` for `n` values of the first stream. -/
abbrev popCall (x : WalkMem.Ctx) (s : LS) (m : MachineData) (n : Nat) : MachineData := callMachine x m (x.slot 2416) s.hs.ptr (BitVec.ofNat 64 n)

/-- **Both pops' premises**, where the run has the loop's stream. -/
theorem pops (h : On x s L m) (hS : 296 ≤ x.S) (hst : s.r.streams = #[⟨some ents, 0⟩]) :
    Pop.PopPre (popCall x s m 2) ∧ ∃ (e : BitVec 64 × Nat) (rd : BitVec 64 → Prop), SegWalk.PopFailPre x.rt x.S s.σ ⟨some ents, 0⟩ e 3 rd (popCall x s m 3) := by
  have e0 : s.hs.ptr = s.hs.ptr + BitVec.ofNat 64 (40 * 0) := (BitVec.add_zero _).symm
  have hi : 0 < s.r.streams.size := by rw [hst]; decide
  have hP := E2.Witness.popFailPre_of (m1 := popCall x s m 3) h rfl h.df h.held (call_pre h _ _ _) (oo := 2416) (by decide) (h.slotOut (m := popCall x s m 3) rfl (fun _ h ↦ h) (o := 2416) (n := 72) (by decide) (by decide)) rfl e0 hi (len := 3) rfl
  have hg : s.r.streams[0] = ⟨some ents, 0⟩ := by simp only [hst]; rfl
  rw [hg] at hP
  exact ⟨E2.popPre_of h (m1 := popCall x s m 2) rfl h.held (call_pre h _ _ _) hS (oo := 2416) (by decide) rfl (sid := 0) e0 (st := ⟨some ents, 0⟩) (by rw [hst]; rfl) rfl
    (e := ent 0) (ents_at (by decide)) rfl, _, _, hP⟩

/-- The premises of `keccak_input`'s contract (`SegWalk.KeccakInputSpec`), at the machine `m`. -/
def InputPre (rt : Runtime) (S : Nat) (σ : RtState) (fl : LeanVM.Semantics.KeccakFlags) (reads : List (K × K)) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ SegWalk.OutOk σ m S (NativeRustcX64.reg m .rdi) SegWalk.inputBytes ∧ SegWalk.FlagsArg (NativeRustcX64.reg m .rsi) fl ∧ reads.length = 17 ∧ SegWalk.OutOk σ m S (NativeRustcX64.reg m .rdx) (16 * 17) ∧
    SegWalk.LimbsAt m.dmem (NativeRustcX64.reg m .rdx) reads ∧ Apart (NativeRustcX64.reg m .rdx) (16 * 17) (NativeRustcX64.reg m .rdi) SegWalk.inputBytes

omit [Host] in
/-- The element whose lane is the word at `a`. -/
def limbAt (d : DataMem) (a : BitVec 64) : K := ⟨UInt64.ofNat (wordOf d a 8)⟩

omit [Host] in
theorem limb_word {d : DataMem} {a : BitVec 64} (h : Mapped d a 8) : WordAt d a 8 (limbAt d a).lane.toNat := by
  refine ⟨h, ?_⟩
  show wordOf d a 8 = (UInt64.ofNat (wordOf d a 8)).toNat
  have := ProverX64V3Clmul.Trace.wordOf_lt' d a 8
  exact (UInt64.toNat_ofNat_of_lt' this).symm

/-- **The premises of `keccak_input`**: the result at the walk's slot 464, the 17 cells at 144, the capacity of padding in the flags. -/
theorem input_pre (h : On x s L m) (fl : LeanVM.Semantics.KeccakFlags) : ∃ reads, InputPre x.rt x.S s.σ fl reads
    (callMachine x m (x.slot 464) (BitVec.ofNat 64 (fl.odd.toNat + 65536 * fl.val.toNat)) (x.slot 144)) := by
  have P := call_pre h (x.slot 464) (BitVec.ofNat 64 (fl.odd.toNat + 65536 * fl.val.toNat)) (x.slot 144)
  have o1 := h.slotOut (m := callMachine x m (x.slot 464) (BitVec.ofNat 64 (fl.odd.toNat + 65536 * fl.val.toNat)) (x.slot 144)) rfl (fun _ h ↦ h) (o := 464) (n := 216) (by decide) (by decide)
  have o2 := h.slotOut (m := callMachine x m (x.slot 464) (BitVec.ofNat 64 (fl.odd.toNat + 65536 * fl.val.toNat)) (x.slot 144)) rfl (fun _ h ↦ h) (o := 144) (n := 272) (by show 144 + 8 + 272 ≤ 2696; omega) (by show 0 < 272; omega)
  have mp : ∀ o, o + 8 ≤ 272 → Mapped m.dmem (x.slot 144 + BitVec.ofNat 64 o) 8 := fun o ho i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact o2.1 (o + i) (by omega)
  refine ⟨List.ofFn fun j : Fin 17 ↦ (limbAt m.dmem (x.slot 144 + BitVec.ofNat 64 (16 * j)), limbAt m.dmem (x.slot 144 + BitVec.ofNat 64 (16 * j + 8))), P.rt, h.df, o1, ?_, List.length_ofFn, o2, fun j hj ↦ ?_, ?_⟩
  · show SegWalk.FlagsArg (BitVec.ofNat 64 _) fl
    unfold SegWalk.FlagsArg
    cases fl.odd <;> cases fl.val <;> decide
  · have hj : j < 17 := by simpa using hj
    simp only [List.getElem_ofFn]
    exact ⟨limb_word (mp _ (by omega)), limb_word (mp _ (by omega))⟩
  · have h1 := h.frame_noWrap
    unfold NoWrap at h1
    have e : ∀ o < 2600, (x.slot o).toNat = (x.R - 8#64).toNat + (o + 8) := fun o ho ↦ by
      have e1 : x.slot o = x.R - 8#64 + BitVec.ofNat 64 (o + 8) := by simpa using x.slot_add o 0
      rw [e1, ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by have : frameBytes = 2696 := rfl; omega)]
    unfold Apart
    left
    show (x.slot 144).toNat + 272 ≤ (x.slot 464).toNat
    rw [e _ (by decide), e _ (by decide)]
    omega

omit [Host] in
/-- The model's pop of three values fails: the entry has two. -/
theorem pop_three : ∃ f, (⟨some ents, 0⟩ : ProverAsm.Model.Execute.Stream).pop 3 = .error f := by
  unfold ProverAsm.Model.Execute.Stream.pop
  simp only [ents_at (show 0 < 22 by decide)]
  exact ⟨_, rfl⟩

omit [Host] in
/-- The model's pop of two values succeeds. -/
theorem pop_two : ∃ v, (⟨some ents, 0⟩ : ProverAsm.Model.Execute.Stream).pop 2 = .ok v := by
  unfold ProverAsm.Model.Execute.Stream.pop
  simp only [ents_at (show 0 < 22 by decide)]
  exact ⟨_, rfl⟩

end

/-- **The premises of both contracts of `Stream::pop` hold at calls from one state**, with the pinned code: a pop of two values, which the model grants, and one of three, which it refuses. -/
theorem pop_met : ∃ (_ : Host) (rt : Runtime) (S : Nat) (σ : RtState) (stream : ProverAsm.Model.Execute.Stream) (e : BitVec 64 × Nat) (rd : BitVec 64 → Prop) (m2 m3 : MachineData),
    Deployment.C6.Target.WalkLib rt S ∧ (∃ k, NativeRustcX64.Placed StreamPop.code k) ∧ (Pop.PopPre m2 ∧ ∃ v, stream.pop 2 = .ok v) ∧ (SegWalk.PopFailPre rt S σ stream e 3 rd m3 ∧ ∃ f, stream.pop 3 = .error f) := by
  obtain ⟨_, rt, S, k, m0, t, j, x, s, L, hp, sp, hW, hk, -, -, -, -, rfl, rfl, -, hst, hP⟩ := serial_hint_met
  obtain ⟨h2, e, rd, h3⟩ := pops hP.on (Nat.le_trans (by decide) (Nat.le_trans (Nat.le_add_left 3344 _) hW.room)) hst
  exact ⟨_, x.rt, x.S, s.σ, _, e, rd, _, _, hW, hW.code.pop, ⟨h2, pop_two⟩, h3, pop_three⟩

/-- **The premises of `keccak_input`'s contract hold at a call from one state**, for each value of the flags, with the pinned code. -/
theorem keccak_input_met : ∃ (_ : Host) (rt : Runtime) (S : Nat) (σ : RtState), Deployment.C6.Target.WalkLib rt S ∧ (∃ k, NativeRustcX64.Placed KeccakKeccakInput.code k) ∧ 424 ≤ S ∧
    ∀ fl, ∃ (reads : List (K × K)) (m : MachineData), InputPre rt S σ fl reads m := by
  obtain ⟨_, rt, S, k, m0, t, j, x, s, L, hp, sp, hW, hk, -, -, -, -, rfl, rfl, -, hst, hP⟩ := serial_hint_met
  refine ⟨_, x.rt, x.S, s.σ, hW, hW.code.keccakInput, Nat.le_trans (by decide) (Nat.le_trans (Nat.le_add_left 3344 _) hW.room), fun fl ↦ ?_⟩
  obtain ⟨reads, h⟩ := input_pre hP.on fl
  exact ⟨reads, _, h⟩

#guard_axioms pop_met
#guard_axioms keccak_input_met

end ProverX64V3Clmul.Runtime.Witness.Joint.Launch
