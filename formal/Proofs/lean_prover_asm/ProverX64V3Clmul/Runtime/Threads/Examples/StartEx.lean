import ProverX64V3Clmul.Runtime.Threads.DrainEndsEx
import ProverX64V3Clmul.Runtime.Threads.Start.Statement

/-!
# `StartSafe`'s premises at one state: the pieces (threads, the examples)

Example (a1) of the start (C12.09): `StartSafe`'s premises together at one state with two threads. This file gives
the pieces over any host; the plan is in `Threads/HANDOFF.md` ("Worker ThreadStart31").

- `exR`, `exR_hyp`: a rely that `StartHyp` asks (`R`): the kept bytes as they were, a nonzero `DTORS` still nonzero,
  `DTORS` and the handle's count still mapped. It is one for any library states `Lg` that own none of those bytes.
- `startS`, `start_global_of`: the state, thread 0 `z` (in a site's wait, in the example), the worker
  `w` (at `thread_start`'s entry, in the example) on memory `d`, any library state `g`, in `DrainEndsEx`'s layout
  `exL`; `StartSafe`'s first four premises (`DrainEnds`' four: `ThreadsAt`, `LibModel` as `LibContracts` at `WLib.B`
  and `WLib.K`, `OwnApart`, `SpawnOk`) hold there with the witness library, in order at every state and owning
  `WLib.O`.
-/

namespace ProverAsm.Threads.Examples

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverAsm.Threads.Start

section
variable [Host]

/-- **The example's rely** of the thread's view: the bytes of `K` as they were, a nonzero `DTORS` still nonzero, and
`DTORS` and the 8 bytes at `tp` (the handle's count) still mapped. -/
def exR (K : BitVec 64 → Prop) (tp : BitVec 64) (d d' : DataMem) : Prop :=
  (∀ q, K q → d'.get? q = d.get? q) ∧
    (¬ WordAt d (addrOf dtorsKeyLabel) 8 0 → ¬ WordAt d' (addrOf dtorsKeyLabel) 8 0) ∧
    ∀ q, InRange (addrOf dtorsKeyLabel) 8 q ∨ InRange tp 8 q → (d.get? q).isSome → (d'.get? q).isSome

/-- `DTORS`' word as it was, where its bytes are. -/
theorem dtors_tr {d d' : DataMem} (he : ∀ q, InRange (addrOf dtorsKeyLabel) 8 q → d'.get? q = d.get? q) {v : Nat}
    (h : WordAt d (addrOf dtorsKeyLabel) 8 v) : WordAt d' (addrOf dtorsKeyLabel) 8 v :=
  DrainWalk.wordAt_tr h fun i hi ↦ he _ (DrainWalk.in_lt hi (by decide))

/-- **`exR` is a rely `StartHyp` asks**, for library states `Lg` that own no byte of `K`, of `DTORS` or of the
handle's count. -/
theorem exR_hyp {G : Type} {Call : LibCalls G} {Lg : G → Prop} {K W : BitVec 64 → Prop} {tp : BitVec 64}
    (hown : ∀ g, Lg g → ∀ q, K q ∨ InRange (addrOf dtorsKeyLabel) 8 q ∨ InRange tp 8 q → ¬ Call.own g q) :
    StartHyp Call Lg (exR K tp) tp K W where
  refl _ := ⟨fun _ _ ↦ rfl, id, fun _ _ h ↦ h⟩
  trans _ _ _ h₁ h₂ := ⟨fun q hq ↦ (h₂.1 q hq).trans (h₁.1 q hq), fun h ↦ h₂.2.1 (h₁.2.1 h),
    fun q hq h ↦ h₂.2.2 q hq (h₁.2.2 q hq h)⟩
  keep _ _ h := h.1
  dtors _ _ h := h.2.1
  mapped _ _ h := h.2.2
  wr X _ hD d₁ d₂ e₁ e₂ hR h₁ h₂ hX := by
    -- a byte of `e₂` is `e₁`'s where `X` holds, `d₂`'s (so `d₁`'s where `R` keeps it) elsewhere
    have he : ∀ q, (¬ X q → d₂.get? q = d₁.get? q) → e₂.get? q = e₁.get? q := fun q hd ↦ by
      by_cases hx : X q
      · exact hX q hx
      · rw [h₂ q hx, hd hx, h₁ q hx]
    refine ⟨fun q hq ↦ he q fun _ ↦ hR.1 q hq, fun hne h0 ↦ ?_, fun q hq hs ↦ ?_⟩
    · rcases hD with hin | hout
      · exact hne (dtors_tr (fun q hq ↦ (hX q (hin q hq)).symm) h0)
      · have hd₂ : WordAt d₂ (addrOf dtorsKeyLabel) 8 0 := dtors_tr (fun q hq ↦ (h₂ q (hout q hq)).symm) h0
        exact hR.2.1 (fun hd₁ ↦ hne (dtors_tr (fun q hq ↦ h₁ q (hout q hq)) hd₁)) hd₂
    · by_cases hx : X q
      · rw [hX q hx]; exact hs
      · rw [h₂ q hx]; exact hR.2.2 q hq (by rw [← h₁ q hx]; exact hs)
  lib g d₁ d₂ d₃ hg hR h₃ := by
    have he : ∀ q, K q ∨ InRange (addrOf dtorsKeyLabel) 8 q ∨ InRange tp 8 q → d₃.get? q = d₂.get? q :=
      fun q hq ↦ h₃ q (hown g hg q hq)
    refine ⟨fun q hq ↦ (he q (.inl hq)).trans (hR.1 q hq), fun hne h0 ↦ ?_, fun q hq hs ↦ ?_⟩
    · exact hR.2.1 hne (dtors_tr (fun q hq ↦ (he q (.inr (.inl hq))).symm) h0)
    · rw [he q (.inr hq)]; exact hR.2.2 q hq hs

end

/-- The bytes no library state owns in the example: the threads' own and the image's. -/
abbrev ThS [Host] (q : BitVec 64) : Prop := ThreadsOwn exL q ∨ HostImage q

/-- **The example's state**: thread 0 `z`, the worker `w`, the memory `d`, every buffer empty, the library's state
`g`. -/
def startS {G : Type} (z w : Thr MachineState) (d : DataMem) (g : G) : Sys MachineState DataMem Ent G :=
  ⟨d, fun i ↦ if i = 0 then some z else if i = 1 then some w else none, fun _ ↦ [], g⟩

/-- **`StartSafe`'s first four premises at `startS`** (`DrainEnds`' four, `LibModel` as `LibContracts` at the
witness's `WLib.B` and `WLib.K`), with the witness library of `Start.libContracts_exists`, in order at every state and
owning `WLib.O`, at any library state `g`, and a `pthread_create` that never answers (`noSpawn`), for a thread 0 `z`
of `exL`'s first block and a worker `w` of its second, each with its RSP and return address in its stack of `exL`, on
any host whose library entries are apart and whose text is `lib`. -/
theorem start_global_of [Host] (hA : LibApart) (hS : StartApart glibcAlloc) (hO : OtherApart)
    (lib : Int64 → Prop) (hT : TextOk lib) (hD : DtpoffIn 160) (rt : Runtime) (z w : Thr MachineState)
    (hz : z.tb = exL.tb 0)
    (hzst : InRange (exL.stack 0).1 (exL.stack 0).2 (rspOf z.st.data) ∧
      InRange (exL.stack 0).1 (exL.stack 0).2 (rspOf z.st.data + 7#64))
    (hw : w.tb = (exL.tb 1))
    (hwst : InRange (exL.stack 1).1 (exL.stack 1).2 (rspOf w.st.data) ∧
      InRange (exL.stack 1).1 (exL.stack 1).2 (rspOf w.st.data + 7#64)) (d : DataMem) (g : Start.WLib ThS) :
    ∃ C : LibCalls (Start.WLib ThS),
      ThreadsAt lib C noSpawn exL (startS z w d g) ∧ LibContracts rt C lib exL.errnoOff WLib.B WLib.K ∧
      OwnApart C (ThreadsOwn exL) ∧ SpawnOk C noSpawn rt exL ∧ (∀ g, C.ok g) ∧ ∀ g q, C.own g q ↔ g.O q := by
  obtain ⟨C, hLM, -, hOA, hok, hown⟩ := Start.libContracts_exists hA hS hO rt lib hT exL.errnoOff (ThreadsOwn exL)
  have hth : ThreadsOf exL (startS z w d g) := fun i t h ↦ by
    rcases i with _ | _ | i <;> simp [startS] at h <;> subst h
    · exact ⟨by decide, hz⟩
    · exact ⟨by decide, hw⟩
  have hst : ∀ i t, (startS z w d g).thr i = some t →
      InRange (exL.stack i).1 (exL.stack i).2 (rspOf t.st.data) ∧
        InRange (exL.stack i).1 (exL.stack i).2 (rspOf t.st.data + 7#64) := fun i t h ↦ by
    rcases i with _ | _ | i <;> simp [startS] at h <;> subst h
    · exact hzst
    · exact hwst
  exact ⟨C, threadsAt_noSpawn hth hst exL_apart (exL_tlsIn hD), hLM, hOA, noSpawn_ok rt, hok, hown⟩

end ProverAsm.Threads.Examples
