module

public import ProverAsm.Commit.X64.Keep.PubCtr
public import ProverAsm.Commit.X64.Keep.PubOff
public import ProverAsm.Commit.X64.Keep.PubPlace
import ProverAsm.Heavy

/-!
# The boundaries of a sink call as one predicate

`callAt` is the boundary of block `i`'s call for each `b`: `SinkAt0`, `SinkAt1`, `SinkAt2`, and `SinkAtX b` from `3` on.
`pubCall` is the `At` of `SinkCodeStepsOnce InHole`: `callAt` with three facts that `atomicOnly` and `excl` need.

- `HoleAt.off`, `HoleAt.place`: the call's stack is off the hole, and the model's flags are at `a` or in the machine's
  block.
- `CallOff`: the call's stack and rows are off the job's bytes and off its heap in the machine's memory, and the stack
  is off the GOT slots. The boundaries `0` to `2` give it (`callAt_callOff`, `pubCall_of_low`). The boundary after the
  return (`SinkRet`) does not, so it goes from boundary to boundary: by `CallOff.run` along a segment that writes no
  byte of the builder's header, for then the heap at the segment's end is the heap at its start, and by
  `callAt_offStable` across another claim's step.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

section
variable [Host]

/-- **The boundary `b` of block `i`'s call** entered with the data `m`. `Sc` is the stack of `Once::call`'s closure,
`Sx` that of `complete`, `S0` that of the hash of many nodes. -/
def callAt (rt : Runtime) (Ss Sc Sx S0 : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData)
    (msg : List K) (pin : JPins) (cx : Ctx) (a : BitVec 64) (ka ki kq w : Nat) (c : Claim) (i : Nat)
    (m : MachineData) : Nat → MachineState → DataMem × (Claim → MLoc) → Prop
  | 0 => SinkAt0 rt Ss σ0 T sc 4 m0 msg pin cx a w c i m
  | 1 => SinkAt1 rt Ss Sc σ0 T sc 4 m0 msg pin cx a ka ki w c i m
  | 2 => SinkAt2 rt Ss σ0 T sc 4 m0 msg pin cx a ka w c i m
  | b + 3 => SinkAtX rt Ss Sx S0 σ0 T sc m0 msg pin cx a ka kq w c i m (b + 3)

/-- **The call's stack and rows are off the job**, for the call entered with the data `m` on `len` words, in the memory
`d`.

- `job`, `rows`: they hold no byte of `readJ`.
- `heap`: they are off the blocks of the job's heap in `d`.
- `got`, `heapGot`, `jobGot`: the stack, these blocks and the job's bytes are off the runtime's GOT slots. -/
structure CallOff (Ss : Nat) (m0 : MachineData) (pin : JPins) (len : Nat) (m : MachineData)
    (d : DataMem) : Prop where
  job : ∀ q, scratchRet m Ss q → ¬ readJ m0 4 pin q
  rows : ∀ q, InRange (reg m .rdx) (8 * len) q → ¬ readJ m0 4 pin q
  heap : ∀ b ∈ readHeap 4 m0 pin d, ∀ q, InRange b.1 b.2 q →
    ¬ (scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * len) q)
  got : ∀ q, scratchRet m Ss q → ∀ l ∈ runtimeSyms, ∀ j < 8, q ≠ gotAddr l + BitVec.ofNat 64 j
  heapGot : ∀ b ∈ readHeap 4 m0 pin d, GotApart b.1 b.2
  jobGot : ∀ q, readJ m0 4 pin q → GotApart q 1

/-- **`At` of `SinkCodeStepsOnce InHole`**: `callAt` and `CallOff`, with the call's stack off the hole and the model's
flags at `a` or in the machine's block. -/
abbrev pubCall (rt : Runtime) (Ss Sc Sx S0 : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData)
    (msg : List K) (pin : JPins) (cx : Ctx) (a : BitVec 64) (ka ki kq w : Nat) (c : Claim)
    (i : Nat) (_ : RtState) (m : MachineData) (b : Nat) (st : MachineState) (s : DataMem × (Claim → MLoc)) : Prop :=
  HoleAt m0 a Ss m (fun st s ↦ callAt rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m b st s ∧
    CallOff Ss m0 pin (callRows cx m0 msg pin w i).length m st.data.dmem) st s

end

/-! ## `CallOff` -/

section
variable [Host] {rt : Runtime} {Ss : Nat} {m0 m : MachineData} {pin : JPins} {d d' : DataMem}

/-- A call's facts in the memory `d` (`SinkCallAt`) give it. -/
theorem CallOff.of_call {sink : Sink} {σ : RtState} {first : Nat} {xs : List K}
    (hc : SinkCallAt rt Ss sink (readJ m0 4 pin) (readHeap 4 m0 pin) σ first xs { m with dmem := d }) :
    CallOff Ss m0 pin xs.length m d := by
  obtain ⟨⟨-, -, -, -, hgs, hgo⟩, -, -, -, -, -, -, hsJ, hJo, hlv, -, -, -, hrJ, -⟩ := id hc
  exact
    { job := fun q hq ↦ hsJ q hq
      rows := fun q hq ↦ by
        have h1 : ¬ readJ m0 4 pin (off (reg m .rdx) (q - reg m .rdx).toNat) := hrJ _ hq
        unfold off at h1
        rwa [← ProverAsm.Runtime.eq_add_of_inRange hq] at h1
      heap := fun b hb q hin ↦ sinkCallAt_off (m := { m with dmem := d }) (H := readHeap 4 m0 pin) hc hb hin
      got := fun q hq l hl j hj e ↦ hgo l hl j hj (by rw [← e]; exact hq)
      heapGot := fun b hb ↦ hgs.2.1 b (hlv b hb)
      jobGot := fun q hq ↦ (hJo q hq).2 }

/-- It depends on the memory by the job's heap alone. -/
theorem CallOff.congr {len : Nat} (h : CallOff Ss m0 pin len m d)
    (e : readHeap 4 m0 pin d' = readHeap 4 m0 pin d) : CallOff Ss m0 pin len m d' :=
  { h with
    heap := by rw [e]; exact h.heap
    heapGot := by rw [e]; exact h.heapGot }

/-- **Another claim's step keeps it** (the field `stable`): each block that the heap gained is off the stack and the
rows, and is live. -/
theorem CallOff.stable {len : Nat} (h : CallOff Ss m0 pin len m d)
    (hgain : ∀ b ∈ readHeap 4 m0 pin d', b ∈ readHeap 4 m0 pin d ∨ ∀ q, InRange b.1 b.2 q →
      ¬ (scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * len) q))
    (hlive : ∃ σ, RtAt rt σ d' ∧ ∀ b ∈ readHeap 4 m0 pin d', b ∈ σ.live) : CallOff Ss m0 pin len m d' := by
  obtain ⟨σ, ⟨-, -, hgs⟩, hl⟩ := hlive
  exact
    { h with
      heap := fun b hb ↦ (hgain b hb).elim (h.heap b) id
      heapGot := fun b hb ↦ hgs.2.1 b (hl b hb) }

end

section
variable [Host] {rt : Runtime} {S Ss Sc Sx S0 : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {pin : JPins} {cx : Ctx} {a : BitVec 64} {ka ki kq w : Nat}

/-- **The place of the stack and the rows at boundary `2`.** -/
theorem SinkAt2.callOff (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) {c : Claim} {i : Nat}
    {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h2 : SinkAt2 rt Ss σ0 T sc 4 m0 msg pin cx a ka w c i m st s) :
    CallOff Ss m0 pin (callRows cx m0 msg pin w i).length m st.data.dmem := by
  have hL := layout_of_pin h hS hps
  obtain ⟨s₁, h0, -⟩ := h2.claimed
  obtain ⟨d1, y, hRy, hy⟩ := h0.start h hS hps
  have hgD := samePRep_flags hL h2.rep h2.once
  have hAD := hgD.1.2 (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) (by rw [hgD.2]; exact lt_of_atStartP hRy hy)
  have hsD := clearFlag_out (p := frameAt m0 1344) st.data.dmem (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)
  obtain ⟨σ₁, hc, -⟩ := h0.call
  exact (CallOff.of_call (m := m) hc).congr (readHeap_flag (lanes := 4) (pin := pin) hL hAD hsD).symm

/-- **`CallOff` along a segment** that writes no byte of the builder's header (`hWh`), with atomic words `L` that have
none (`hLh`): at each end of the segment that is no stop, the header and so the heap are as at its start. `B` is what
the segment's run gives there. -/
theorem CallOff.run (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i)) {σ₀ : RtState}
    {Rd Wr : BitVec 64 → Prop} {L : DataMem → List (BitVec 64 × Nat)} {len : Nat} {m : MachineData}
    {st : MachineState} {s : DataMem × (Claim → MLoc)} {n : Prop} {B : MachineState → Prop}
    (ho : CallOff Ss m0 pin len m st.data.dmem) (hrep : readPRep cx σ0 T sc 4 m0 pin w st.data.dmem s)
    (hno : ∀ q, readJ m0 4 pin q → ¬ σ₀.own q) (hWh : ∀ q, Hdr (frameAt m0 1344) q → ¬ Wr q)
    (hLh : ∀ d, (∀ q, Hdr (frameAt m0 1344) q → d.get? q = st.data.dmem.get? q) → ∀ x ∈ L d, ∀ q,
      InRange x.1 x.2 q → ¬ Hdr (frameAt m0 1344) q)
    (hrun : Eventually (SegStepIn Host.exe (rt.at σ₀) Rd Wr)
      (fun st₁ ↦ AtStop st₁ ∨ (n ∧ AtomicAt Host.exe (L st₁.data.dmem) st₁ ∧ step1 Host.exe st₁ B) ∨ B st₁) st) :
    Eventually (SegStepIn Host.exe (rt.at σ₀) Rd Wr)
      (fun st₁ ↦ AtStop st₁ ∨ (n ∧ AtomicAt Host.exe (L st₁.data.dmem) st₁ ∧
        step1 Host.exe st₁ fun st₂ ↦ B st₂ ∧ CallOff Ss m0 pin len m st₂.data.dmem) ∨
        B st₁ ∧ CallOff Ss m0 pin len m st₁.data.dmem) st := by
  -- a memory with the same header has the same heap
  have hof : ∀ d : DataMem, (∀ q, Hdr (frameAt m0 1344) q → d.get? q = st.data.dmem.get? q) →
      CallOff Ss m0 pin len m d := fun d hd ↦
    ho.congr (congrArg (fun l : List (BitVec 64 × Nat) ↦ l ++ (pinRegions 4 m0 pin).tail)
      (merkleHeap_hdr st.data.dmem d hd))
  refine (segStep_kept hrun).monoR fun st₁ hs ↦ ?_
  rcases hs with hs | ⟨hs, hk⟩
  · exact .inl hs
  have hh : ∀ q, Hdr (frameAt m0 1344) q → st₁.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ by
    obtain ⟨j, hj, e⟩ := id hq
    refine hk q (by rw [e]; exact hdr_mapped (msg := msg) h hS hps hfa hrep hj) (hWh q hq) (hno q ?_)
    rw [e]
    exact readJ_header j hj
  rcases hs with hs | ⟨h1, h2, h3⟩ | hs
  · exact .inl hs
  · obtain ⟨x, hx, h4⟩ := atomicAt_word h2 h3
    exact .inr (.inl ⟨h1, h2, step1_mono h4 fun st₂ ⟨h5, h6⟩ ↦
      ⟨h5, hof _ fun q hq ↦ (h6 q fun hr ↦ hLh _ hh x hx q hr hq).trans (hh q hq)⟩⟩)
  · exact .inr (.inr ⟨hs, hof _ hh⟩)

/-! ## `callAt` -/

omit [Host] in
theorem HoleAt.mono {m : MachineData} {B B' : MachineState → DataMem × (Claim → MLoc) → Prop} {st : MachineState}
    {s : DataMem × (Claim → MLoc)} (hH : HoleAt m0 a Ss m B st s) (hB : B st s → B' st s) : HoleAt m0 a Ss m B' st s :=
  ⟨hB hH.base, hH.off, hH.place⟩

omit [Host] in
theorem two_or_three {b : Nat} (hb : 2 ≤ b) : b = 2 ∨ ∃ k, b = k + 3 :=
  (Nat.eq_or_lt_of_le hb).imp Eq.symm fun h ↦ ⟨b - 3, by omega⟩

/-- At the boundaries `0` and `1` this is `segAt`. -/
theorem callAt_seg {c : Claim} {i : Nat} (σ : RtState) {m : MachineData} {b : Nat} (hb : b < 2) {st : MachineState}
    {s : DataMem × (Claim → MLoc)} (hA : callAt rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m b st s) :
    segAt rt Ss Sc σ0 T sc 4 m0 msg pin cx a ka ki w (fun _ _ _ _ _ _ _ ↦ False) c i σ m b st s := by
  match b, hb, hA with
  | 0, _, hA => exact hA
  | 1, _, hA => exact hA

/-- The return is a boundary at each `b` from `3` on. -/
theorem callAt_ret {c : Claim} {i : Nat} {m : MachineData} {b : Nat} (hb : 2 ≤ b) {st : MachineState}
    {s : DataMem × (Claim → MLoc)} (h4 : SinkRet rt σ0 T sc m0 msg pin cx a w c i m st s) :
    callAt rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m (b + 1) st s := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 2 := ⟨b - 2, by omega⟩
  exact Or.inr h4

/-- From boundary `2` on the call's stack is off the job's bytes and the block is in the claim, or the call returned. -/
theorem callAt_later {c : Claim} {i : Nat} {m : MachineData} {b : Nat} (hb : 2 ≤ b) {st : MachineState}
    {s : DataMem × (Claim → MLoc)} (hA : callAt rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m b st s) :
    ((∀ q, scratchRet m Ss q → ¬ readJ m0 4 pin q) ∧ c.start ≤ i ∧ i < c.stop) ∨
      SinkRet rt σ0 T sc m0 msg pin cx a w c i m st s := by
  rcases two_or_three hb with rfl | ⟨k, rfl⟩
  · have h2 : SinkAt2 rt Ss σ0 T sc 4 m0 msg pin cx a ka w c i m st s := hA
    exact Or.inl h2.stack
  · have hX : SinkAtX rt Ss Sx S0 σ0 T sc m0 msg pin cx a ka kq w c i m (k + 3) st s := hA
    rcases hX with ⟨-, h3, -⟩ | h4
    · obtain ⟨σ, ⟨-, -, -, -, -, -, -, hsJ, -⟩, -⟩ := h3.call
      exact Or.inl ⟨hsJ, h3.lo, h3.hi⟩
    · exact Or.inr h4

/-- **The field `rep`** for `callAt`. -/
theorem callAt_rep {c : Claim} {i : Nat} {m : MachineData} {b : Nat} {st : MachineState}
    {s : DataMem × (Claim → MLoc)} (hA : callAt rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m b st s) :
    readPRep cx σ0 T sc 4 m0 pin w st.data.dmem s := by
  match b, hA with
  | 0, hA => exact sinkAt0_rep c i m st s hA
  | 1, hA => exact sinkAt1_rep c i m st s hA
  | 2, hA => exact sinkAt2_rep c i m st s hA
  | b + 3, hA =>
    have hX : SinkAtX rt Ss Sx S0 σ0 T sc m0 msg pin cx a ka kq w c i m (b + 3) st s := hA
    exact sinkAtX_rep hX

/-- **The boundaries `0` to `2` give `CallOff`.** -/
theorem callAt_callOff (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) {c : Claim} {i : Nat}
    {m : MachineData} {b : Nat} (hb : b ≤ 2) {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (hA : callAt rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m b st s) :
    CallOff Ss m0 pin (callRows cx m0 msg pin w i).length m st.data.dmem := by
  rcases Nat.lt_or_eq_of_le hb with hb | rfl
  · obtain ⟨σ₁, hc, -⟩ := (segAt_entry hb (callAt_seg σ0 hb hA)).call
    exact CallOff.of_call (m := m) hc
  · have h2 : SinkAt2 rt Ss σ0 T sc 4 m0 msg pin cx a ka w c i m st s := hA
    exact h2.callOff h hS hps

/-- **A boundary `0` to `2` with the two facts of `HoleAt` is a boundary `pubCall`.** -/
theorem pubCall_of_low (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) {c : Claim} {i : Nat}
    (σ : RtState) {m : MachineData} {b : Nat} (hb : b ≤ 2) {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (hH : HoleAt m0 a Ss m (callAt rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m b) st s) :
    pubCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i σ m b st s :=
  ⟨⟨hH.base, callAt_callOff h hS hps hb hH.base⟩, hH.off, hH.place⟩

/-- **The end of a segment at a boundary `0` to `2`**, in `pubCall`. -/
theorem pubCall_run_low (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) {c : Claim} {i : Nat}
    (σ : RtState) {m : MachineData} {b : Nat} (hb : b ≤ 2) {st : MachineState} {s' : DataMem × (Claim → MLoc)}
    {tr : MachineState → (MachineState → Prop) → Prop} {L : DataMem → List (BitVec 64 × Nat)} {n : Prop}
    (hrun : Eventually tr (fun st₁ ↦ AtStop st₁ ∨ (n ∧ AtomicAt Host.exe (L st₁.data.dmem) st₁ ∧
      step1 Host.exe st₁ (HoleAt m0 a Ss m (callAt rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m b) · s')) ∨
      HoleAt m0 a Ss m (callAt rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m b) st₁ s') st) :
    Eventually tr (fun st₁ ↦ AtStop st₁ ∨ (n ∧ AtomicAt Host.exe (L st₁.data.dmem) st₁ ∧
      step1 Host.exe st₁ (pubCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i σ m b · s')) ∨
      pubCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i σ m b st₁ s') st :=
  hrun.monoR fun _ hs ↦ hs.imp_right (Or.imp
    (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, step1_mono h3 fun _ ↦ pubCall_of_low h hS hps σ hb⟩) (pubCall_of_low h hS hps σ hb))

/-- **`CallOff` across another claim's step** (the field `stable`), from the boundary in the old memory and in the new
one, and what the field says of the runtime's state. -/
theorem callAt_offStable (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) {c : Claim} {i : Nat}
    {m : MachineData} {b : Nat} {st : MachineState} {s s' : DataMem × (Claim → MLoc)} {M' : DataMem}
    (hA : callAt rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m b st s)
    (ho : CallOff Ss m0 pin (callRows cx m0 msg pin w i).length m st.data.dmem)
    (hA' : callAt rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m b ⟨{ st.data with dmem := M' }, st.pc⟩ s')
    (hrt : ∀ σ₀, RtAt rt σ₀ st.data.dmem → (∀ b ∈ readHeap 4 m0 pin st.data.dmem, b ∈ σ₀.live) →
      ∃ σ₁, RtAt rt σ₁ M' ∧ (∀ b ∈ readHeap 4 m0 pin M', b ∈ σ₁.live) ∧
        ∀ b ∈ readHeap 4 m0 pin M', b ∈ readHeap 4 m0 pin st.data.dmem ∨
          ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m Ss q ∨
            InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q)) :
    CallOff Ss m0 pin (callRows cx m0 msg pin w i).length m M' := by
  by_cases hb : b ≤ 2
  · exact callAt_callOff h hS hps hb hA'
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 3 := ⟨b - 3, by omega⟩
  have hX : SinkAtX rt Ss Sx S0 σ0 T sc m0 msg pin cx a ka kq w c i m (k + 3) st s := hA
  -- a state of the runtime with the heap live, in the old memory
  have hl : ∃ σ, RtAt rt σ st.data.dmem ∧ ∀ b ∈ readHeap 4 m0 pin st.data.dmem, b ∈ σ.live := by
    rcases hX with ⟨-, h3, -⟩ | h4
    · obtain ⟨σ₁, hc, -⟩ := h3.call
      obtain ⟨⟨-, hinv, hla, -, hgs, -⟩, -, -, -, -, -, -, -, -, hlv, -⟩ := id hc
      exact ⟨σ₁, ⟨hinv, hla, hgs⟩, hlv⟩
    · exact h4.live
  obtain ⟨σ₀, h1, h2⟩ := hl
  obtain ⟨σ₁, h3, h4, h5⟩ := hrt σ₀ h1 h2
  exact ho.stable h5 ⟨σ₁, h3, h4⟩

end

end

#guard_axioms CallOff.of_call
#guard_axioms CallOff.stable
#guard_axioms SinkAt2.callOff
#guard_axioms CallOff.run
#guard_axioms callAt_rep
#guard_axioms pubCall_of_low
#guard_axioms pubCall_run_low
#guard_axioms callAt_offStable

end ProverAsm.Commit.X64.Keep
