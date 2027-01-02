module

public import ProverAsm.Commit.X64.Keep.RunLate
import ProverAsm.Heavy

/-!
# The boundaries of a sink call over the ghost state, and their access sets

- `RunCall`: the boundary `b` of a call, `0` to `71`. Up to `5` it is one of `RunAt0` to `RunPast` with two facts of the
  call: the bytes off the job's `Fresh` that were data memory at the entry still are, and the call's stack is off the
  hole. From `6` on it is `RunLate`, the published boundary `b - 4`.
- `runRd`, `runWr`: the access sets. The box of the `OnceLock` is in the sets of the boundaries `3` and `4` only while
  the claim's own call is open. `runPriv`: the block that `calloc` gave the opener, before it is published.
- `RunCall.free`: before the flags are allocated no set has a byte of the `OnceLock`, but the opener's own two sets.
- `runCall_excl`, `runCall_held`, `runCall_priv`, `runCall_wrIn`, `runCall_atomicOnly`, `runCall_keep`: the fields of
  `SinkCodeStepsOnce` on the sets. `excl` has no exception for the `Once` word.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

section
variable [Host]

/-- The boundaries up to the claim. -/
def runLow (rt : Runtime) (Ss Sc : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (msg : List K)
    (pin : JPins) (cx : Ctx) (a : BitVec 64) (ka ki kk w : Nat) (c : Claim) (i : Nat) (m : MachineData) :
    Nat → Ghost → Option OnceRun → MachineState → DataMem × (Claim → RLoc) → Prop
  | 0 => RunAt0 rt Ss σ0 T sc 4 m0 msg pin cx a w c i m
  | 1 => RunAt1 rt Ss σ0 T sc 4 m0 msg pin cx a ka w c i m
  | 2 => RunAt2 rt Ss σ0 T sc 4 m0 msg pin cx a ka ki w c i m
  | 3 => RunAt3 rt Ss Sc σ0 T sc 4 m0 msg pin cx a ka ki w c i m
  | 4 => RunAt4 rt Ss Sc σ0 T sc 4 m0 msg pin cx a ka ki kk w c i m
  | _ => RunPast rt Ss σ0 T sc 4 m0 msg pin cx a ka ki w c i m

/-- **The boundary `b` of the call for block `i` of claim `c`**, entered with the data `m`. -/
def RunCall (rt : Runtime) (Ss Sc Sx S0 : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData)
    (msg : List K) (pin : JPins) (cx : Ctx) (a : BitVec 64) (ka ki kk kq w : Nat) (c : Claim) (i : Nat)
    (m : MachineData) (b : Nat) (γ : Ghost) (on : Option OnceRun) (st : MachineState)
    (s : DataMem × (Claim → RLoc)) : Prop :=
  (b ≤ 5 ∧ runLow rt Ss Sc σ0 T sc m0 msg pin cx a ka ki kk w c i m b γ on st s ∧
    KeptOff (readJobP cx σ0 T sc 4 m0 msg pin a).Fresh m.dmem st.data.dmem ∧ ∀ q, scratchRet m Ss q → ¬InHole q) ∨
  ∃ k, b = k + 6 ∧ RunLate rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m (k + 2) γ on st s

/-- **What the segment from boundary `b` reads.** -/
def runRd (Ss : Nat) (σ0 : RtState) (m0 : MachineData) (msg : List K) (pin : JPins) (cx : Ctx) (w : Nat) :
    Claim → Nat → MachineData → Nat → DataMem × (Claim → RLoc) → BitVec 64 → Prop
  | _, _, m, 0, _, q => scratchRet m Ss q ∨ InRange (frameAt m0 296) 8 q ∨ Absorb.headO (frameAt m0 1344) q ∨
      InRange (gotAddr "memcpy") 8 q
  | _, _, m, 1, _, q => scratchRet m Ss q
  | _, _, m, 2, _, q => InRange claimOnceSlot.1 8 q ∨ scratchRet m Ss q
  | c, _, m, 3, s, q => scratchRet m Ss q ∨ (Opens s c ∧ InRange (lockAt m0) 16 q) ∨ InRange (gotAddr "calloc") 8 q
  | c, _, m, 4, s, q => scratchRet m Ss q ∨ (Opens s c ∧ InRange (lockAt m0) 16 q)
  | _, _, m, 5, _, q => claimRd Ss m0 m q
  | c, i, m, b + 6, s, q => laterRd Ss m0 msg pin cx w c i σ0 m (b + 2) (dropRun s) q

/-- **What it writes.** -/
def runWr (Ss : Nat) (σ0 : RtState) (m0 : MachineData) (msg : List K) (pin : JPins) (cx : Ctx) (w : Nat) :
    Claim → Nat → MachineData → Nat → DataMem × (Claim → RLoc) → BitVec 64 → Prop
  | _, _, m, 0, _, q => scratchRet m Ss q
  | _, _, m, 1, _, q => scratchRet m Ss q
  | _, _, m, 2, _, q => scratchRet m Ss q
  | c, _, m, 3, s, q => scratchRet m Ss q ∨ (Opens s c ∧ InRange (lockAt m0) 16 q)
  | c, _, m, 4, s, q => scratchRet m Ss q ∨ (Opens s c ∧ InRange (lockAt m0) 16 q)
  | _, _, m, 5, _, q => scratchRet m Ss q
  | c, i, m, b + 6, s, q => laterWr Ss m0 msg pin cx w c i σ0 m (b + 2) (dropRun s) q

/-- **The bytes that a call at boundary `4` needs unchanged**: the block that `calloc` gave it. -/
def runPriv (cx : Ctx) (b : Nat) (on : Option OnceRun) (st : MachineState) (q : BitVec 64) : Prop :=
  b = 4 ∧ on ≠ none ∧ reg st.data .rax ≠ 0 ∧ InRange (reg st.data .rax) cx.G0 q

end

section
variable [Host] {rt : Runtime} {S Ss Sc Sx S0 : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {pin : JPins} {cx : Ctx} {a : BitVec 64} {ka ki kk kq w : Nat}
  {c c' : Claim} {i i' : Nat} {m m' : MachineData} {b b' : Nat} {γ γ' : Ghost} {on on' : Option OnceRun}
  {st st' : MachineState} {s s' : DataMem × (Claim → RLoc)} {q : BitVec 64}

/-! ## The facts of a boundary -/

omit [Host] in
/-- The six boundaries up to the claim, one by one. -/
theorem low_cases {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) {b : Nat}
    (hb : b ≤ 5) : P b := by
  match b, hb with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5

/-- **The job's part of each boundary up to the claim, and its link.** -/
theorem runLow_job (hb : b ≤ 5) : runLow rt Ss Sc σ0 T sc m0 msg pin cx a ka ki kk w c i m b γ on st s →
    RunJob rt Ss σ0 T sc 4 m0 msg pin cx a w c i m st.data.dmem γ s ∧ OnLink m0 s c on :=
  low_cases (P := fun b ↦ runLow rt Ss Sc σ0 T sc m0 msg pin cx a ka ki kk w c i m b γ on st s →
      RunJob rt Ss σ0 T sc 4 m0 msg pin cx a w c i m st.data.dmem γ s ∧ OnLink m0 s c on)
    (fun h ↦ ⟨RunAt0.job h, RunAt0.link h⟩) (fun h ↦ ⟨RunAt1.job h, RunAt1.link h⟩)
    (fun h ↦ ⟨Or.elim h (·.job) (·.1), RunAt2.link h⟩)
    (fun h ↦ ⟨Or.elim h (·.job) fun ⟨_, _, h, _⟩ ↦ h, RunAt3.link h⟩)
    (fun h ↦ ⟨Or.elim h (·.job) fun ⟨_, _, h, _⟩ ↦ h, RunAt4.link h⟩)
    (fun h ↦ ⟨RunPast.job h, by rw [RunPast.shut h]; exact .idle (RunPast.idle h)⟩) hb

/-- **The field `rep`.** -/
theorem RunCall.rep (h : RunCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m b γ on st s) :
    RunRep rt cx σ0 T sc 4 m0 pin a w st.data.dmem γ s := by
  rcases h with ⟨hb, h, -⟩ | ⟨k, -, h⟩
  · exact (runLow_job hb h).1.rep
  · exact h.rep

/-- **The field `link`.** -/
theorem RunCall.link (h : RunCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m b γ on st s) :
    OnLink m0 s c on := by
  rcases h with ⟨hb, h, -⟩ | ⟨k, -, h⟩
  · exact (runLow_job hb h).2
  · rw [h.shut]
    exact .idle h.idle

/-- The model has the flags allocated from boundary `5` on. -/
theorem RunCall.done5 (h : RunCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m b γ on st s)
    (hb : 5 ≤ b) : OnceDone (frameAt m0 1344) s.1 := by
  rcases h with ⟨hb', h, -⟩ | ⟨k, -, h⟩
  · obtain rfl : b = 5 := Nat.le_antisymm hb' hb
    exact RunPast.once h
  · exact h.once

/-- The stack and the rows are off the job and its heap, at each boundary. -/
theorem RunCall.off (h : RunCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m b γ on st s) :
    CallOff Ss m0 pin (callRows cx m0 msg pin w i).length m st.data.dmem := by
  rcases h with ⟨hb, h, -⟩ | ⟨k, -, h⟩
  · exact CallOff.of_call (runLow_job hb h).1.call
  · exact h.call.base.2

theorem RunCall.hole (h : RunCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m b γ on st s) :
    ∀ q, scratchRet m Ss q → ¬InHole q := by
  rcases h with ⟨-, -, -, h⟩ | ⟨k, -, h⟩
  · exact h
  · exact h.call.off

/-- **A boundary with the flags allocated is a published one**: boundary `0` up to the claim. -/
theorem RunCall.pub (h : RunCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m b γ on st s)
    (hC : RunClosed cx σ0 T sc 4 m0 pin a w st.data.dmem γ s) :
    ∃ m₁ b₁ st₁, (∀ q, scratchRet m₁ Ss q ↔ scratchRet m Ss q) ∧ (b ≤ 5 → b₁ = 0) ∧ (∀ k, b = k + 6 → b₁ = k + 2) ∧
      callAt rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m₁ b₁ st₁ (dropRun s) ∧
      CallOff Ss m0 pin (callRows cx m0 msg pin w i).length m₁ st₁.data.dmem ∧ st₁.data.dmem = st.data.dmem ∧
      ∀ q, runRd Ss σ0 m0 msg pin cx w c i m b s q ∨ runWr Ss σ0 m0 msg pin cx w c i m b s q →
        sinkRd Ss m0 (laterRd Ss m0 msg pin cx w) c i σ0 m₁ b₁ (dropRun s) q ∨
          sinkWr Ss m0 (laterWr Ss m0 msg pin cx w) c i σ0 m₁ b₁ (dropRun s) q := by
  rcases h with ⟨hb, h, -, -⟩ | ⟨k, rfl, h⟩
  · have hJ := (runLow_job hb h).1
    refine ⟨{ m with dmem := st.data.dmem }, 0, ⟨{ m with dmem := st.data.dmem }, (keepSink m0).entry⟩,
      fun _ ↦ Iff.rfl, fun _ ↦ rfl, fun k hk ↦ absurd hb (by omega), hJ.sinkAt0 hC, CallOff.of_call hJ.call, rfl,
      fun q hq ↦ ?_⟩
    have hbox : InRange (lockAt m0) 16 q → claimWr Ss m0 m q := fun hq ↦ .inr (Nat.lt_trans hq (by decide))
    refine .inl ?_
    show claimRd Ss m0 m q
    refine low_cases (P := fun b ↦ runRd Ss σ0 m0 msg pin cx w c i m b s q ∨ runWr Ss σ0 m0 msg pin cx w c i m b s q →
      claimRd Ss m0 m q) ?_ ?_ ?_ ?_ ?_ ?_ hb hq
    · rintro ((hq | hq | hq | hq) | hq)
      · exact .inl (.inl hq)
      · exact .inr (.inl (.inr (.inl hq)))
      · exact .inr (.inl (.inr (.inr (.inl hq.1))))
      · exact .inr (.inl (.inr (.inr (.inr hq))))
      · exact .inl (.inl hq)
    · rintro (hq | hq)
      · exact .inl (.inl hq)
      · exact .inl (.inl hq)
    · rintro ((hq | hq) | hq)
      · exact .inr (.inr (.inl hq))
      · exact .inl (.inl hq)
      · exact .inl (.inl hq)
    · rintro ((hq | hq | hq) | (hq | hq))
      · exact .inl (.inl hq)
      · exact .inl (hbox hq.2)
      · exact .inr (.inr (.inr hq))
      · exact .inl (.inl hq)
      · exact .inl (hbox hq.2)
    · rintro ((hq | hq) | (hq | hq))
      · exact .inl (.inl hq)
      · exact .inl (hbox hq.2)
      · exact .inl (.inl hq)
      · exact .inl (hbox hq.2)
    · rintro (hq | hq)
      · exact hq
      · exact .inl (.inl hq)
  · exact ⟨m, k + 2, st, fun _ ↦ Iff.rfl, fun hb ↦ absurd hb (by omega), fun k' hk ↦ by omega, h.call.base.1,
      h.call.base.2, rfl, fun q hq ↦ hq⟩

/-! ## The bytes of the `OnceLock` -/

omit [Host] in
/-- The closure's environment word is not in the `OnceLock`. -/
theorem env_not_once (hq : InRange (frameAt m0 296) 8 q) (hO : InRange (off (frameAt m0 1344) 288) 24 q) : False := by
  obtain ⟨x, hx, e1⟩ : ∃ x < 8, q = rspOf m0 + BitVec.ofNat 64 296 + BitVec.ofNat 64 x :=
    ⟨_, hq, ProverAsm.Runtime.eq_add_of_inRange hq⟩
  obtain ⟨y, hy, e2⟩ : ∃ y < 24, q = rspOf m0 + BitVec.ofNat 64 1344 + BitVec.ofNat 64 288 + BitVec.ofNat 64 y :=
    ⟨_, hO, ProverAsm.Runtime.eq_add_of_inRange hO⟩
  rw [add_ofNat_add] at e1
  rw [add_ofNat_add, add_ofNat_add] at e2
  have e4 := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp (e1.symm.trans e2))
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at e4
  omega

/-- **Before the flags are allocated no set has a byte of the `OnceLock`**, but the sets of the boundaries `3` and `4`
of the claim whose own call is open. They have the box, not the word. -/
theorem RunCall.free (h : RunCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m b γ on st s)
    (hn : ¬OnceDone (frameAt m0 1344) s.1) (hO : InRange (ProverAsm.Statement.Commit.off (frameAt m0 1344) 288) 24 q)
    (hq : runRd Ss σ0 m0 msg pin cx w c i m b s q ∨ runWr Ss σ0 m0 msg pin cx w c i m b s q) :
    Opens s c ∧ InRange (lockAt m0) 16 q := by
  have hJb : readJ m0 4 pin q := readJ_hdr (once_hdr hO)
  have hoff := h.off
  obtain ⟨M1, hM1⟩ := h.rep.model
  have hstk : ¬scratchRet m Ss q := fun h ↦ hoff.job q h hJb
  have hslot : ¬InRange claimOnceSlot.1 8 q := fun hs ↦ by
    obtain ⟨⟨hInv, -⟩, -⟩ := hM1.1
    have hin : InRange (frameAt m0 1344) mbBytes q := by
      obtain ⟨j, hj, e⟩ := once_hdr hO
      rw [e]
      exact ProverAsm.Runtime.inRange_add hj
    exact (inv_read hInv (mem_readAddrs (r := claimOnceSlot) (List.mem_append_right _ List.mem_cons_self) hs)).2.2.2.2
      _ hdr_mem_regions hin
  have hb : b ≤ 4 := Nat.le_of_not_lt fun hb ↦ hn (h.done5 hb)
  refine low_cases (P := fun b ↦ b ≤ 4 → runRd Ss σ0 m0 msg pin cx w c i m b s q ∨
    runWr Ss σ0 m0 msg pin cx w c i m b s q → Opens s c ∧ InRange (lockAt m0) 16 q) ?_ ?_ ?_ ?_ ?_ ?_
    (Nat.le_succ_of_le hb) hb hq
  · rintro - ((hq | hq | hq | hq) | hq)
    · exact absurd hq hstk
    · exact (env_not_once hq hO).elim
    · exact absurd hO hq.2
    · exact absurd hJb (hoff.got_not_job (by decide) hq)
    · exact absurd hq hstk
  · rintro - (hq | hq)
    · exact absurd hq hstk
    · exact absurd hq hstk
  · rintro - ((hq | hq) | hq)
    · exact absurd hq hslot
    · exact absurd hq hstk
    · exact absurd hq hstk
  · rintro - ((hq | hq | hq) | (hq | hq))
    · exact absurd hq hstk
    · exact hq
    · exact absurd hJb (hoff.got_not_job (by decide) hq)
    · exact absurd hq hstk
    · exact hq
  · rintro - ((hq | hq) | (hq | hq))
    · exact absurd hq hstk
    · exact hq
    · exact absurd hq hstk
    · exact hq
  · exact fun h ↦ absurd h (by decide)

omit [Host] in
/-- The word is one of the `OnceLock`'s bytes. -/
theorem word_once (hq : InRange (lockWord m0) 4 q) : InRange (off (frameAt m0 1344) 288) 24 q :=
  Nat.lt_trans (lockWord_box hq) (by decide)

/-- **No write set has a byte of the `Once` word.** -/
theorem RunCall.word_wr (h : RunCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m b γ on st s)
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a) (hq : InRange (lockWord m0) 4 q) :
    ¬runWr Ss σ0 m0 msg pin cx w c i m b s q := fun hw ↦ by
  obtain ⟨σp, dp, hps⟩ := hs.pins
  by_cases hn : OnceDone (frameAt m0 1344) s.1
  · have hJb : readJ m0 4 pin q := lockWord_job hq
    have hstk : ¬scratchRet m Ss q := fun h' ↦ h.off.job q h' hJb
    rcases h with ⟨hb, h, -⟩ | ⟨k, rfl, h⟩
    · refine low_cases (P := fun b ↦ ¬runWr Ss σ0 m0 msg pin cx w c i m b s q) hstk hstk hstk ?_ ?_ hstk hb hw
      · exact fun hw ↦ hw.elim hstk fun hw ↦ box_off_word hw.2 hq
      · exact fun hw ↦ hw.elim hstk fun hw ↦ box_off_word hw.2 hq
    · exact laterSets_once hs.pre hs.stack hps c i σ0 (b := k + 2) (s := dropRun s) (by omega) h.call.base.2
        (callAt_rep h.call.base.1) (word_once hq) (.inr hw)
  · exact box_off_word (h.free hn (word_once hq) (.inr hw)).2 hq

/-! ## The fields on the sets -/

/-- **`excl`**, with no exception: a job byte that one call may write is in no set of a concurrent call. -/
theorem runCall_excl (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a)
    (ha : ∀ q, InRange a cx.G0 q → InHole q) (hcc : Concurrent c c')
    (h : RunCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m b γ on st s)
    (h' : RunCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c' i' m' b' γ' on' st' s)
    (hw : runWr Ss σ0 m0 msg pin cx w c i m b s q) (hj : JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) s.1 q) :
    ¬runRd Ss σ0 m0 msg pin cx w c' i' m' b' s q ∧ ¬runWr Ss σ0 m0 msg pin cx w c' i' m' b' s q := by
  obtain ⟨σp, dp, hps⟩ := hs.pins
  have hne : c ≠ c' := fun e ↦ hcc.1 (congrArg Claim.worker e)
  refine not_or.mp fun hq ↦ ?_
  by_cases ho : OnceDone (frameAt m0 1344) s.1
  · -- the flags are allocated: the published boundaries' exclusion
    obtain ⟨hC, -⟩ := h.rep.closed_of_once ho
    obtain ⟨hC', -⟩ := h'.rep.closed_of_once ho
    obtain ⟨m₂, b₂, st₂, -, -, -, hA', hof', -, hsub'⟩ := h'.pub hC'
    have hstk : ¬scratchRet m Ss q := fun hsq ↦ by
      rw [jobByte_readHeap] at hj
      exact hj.elim (h.off.job q hsq)
        (stack_heap_off hs.pre hs.stack hps ha hC.rep.1 h.off hC.rep.2 h.hole q hsq)
    have hidle := hC.idle c
    have hoff := h.off
    rcases h with ⟨hb, h, -⟩ | ⟨k, rfl, h⟩
    · refine low_cases (P := fun b ↦ ¬runWr Ss σ0 m0 msg pin cx w c i m b s q) hstk hstk hstk ?_ ?_ hstk hb hw
      · exact fun hw ↦ hw.elim hstk fun hw ↦ hidle hw.1
      · exact fun hw ↦ hw.elim hstk fun hw ↦ hidle hw.1
    · by_cases hO : InRange (off (frameAt m0 1344) 288) 24 q
      · exact laterSets_once hs.pre hs.stack hps c i σ0 (b := k + 2) (s := dropRun s) (by omega) h.call.base.2
          (callAt_rep h.call.base.1) hO (.inr hw)
      · obtain ⟨h1, h2⟩ := callAt_excl hs.pre hs.stack hps hs.ctx ha hcc (σ := σ0) (σ' := σ0) (b := k + 2)
          h.call.base.1 hA' hoff hof' h.call.place h.call.off hw hj hO
        exact (hsub' q hq).elim h1 h2
  · -- no flags: the write is of the box, by the opener
    have hheap : merkleHeap (frameAt m0 1344) s.1 = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun b hb ↦ ho (mem_merkleHeap_iff.mp hb).1
    have hjq : readJ m0 4 pin q := by
      rw [jobByte_readHeap] at hj
      refine hj.elim id ?_
      rintro ⟨b, hb, -⟩
      rw [hheap] at hb
      cases hb
    have hstk : ¬scratchRet m Ss q := fun hsq ↦ h.off.job q hsq hjq
    have hb : b ≤ 4 := Nat.le_of_not_lt fun hb ↦ ho (h.done5 hb)
    have hop : Opens s c ∧ InRange (lockAt m0) 16 q := by
      refine low_cases (P := fun b ↦ b ≤ 4 → runWr Ss σ0 m0 msg pin cx w c i m b s q →
        Opens s c ∧ InRange (lockAt m0) 16 q) ?_ ?_ ?_ ?_ ?_ ?_ (Nat.le_succ_of_le hb) hb hw
      · exact fun _ hw ↦ absurd hw hstk
      · exact fun _ hw ↦ absurd hw hstk
      · exact fun _ hw ↦ absurd hw hstk
      · exact fun _ hw ↦ hw.resolve_left hstk
      · exact fun _ hw ↦ hw.resolve_left hstk
      · exact fun h ↦ absurd h (by decide)
    have hO : InRange (off (frameAt m0 1344) 288) 24 q := Nat.lt_trans hop.2 (by decide)
    exact hne (h.rep.one hop.1 (h'.free ho hO hq).1)

/-- **`held`**: no set has a byte of a word on which a call is open. -/
theorem runCall_held {o : OnceRun}
    (h : RunCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m b γ (some o) st s)
    (h' : RunCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c' i' m' b' γ' on' st' s)
    (hq : InRange (reg o.m .rdi) 4 q) :
    ¬runRd Ss σ0 m0 msg pin cx w c' i' m' b' s q ∧ ¬runWr Ss σ0 m0 msg pin cx w c' i' m' b' s q := by
  have hl := h.link
  rw [hl.word o rfl] at hq
  exact not_or.mp fun hq' ↦ box_off_word (h'.free (h.rep.cold hl.opens).2 (word_once hq) hq').2 hq

/-- **`priv`**: the opener's block is a held block of the arena, and none of its bytes is the job's. -/
theorem runCall_priv
    (h : RunCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m b γ on st s)
    (hq : runPriv cx b on st q) :
    ¬JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) st.data.dmem q ∧ keepArena σ0 T sc 4 m0 pin q ∧
      ∃ x, FlagsHeld T γ x ∧ InRange x.1 x.2 q := by
  obtain ⟨rfl, hon, hp, hq⟩ := hq
  have hrep := h.rep
  rcases h with ⟨-, h, -⟩ | ⟨k, hk, -⟩
  swap
  · exact absurd hk (by omega)
  have h4 : RunAt4 rt Ss Sc σ0 T sc 4 m0 msg pin cx a ka ki kk w c i m γ on st s := h
  rcases h4 with h4 | ⟨o, -, -, hop, -, -, -, -, -, -, hgb⟩
  · exact absurd h4.shut hon
  have hB := hgb hp
  have e := ProverAsm.Runtime.eq_add_of_inRange hq
  have hlt : (q - reg st.data .rax).toNat < cx.G0 := hq
  refine ⟨?_, by rw [e]; exact hB.arena _ hlt, _, hB.held, hq⟩
  rw [jobByte_readHeap]
  rintro (hj | ⟨x, hx, -⟩)
  · rw [e] at hj
    exact (hB.apart _ hlt).2.2 hj
  · rw [heap_running (hrep.cold hop).1] at hx
    cases hx

/-- **The writes are of the builder's bytes or of the call's stack**: no segment writes the read-only memory. -/
theorem runWr_keep (hq : runWr Ss σ0 m0 msg pin cx w c i m b s q) : keepJ m0 4 pin q ∨ scratchRet m Ss q := by
  have box : InRange (lockAt m0) 16 q → keepJ m0 4 pin q := fun h ↦ merkleJ_hdr (lockBox_hdr (by decide) h)
  have node : ∀ {L F n : Nat}, climbNd m0 pin L F n q → keepJ m0 4 pin q := fun h ↦
    merkleJ_builder (climbSet_builder h)
  match b, hq with
  | 0, hq => exact .inr hq
  | 1, hq => exact .inr hq
  | 2, hq => exact .inr hq
  | 3, hq => exact hq.elim .inr fun h ↦ .inl (box h.2)
  | 4, hq => exact hq.elim .inr fun h ↦ .inl (box h.2)
  | 5, hq => exact .inr hq
  | 6, hq =>
    have hq : arriveWrN Ss m (blockClimb cx m0 pin (callRow cx m0 msg pin w i)) q := hq
    exact hq.elim .inr fun h ↦ .inl (node h)
  | k + 7, hq =>
    have hq : placeWr Ss m0 pin m ((dropRun s).2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) q := hq
    rcases hq with hq | ⟨_, _, _, _, -, hq⟩
    · exact .inr hq
    · exact .inl (node hq)

/-- **`wrIn`**: the writes are of the job's bytes or of the call's stack. -/
theorem runCall_wrIn (hq : runWr Ss σ0 m0 msg pin cx w c i m b s q) : readJ m0 4 pin q ∨ scratchRet m Ss q :=
  (runWr_keep hq).imp_left readJ_of_keepJ

/-- **`atomicOnly`**: no set has a byte of an atomic word. -/
theorem runCall_atomicOnly (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a)
    (h : RunCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m b γ on st s)
    (hq : runRd Ss σ0 m0 msg pin cx w c i m b s q ∨ runWr Ss σ0 m0 msg pin cx w c i m b s q) :
    ¬InWords (sinkL m0 (ctrWords m0 pin) st.data.dmem) q := by
  obtain ⟨σp, dp, hps⟩ := hs.pins
  rcases h.rep.2 with hC | ⟨c₀, M0, hO⟩
  · obtain ⟨m₁, b₁, st₁, -, -, -, hA, hof, he, hsub⟩ := h.pub hC
    have h1 := callAt_atomicOnly hs.pre hs.stack hps c i σ0 m₁ st₁ (dropRun s) q hA hof (hsub q hq)
    rwa [he] at h1
  · -- the word is RUNNING: the words are the counters
    have hheap := heap_running hO.run
    have hcl : claimRd Ss m0 m q := by
      rcases h with ⟨hb, h, -⟩ | ⟨k, -, h⟩
      · refine low_cases (P := fun b ↦ b ≤ 4 → runRd Ss σ0 m0 msg pin cx w c i m b s q ∨
          runWr Ss σ0 m0 msg pin cx w c i m b s q → claimRd Ss m0 m q) ?_ ?_ ?_ ?_ ?_ ?_ hb ?_ hq
        · rintro - ((hq | hq | hq | hq) | hq)
          · exact .inl (.inl hq)
          · exact .inr (.inl (.inr (.inl hq)))
          · exact .inr (.inl (.inr (.inr (.inl hq.1))))
          · exact .inr (.inl (.inr (.inr (.inr hq))))
          · exact .inl (.inl hq)
        · rintro - (hq | hq)
          · exact .inl (.inl hq)
          · exact .inl (.inl hq)
        · rintro - ((hq | hq) | hq)
          · exact .inr (.inr (.inl hq))
          · exact .inl (.inl hq)
          · exact .inl (.inl hq)
        · rintro - ((hq | hq | hq) | (hq | hq))
          · exact .inl (.inl hq)
          · exact .inl (.inr (Nat.lt_trans hq.2 (by decide)))
          · exact .inr (.inr (.inr hq))
          · exact .inl (.inl hq)
          · exact .inl (.inr (Nat.lt_trans hq.2 (by decide)))
        · rintro - ((hq | hq) | (hq | hq))
          · exact .inl (.inl hq)
          · exact .inl (.inr (Nat.lt_trans hq.2 (by decide)))
          · exact .inl (.inl hq)
          · exact .inl (.inr (Nat.lt_trans hq.2 (by decide)))
        · exact fun h ↦ absurd h (by decide)
        · refine Nat.le_of_not_lt fun hb4 ↦ hO.not_done ?_
          obtain rfl : b = 5 := Nat.le_antisymm hb hb4
          exact RunPast.once h
      · exact absurd h.once hO.not_done
    have hother : OtherByte Ss m0 pin (callRows cx m0 msg pin w i).length m q :=
      (claimRd_cases hcl).imp_right fun hq ↦ .inr (.inr hq)
    rintro ⟨x, hx, hin⟩
    rcases List.mem_append.mp hx with hx | hx
    · rw [hheap] at hx
      cases hx
    · exact otherByte_off hs.pre hs.stack hps h.off hO.rep.1 hother (ctrWords_in ⟨x, hx, hin⟩)

/-- **`keep`**: another claim's steps do not change the sets. -/
theorem runCall_keep {n : Nat} (hstep : OtherSteps T n (runLab cx σ0 T sc 4 m0 pin a w) c s s') :
    (runRd Ss σ0 m0 msg pin cx w c i m b s q → runRd Ss σ0 m0 msg pin cx w c i m b s' q) ∧
      (runWr Ss σ0 m0 msg pin cx w c i m b s q → runWr Ss σ0 m0 msg pin cx w c i m b s' q) := by
  have hloc := otherSteps_loc hstep
  have ho : Opens s c → Opens s' c := fun h ↦ by
    unfold Opens at h ⊢
    rwa [hloc]
  match b with
  | 0 => exact ⟨id, id⟩
  | 1 => exact ⟨id, id⟩
  | 2 => exact ⟨id, id⟩
  | 3 => exact ⟨Or.imp_right (Or.imp_left (And.imp_left ho)), Or.imp_right (And.imp_left ho)⟩
  | 4 => exact ⟨Or.imp_right (And.imp_left ho), Or.imp_right (And.imp_left ho)⟩
  | 5 => exact ⟨id, id⟩
  | k + 6 =>
    have hloc' : (dropRun s').2 c = (dropRun s).2 c := congrArg Prod.fst hloc
    exact laterSets_congr c i σ0 m (b := k + 2) (by omega) hloc' q

end

end

#guard_axioms RunCall.pub
#guard_axioms RunCall.free
#guard_axioms runCall_excl
#guard_axioms runCall_held
#guard_axioms runCall_priv
#guard_axioms runCall_atomicOnly
#guard_axioms runCall_keep

end ProverAsm.Commit.X64.Keep
