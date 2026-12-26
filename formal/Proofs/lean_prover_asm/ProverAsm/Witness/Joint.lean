module

public import ProverAsm.Witness.EntryImg
public import ProverAsm.Witness.EntryImg.Host
public import ProverAsm.Runtime.Ranges

/-!
# The end statements' premises hold together, with the pool fresh and with the pool ready

`ProveCorrectOn` and `ExecuteCorrectOn` (`Bridge.ProverAsm.StatementX64.Prove`) take, of the call: a valid input
(`ValidInput`), for `prove` its rate's word below `2 ^ 32`, for `execute` a buffer of fewer than `2 ^ 32` words, the
loaded binary's bytes (`ImageData`), the thread-locals' offset words (`LoaderTls`),
and `EntryPre` with the image premise `EntryImg`, which holds the runtime's
contracts (`RuntimeContracts`), its precondition (`RtPre`) and the statics (`StaticsOk`). `Premises r S Sw n unit`
is all of these at one state, with an input of one instruction, a buffer of one unit, `n` bytes of stack and the
statics' memory `MJ r`, and what every memory that `StaticsOk` admits there holds. `WORKER_ID` and `SCRATCH` are
at the linked addresses, as in the end statements (`hostWorkerCell`, `hostScratchOff`), in both modes of a link
(`modOff`): on `jhost false` the call of `__tls_get_addr` is kept and `SCRATCH`'s offset is `0`; on `jhost true` it is
relaxed and the offset is `-0xA0`, modulo `2 ^ 64` (`jhost_scratchOff`), the offsets being all that differs.

On the witness's host `jhost neg`, for both `neg`, for every `S`, `Sw` and `frames` with `S + frames ≤ 2 ^ 30`, for
`prove` (`unit = 1`) and `execute` (`unit = 8`):

- `joint_fresh`: they hold with the pool not initialized (`PoolUninit`), as at the program's first call;
- `joint_ready`: they hold with the pool ready (`PoolReady`), of one worker, the dispatcher;
- `joint_two`: they hold with the pool ready, of two workers, as after a call that dispatched. Worker `1` is a started
  thread with its own thread-local block, scratch line, handle and stack.

On the first two paths the statics' memory is the least that `StaticsOk` admits, the dispatcher's thread-local cells
(`mj_iff`, `Premises.needs`). With two workers there is no least one: `StaticsOk` does not say where worker `1`'s block
is, only that it is off the pool, the tables and the dispatcher's cells (`clause_needed`, `EntryImg.lean`).

**Premises left.** `joint_fresh`, `joint_ready` and `joint_two` have none but the bound on the stack: the runtime's
contracts are proved for the witness's C library (`EntryImg/Host.lean`, `runtimeContracts`). `premises_of` is the
same on any host whose labels meet `LabelPlan`, with `RuntimeContracts` as its named premise.
`LoaderTls` holds at all nine `tls_index`es.

**What this does not show.**
- `AllPlaced`, the end statements' premise that the host places the pinned prover's functions, is not among `Premises`:
  `jhost` holds no prover code. On a host that places it, four contracts are about pinned code (`drain`, `Once::call`
  and the initializers of `TOPOLOGY` and `POOL`), and no proof gives them there.
- That a real C library meets the contracts at a given budget.
- That the pinned code is right after a linker's relaxation. `jhost true` has the relaxed mode's offsets only: its
  library still has `__tls_get_addr`, whose contract is among `RuntimeContracts`, and returns the thread's block. That
  the instructions a linker puts in place of the call give the same address is open (`ELF-TLS-CALL`, `TCB-runtime.md`).
- The offsets of a linked file. `-0xA0` and the thread-locals' places are this witness's choice, not read from one.
- Anything of a next call. The image's bytes at this call are proved of this memory (`imageData`), not assumed; that a
  return keeps them for the next call is another theorem's (`Returns.imageData` and `imageData_next`,
  `ProverAsm/EntryChain.lean`). The states of `joint_ready` and `joint_two` are built, not reached by a
  call.
-/

@[expose] public section

namespace ProverAsm.Witness.Joint

open NativeRustcX64 NativeRustcX64.BinaryBridge XmssAsm.Witness LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Prover.Exec ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Statement
open ProverAsm.Statement.X64 ProverAsm.Witness.EntryImg
open ProverAsm.Witness.Commit (mapped_of mapped_at toNat_gotAddr)
open LeanVM.Protocol.KeccakHash (wordBytes)

-- The labels here are a host's, not another witness module's.
attribute [local instance high] instLabelsOfHost

/-! ## The input -/

/-- The input: one `XOR` of the cells at offset `g ^ 0`, no hints, no streams, a zero public input, the rate `1`. -/
def xJ : Input where
  prog := ⟨0, Nat.zero_le _, fun _ ↦ .xor 1 1 1⟩
  adv := ⟨0, [], []⟩
  input := ⟨fun _ ↦ 0⟩
  rho := 1

/-- Filling the table of logarithms keeps the entries it has. -/
theorem fill_isSome (gs : K) (step : Nat) (z : UInt64) : ∀ (n k : Nat) (y : K) (I : Idx), I[z]?.isSome = true →
    (fill gs step n k y I)[z]?.isSome = true
  | 0, _, _, _, h => h
  | n + 1, k, y, I, h => by
    unfold fill
    refine fill_isSome gs step z n _ _ _ ?_
    rw [Std.HashMap.getElem?_insert]
    split
    · rfl
    · exact h

/-- The baby steps start with `g ^ 0`. -/
theorem baby_one : baby[(1 : K).lane]?.isSome = true := by
  unfold baby
  rw [show 2 ^ 17 = 131071 + 1 from rfl, fill]
  refine fill_isSome _ _ _ _ _ _ _ ?_
  exact congrArg Option.isSome Std.HashMap.getElem?_insert_self

/-- The offset `g ^ 0` reads back, whatever `g`'s order. -/
theorem offOf_one : ∃ j, offOf 1 = some j := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp baby_one
  refine ⟨2 ^ 17 * 0 + j, ?_⟩
  have h : bsgs (2047 + 1) 0 1 = some (2 ^ 17 * 0 + j) := by
    unfold bsgs
    simp only [hj]
  exact h

theorem validInput : ValidInput xJ := by
  obtain ⟨j, hj⟩ := offOf_one
  refine ⟨by decide, fun i ↦ ?_, fun e he ↦ absurd he List.not_mem_nil, List.nodup_nil, List.nodup_nil⟩
  show (decode (.xor 1 1 1)).isSome = true
  simp [decode, hj]

/-! ## The call's objects in memory -/

/-- Runs of 8 bytes, one per word. -/
theorem holds_words {d : DataMem} : ∀ (ws : List Nat) (a : BitVec 64), HoldsAt d a (ws.flatMap (leBytes 8)) →
    ∀ i (h : i < ws.length), HoldsAt d (a + BitVec.ofNat 64 (8 * i)) (leBytes 8 ws[i])
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | x :: ws, a, hh, 0, _ => by
    rw [List.flatMap_cons] at hh
    show HoldsAt d (a + 0#64) (leBytes 8 x)
    rw [BitVec.add_zero]
    exact holdsAt_append_left hh
  | x :: ws, a, hh, i + 1, h => by
    rw [List.flatMap_cons] at hh
    have hl : (leBytes 8 x).length = 8 := (List.length_map _).trans List.length_range
    have ih := holds_words ws _ (holdsAt_append_right hh) i (Nat.lt_of_succ_lt_succ h)
    rw [hl, add_ofNat_add, show 8 + 8 * i = 8 * (i + 1) by omega] at ih
    exact ih

/-- **Words in memory**, in `R`. -/
theorem wordsAt_of {R : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} {ws : List Nat}
    (hh : HoldsAt d a (ws.flatMap (leBytes 8))) (hn : a.toNat + 8 * ws.length ≤ 2 ^ 64) (hw : ∀ v ∈ ws, v < 256 ^ 8)
    (hR : ∀ k < 8 * ws.length, R (a + BitVec.ofNat 64 k)) : WordsAt R d a ws := by
  refine ⟨hn, fun i hi ↦ ⟨hw _ (List.getElem_mem hi), holds_words ws a hh i hi, fun j hj ↦ ?_⟩⟩
  have hj' : j < 8 := by
    have hl : (leBytes 8 ws[i]).length = 8 := (List.length_map _).trans List.length_range
    omega
  show R (a + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j)
  rw [add_ofNat_add]
  exact hR _ (by omega)

/-- An area of no word. -/
theorem wordArea_nil {R : BitVec 64 → Prop} {d : DataMem} : WordArea R d 0 0 [] :=
  ⟨by decide, fun h ↦ absurd rfl h⟩

theorem encodes : Encodes xJ ⟨[zeros 12], [], [], [], [], [], []⟩ := by
  refine ⟨⟨by simp [xJ], fun i h h' ↦ ?_⟩, ⟨[], List.Perm.refl _, .nil,
    ⟨rfl, fun i h ↦ absurd h (Nat.not_lt_zero _)⟩, rfl⟩, fun s h ↦ absurd h List.not_mem_nil,
    ⟨rfl, fun i h ↦ absurd h (Nat.not_lt_zero _)⟩, rfl, rfl⟩
  obtain rfl : i = 0 := Nat.lt_one_iff.1 h
  exact ⟨0, 0, 0, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, rfl⟩

-- `mem` is a concrete memory: where `(mJ r).dmem` meets `mem r`, only `mJ` may unfold.
seal mem

section Labels
variable [Kraken.Labels]

/-- The input is at `inpJ`, its bytes in `RJ`. -/
theorem inputAt {r : Path} : InputAt RJ (mem r) inpJ xJ := by
  have h1 : WordsAt RJ (mem r) inpJ inWords :=
    wordsAt_of hold_inp (by decide) (by decide +kernel) fun k hk ↦ Or.inl (inRange_add hk)
  have e : (List.flatten [zeros 12]).flatMap (leBytes 8) = List.replicate 96 0 := by decide +kernel
  have h2 : WordsAt RJ (mem r) insJ (List.flatten [zeros 12]) :=
    wordsAt_of (by rw [e]; exact hold_ins) (by decide) (by decide +kernel) fun k hk ↦ Or.inr (inRange_add hk)
  exact ⟨by decide, by decide, by decide, ⟨[zeros 12], [], [], [], [], [], []⟩, 0x5100100, 0, 0, 0, 0, 0, 0, 0,
    encodes, h1, ⟨by decide, fun _ ↦ ⟨by decide, by decide, h2⟩⟩, wordArea_nil, wordArea_nil,
    ⟨by decide, fun h ↦ absurd rfl h⟩, wordArea_nil, wordArea_nil, wordArea_nil, wordArea_nil⟩

/-- The output's struct names the buffer `bufJ` of one unit. -/
theorem outputAt {r : Path} {unit : Nat} (hu : unit = 1 ∨ unit = 8) : OutputAt (mem r) outJ bufJ 1 unit := by
  have e : [bufJ.toNat, 1].flatMap (leBytes 8) =
      ProverAsm.Witness.Commit.w 0x5200000 ++ ProverAsm.Witness.Commit.w 1 := by decide +kernel
  have h1 : WordsAt (fun _ ↦ True) (mem r) outJ [bufJ.toNat, 1] :=
    wordsAt_of (by rw [e]; exact holdsAt_append_left hold_out) (by decide) (by decide +kernel) fun _ _ ↦ trivial
  have hb : unit * 1 ≤ 8 := by omega
  refine ⟨by decide, by decide, h1, mapped_at hold_out 16 16 (by decide +kernel), by
    unfold NoWrap
    decide, fun _ ↦ ⟨by decide, ?_, mapped_of hold_buf _ (by rw [List.length_replicate]; exact hb), ?_⟩⟩
  · rcases hu with rfl | rfl <;> decide
  · have h : bufJ.toNat = 0x5200000 := by decide
    show bufJ.toNat + unit * 1 ≤ 2 ^ 64
    omega

/-- `n` bytes of stack. -/
theorem stackOk {r : Path} {n : Nat} (hn : n ≤ 2 ^ 30) : StackOk (mJ r) n := by
  have hr : rspJ.toNat = 0x80000008 := by decide
  have hs := toNat_rspSub hn
  have hb : (BitVec.ofNat 64 0x40000000).toNat = 0x40000000 := by decide
  show n ≤ rspJ.toNat ∧ rspJ.toNat + 8 ≤ 2 ^ 64 ∧ Mapped (mem r) (rspJ - BitVec.ofNat 64 n) (n + 8)
  exact ⟨by omega, by omega, mapped_window hold_stk (by omega) (by rw [List.length_replicate]; omega)⟩

/-- The return address, `0`, is at RSP. -/
theorem retAt {r : Path} : BytesAt (mem r) rspJ (wordBytes (UInt64.ofBitVec (0 : Int64).toBitVec)) := fun i hi ↦ by
  have hl : (wordBytes (UInt64.ofBitVec (0 : Int64).toBitVec)).length = 8 := NativeRustc.length_wordBytes _
  have hz : ∀ i (h : i < (wordBytes (UInt64.ofBitVec (0 : Int64).toBitVec)).length),
      (wordBytes (UInt64.ofBitVec (0 : Int64).toBitVec))[i] = 0 := by decide +kernel
  have h := hold_stk (r := r) (0x40000008 + i) (by rw [List.length_replicate]; omega)
  rw [List.getElem_replicate, BitVec.ofNat_add 0x40000008 i, ← BitVec.add_assoc,
    show BitVec.ofNat 64 0x40000000 + BitVec.ofNat 64 0x40000008 = rspJ by decide] at h
  rw [hz i hi]
  exact h

/-! ## The runtime's precondition -/

omit [Kraken.Labels] in
/-- The live blocks lie in the pool's and worker `1`'s places. -/
theorem blocks_win {r : Path} : ∀ b ∈ blocks r, b.1.toNat + b.2 ≤ 2 ^ 62 ∧
    ((0x10000080 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ 0x10000300) ∨
      (0x10000320 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ 0x10000350) ∨
      (0x10000360 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ 0x10000390) ∨
      (0x100003C0 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ 0x10000440)) ∧ b.1.toNat + b.2 ≤ bump r := by
  cases r <;> decide

omit [Kraken.Labels] in
/-- The heap's bytes outside those places, or past the bump value, are the runtime's. -/
theorem own_of {r : Path} {p : BitVec 64} (h1 : 0x10000000 ≤ p.toNat) (h2 : p.toNat < 0x20000000)
    (h3 : p.toNat < 0x10000080 ∨ (0x10000300 ≤ p.toNat ∧ p.toNat < 0x10000320) ∨
      (0x10000350 ≤ p.toNat ∧ p.toNat < 0x10000360) ∨ (0x10000390 ≤ p.toNat ∧ p.toNat < 0x100003C0) ∨
      bump r ≤ p.toNat) : (σJ r).own p := by
  refine ⟨⟨h1, h2⟩, fun b hb h ↦ ?_⟩
  obtain ⟨h4, h5, h6⟩ := blocks_win b hb
  have := inRange_win (lo := b.1.toNat) (hi := b.1.toNat + b.2) ⟨le_refl _, le_refl _⟩ h4 h
  omega

/-- A live block of the witness's allocator: its size's word and that word's bytes. -/
theorem header {r : Path} {a : Nat} {v : Nat}
    (h : HoldsAt (mem r) (BitVec.ofNat 64 a) (ProverAsm.Witness.Commit.w v)) (hv : v.toUInt64.toNat = v)
    (ha : a = 0x10000078 ∨ a = 0x10000318 ∨ a = 0x10000358 ∨ a = 0x100003B8) :
    ProverAsm.Runtime.WordAt (mem r) (BitVec.ofNat 64 a) 8 v ∧
      ∀ i < 8, (σJ r).own (BitVec.ofNat 64 a + BitVec.ofNat 64 i) := by
  have hw := ProverAsm.Witness.TranscriptTier.wordAt8 h
  rw [hv] at hw
  refine ⟨hw, fun i hi ↦ ?_⟩
  have ea := toNat_lit (n := a) (by omega)
  have e := toNat_byte (a := BitVec.ofNat 64 a) (i := i) (hi := 0x100003C0) (by omega) (by decide)
  exact own_of (by omega) (by omega) (by omega)

/-- Each live block's header holds its size, in bytes of the runtime's. -/
theorem headers {r : Path} : ∀ b ∈ blocks r, ProverAsm.Runtime.WordAt (mem r) (b.1 - 8#64) 8 b.2 ∧
    ∀ i < 8, (σJ r).own (b.1 - 8#64 + BitVec.ofNat 64 i) := by
  have h1 : poolJ - 8#64 = BitVec.ofNat 64 0x10000078 := by decide
  have h2 : wpJ - 8#64 = BitVec.ofNat 64 0x10000318 := by decide
  have h3 : thJ - 8#64 = BitVec.ofNat 64 0x10000358 := by decide
  have h4 : lnJ - 8#64 = BitVec.ofNat 64 0x100003B8 := by decide
  have kp : ProverAsm.Runtime.WordAt (mem r) (poolJ - 8#64) 8 poolBytes ∧
      ∀ i < 8, (σJ r).own (poolJ - 8#64 + BitVec.ofNat 64 i) := by
    rw [h1]
    exact header hold_poolHdr (by decide) (.inl rfl)
  have kw : ProverAsm.Runtime.WordAt (mem r) (wpJ - 8#64) 8 (workerBytes * workers r) ∧
      ∀ i < 8, (σJ r).own (wpJ - 8#64 + BitVec.ofNat 64 i) := by
    rw [h2]
    exact header hold_wpHdr (by cases r <;> decide) (.inr (.inl rfl))
  have kt : ProverAsm.Runtime.WordAt (mem r) (thJ - 8#64) 8 threadBytes ∧
      ∀ i < 8, (σJ r).own (thJ - 8#64 + BitVec.ofNat 64 i) := by
    rw [h3]
    exact header hold_thHdr (by decide) (.inr (.inr (.inl rfl)))
  have kl : ProverAsm.Runtime.WordAt (mem r) (lnJ - 8#64) 8 (lineBytes * 2) ∧
      ∀ i < 8, (σJ r).own (lnJ - 8#64 + BitVec.ofNat 64 i) := by
    rw [h4]
    exact header hold_lnHdr (by decide) (.inr (.inr (.inr rfl)))
  cases r with
  | fresh => exact fun _ hb ↦ absurd hb List.not_mem_nil
  | one => exact List.forall_mem_cons.2 ⟨kp, List.forall_mem_singleton.2 kw⟩
  | two =>
    exact List.forall_mem_cons.2 ⟨kp, List.forall_mem_cons.2 ⟨kw, List.forall_mem_cons.2 ⟨kt,
      List.forall_mem_singleton.2 kl⟩⟩⟩

/-- **The heap's invariant**, its bump value `bump r`. -/
theorem heapInv {r : Path} : HeapInv (σJ r) (mem r) (bump r) := by
  have hbv : (bump r).toUInt64.toNat = bump r := by cases r <;> decide
  have hb0 : 0x10000010 ≤ bump r ∧ bump r ≤ 0x20000000 ∧ bump r % 16 = 0 := by cases r <;> decide
  have eb : (BitVec.ofNat 64 0x10000000).toNat = 0x10000000 := by decide
  have hw := ProverAsm.Witness.TranscriptTier.wordAt8 (hold_bump (r := r))
  rw [hbv] at hw
  refine ⟨hw, hb0.1, hb0.2.1, hb0.2.2, fun i hi ↦ ?_, fun p h1 h2 ↦ ?_, fun b hb ↦ ?_⟩
  · have e := toNat_byte (a := BitVec.ofNat 64 0x10000000) (i := i) (hi := 0x10000010) (by omega) (by decide)
    show (σJ r).own (BitVec.ofNat 64 0x10000000 + BitVec.ofNat 64 i)
    exact own_of (by omega) (by omega) (by omega)
  · have h2' : p.toNat < 0x20000000 := h2
    exact ⟨own_of (by omega) h2' (by omega), heap_mapped (by omega) h2'⟩
  · have h1 := live_reg hb
    have h2 := (blocks_win b hb).2.2
    refine ⟨?_, by omega, headers b hb⟩
    show 0x10000010 + 16 ≤ b.1.toNat
    omega

theorem liveApart {r : Path} : LiveApart (σJ r) (mem r) := by
  have hm : ∀ b ∈ blocks r, Mapped (mem r) b.1 b.2 := by
    have kp : Mapped (mem r) poolJ poolBytes := mapped_of hold_pool _ (by cases r <;> decide +kernel)
    have kw : Mapped (mem r) wpJ (workerBytes * workers r) := mapped_of hold_wp _ (by cases r <;> decide +kernel)
    have kt : Mapped (mem r) thJ threadBytes := mapped_of hold_th _ (by decide +kernel)
    have kl : Mapped (mem r) lnJ (lineBytes * 2) := mapped_of hold_ln _ (by rw [List.length_replicate]; decide)
    cases r with
    | fresh => exact fun _ hb ↦ absurd hb List.not_mem_nil
    | one => exact List.forall_mem_cons.2 ⟨kp, List.forall_mem_singleton.2 kw⟩
    | two =>
      exact List.forall_mem_cons.2 ⟨kp, List.forall_mem_cons.2 ⟨kw, List.forall_mem_cons.2 ⟨kt,
        List.forall_mem_singleton.2 kl⟩⟩⟩
  have hp : (blocks r).Pairwise fun b b' ↦ b.1.toNat + b.2 ≤ b'.1.toNat ∨ b'.1.toNat + b'.2 ≤ b.1.toNat := by
    cases r <;> decide
  have hn : ∀ b ∈ blocks r, b.1 ≠ 0 ∧ b.2 < 2 ^ 63 ∧ 0 < b.2 ∧ b.1.toNat + b.2 < 2 ^ 64 := by cases r <;> decide
  refine ⟨fun b hb i hi ↦ live_not_own ⟨b, hb, inRange_add hi⟩, hp, fun b hb ↦ ⟨hm b hb, ?_, hn b hb⟩⟩
  exact Nat.le_of_lt (hn b hb).2.2.2

/-- Byte `i` of a GOT slot is in `[0xA000, 0xA068)`. -/
theorem got_win (P : LabelPlan) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    0xA000 ≤ (gotAddr l + BitVec.ofNat 64 i).toNat ∧ (gotAddr l + BitVec.ofNat 64 i).toNat < 0xA068 := by
  have h := runtimeSyms_idxOf_lt l hl
  have e0 := toNat_gotAddr P.got (by decide) hl
  have e := toNat_byte (a := gotAddr l) (i := i) (hi := 0xB000) (by omega) (by decide)
  omega

theorem gotSlots (P : LabelPlan) {r : Path} : GotSlots (σJ r) (mem r) := by
  refine ⟨fun l hl ↦ ⟨got_word P hl, ?_, fun i hi h ↦ ?_⟩, fun b hb ↦ ?_,
    gotPairwise_of (base := 0xA000) fun l hl ↦ toNat_gotAddr P.got (by decide) hl⟩
  · have h := runtimeSyms_idxOf_lt l hl
    have e0 := toNat_gotAddr P.got (by decide) hl
    show (gotAddr l).toNat + 8 ≤ 2 ^ 64
    omega
  · have h1 := got_win P hl hi
    have h2 := own_win h
    omega
  · have h := live_reg hb
    exact gotApart_win P (by omega) (.inr (by omega))

/-- **The runtime's precondition** at every budget `S ≤ 2 ^ 30`. -/
theorem rtPre (P : LabelPlan) {r : Path} {S : Nat} (hS : S ≤ 2 ^ 30) : RtPre wrt S (σJ r) (mJ r) := by
  refine ⟨stackOk hS, ⟨bump r, heapInv⟩, liveApart, fun p hp h ↦ ?_, gotSlots P, fun l hl i hi h ↦ ?_⟩
  · have h1 := stk_win hS hp
    have h2 := own_win h
    omega
  · have h1 := got_win P hl hi
    have h2 := stk_win hS h
    omega

end Labels

/-! ## The premises together -/

/-- **The premises of `ProveCorrectOn` (`unit = 1`) and `ExecuteCorrectOn` (`unit = 8`) on the call**, at the entry
state `mJ r` with the input `xJ`, the buffer `bufJ` of one unit, `n` bytes of stack, the witness's runtime `wrt` and the
statics' memory `MJ r`; and what every memory that `StaticsOk` admits at this state holds. -/
structure Premises [Host] (r : Path) (S Sw n unit : Nat) : Prop where
  /-- The input is valid. -/
  valid : ValidInput xJ
  /-- Its rate's word is a `u32`. -/
  rate : xJ.rho < 2 ^ 32
  /-- The loaded binary's bytes are in memory. -/
  image : ImageData (mJ r)
  /-- The thread-locals' offset words are `0`. -/
  loader : LoaderTls (mJ r)
  /-- The entry's premise, with the image premise and the runtime's contracts and precondition, `WORKER_ID` and
  `SCRATCH` at the linked addresses. -/
  pre : EntryPre S Sw n unit wrt tb0 (hostWorkerCell tb0) hostScratchOff
    (ProverAsm.Statement.X64.EntryImg tb0 (hostWorkerCell tb0) hostScratchOff (LJ r) (MJ r) (LvJ r) n unit
      RJ bufJ 1) xJ RJ (σJ r).own bufJ 1 (mJ r) 0
  /-- What every admissible statics' memory holds: the dispatcher's thread-local cells and the pool's memory. -/
  needs : ∀ (L : ScratchList) (M : BitVec 64 → Prop),
    StaticsOk (σJ r) tb0 (hostWorkerCell tb0) hostScratchOff L M (mJ r).dmem →
    ∀ p, TlsCells tb0 (hostWorkerCell tb0) hostScratchOff p ∨ PoolMem poolJ wpJ (workers r) (mJ r).dmem p → M p

/-- No byte of a `tls_index` is in a table or a static. -/
theorem tls_off [Kraken.Labels] (P : LabelPlan) :
    ∀ p, ProverAsm.Statement.Commit.X64.InRegions (tlsIndexRegions (tlsIndexSyms.map addrOf)) p →
      ¬ ProverAsm.Statement.Commit.X64.InRegions
        (tableRegions proverRodata ++ relroRegions proverRelro ++ relroRegions proverData) p := by
  rintro p ⟨a, ha, hpa⟩ ⟨b, hb, hpb⟩
  have h1 := inRange_win (tls_reg P (r := .fresh) ha).1 (by decide) hpa
  rcases List.mem_append.1 hb with hb | hb
  · rcases List.mem_append.1 hb with hb | hb
    · have h2 := inRange_win (ro_reg P (r := .fresh) hb).1 (by decide) hpb
      omega
    · have h2 := inRange_win (rel_reg P (r := .fresh) hb).1 (by decide) hpb
      omega
  · have h2 := inRange_win (dat_reg P (r := .fresh) hb).1 (by decide) hpb
    omega

/-- **The premises hold on any host with the labels of `LabelPlan`**, given the runtime's contracts there
(`RuntimeContracts`), the premise on the host's code, on every path. -/
theorem premises_of [Host] (P : LabelPlan) (r : Path) {S Sw n unit : Nat} (hS : S ≤ n) (hn : n ≤ 2 ^ 30)
    (hu : unit = 1 ∨ unit = 8) (hc : RuntimeContracts wrt S Sw tb0 (hostWorkerCell tb0) hostScratchOff) :
    Premises r S Sw n unit := by
  refine ⟨validInput, by decide, imageData P (r := r) rfl,
    ⟨fun _ hl ↦ (tls_at P (r := r) hl).2.2, tls_off P⟩, ?_,
    fun _ _ h ↦ staticsOk_needs P h⟩
  unfold EntryPre
  refine ⟨inputAt, outputAt hu, stackOk hn, by show rspJ.toNat % 16 = 8; decide, rfl, retAt,
    ⟨hc, σJ r, rtPre P (le_trans hS hn), rfl, entryImg P r hn hu⟩, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_,
    fun p hp h ↦ ?_, holeUnmapped⟩
  · have h0 := rj_win hp
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have := out_win h
      omega
    · have := buf_win hu h
      omega
    · have := stk_win hn h
      omega
    · have := own_win h
      omega
  · have h0 := out_win hp
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have := buf_win hu h
      omega
    · have := stk_win hn h
      omega
    · have := own_win h
      omega
  · have h0 := buf_win hu hp
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := stk_win hn h
      omega
    · have := own_win h
      omega
  · have h1 := stk_win hn hp
    have h2 := own_win h
    omega

/-- **The premises hold together with the pool not initialized**, on `jhost neg`, at every budget `S`, `Sw` and `frames`
with `S + frames ≤ 2 ^ 30`, for `prove` and `execute`. The statics' memory is the dispatcher's thread-local cells
alone. What this does not show is in the module's documentation (`AllPlaced`, a real C library's budget, a next
call). -/
theorem joint_fresh (neg : Bool) (S Sw frames : Nat) (h : S + frames ≤ 2 ^ 30) {unit : Nat}
    (hu : unit = 1 ∨ unit = 8) :
    @Premises (jhost neg) .fresh S Sw (S + frames) unit ∧
      @PoolUninit (jlabels neg) (@mJ (jlabels neg) .fresh).dmem ∧
      ∀ p, @MJ (jlabels neg) .fresh p ↔ @TlsCells (jlabels neg) tb0 (@hostWorkerCell (jlabels neg) tb0)
        (@hostScratchOff (jlabels neg)) p :=
  ⟨@premises_of (jhost neg) (labelPlan neg) .fresh S Sw (S + frames) unit (Nat.le_add_right _ _) h hu
      (runtimeContracts neg S Sw _ _),
    @poolUninit (jlabels neg) (labelPlan neg), fun p ↦ @mj_iff (jlabels neg) .fresh (by decide) p⟩

/-- **The premises hold together with the pool ready**, of one worker, on `jhost neg`, at every budget `S`, `Sw` and
`frames` with `S + frames ≤ 2 ^ 30`, for `prove` and `execute`. The statics' memory is the dispatcher's thread-local
cells alone: a pool of one worker has no memory (`PoolMem`). What this does not show is in the module's
documentation. -/
theorem joint_ready (neg : Bool) (S Sw frames : Nat) (h : S + frames ≤ 2 ^ 30) {unit : Nat}
    (hu : unit = 1 ∨ unit = 8) :
    @Premises (jhost neg) .one S Sw (S + frames) unit ∧
      @ProverAsm.Statement.Commit.X64.PoolReady (jlabels neg) (σJ .one) 1 poolJ wpJ (@hostWorkerCell (jlabels neg) tb0)
        (@scJ (jlabels neg)) (@mJ (jlabels neg) .one).dmem ∧
      ∀ p, @MJ (jlabels neg) .one p ↔ @TlsCells (jlabels neg) tb0 (@hostWorkerCell (jlabels neg) tb0)
        (@hostScratchOff (jlabels neg)) p :=
  ⟨@premises_of (jhost neg) (labelPlan neg) .one S Sw (S + frames) unit (Nat.le_add_right _ _) h hu
      (runtimeContracts neg S Sw _ _),
    @poolReady (jlabels neg) (labelPlan neg) .one (by decide), fun p ↦ @mj_iff (jlabels neg) .one (by decide) p⟩

/-- **The premises hold together with the pool ready and a started worker**, two workers in all, on `jhost neg`, at
every budget `S`, `Sw` and `frames` with `S + frames ≤ 2 ^ 30`, for `prove` and `execute`. The state holds worker
`1`'s thread-local block with its scratch of two lines, its thread's block and its stack (`worker_stack`). What this
does not show is in the module's documentation. -/
theorem joint_two (neg : Bool) (S Sw frames : Nat) (h : S + frames ≤ 2 ^ 30) {unit : Nat}
    (hu : unit = 1 ∨ unit = 8) :
    @Premises (jhost neg) .two S Sw (S + frames) unit ∧
      @ProverAsm.Statement.Commit.X64.PoolReady (jlabels neg) (σJ .two) 2 poolJ wpJ (@hostWorkerCell (jlabels neg) tb0)
        (@scJ (jlabels neg)) (@mJ (jlabels neg) .two).dmem :=
  ⟨@premises_of (jhost neg) (labelPlan neg) .two S Sw (S + frames) unit (Nat.le_add_right _ _) h hu
      (runtimeContracts neg S Sw _ _),
    @poolReady (jlabels neg) (labelPlan neg) .two (by decide)⟩

#guard_axioms premises_of
#guard_axioms joint_fresh
#guard_axioms joint_ready
#guard_axioms joint_two

end ProverAsm.Witness.Joint

end
