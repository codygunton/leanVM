import ProverX64V3Clmul.Runtime.Witness.Joint.ReadyHead
import ProverX64V3Clmul.KeccakGkr.ProveLayer.PhaseModel
import ProverAsm.Heavy

/-!
# The premises of `skip_sums`' dispatch on the joint host (C9.13, C9.14)

`prove_layer`'s dispatch of `skip_sums` starts from `SkipStart` (`ProveLayer/Start.lean`), and its claims run on the job's invariant `SkipInv`
(`Skip/Contract.lean`). One state on `hostS` has both (`skipStart_joint`), with the code of `prove_layer`, of the claim closure and of
`Witness::layer` placed:

- the memory is the two-thread state's (`TwoState.dT`) with the data `esK`: the frame's words at `0x21000000`, `1600` zero weights, one round, two
  zero group weights, two empty slots, and a witness of one block (`2 ^ 9` instances, one segment of `24` rounds) whose words are zero;
- the witness has its block in each of its rounds (`has_K`), so `Witness::layer` does not stop;
- the group weights are two for the one block of the one segment, as `SkipInv.rowsIn` asks.

The frame holds the words of `SkipStart` and also those that `prove_layer` writes before the dispatch, so `SkipInv` holds in the same memory.

The state is built: no run is shown to reach it.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.KeccakGkr.Skip ProverX64V3Clmul.KeccakGkr.ProveLayer ProverX64V3Clmul.KeccakGkr.WitLayer

set_option maxRecDepth 100000

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-! ## The dispatch's facts with a call's data -/

section
variable [End] {es : List Commit.Ent}

/-- A shared byte of the dispatch is one that a dispatch reads or the threads use, or `IN_TASK`. -/
theorem sharedD (hD : TwoState.Data es) {q : BitVec 64} (h : xR.Shared linesR (TwoState.dT slotOf (startOf cellsAt) es) q) :
    TwoState.Busy q ∨ q = TwoState.itT := by
  have rd : ∀ {q}, DispatchReads pE wE 2 WarmProve.cellW (TwoState.dT slotOf (startOf cellsAt) es) q → TwoState.Busy q := fun h =>
    TwoState.reads_busy factsS threadsS hD h
  rcases h with (⟨-, hp⟩ | hi | ⟨i, -, hl⟩) | ((ht | hp | hc) | hi | hc)
  · exact .inl (rd (.inl hp))
  · exact .inr (WarmProve.byte_one hi)
  · exact absurd hl (Two.no_line (i := i))
  · exact .inl (rd (.inr (.inl ht)))
  · exact .inl (rd (.inr (.inr (.inl hp))))
  · exact .inl (rd (.inr (.inr (.inr (.inr hc)))))
  · exact .inr (WarmProve.byte_one hi)
  · exact .inl (rd (.inr (.inr (.inr (.inl hc)))))

/-- A byte of the threads or of the image's statics. -/
theorem busy_off (hD : TwoState.Data es) {q : BitVec 64} (hb : TwoState.Busy q) :
    ¬ TwoState.Area q ∧ ¬ TwoState.sT.own q ∧ GotApart q 1 ∧ ((TwoState.dT slotOf (startOf cellsAt) es).get? q).isSome := by
  have hw : ∀ l, TwoState.Win l q → q.toNat < 0x5000000 := fun _ h => (TwoState.win_low factsS h).2
  have hl := busy_lt hb
  exact ⟨TwoState.busy_area hw hb, TwoState.busy_own hb hw, TwoState.busy_got factsS hb, TwoState.dT_some hD (by omega)⟩

theorem sharedD_off (hD : TwoState.Data es) {q : BitVec 64} (h : xR.Shared linesR (TwoState.dT slotOf (startOf cellsAt) es) q) :
    ¬ TwoState.Area q ∧ ¬ TwoState.sT.own q ∧ GotApart q 1 ∧ ((TwoState.dT slotOf (startOf cellsAt) es).get? q).isSome := by
  have hit := TwoState.it_at threadsS
  rcases sharedD hD h with hb | rfl
  · exact busy_off hD hb
  · refine ⟨fun ha => by unfold TwoState.Area at ha; omega, it_own, it_got, TwoState.dT_some hD (by omega)⟩

/-- `IN_TASK` is no byte that the dispatch's statics or `WORKER_ID` have. -/
theorem pubD (hD : TwoState.Data es) : PubPre 2 TwoState.itT WarmProve.cellW 0 TwoState.sT (TwoState.dT slotOf (startOf cellsAt) es) :=
  have hr := TwoState.pool_readyT factsS threadsS hD
  ⟨hr.1.1, wordAt_of_digits (by decide) fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [show TwoState.itT + BitVec.ofNat 64 0 = TwoState.itT from BitVec.add_zero _, TwoState.it_clear factsS threadsS hD]
    rfl, hr.1.2.2.1, by decide, topo_nw, pool_nw, panic_nw, it_statics, it_cell, it_own, it_got⟩

/-- **The dispatch's facts at a head** of the site `K`, for a context whose frame and stack are in `Area`. -/
theorem headInvD {K : DispSite} {c : DispCtx} (hX : c.X = xR) (hrt : c.rt = wrt 64) (hfr : FrameOk K c) (hstk : ∀ q, K.Stk c q → TwoState.Area q)
    (hvt : TwoState.Quiet K.vt) (hsl : (K.vt, vtableCall, K.tramp) ∈ proveImageAll.slots) (hD : TwoState.Data es) {m : MachineData}
    (hm : m.dmem = TwoState.dT slotOf (startOf cellsAt) es) : HeadInv K c TwoState.sT linesR m := by
  have hr := TwoState.pool_readyT factsS threadsS hD
  have hwin : ∀ i < 8, TwoState.Win K.vt (addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) := fun i hi =>
    TwoState.win_of factsS hvt.1 (o := vtableCall) (n := 8) (by decide) (ProverAsm.Runtime.inRange_add hi)
  have hvts := TwoState.vtables_at factsS hD (vs := [(K.vt, K.tramp)]) (o := vtableCall) (by simpa using hsl) List.mem_cons_self
  refine ⟨hfr, fun q hq => ?_, fun q hq hs => ?_, fun q hq => TwoState.free_own factsS (.inl (hstk q hq)), fun l hl i hi hs => ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm]
    exact TwoState.dT_some hD (by have := hstk q hq; unfold TwoState.Area at this; omega)
  · rw [hX, hm] at hs
    exact (sharedD_off hD hs).1 (hstk q hq)
  · have ha := hstk _ hs
    obtain ⟨e, -, h2⟩ := factsS.slot l (List.mem_append_right _ hl)
    have hp : (gotAddr l + BitVec.ofNat 64 i).toNat < 4744 := by
      rw [e, EntryLoaded.nat_add (by omega)]
      omega
    unfold TwoState.Area at ha
    omega
  · rw [hrt, hm]
    exact TwoState.rtAt factsS hD
  · rw [hX, hm]
    exact pubD hD
  · rw [hX, hm]
    exact hr.1.2.1
  · rw [hX, hm]
    exact hr.1.2.2.2.1
  · rw [hX, hm]
    exact fun q hs => ⟨(sharedD_off hD hs).2.1, fun _ => (sharedD_off hD hs).2.2.1⟩
  · rw [hX, hm]
    exact fun q hs => (sharedD_off hD hs).2.2.2
  · rw [hX]
    exact fun i _ q hq => absurd hq (Two.no_line (i := i))
  · rw [hX, hm]
    refine ⟨hvts, fun i hi => ⟨fun hs => ?_, fun hs => ?_⟩⟩
    · have := hstk _ hs
      have := (TwoState.win_low factsS (hwin i hi)).2
      unfold TwoState.Area at *
      omega
    · have hl := (TwoState.win_low factsS (hwin i hi)).2
      rcases sharedD hD hs with hb | e
      · exact TwoState.free_busy factsS (.inr ⟨K.vt, hvt, hwin i hi⟩) hb
      · have := TwoState.it_at threadsS
        rw [e] at hl
        omega

end

/-! ## The data -/

/-- The context of `prove_layer`'s dispatch: `ctxR`, whose frame has room for `74480` bytes. -/
abbrev ctxK : DispCtx := ctxR

theorem frK : FrameOk skipK ctxK := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem base_nat {j : Nat} (h : j < 74480) : (ctxK.base + BitVec.ofNat 64 j).toNat = 0x21000000 + j := by
  show (BitVec.ofNat 64 0x21000000 + BitVec.ofNat 64 j).toNat = _
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat]
  omega

theorem stkK {q : BitVec 64} (h : skipK.Stk ctxK q) : 0x20F00008 ≤ q.toNat ∧ q.toNat < 0x210122F0 := by
  have h' : InRange (BitVec.ofNat 64 0x20F00008) (0x100000 - 8 + 74480) q := h
  have := rgN h' (by decide)
  omega

theorem stkK_area {q : BitVec 64} (h : skipK.Stk ctxK q) : TwoState.Area q := by
  have := stkK h
  unfold TwoState.Area
  omega

/-- The weights, the rounds, the groups, the witness, its extent's header and words, the slots. -/
abbrev wK : Nat := 0x22000000
abbrev rK : Nat := 0x22010000
abbrev gK : Nat := 0x22011000
abbrev qK : Nat := 0x22012000
abbrev hK : Nat := 0x22013000
abbrev pK : Nat := 0x22014000
abbrev dK : Nat := 0x23000000
/-- The frame. -/
abbrev bK : Nat := 0x21000000

/-- The words of the data: the frame's, the round, the witness's, its extent's header, the slots' capacity words. -/
def wordsK : List (Nat × Nat) :=
  [(bK + 360, wK), (bK + 656, 2 ^ 63 - 128), (bK + 1024, 1), (bK + 1112, rK), (bK + 1120, 1), (bK + 1128, qK), (bK + 1152, bK + 11472), (bK + 1160, bK + 3024), (bK + 1264, wK),
    (bK + 1272, 1600), (bK + 1800, 1), (bK + 2456, gK), (bK + 2464, 2), (bK + 3024, bK + 1264), (bK + 3040, bK + 49872), (bK + 11472, pK),
    (bK + 11480, 1), (bK + 11488, 2), (bK + 49872, bK + 1800), (bK + 49880, bK + 1024), (bK + 49888, bK + 1104), (bK + 49896, bK + 2448),
    (rK, 24), (qK + 8, hK), (qK + 16, 1), (qK + 24, 2 ^ 64 - 1), (qK + 64, 9), (qK + 80, 1), (hK + 8, dK), (hK + 16, 320000), (hK + 24, 0),
    (hK + 32, 1), (pK + 8, 2 ^ 64 - 1), (pK + 136, 2 ^ 64 - 1)]

/-- The zero ranges: the weights, the group weights, the block's words in the `25` rounds. -/
def zerosK : List (Nat × Nat) := [(wK, 38400), (gK, 48), (dK, 2560000)]

/-- The eight bytes of a word. -/
def le8 (v : Nat) : List UInt8 := (List.range 8).map fun i ↦ UInt8.ofNat (v / 256 ^ i)

theorem le8_length (v : Nat) : (le8 v).length = 8 := by simp [le8]

section
variable [End]

def esK : List Commit.Ent :=
  (BitVec.ofNat 64 (bK + 40), 8, le8 TwoState.itT.toNat) ::
    (wordsK.map fun p ↦ (BitVec.ofNat 64 p.1, 8, le8 p.2)) ++ zerosK.map fun p ↦ (BitVec.ofNat 64 p.1, p.2, List.replicate p.2 0)

/-- The data's places. -/
def layK : List (BitVec 64 × Nat) :=
  (BitVec.ofNat 64 (bK + 40), 8) :: (wordsK.map fun p ↦ (BitVec.ofNat 64 p.1, 8)) ++ zerosK.map fun p ↦ (BitVec.ofNat 64 p.1, p.2)

omit [End] in
theorem esK_lay : (esK.map fun e ↦ (e.1, e.2.1)) = layK := by
  simp only [esK, layK, List.map_cons, List.map_append, List.map_map, Function.comp_def]

omit [End] in
theorem dataK : TwoState.Data esK where
  len e he := by
    rcases List.mem_append.1 he with he | he
    · rcases List.mem_cons.1 he with rfl | he
      · exact le8_length _
      · obtain ⟨p, -, rfl⟩ := List.mem_map.1 he
        exact le8_length _
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 he
      exact List.length_replicate
  lay := by
    rw [esK_lay]
    decide +kernel
  area e he := by
    have h : (e.1, e.2.1) ∈ layK := by
      rw [← esK_lay]
      exact List.mem_map_of_mem (f := fun e : Commit.Ent ↦ (e.1, e.2.1)) he
    have hc : ∀ r ∈ layK, 0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000 := by decide +kernel
    exact hc _ h

/-- The memory. It is not to be computed: its blocks of zeros have millions of bytes. -/
@[irreducible] def dmK : DataMem := TwoState.dT slotOf (startOf cellsAt) esK

theorem dmK_eq : dmK = TwoState.dT slotOf (startOf cellsAt) esK := by
  delta dmK
  exact Eq.refl _

theorem holdsK : ∀ e ∈ esK, XmssAsm.Witness.HoldsAt dmK e.1 e.2.2 := by
  rw [dmK_eq]
  exact TwoState.dT_holds dataK

theorem someK {q : BitVec 64} (h : q.toNat < 0x40001000) : (dmK.get? q).isSome := by
  rw [dmK_eq]
  exact TwoState.dT_some dataK h

theorem mappedK {A n : Nat} (h : A + n ≤ 0x40001000) : Mapped dmK (BitVec.ofNat 64 A) n := by
  rw [dmK_eq]
  exact TwoState.dT_mapped dataK h

theorem poolK {q : BitVec 64} (h : PoolMem pE wE 2 dmK q) :
    (0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000300) ∨ (0x10000310 ≤ q.toNat ∧ q.toNat < 0x10000340) := by
  rw [dmK_eq] at h
  exact TwoState.pool_at dataK h

theorem fileK : FileAt proveImageAll dmK := by
  rw [dmK_eq]
  exact TwoState.file_at factsS dataK

theorem indexK {l : Label} (hl : l ∈ proveImageAll.tls) : ProverAsm.Statement.TlsIndexAt dmK (addrOf l) := by
  rw [dmK_eq]
  exact TwoState.index_at factsS dataK hl

theorem readyK : ProverAsm.Statement.Commit.X64.PoolReady TwoState.sT 2 pE wE WarmProve.cellW (WarmProve.scW (startOf cellsAt)) dmK := by
  rw [dmK_eq]
  exact TwoState.pool_readyT factsS threadsS dataK

theorem usedK : ¬ (DispatchReads pE wE 2 WarmProve.cellW dmK TwoState.itT ∨ WorkerMem TwoState.sT wE 2 tbE dmK TwoState.itT) := by
  rw [dmK_eq]
  exact TwoState.it_used factsS threadsS dataK

theorem sharedK {q : BitVec 64} (h : xR.Shared linesR dmK q) : ¬ TwoState.Area q ∧ ¬ TwoState.sT.own q ∧ GotApart q 1 ∧ (dmK.get? q).isSome := by
  rw [dmK_eq] at h ⊢
  exact sharedD_off dataK h

/-- A word of the data. -/
theorem word_of {A v : Nat} (hv : v < 2 ^ 64) (h : (BitVec.ofNat 64 A, 8, le8 v) ∈ esK) : WordAt dmK (BitVec.ofNat 64 A) 8 v :=
  wordAt_of_digits (by norm_num; exact hv) fun i hi ↦ by
    refine (holdsK _ h i (by rw [le8_length]; exact hi)).trans (congrArg some ?_)
    simp [le8]

theorem wordK {A v : Nat} (h : (A, v) ∈ wordsK) : WordAt dmK (BitVec.ofNat 64 A) 8 v := by
  have hc : ∀ p ∈ wordsK, p.2 < 2 ^ 64 := by decide +kernel
  exact word_of (hc _ h) (List.mem_append_left _ (List.mem_cons_of_mem _
    (List.mem_map_of_mem (f := fun p : Nat × Nat ↦ (BitVec.ofNat 64 p.1, 8, le8 p.2)) h)))

theorem itK : WordAt dmK (BitVec.ofNat 64 (bK + 40)) 8 TwoState.itT.toNat := word_of TwoState.itT.isLt (List.mem_append_left _ List.mem_cons_self)

/-- A word at an offset of the frame or of an object. -/
theorem wordO {A o v : Nat} (h : (A + o, v) ∈ wordsK) : WordAt dmK (BitVec.ofNat 64 A + BitVec.ofNat 64 o) 8 v := by
  rw [← BitVec.ofNat_add]
  exact wordK h

/-- A zero word. -/
theorem zeroK {A n : Nat} (h : (A, n) ∈ zerosK) {o : Nat} (ho : o + 8 ≤ n) : WordAt dmK (BitVec.ofNat 64 A + BitVec.ofNat 64 o) 8 0 :=
  wordAt_of_digits (by decide) fun i hi ↦ by
    have hm : (BitVec.ofNat 64 A, n, List.replicate n 0) ∈ esK :=
      List.mem_append_right _ (List.mem_map_of_mem (f := fun p : Nat × Nat ↦ (BitVec.ofNat 64 p.1, p.2, List.replicate p.2 (0 : UInt8))) h)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine (holdsK _ hm (o + i) (by rw [List.length_replicate]; omega)).trans (congrArg some ?_)
    simp

/-! ## The model -/

/-- The witness's one extent: a block's `25` rounds of zeros. -/
def extK : Ext := ⟨BitVec.ofNat 64 dK, 320000, 0, 1, fun _ ↦ 0⟩

/-- The witness: one extent of one block, no padding. -/
def witK : WitV := ⟨[extK], BitVec.ofNat 64 hK, none, 1⟩

/-- The layer: `2 ^ 9` instances in one block, one segment of `24` rounds, at its last round. -/
def modK : SkipModel where
  T := 2
  W := ⟨⟨9, 24⟩, 1, fun _ _ _ ↦ 0⟩
  step := 0
  blocks := blocksOf witK
  ws := Array.replicate 1600 fun _ ↦ 0
  gs := fun _ _ ↦ 0
  nGroups := 2

omit [End] in
theorem roundsK : modK.W.rounds modK.step = [24] := by decide

omit [End] in
theorem fullK : witK.Full 25 where
  len e he := by
    obtain rfl := List.mem_singleton.1 he
    decide
  sorted := List.pairwise_singleton _ _
  cover g hg := ⟨_, List.mem_singleton.2 rfl, Nat.zero_le _, hg⟩

omit [End] in
/-- **The witness has the tasks' blocks.** -/
theorem has_K : ∀ s < (modK.W.rounds modK.step).length, ∀ g < modK.W.written, HasBlock witK ((modK.W.rounds modK.step).getD s 0) g := by
  rw [roundsK]
  intro s hs g hg
  obtain rfl : s = 0 := Nat.lt_one_iff.1 hs
  exact fullK.has (by decide) hg

/-- **The witness in memory.** -/
theorem witAtK : WitAt (BitVec.ofNat 64 qK) witK dmK := by
  have kw : ∀ {A o v : Nat}, (A + o, v) ∈ wordsK → KeccakF.WordAt dmK (BitVec.ofNat 64 A + BitVec.ofNat 64 o) (BitVec.ofNat 64 v) :=
      fun {A o v} h ↦ by
    have hc : ∀ p ∈ wordsK, p.2 < 2 ^ 64 := by decide +kernel
    exact Hints.kword_of_wordAt (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hc _ h)]; exact wordO h)
  refine ⟨mappedK (by decide), by unfold NoWrap; decide, kw (by decide +kernel), kw (by decide +kernel), kw (by decide +kernel), by decide,
    by decide, by unfold NoWrap; decide, mappedK (by decide), fun i hi ↦ ?_, ?_⟩
  · have h : ExtHdr dmK (BitVec.ofNat 64 hK) extK ∧ ExtOk dmK extK :=
      ⟨⟨kw (by decide +kernel), kw (by decide +kernel), kw (by decide +kernel), kw (by decide +kernel)⟩, by decide, by decide,
        by unfold NoWrap; decide, fun j hj ↦ zeroK (n := 2560000) (by decide +kernel) (by have : j < 320000 := hj; omega)⟩
    have e0 : witK.extsPtr + BitVec.ofNat 64 (40 * 0) = BitVec.ofNat 64 hK := by decide
    obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    rw [e0]
    exact h
  · exact kw (A := qK) (o := 24) (v := 2 ^ 64 - 1) (by decide +kernel)

/-! ## The bytes of the job -/

/-- A byte that the job reads: of the image, or of the data off the frame. -/
def JobB (q : BitVec 64) : Prop := (0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000) ∨ (0x22000000 ≤ q.toNat ∧ q.toNat < 0x24000000)

/-- The state at `2425`. -/
def mK : MachineData where
  regs := { rsp := 0x21000010, r13 := 1600, r14 := 0x2100C2D0 }
  dmem := dmK
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

/-- The caller's bytes. -/
abbrev plainK : BitVec 64 → Prop := Plain ctxK TwoState.sT mK

theorem plain_of {q : BitVec 64} (h1 : q.toNat < 0x40001000) (h2 : ¬ TwoState.sT.own q) (h3 : q.toNat < 0x20F00008 ∨ 0x210122F0 ≤ q.toNat) :
    plainK q :=
  ⟨someK h1, h2, fun h ↦ by have := stkK h; omega⟩

theorem job_plain {q : BitVec 64} (h : JobB q) : plainK q :=
  plain_of (by unfold JobB at h; omega) (fun ho ↦ by have := TwoState.own_at ho; unfold JobB at h; omega) (by unfold JobB at h; omega)

omit [End] in
/-- A byte of a worker's thread-local block. -/
theorem thread_at {i : Nat} (hi : i < 2) {l : Label × Nat} (hl : l ∈ WarmProve.warmLocals) {q : BitVec 64} (h : InRange (tbE i + addrOf l.1) l.2 q) :
    (0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000098) ∨ (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428) := WarmProve.local_block threadsS hi hl h

theorem thread_plain {q : BitVec 64} (h : (0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000098) ∨ (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428)) : plainK q :=
  plain_of (by omega) (fun ho ↦ by have := TwoState.own_at ho; omega) (by omega)

omit [End] in
theorem cell_at {i : Nat} (hi : i < 2) {q : BitVec 64} (h : InRange (scratchCell (xR.tbs i) xR.off) scratchCellBytes q) :
    (0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000098) ∨ (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428) := by
  have h : InRange (scratchCell (tbE i) (startOf cellsAt scratchDtpoffLabel)) scratchCellBytes q := h
  rw [WarmProve.cell_eq threadsS] at h
  exact thread_at hi WarmProve.scratch_mem h

theorem not_pool {q : BitVec 64} (h : q.toNat < 0x10000080 ∨ 0x10000390 ≤ q.toNat) : ¬ PoolMem xR.p xR.wp xR.T dmK q := fun hp ↦ by
  have := poolK hp
  omega

omit [End] in
/-- A label of the image: its object's place. -/
theorem image_at {l : Label} (hl : l ∈ ImageWindows.proveLabels) {n : Nat} (hn : n ≤ 0x4000) :
    (addrOf l).toNat = ImageWindows.idxAddr ImageWindows.proveLabels l ∧ 0x1000000 ≤ (addrOf l).toNat ∧ (addrOf l).toNat + n ≤ 0x5000000 := by
  have h := TwoState.part_at factsS hl (o := 0) (n := n) (by omega)
  have e : (addrOf l).toNat = ImageWindows.idxAddr ImageWindows.proveLabels l + 0 := (congrArg BitVec.toNat (BitVec.add_zero _)).symm.trans h.1
  omega

omit [End] in
theorem image_job {l : Label} (hl : l ∈ ImageWindows.proveLabels) {n : Nat} (hn : n ≤ 0x4000) {q : BitVec 64}
    (h : InRange (addrOf l) n q) : JobB q := by
  obtain ⟨-, h1, h2⟩ := image_at hl hn
  have := (Sym.inRange_iff (by omega)).1 h
  exact .inl (by omega)

omit [End] in
theorem nat_job {A n : Nat} (h1 : 0x22000000 ≤ A) (h2 : A + n ≤ 0x24000000) {q : BitVec 64} (h : InRange (BitVec.ofNat 64 A) n q) : JobB q := by
  have := rgN h (by omega)
  exact .inr (by omega)

omit [End] in
theorem lcpi_mem : ∀ n ∈ lcpiNs, (lcpi n, lcpiBytes n) ∈ proveImageAll.tables := by heavy_decide

omit [End] in
theorem jump_mem : ∀ t < 2, (skipJt t, (skipJtTargets t).map fun j ↦ ".LSkipClmulSkipBlockClosure1_" ++ toString j) ∈ proveImageAll.jumps := by
  heavy_decide

omit [End] in
theorem idx_mem : workerIdTlsIndexLabel ∈ proveImageAll.tls := by heavy_decide

omit [End] in
theorem lcpi_len : ∀ n ∈ lcpiNs, (lcpiBytes n).length ≤ 32 := by heavy_decide

omit [End] in
theorem consts_job {q : BitVec 64} (h : SkipConstFp q) : JobB q := by
  rcases h with ⟨n, hn, h⟩ | ⟨t, ht, h⟩
  · exact image_job (TwoState.table_label (lcpi_mem n hn)) (by have := lcpi_len n hn; omega) h
  · exact image_job (TwoState.jump_label (jump_mem t ht)) (by decide) h

/-- **Closure1's constants are in the image.** -/
theorem constsK : SkipConstsAt dmK := by
  refine ⟨fun n hn ↦ ⟨?_, ?_, fun _ ↦ ?_⟩, fun t ht j hj ↦ ?_, fun t ht ↦ ?_⟩
  · intro i hi
    exact (fileK.table _ (lcpi_mem n hn)).1 i hi
  · have := image_at (l := lcpi n) (TwoState.table_label (lcpi_mem n hn)) (n := (lcpiBytes n).length) (by have := lcpi_len n hn; omega)
    unfold NoWrap
    omega
  · rw [(image_at (l := lcpi n) (TwoState.table_label (lcpi_mem n hn)) (n := 0) (by decide)).1]
    unfold ImageWindows.idxAddr
    omega
  · have hl : ((skipJtTargets t).map fun j ↦ ".LSkipClmulSkipBlockClosure1_" ++ toString j).length = 4 := by
      have hc : ∀ t < 2, ((skipJtTargets t).map fun j ↦ ".LSkipClmulSkipBlockClosure1_" ++ toString j).length = 4 := by decide
      exact hc t ht
    obtain ⟨v, h1, h2⟩ := fileK.jump _ (jump_mem t ht) j (by rw [hl]; exact hj)
    refine ⟨v, h1, h2.trans ?_⟩
    rw [List.getElem_map]
    congr 2
    have : j < (skipJtTargets t).length := by rw [List.length_map] at hl; omega
    rw [List.getD_eq_getElem _ _ this]
  · have := image_at (l := skipJt t) (TwoState.jump_label (jump_mem t ht)) (n := 16) (by decide)
    unfold NoWrap
    omega

omit [End] in
theorem wit_job {q : BitVec 64} (h : WitFp (BitVec.ofNat 64 qK) witK q) : JobB q := by
  rcases h with h | h | ⟨e, he, h⟩
  · exact nat_job (by decide) (by decide) h
  · exact nat_job (A := hK) (n := 40) (by decide) (by decide) h
  · obtain rfl := List.mem_singleton.1 he
    exact nat_job (A := dK) (n := 2560000) (by decide) (by decide) h

omit [End] in
/-- The bytes that the job reads off the frame. -/
theorem skipX_at {q : BitVec 64}
    (h : SkipX ctxK modK (WitFp (BitVec.ofNat 64 qK) witK) (BitVec.ofNat 64 wK) (BitVec.ofNat 64 rK) (BitVec.ofNat 64 gK) q) :
    JobB q ∨ InRange WarmProve.cellW 8 q := by
  rcases h with h | h | h | h | h | h | h
  · exact .inl (image_job (TwoState.tls_label idx_mem) (by decide) h)
  · exact .inr h
  · rw [show 24 * modK.ws.size = 38400 from by simp [modK]] at h
    exact .inl (nat_job (by decide) (by decide) h)
  · rw [roundsK] at h
    exact .inl (nat_job (by decide) (by decide) h)
  · exact .inl (nat_job (A := gK) (n := 48) (by decide) (by decide) h)
  · exact .inl (consts_job h)
  · exact .inl (wit_job h)

omit [End] in
/-- `WORKER_ID` of the dispatching thread. -/
theorem cellW_eq : WarmProve.cellW = tbE 0 + addrOf workerIdDtpoffLabel := congrArg (· + addrOf workerIdDtpoffLabel) WarmProve.tb_eq

end

/-! ## The state before the dispatch -/

theorem vtK_slot : (skipK.vt, vtableCall, skipK.tramp) ∈ proveImageAll.slots := by heavy_decide

theorem vtK_quiet : TwoState.Quiet skipK.vt := by
  unfold TwoState.Quiet
  decide +kernel

/-- The addresses of the state's objects. -/
abbrev WK : BitVec 64 := BitVec.ofNat 64 wK
abbrev RK : BitVec 64 := BitVec.ofNat 64 rK
abbrev GK : BitVec 64 := BitVec.ofNat 64 gK
abbrev QK : BitVec 64 := BitVec.ofNat 64 qK
abbrev PK : BitVec 64 := BitVec.ofNat 64 pK

theorem ws_size : modK.ws.size = 1600 := Array.size_replicate ..

theorem ws_zero (j : Nat) : modK.ws.getD j (fun _ ↦ 0) = fun _ ↦ 0 := by
  by_cases h : j < 1600 <;> simp [modK, Array.getD, h]

section
variable [End]

theorem weightsK : ∀ j < modK.ws.size, WordsAt dmK (WK + BitVec.ofNat 64 (24 * j)) 3 (modK.ws.getD j fun _ ↦ 0) := fun j hj k hk ↦ by
  rw [ws_size] at hj
  rw [ws_zero, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact zeroK (n := 38400) (by decide +kernel) (by omega)

theorem groupsK : ∀ n < modK.nGroups, WordsAt dmK (GK + BitVec.ofNat 64 (24 * n)) 3 (modK.gs n) := fun n hn k hk ↦ by
  have hn : n < 2 := hn
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact zeroK (n := 48) (by decide +kernel) (by omega)

theorem roundsAtK : WordsAt dmK RK (modK.W.rounds modK.step).length fun s ↦ BitVec.ofNat 64 ((modK.W.rounds modK.step).getD s 0) := by
  rw [roundsK]
  intro s hs
  obtain rfl : s = 0 := Nat.lt_one_iff.1 hs
  exact wordO (o := 0) (v := 24) (by decide +kernel)

theorem tlsK : Mapped dmK (addrOf workerIdTlsIndexLabel) 16 ∧ NoWrap (addrOf workerIdTlsIndexLabel) 16 ∧
    WordAt dmK (addrOf workerIdTlsIndexLabel + 8#64) 8 0 :=
  indexK idx_mem

omit [End] in
theorem cellW_at {q : BitVec 64} (h : InRange WarmProve.cellW 8 q) :
    (0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000098) ∨ (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428) :=
  thread_at (i := 0) (by decide) WarmProve.worker_mem (by rwa [cellW_eq] at h)

omit [End] in
theorem cellW_nw : NoWrap WarmProve.cellW 8 := by
  have h := cellW_at (q := WarmProve.cellW) (by unfold InRange; simp)
  unfold NoWrap
  omega

theorem shared_plain {q : BitVec 64} (h : ctxK.X.Shared linesR mK.dmem q) : plainK q :=
  have h := sharedK h
  ⟨h.2.2.2, h.2.1, fun hs ↦ h.1 (stkK_area hs)⟩

/-- The bytes that the job reads off the frame are the caller's, and nothing that the dispatch or the threads write. -/
theorem skipX_off {q : BitVec 64} (h : SkipX ctxK modK (WitFp QK witK) WK RK GK q) : plainK q ∧ q ≠ ctxK.X.it ∧
    ¬ PoolMem ctxK.X.p ctxK.X.wp ctxK.X.T mK.dmem q ∧ GotApart q 1 ∧
    ∀ i < ctxK.X.T, ¬ InScratch (scratchCell (ctxK.X.tbs i) ctxK.X.off) (linesR i) q := by
  rcases skipX_at h with h | h
  · have hit := TwoState.it_at threadsS
    refine ⟨job_plain h, ?_, not_pool (by unfold JobB at h; omega), WarmProve.got_byte factsS (by unfold JobB at h; omega), fun i hi hs ↦ ?_⟩
    · rintro rfl
      have h : JobB TwoState.itT := h
      unfold JobB at h
      omega
    · rcases hs with hs | hs
      · have := cell_at hi hs
        unfold JobB at h
        omega
      · exact Two.no_line (i := i) hs
  · have hc := cellW_at h
    refine ⟨thread_plain hc, ?_, not_pool (by omega), WarmProve.got_byte factsS (by omega), fun i hi hs ↦ ?_⟩
    · rintro rfl
      exact it_cell h
    · rcases hs with hs | hs
      · obtain ⟨-, -, -, -, -, hw, -⟩ := readyK.1.2.2.2.1 0 (by decide)
        exact (hw q (.inl (by rw [cellW_eq] at h; exact h))).2.2 i hi hs
      · exact Two.no_line (i := i) hs

/-- **The state before the dispatch of `skip_sums`**: `SkipStart`. -/
theorem skipStartK : SkipStart ctxK plainK modK (WitAt QK witK) (WitFp QK witK) WK RK QK GK 9 TwoState.sT linesR mK where
  head := headInvD rfl rfl frK (fun _ ↦ stkK_area) vtK_quiet vtK_slot dataK dmK_eq
  rsp := rfl
  df := rfl
  xOff p hp := ⟨hp.2.2, hp.1, hp.2.1⟩
  shX p hp := shared_plain hp
  cellX i hi p hp := thread_plain (cell_at hi hp)
  wordX i hi p hp := thread_plain (by
    rcases hp with hp | ⟨-, l, hl, hp⟩
    · exact thread_at hi WarmProve.worker_mem hp
    · exact thread_at hi (WarmProve.start_mem hl) hp)
  cellOff i hi p hp := ⟨by
    rintro rfl
    exact TwoState.it_scratch threadsS ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, hp⟩,
    not_pool (by have := cell_at hi hp; omega)⟩
  idOff := by
    rintro p ⟨i, -, hi, h⟩
    refine ⟨?_, not_pool (by have := thread_at hi WarmProve.worker_mem h; omega)⟩
    rintro rfl
    exact usedK (.inr (.inl ⟨i, hi, .inr h⟩))
  vtX i hi := by
    have h := TwoState.win_low factsS (TwoState.win_of factsS vtK_quiet.1 (o := vtableCall) (n := 8) (by decide) (ProverAsm.Runtime.inRange_add hi))
    exact job_plain (.inl h)
  itW := by
    show WordAt dmK (BitVec.ofNat 64 bK + BitVec.ofNat 64 40) 8 _
    rw [← BitVec.ofNat_add]
    exact itK
  pre :=
    { qW := wordO (A := bK) (v := qK) (by decide +kernel)
      qX := ⟨fun p h ↦ job_plain (nat_job (by decide) (by decide) h), by unfold NoWrap; decide⟩
      lgW := by
        have h := wordO (A := qK) (o := 64) (v := 9) (by decide +kernel)
        refine ⟨wordAt_of_digits (by decide) fun i hi ↦ ?_, by decide⟩
        exact h.byte (show i < 8 by omega)
      wrW := wordO (A := qK) (v := 1) (by decide +kernel)
      nrW := wordO (A := bK) (v := 1) (by decide +kernel)
      wW := wordO (A := bK) (v := wK) (by decide +kernel)
      r13 := by rw [ws_size]; rfl
      r14 := rfl
      topo := ⟨readyK.1.1, by decide⟩
      topoX := ⟨fun p h ↦ shared_plain (.inr (.inl (.inl h))), topo_nw⟩
      few := by decide
      capW := wordO (A := bK) (v := 2 ^ 63 - 128) (by decide +kernel) }
  roundsW := wordO (A := bK) (v := rK) (by decide +kernel)
  groupsW := ⟨wordO (A := bK) (v := gK) (by decide +kernel), wordO (A := bK) (v := 2) (by decide +kernel)⟩
  jobX p hp := skipX_off hp
  tls := tlsK.2.2
  weights := weightsK
  rounds := roundsAtK
  groups := groupsK
  wit := witAtK
  consts := constsK
  noWrap := ⟨tlsK.2.1, by rw [ws_size]; unfold NoWrap; decide, by rw [roundsK]; unfold NoWrap; decide, by unfold NoWrap; decide, cellW_nw⟩
  threads := rfl
  nBlocks := by decide
  tasks := by decide
  enough := by rw [ws_size]
  writtenLe := by decide
  rowsIn := by decide

/-! ## The job's invariant -/

/-- The slots' two capacity words say that they are empty. -/
theorem emptyK : SlotsEmpty (skipE ctxK PK WK RK QK GK) modK dmK := by
  intro i hi hf
  have hi : i < 2 := hi
  refine hf ?_
  have h : WordAt dmK (slotAddr (skipE ctxK PK WK RK QK GK) i + 8#64) 8 (2 ^ 64 - 1) := by
    have e : slotAddr (skipE ctxK PK WK RK QK GK) i + 8#64 = BitVec.ofNat 64 pK + BitVec.ofNat 64 (128 * i + 8) := by
      show BitVec.ofNat 64 pK + BitVec.ofNat 64 (128 * i) + BitVec.ofNat 64 8 = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e]
    exact wordO (by interval_cases i <;> decide +kernel)
  unfold wordAt
  rw [h.2]
  rfl

omit [End] in
/-- A byte of the slots is none that the job reads. -/
theorem slots_offK {q : BitVec 64} (h : InRange PK 256 q) : ¬ SkipRd (skipE ctxK PK WK RK QK GK) modK (WitFp QK witK) (fun _ ↦ False) q := fun hr ↦ by
  have hq := rgN (A := 0x22014000) h (by decide)
  rcases skipRd_cases hr with ⟨j, -, h2, rfl⟩ | h
  · rw [base_nat (by omega)] at hq
    omega
  · rcases h with h | h | h | h | h | h | h
    · have := image_at (l := workerIdTlsIndexLabel) (TwoState.tls_label idx_mem) (n := 16) (by decide)
      have := (Sym.inRange_iff (by omega)).1 h
      omega
    · have := cellW_at h
      omega
    · rw [ws_size] at h
      have := rgN (A := 0x22000000) h (by decide)
      omega
    · rw [roundsK] at h
      have := rgN (A := 0x22010000) h (by decide)
      simp only [List.length_singleton] at this
      omega
    · have := rgN (A := 0x22011000) (n := 48) h (by decide)
      omega
    · rcases h with ⟨n, hn, h⟩ | ⟨t, ht, h⟩
      · have := image_at (l := lcpi n) (TwoState.table_label (lcpi_mem n hn)) (n := (lcpiBytes n).length) (by have := lcpi_len n hn; omega)
        have := (Sym.inRange_iff (by omega)).1 h
        omega
      · have := image_at (l := skipJt t) (TwoState.jump_label (jump_mem t ht)) (n := 16) (by decide)
        have := (Sym.inRange_iff (by omega)).1 h
        omega
    · rcases h with h | h | ⟨e, he, h⟩
      · have := rgN (A := 0x22012000) h (by decide)
        omega
      · have := rgN (A := 0x22013000) (n := 40) h (by decide)
        omega
      · obtain rfl := List.mem_singleton.1 he
        have := rgN (A := 0x23000000) (n := 2560000) h (by decide)
        omega

/-- **The invariant of `skip_sums`' job** in the same memory, with the slots at `PK`. -/
theorem skipInvK : SkipInv (skipE ctxK PK WK RK QK GK) modK (WitAt QK witK) (WitFp QK witK) (fun _ ↦ False) dmK := by
  have fw : ∀ {o v : Nat}, (bK + o, v) ∈ wordsK → WordAt dmK (ctxK.base + BitVec.ofNat 64 o) 8 v := wordO
  have nw : ∀ {o n : Nat}, o + n < 74480 → NoWrap (ctxK.base + BitVec.ofNat 64 o) n := fun {o n} h ↦ by
    unfold NoWrap
    rw [base_nat (by omega)]
    omega
  refine
    { env := fun j hj ↦ ?_
      view := fun j hj ↦ ?_
      run := ⟨fw (o := 3024) (by decide +kernel), ?_⟩
      initS := fun j hj ↦ ?_
      fold := fun j hj ↦ ?_
      written := fw (o := 1800) (by decide +kernel)
      nb := fw (o := 1024) (v := 1) (by decide +kernel)
      layer := fun j hj ↦ ?_
      groupsV := fun j hj ↦ ?_
      tls := ⟨tlsK.1, tlsK.2.2⟩
      weights := weightsK
      rounds := roundsAtK
      groups := groupsK
      wit := witAtK
      consts := constsK
      enough := by rw [ws_size]
      writtenLe := by decide
      rowsIn := by decide
      mapped := fun q hq ↦ ?_
      noWrap := ⟨nw (by decide), nw (by decide), nw (by decide), nw (by decide), nw (by decide), nw (by decide), nw (by decide), nw (by decide),
        nw (by decide), tlsK.2.1, skipStartK.noWrap.2.1, skipStartK.noWrap.2.2.1, skipStartK.noWrap.2.2.2.1,
        by show NoWrap PK (128 * 2); unfold NoWrap; decide, cellW_nw⟩
      slotsMapped := mappedK (by decide)
      slotsApart := fun q hq ↦ slots_offK hq
      slotsWf := fun i hi hf ↦ (emptyK i hi hf).elim
      slotsApartEach := fun i hi _ _ _ hf ↦ (emptyK i hi hf).elim }
  · show WordAt dmK (BitVec.ofNat 64 bK + BitVec.ofNat 64 1152 + BitVec.ofNat 64 (8 * j)) 8 _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    interval_cases j
    · exact wordO (v := bK + 11472) (by decide +kernel)
    · exact wordO (v := bK + 3024) (by decide +kernel)
  · show WordAt dmK (BitVec.ofNat 64 bK + BitVec.ofNat 64 11472 + BitVec.ofNat 64 (8 * j)) 8 _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    interval_cases j
    · exact wordO (v := pK) (by decide +kernel)
    · exact wordO (v := 1) (by decide +kernel)
    · exact wordO (v := 2) (by decide +kernel)
  · show WordAt dmK (BitVec.ofNat 64 bK + BitVec.ofNat 64 3024 + BitVec.ofNat 64 16) 8 (bK + 49872)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact wordO (by decide +kernel)
  · show WordAt dmK (BitVec.ofNat 64 bK + BitVec.ofNat 64 1264 + BitVec.ofNat 64 (8 * j)) 8 _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ws_size]
    interval_cases j
    · exact wordO (v := wK) (by decide +kernel)
    · exact wordO (v := 1600) (by decide +kernel)
  · show WordAt dmK (BitVec.ofNat 64 bK + BitVec.ofNat 64 49872 + BitVec.ofNat 64 (8 * j)) 8 _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    interval_cases j
    · exact wordO (v := bK + 1800) (by decide +kernel)
    · exact wordO (v := bK + 1024) (by decide +kernel)
    · exact wordO (v := bK + 1104) (by decide +kernel)
    · exact wordO (v := bK + 2448) (by decide +kernel)
  · show WordAt dmK (BitVec.ofNat 64 bK + BitVec.ofNat 64 1104 + BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * j)) 8 _
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, roundsK]
    interval_cases j
    · exact wordO (v := rK) (by decide +kernel)
    · exact wordO (v := 1) (by decide +kernel)
    · exact wordO (v := qK) (by decide +kernel)
  · show WordAt dmK (BitVec.ofNat 64 bK + BitVec.ofNat 64 2448 + BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * j)) 8 _
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    interval_cases j
    · exact wordO (v := gK) (by decide +kernel)
    · exact wordO (v := 2) (by decide +kernel)
  · rcases skipRd_cases hq with ⟨j, -, h2, rfl⟩ | h
    · refine someK ?_
      rw [base_nat (by omega)]
      omega
    · exact (skipX_off h).1.1

end

/-- **The premises of `skip_sums`' dispatch hold together on `hostS`**: the code of `prove_layer`, of the claim closure and of `Witness::layer` is
placed; one memory has the state before the dispatch (`SkipStart`) and the job's invariant with empty slots (`SkipInv`); the witness has the tasks'
blocks; and there is a task. -/
theorem skipStart_joint : ∃ (k k1 kl : Nat) (c : DispCtx) (M : SkipModel) (V : WitV) (W R q G p : BitVec 64) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (m : MachineData),
    Placed ProverProveLayer.code k ∧ Placed SkipClmulSkipBlockClosure1.code k1 ∧ Placed WitnessLayer.code kl ∧ 0 < M.tasks ∧ M.blocks = blocksOf V ∧
      (∀ s < (M.W.rounds M.step).length, ∀ g < M.W.written, HasBlock V ((M.W.rounds M.step).getD s 0) g) ∧
      SkipStart c (Plain c σ m) M (WitAt q V) (WitFp q V) W R q G 9 σ lines m ∧
      SkipInv (skipE c p W R q G) M (WitAt q V) (WitFp q V) (fun _ ↦ False) m.dmem ∧ SlotsEmpty (skipE c p W R q G) M m.dmem := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := placedS (f := Place.KeccakGkr3.fProverProveLayer) (Place.Lists.in_KeccakGkr3 (List.mem_of_getElem?
    (show Place.KeccakGkr3.fns[0]? = some Place.KeccakGkr3.fProverProveLayer from rfl))) (by decide +kernel)
  obtain ⟨k1, hk1⟩ := placedS (f := Place.KeccakGkr4.fSkipClmulSkipBlockClosure1) (Place.Lists.in_KeccakGkr4 (List.mem_of_getElem?
    (show Place.KeccakGkr4.fns[11]? = some Place.KeccakGkr4.fSkipClmulSkipBlockClosure1 from rfl))) (by decide +kernel)
  obtain ⟨kl, hkl⟩ := placedS (f := Place.KeccakGkr4.fWitnessLayer) (Place.Lists.in_KeccakGkr4 (List.mem_of_getElem?
    (show Place.KeccakGkr4.fns[22]? = some Place.KeccakGkr4.fWitnessLayer from rfl))) (by decide +kernel)
  exact ⟨k, k1, kl, ctxK, modK, witK, WK, RK, QK, GK, PK, TwoState.sT, linesR, mK, hk, hk1, hkl, by decide, rfl, has_K, skipStartK, skipInvK, emptyK⟩

#guard_axioms skipStart_joint

end ProverX64V3Clmul.Runtime.Witness.Joint
