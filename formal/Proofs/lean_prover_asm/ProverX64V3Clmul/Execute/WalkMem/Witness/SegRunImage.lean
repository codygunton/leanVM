module

public import ProverX64V3Clmul.Execute.ExecOnce.Image
public import ProverX64V3Clmul.Execute.WalkMem.Witness.Worker
public import ProverX64V3Clmul.Execute.WalkMem.Witness.HostFixJt

/-!
# `segments::run`'s read-only data are satisfiable

`segRunImage_w`: the witness's memory (`wmem`) on the witness host holds what
`ExecOnce.SegRunImage` asks of the linked image: `walk::<Mem>`'s and the hints' data (as
`walkMemPre_sat` has them), `segments::run`'s pools (`runRoData`), the segment worker's job
vtable, hashbrown's empty `RawTable`, the constants of `Prediction::args` and `Prediction::own`,
`walk::<Segment>`'s jump tables (`jt_w`, sections `22` and `23`), and `finish`'s vtables' `call`
words and jump table (`srSecs`, at `srAddr`). So the image part of `SegRunPre.of_image`'s
hypotheses is not vacuous.
-/

@[expose] public section

namespace ProverX64V3Clmul.Execute.WalkMem.Witness

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverX64V3Clmul.Hints ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.ExecOnce (SegRunImage SegRunRoAt SegWorkerVtAt EmptyRawTableAt
  FinishRoAt)

/-! ## `srSecs`' bytes and words -/

/-- `srSecs`' object `k`'s byte `i`, in section `9`'s slot (`srByte`). -/
theorem byteAt_sr {k i : Nat} (hk : k < 14) (hi : i < 0x40) :
    byteAt (srAddr k + i) = srByte k i := by
  rw [show srAddr k + i = roAddr 9 + (0x400 + 0x40 * k + i) by simp only [srAddr]; omega,
    byteAt_ro (by decide) (by omega), roByte_9, pvByte, ite_eq_left (by omega),
    ite_eq_left (by omega), show (0x400 + 0x40 * k + i - 0x400) / 0x40 = k by omega,
    show (0x400 + 0x40 * k + i - 0x400) % 0x40 = i by omega]

/-- `srSecs`' object `k`'s address. -/
theorem toNat_sr0 {k : Nat} (hk : k < 14) : (BitVec.ofNat 64 (srAddr k)).toNat = srAddr k :=
  toNat_A (by simp only [srAddr, roAddr, roBase]; omega)

/-- Byte `o` of `srSecs`' object `k`, by address. -/
theorem toNat_sr {k o : Nat} (hk : k < 14) (ho : o < 0x40) :
    (BitVec.ofNat 64 (srAddr k) + BitVec.ofNat 64 o).toNat = srAddr k + o := by
  rw [toNat_add_ofNat _ _ (by rw [toNat_sr0 hk]; simp only [srAddr, roAddr, roBase]; omega),
    toNat_sr0 hk]

/-- A word of `srSecs`' object `k` at offset `o`, from `srByte`. -/
theorem srWord {a : BitVec 64} {k o n v : Nat} (ha : a.toNat = srAddr k + o) (hk : k < 14)
    (hon : o + n ≤ 0x40) (hv : v < 256 ^ n) (h : ∀ i < n, srByte k (o + i) = wb v i) :
    WordAt wmem a n v :=
  wordAt_wmem (by rw [ha]; simp only [srAddr, roAddr, roBase]; omega) hv fun i hi ↦ by
    rw [ha, Nat.add_assoc, byteAt_sr hk (by omega), h i hi]

/-! ## The objects -/

/-- **The segment worker's job vtable.** -/
theorem segWorkerVtAt_w : SegWorkerVtAt wmem := by
  unfold SegWorkerVtAt
  rw [addr_segWorkerVt]
  have w : ∀ {o v : Nat}, o + 8 ≤ 0x40 → v < 256 ^ 8 → (∀ i < 8, srByte 0 (o + i) = wb v i) →
      WordAt wmem (BitVec.ofNat 64 (srAddr 0) + BitVec.ofNat 64 o) 8 v := fun {o v} hon hv h ↦
    srWord (toNat_sr (k := 0) (o := o) (by decide) (by omega)) (by decide) hon hv h
  refine ⟨srWord (k := 0) (o := 0) (toNat_sr0 (k := 0) (by decide)) (by decide) (by decide)
      (by decide) fun i hi ↦ ?_,
    w (o := 8) (by decide) (by decide) fun i hi ↦ ?_,
    w (o := 16) (by decide) (by decide) fun i hi ↦ ?_,
    w (o := 24) (by decide) (lt256 _) fun i hi ↦ ?_,
    w (o := 32) (by decide) (lt256 _) fun i hi ↦ ?_,
    w (o := vtableCall) (by decide) (lt256 _) fun i hi ↦ ?_⟩
  · rw [srByte, ite_eq_left (by omega), ite_eq_left (by omega)]; simp [wb]
  · rw [srByte, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show (8 + i) % 8 = i by omega]
  · rw [srByte, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show (16 + i) % 8 = i by omega]
  · rw [srByte, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · rw [srByte, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega), show (32 + i) % 8 = i by omega]
  · show srByte 0 (40 + i) = _
    rw [srByte, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega), show (40 + i) % 8 = i by omega]

/-- **hashbrown's empty `RawTable`.** -/
theorem emptyRawTableAt_w : EmptyRawTableAt wmem := by
  obtain ⟨h0, h8, h16, h24⟩ := empty_w' (hi := 0)
  refine ⟨h0, fun i hi ↦ ?_⟩
  match i, hi with
  | 0, _ => exact h8
  | 1, _ => exact h16
  | 2, _ => exact h24

/-- A `call` word of `finish`'s jobs' vtables (`srSecs`' objects `1` and `2`). -/
theorem finishCall_w {k : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) {v : Nat} (hv : v < 256 ^ 8)
    (h : ∀ i < 8, srByte k (40 + i) = wb v i) :
    WordAt wmem (BitVec.ofNat 64 (srAddr k) + BitVec.ofNat 64 vtableCall) 8 v :=
  srWord (o := 40) (toNat_sr (k := k) (o := 40) (by omega) (by decide)) (by omega) (by decide) hv h

/-- **`finish`'s read-only objects**: its jobs' vtables' `call` words, its fixups' jump table. -/
theorem finishRoAt_w : FinishRoAt wmem := by
  unfold FinishRoAt
  rw [show (Kraken.label! fixVt).toBitVec = BitVec.ofNat 64 (srAddr 1) from addr_fixVt,
    show (Kraken.label! cntVt).toBitVec = BitVec.ofNat 64 (srAddr 2) from addr_cntVt]
  have e3 : (BitVec.ofNat 64 (srAddr 3)).toNat = srAddr 3 := toNat_sr0 (by decide)
  refine ⟨finishCall_w (k := 1) (by decide) (by decide) (lt256 _) fun i hi ↦ ?_,
    by unfold NoWrap; rw [toNat_sr0 (k := 1) (by decide)]; decide,
    finishCall_w (k := 2) (by decide) (by decide) (lt256 _) fun i hi ↦ ?_,
    by unfold NoWrap; rw [toNat_sr0 (k := 2) (by decide)]; decide,
    fun i hi ↦ ⟨(fixJtVal i).toNat, ?_, ?_⟩, fun q hq ↦ ?_⟩
  · rw [srByte, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left]
  · rw [srByte, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · rw [addr_fixupsJT]
    refine srWord (k := 3) (o := 4 * i) (toNat_sr (k := 3) (o := 4 * i) (by decide) (by omega))
      (by decide) (by omega) (fixJtVal i).isLt fun j hj ↦ ?_
    rw [srByte, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), ite_eq_left (by omega), show (4 * i + j) / 4 = i by omega,
      show (4 * i + j) % 4 = j by omega]
  · rw [addr_fixupsJT, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact fixJt_val i hi
  · rw [addr_fixupsJT] at hq
    have hnw : (BitVec.ofNat 64 (srAddr 3)).toNat + 24 ≤ 2 ^ 64 := by rw [e3]; decide
    rw [inRange_iff hnw, e3] at hq
    simp only [srAddr, roAddr, roBase] at hq
    omega

/-- A vtable of `RowSet::append`'s (`srSecs`' objects `7` to `12`, `appendVts`' `k - 7`): its
`call` word its table's trampoline, not wrapping. -/
theorem appVt_w {k : Nat} (hk1 : 7 ≤ k) (hk2 : k < 13) {l : Label} {rk : ProverAsm.Runtime.RowKind}
    (ha : (Kraken.label! l).toBitVec = BitVec.ofNat 64 (srAddr k))
    (hrk : (appendVts.getD (k - 7) ("", .drow)).2 = rk) :
    WordAt wmem ((Kraken.label! l).toBitVec + BitVec.ofNat 64 vtableCall) 8
        (Kraken.label! rk.trampoline).toBitVec.toNat ∧
      NoWrap (Kraken.label! l).toBitVec (vtableCall + 8) := by
  rw [ha]
  refine ⟨srWord (o := 40) (toNat_sr (k := k) (o := 40) (by omega) (by decide)) (by omega)
    (by decide) (lt256 _) fun i hi ↦ ?_, ?_⟩
  · rw [srByte, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hk2, ite_eq_left (by omega),
      Nat.add_sub_cancel_left, hrk]
  · unfold NoWrap
    rw [toNat_sr0 (by omega)]
    have h : srAddr k + (vtableCall + 8) ≤ 0x700000 := by
      simp only [srAddr, roAddr, roBase, vtableCall]; omega
    exact Nat.le_trans h (by decide)

/-- **`RowSet::append`'s read-only objects at `finish`'s call**: its vtables' `call` words,
`IN_TASK`'s TLS descriptor (zeros, its offset word `0`). -/
theorem appendRoAt_w : ExecOnce.AppendRoAt wmem := by
  unfold ExecOnce.AppendRoAt
  refine ⟨fun v hv ↦ ?_, ?_, ?_⟩
  · simp only [appendVts, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact appVt_w (k := 7) (by decide) (by decide) addr_appVt0 rfl
    · exact appVt_w (k := 8) (by decide) (by decide) addr_appVt1 rfl
    · exact appVt_w (k := 9) (by decide) (by decide) addr_appVt2 rfl
    · exact appVt_w (k := 10) (by decide) (by decide) addr_appVt3 rfl
    · exact appVt_w (k := 11) (by decide) (by decide) addr_appVt4 rfl
    · exact appVt_w (k := 12) (by decide) (by decide) addr_appVt5 rfl
  · unfold NoWrap
    rw [addr_inTaskTlsld, toNat_sr0 (by decide)]
    have h : srAddr 13 + 16 ≤ 0x700000 := by decide
    exact Nat.le_trans h (by decide)
  · rw [addr_inTaskTlsld]
    refine srWord (k := 13) (o := 8) (toNat_sr (k := 13) (o := 8) (by decide) (by decide))
      (by decide) (by decide) (by decide) fun i hi ↦ ?_
    rw [srByte, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    simp [wb]

/-- **`segments::run`'s other read-only objects.** -/
theorem segRunRoAt_w : SegRunRoAt wmem :=
  ⟨segWorkerVtAt_w, emptyRawTableAt_w,
    fun q hq ↦ ⟨consts_w (hi := 0) q (List.mem_append_left _ hq), aligned_w q hq⟩,
    consts_w (hi := 0) (SegRun.ownLowLabel, [0, 0, 1, 0])
      (List.mem_append_right _ List.mem_cons_self), finishRoAt_w, appendRoAt_w,
    (jt_w (S := 0) (by unfold SegRun.workerFrame; decide) (hi := 0) (by decide)).1⟩

/-- A pool of `runRoData`, `srSecs`' object `k`: its bytes, aligned (`TableDataAt`). -/
theorem tableDataAt_sr {k : Nat} (h1 : 4 ≤ k) (h2 : k < 7) {t : Label × List UInt8}
    (ht : ExecOnce.runRoData.getD (k - 4) ("", []) = t)
    (ha : addrOf t.1 = BitVec.ofNat 64 (srAddr k)) (hl : t.2.length = 16)
    (hal : (BitVec.ofNat 64 (srAddr k)).toNat % ProverAsm.Statement.tableAlign t.1 = 0) :
    ProverAsm.Statement.TableDataAt wmem t := by
  show BytesAt wmem (addrOf t.1) t.2 ∧ (addrOf t.1).toNat % ProverAsm.Statement.tableAlign t.1 = 0
  rw [ha]
  refine ⟨bytesAt_wmem (by rw [toNat_sr0 (by omega)]; simp only [srAddr, roAddr, roBase]; omega)
    fun i hi ↦ ?_, hal⟩
  rw [toNat_sr0 (by omega), byteAt_sr (by omega) (by omega), srByte, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2, ht,
    getD_of_lt _ hi]

/-- **`segments::run`'s constant pools.** -/
theorem runRo_w : ∀ t ∈ ExecOnce.runRoData, ProverAsm.Statement.TableDataAt wmem t := by
  intro t ht
  simp only [ExecOnce.runRoData, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact tableDataAt_sr (k := 4) (by decide) (by decide) rfl addr_run0 rfl (by decide +kernel)
  · exact tableDataAt_sr (k := 5) (by decide) (by decide) rfl addr_run1 rfl (by decide +kernel)
  · exact tableDataAt_sr (k := 6) (by decide) (by decide) rfl addr_run2 rfl (by decide +kernel)

/-! ## The image -/

/-- **`SegRunImage` is satisfiable**: the witness's memory holds every read-only datum
`segments::run`'s precondition takes from the linked image. -/
theorem segRunImage_w : SegRunImage wmem where
  jt _ hpl := jtAt hpl
  wconsts := ProverX64V3Clmul.Execute.WalkMem.Witness.walkConsts
  lookups l hl :=
    ⟨((hintsConsts (S := 0) (by decide)).1 l hl).1, ((hintsConsts (S := 0) (by decide)).1 l hl).2.1⟩
  frob := frobAt
  vtable := vtableAt
  constsOffTable := constsOffTable_w
  errBytes := (errConstsAt (S := 0) (by decide)).1
  runRo := runRo_w
  segRo := segRunRoAt_w
  groupPool := groupPool_w
  segPools :=
    have h := pools_w (S := 0) (by decide) (hi := 0) (by decide)
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, (segConsts_w (S := 0) (by decide) (hi := 0) (by decide)).1⟩

end ProverX64V3Clmul.Execute.WalkMem.Witness

end
