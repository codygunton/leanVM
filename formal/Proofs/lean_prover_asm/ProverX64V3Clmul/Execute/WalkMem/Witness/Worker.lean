module

public import ProverX64V3Clmul.Execute.WalkMem.Witness.HostSegJt
public import ProverX64V3Clmul.Execute.WalkMem.Witness.Pre
public import ProverAsm.Runtime.DispatchRt
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Walk

/-!
# The segment worker's precondition is satisfiable

`workerPre_sat`: on the witness host (`whost`), with the witness's runtime (`LibcWitness.wrt`) and
the worker's kit (`wwKit`, `SegWalk.Kit.workerKit` of the plan's and the g-power table's bytes),
`WorkerPre` holds of the machine `wwm hi` running the segments `0..hi`, `hi ≤ 1`, of a dispatch
with bounds `[2, 3]` and the prediction `wPred` (frame `LOW`, stride `1`, no heap step, no
cursor, no argument), from the run `wS` (`walk::<Mem>`'s witness's `Mem` with two pages of unwritten cells, and
its `Run`), for every stack budget `S` the witness's stack holds. Two instances:

- `workerPre_empty`: the empty range `0..0`;
- `workerPre_one`: the one segment `0..1`, which owns the one cell `LOW` (`seg0_own`) in its
  second page and writes it and its slot.

Both also give `WorkerRoom` (`workerRoom`: every cell starts unwritten, count `0`), so
`WorkerSpec`'s precondition, and `WalkKit`'s laws for `workerKit`, are not vacuous.

The worker's objects are in the objects' zone from `dBase + 0x800` (`workerWords`): the
environment, the bounds, the prediction, the page pointers, `par_lo`, the streams' and the
counts' `Vec`s, the slots from `wkBaseA`; its two pages are the zeros at `wkPageA`. What the
worker writes (`WorkerW`), reads (`WorkerR`) and the shared reads (`wwReads`) are located by
address (`workerW_loc`, `workerR_loc`, `wwReads_loc`), so each apartness is arithmetic.
-/

@[expose] public section

namespace ProverX64V3Clmul.Execute.WalkMem.Witness

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegRun
open ProverAsm.Model.Execute (Mem Run Cell WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg Segment inRange parLo segInit)

/-! ## The worker's objects -/

/-- The g-power table's address: the `Mem`'s at `memA + 48`. -/
abbrev wGa : BitVec 64 := A memA + 48#64

/-- **The shared reads**: the plan's bytes, the g-power table's regions, the stream's entries
(the entry's `Vec<F192>` header and its value, the 48 bytes from `wkEsA`). -/
def wwReads (p : BitVec 64) : Prop :=
  wReads p ∨ InRegions (SegWalk.Loop.gpowRegions wGa wGh wGPow) p ∨ InRange (A wkEsA) 0x30 p

/-- **The worker's kit**: `workerKit` of the shared reads, nothing asked of the entries beyond
their `Vec<F192>`s. -/
noncomputable def wwKit : WalkKit GPow := SegWalk.Kit.workerKit wwReads fun _ _ _ ↦ True

/-- The one stream: one entry, the single value `0`; cursor `0`. -/
def wSt : ProverAsm.Model.Execute.Stream := ⟨some #[[0]], 0⟩

/-- The run at the first segment's start: `walk::<Mem>`'s witness's `Mem` with two pages, every
cell unwritten; its `Run` with the one stream `wSt`; no Keccak step. -/
def wS : WalkState GPow :=
  ({ wMem with cells := fun _ ↦ Cell.unwritten, pages := 2 }, { wRun with streams := #[wSt] }, #[])

theorem wS_streams_size : wS.2.1.streams.size = 1 := rfl

/-- The prediction: pc `0`, stream `0`, iteration 2's frame `LOW`, `next_free` `0`, no cursor;
stride `1`, no heap step, no argument. -/
def wPred : Prediction Arg := ⟨0, 0, ⟨0x10000, 0, []⟩, 1, 0, [], []⟩

/-- The bounds: one segment, iterations `2..3`. -/
def wBs : List Nat := [2, 3]

/-- The environment's addresses. -/
def wkE : WorkerEnv :=
  ⟨A wkEnvA, A wkMcA, A wkOpA, A wkBaseA, A wkDcA, A wkBpA, A wkPrA, A wkPvA, A wkPloA, wGa,
    A wkSvA, A wkCvA, A planA⟩

/-- An empty `Vec`'s header: capacity `0`, dangling pointer `8`. -/
def wHd : VecHdr := ⟨0, 8⟩

/-- The page pointers' header: two pointers at `wkHpA`. -/
def wHp : VecHdr := ⟨2, A wkHpA⟩

/-- The streams' header: one stream at `wkStA`. -/
def wHs : VecHdr := ⟨1, A wkStA⟩

/-- The stream's entries' slice: one entry at `wkEsA`. -/
def wEs (_ : Nat) : BitVec 64 × Nat := (A wkEsA, 1)

/-- The bytecode counts' header: one count, dangling pointer `4`. -/
def wHcv : VecHdr := ⟨1, 4⟩

/-- The pages: `wkPageA` and the next `2 MiB`. -/
def wPg (i : Nat) : BitVec 64 := A (wkPageA + 0x200000 * i)

/-- **The worker's machine**: RSP `wm`'s, RDI the environment, the segments `0..hi` (RSI, RDX);
memory `wmem`. -/
def wwm (hi : Nat) : MachineData where
  regs :=
    { rsp := 0x80000008
      rdi := 0x30000800
      rsi := 0
      rdx := UInt64.ofNat hi }
  dmem := wmem

theorem wwm_rsp (hi : Nat) : rspOf (wwm hi) = A rspA := rfl
theorem wwm_dmem (hi : Nat) : (wwm hi).dmem = wmem := rfl
theorem wwm_lo (hi : Nat) : (reg (wwm hi) .rsi).toNat = 0 := rfl
theorem wwm_rdx (hi : Nat) : reg (wwm hi) .rdx = BitVec.ofNat 64 hi := rfl
theorem wwm_hi {hi : Nat} (h : hi ≤ 1) : (reg (wwm hi) .rdx).toNat = hi := by
  rw [wwm_rdx, BitVec.toNat_ofNat]
  omega

/-- The addresses' values, unfolded, for `omega`. -/
macro "waddr" : tactic => `(tactic| ((try simp only [A, dBase, memA, planA, progA, atA, opsA,
  wkEnvA, wkMcA, wkOpA, wkDcA, wkBpA, wkPrA, wkPvA, wkHpA, wkPloA, wkSvA, wkCvA, wkBaseA, wkPageA,
  wkStA, wkEsA, wkEvA, wEs, wGa, wPg, wkE, wHp, wHs, wS_streams_size, wBs, predBytes, List.length_cons, List.length_nil, roAddr, roBase, blkAddr, heapTop, rspA, cellBytes, pageCells, outBytes,
  workerFrame, tableBytes, gpowBytes, BitVec.toNat_add, BitVec.toNat_ofNat] at *) <;> omega))

/-! ## The model's facts -/

theorem seg0_own {k : Nat} :
    segOwn (seg0 wS wPred wBs 0) k = true ↔ k = ProverAsm.Model.Segments.low := by
  simp [segOwn, seg0, segInit, wBs, wPred, Prediction.start, inRange, ProverAsm.Model.Segments.low]
  omega

theorem wPred_owns {k : Nat} : wPred.Owns 2 3 k ↔ k = ProverAsm.Model.Segments.low := by
  simp only [Prediction.Owns, wPred, Prediction.start, ProverAsm.Model.Segments.low]
  omega

theorem parLo_w : parLo wPred wBs = 0x10000 := by decide

/-! ## Words -/

/-- The page bytes are zeros. -/
theorem byteAt_page {i : Nat} (h1 : wkPageA ≤ i) (h2 : i < dBase) : byteAt i = 0 := by
  have c3 : ¬ i < roBase := by simp only [wkPageA, roBase] at *; omega
  have c4 : ¬ i < roAddr 37 := by simp only [wkPageA, roAddr, roBase] at *; omega
  unfold byteAt
  rw [ite_eq_right (by simp only [wkPageA] at *; omega), ite_eq_right (by simp only [wkPageA] at *; omega),
    ite_eq_right c3, ite_eq_right c4, ite_eq_right (by simp only [wkPageA] at *; omega),
    ite_eq_right (by simp only [wkPageA] at *; omega), ite_eq_left h2]

theorem pageZero {a : BitVec 64} {n : Nat} (h1 : wkPageA ≤ a.toNat) (h2 : a.toNat + n ≤ dBase) :
    WordAt wmem a n 0 :=
  wordAt_wmem (by simp only [dBase] at h2; omega) (Nat.pow_pos (by decide)) fun i hi ↦ by
    rw [byteAt_page (by omega) (by omega)]
    simp [wb]

/-- Cell `k` of the two pages is at `wkPageA + 32 k`. -/
theorem cellAddr_toNat {k : Nat} (hk : k < pageCells * 2) :
    (cellAddr wPg k).toNat = wkPageA + 32 * k := by
  unfold cellAddr
  waddr

/-- **Every cell of the pages is unwritten.** -/
theorem cellAt_page {k : Nat} (hk : k < pageCells * 2) : CellAt wmem (cellAddr wPg k) Cell.unwritten := by
  have e := cellAddr_toNat hk
  have hk' : k < 131072 := hk
  have z : ∀ o n, o + n ≤ 32 → WordAt wmem (cellAddr wPg k + BitVec.ofNat 64 o) n 0 := fun o n h ↦
    pageZero (by rw [toNat_add_ofNat _ _ (by simp only [wkPageA] at e; omega), e]; omega)
      (by rw [toNat_add_ofNat _ _ (by simp only [wkPageA] at e; omega), e]; simp only [wkPageA, dBase]; omega)
  have z0 : WordAt wmem (cellAddr wPg k) 8 0 :=
    pageZero (by rw [e]; omega) (by rw [e]; simp only [wkPageA, dBase]; omega)
  exact ⟨z0, z 8 8 (by omega), z 16 8 (by omega), z 24 4 (by omega), z 28 1 (by omega)⟩

/-- A word of the worker's objects. -/
theorem wWord {a : BitVec 64} {o n v : Nat} (ha : a.toNat = dBase + o) (hon : o + n ≤ 0x1000)
    (hv : v < 256 ^ n) (h : ∀ i < n, dataByte (o + i) = wb v i) : WordAt ((wwm 0).dmem) a n v :=
  dataWord ha hon hv h

theorem envAt (hi : Nat) : WorkerEnvAt (wwm hi).dmem wkE wBs.length := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact dataWord (o := 0x800) (by waddr) (by omega) (lt256 _) (by decide)
  · exact dataWord (o := 0x810) (by waddr) (by omega) (lt256 _) (by decide)
  · exact dataWord (o := 0x820) (by waddr) (by omega) (lt256 _) (by decide)
  · exact dataWord (o := 0x818) (by waddr) (by omega) (lt256 _) (by decide)
  · exact dataWord (o := 0x830) (by waddr) (by omega) (lt256 _) (by decide)
  · exact dataWord (o := 0x838) (by waddr) (by omega) (by decide) (by decide)
  · exact dataWord (o := 0x840) (by waddr) (by omega) (lt256 _) (by decide)
  · exact dataWord (o := 0x848) (by waddr) (by omega) (lt256 _) (by decide)
  · exact dataWord (o := 0x850) (by waddr) (by omega) (lt256 _) (by decide)
  · exact dataWord (o := 0x858) (by waddr) (by omega) (lt256 _) (by decide)
  · exact dataWord (o := 0x860) (by waddr) (by omega) (lt256 _) (by decide)
  · exact dataWord (o := 0x868) (by waddr) (by omega) (lt256 _) (by decide)
  · exact dataWord (o := 0x870) (by waddr) (by omega) (lt256 _) (by decide)

theorem boundsAt : ∀ i (hi : i < wBs.length),
    WordAt wmem (A wkBpA + BitVec.ofNat 64 (8 * i)) 8 wBs[i] := by
  intro i hi
  have hi' : i < 2 := hi
  match i, hi' with
  | 0, _ =>
    show WordAt wmem (A wkBpA + BitVec.ofNat 64 (8 * 0)) 8 2
    exact dataWord (o := 0x880) (by waddr) (by omega) (by decide) (by decide)
  | 1, _ =>
    show WordAt wmem (A wkBpA + BitVec.ofNat 64 (8 * 1)) 8 3
    exact dataWord (o := 0x888) (by waddr) (by omega) (by decide) (by decide)

/-- An empty `Vec`'s header at offset `o`: capacity `0`, pointer `8`, length `0`. -/
theorem emptyVec {a : BitVec 64} {o : Nat} (ha : a.toNat = dBase + o) (ho : o + 24 ≤ 0x1000)
    (h : ∀ i < 8, dataByte (o + i) = 0 ∧ dataByte (o + 8 + i) = wb 8 i ∧ dataByte (o + 16 + i) = 0) :
    VecHdrAt wmem a wHd 0 := by
  have hz : ∀ i < 8, (0 : UInt8) = wb 0 i := fun i _ ↦ by simp [wb]
  refine ⟨dataWord ha (by omega) (by decide) fun i hi ↦ (h i hi).1.trans (hz i hi),
    dataWord (o := o + 8) (by rw [toNat_add_ofNat _ _ (by simp only [dBase] at ha; omega), ha]; rfl)
      (by omega) (by decide) fun i hi ↦ (h i hi).2.1,
    dataWord (o := o + 16) (by rw [toNat_add_ofNat _ _ (by simp only [dBase] at ha; omega), ha]; rfl)
      (by omega) (by decide) fun i hi ↦ (h i hi).2.2.trans (hz i hi), Nat.le_refl _⟩

theorem predAt : PredAt wmem (A wkPrA) wHd wHd wPred := by
  refine ⟨emptyVec (o := 0x890) (by waddr) (by omega) (by decide),
    fun _ hi ↦ absurd hi (Nat.not_lt_zero _), ?_, ?_,
    emptyVec (o := 0x8B0) (by waddr) (by omega) (by decide), fun _ hi ↦ absurd hi (Nat.not_lt_zero _),
    ?_, ?_, ?_, ?_⟩
  · exact dataWord (o := 0x8A8) (by waddr) (by omega) (by decide) (by decide)
  · exact dataWord (o := 0x8AC) (by waddr) (by omega) (by decide) (by decide)
  · exact dataWord (o := 0x8E0) (by waddr) (by omega) (by decide) (by decide)
  · exact dataWord (o := 0x8E4) (by waddr) (by omega) (by decide) (by decide)
  · exact dataWord (o := 0x8E8) (by waddr) (by omega) (by decide) (by decide)
  · exact dataWord (o := 0x8EC) (by waddr) (by omega) (by decide) (by decide)

theorem argsAt : ArgsAt wmem (A wkPrA + 56#64) wHd wPred.args :=
  ⟨emptyVec (o := 0x8C8) (by waddr) (by omega) (by decide), fun _ hi ↦ absurd hi (Nat.not_lt_zero _),
    fun _ hi ↦ absurd hi (Nat.not_lt_zero _), fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

theorem wkPagesAt : VecHdrAt wmem (A wkPvA) wHp 2 :=
  ⟨dataWord (o := 0x8F0) (by waddr) (by omega) (by decide) (by decide),
    dataWord (o := 0x8F8) (by waddr) (by omega) (lt256 _) (by decide),
    dataWord (o := 0x900) (by waddr) (by omega) (by decide) (by decide), by decide⟩

theorem pageAt : ∀ i < 2, WordAt wmem (wHp.ptr + BitVec.ofNat 64 (8 * i)) 8 (wPg i).toNat := by
  intro i hi
  match i, hi with
  | 0, _ => exact dataWord (o := 0x908) (by waddr) (by omega) (lt256 _) (by decide)
  | 1, _ => exact dataWord (o := 0x910) (by waddr) (by omega) (lt256 _) (by decide)

theorem parLoAt : ParLoAt wmem (A wkPloA) (parLo wPred wBs) := by
  rw [parLo_w]
  exact .inl ⟨dataWord (o := 0x918) (by waddr) (by omega) (by decide) (by decide),
    dataWord (o := 0x91C) (by waddr) (by omega) (by decide) (by decide)⟩

theorem streamsAt : VecHdrAt wmem (A wkSvA) wHs wS.2.1.streams.size := by
  rw [wS_streams_size]
  exact ⟨dataWord (o := 0x920) (by waddr) (by omega) (by decide) (by decide),
    dataWord (o := 0x928) (by waddr) (by omega) (lt256 _) (by decide),
    dataWord (o := 0x930) (by waddr) (by omega) (by decide) (by decide), by decide⟩

/-- **The stream** at `wkStA`: its entries' slice at `wkEsA`, of one entry, cursor `0`. -/
theorem wkStreamAt : StreamAt wmem (A wkStA + BitVec.ofNat 64 (40 * 0)) (wEs 0) wSt :=
  ⟨dataWord (o := 0x970) (by waddr) (by omega) (lt256 _) (by decide),
    dataWord (o := 0x978) (by waddr) (by omega) (by decide) (by decide), by decide,
    fun es h ↦ by cases h; rfl, dataWord (o := 0x980) (by waddr) (by omega) (by decide) (by decide)⟩

/-- **The stream's name**, on any reads: the empty `&str` (its pointer and length `0`). -/
theorem wkStreamNameIn (R : BitVec 64 → Prop) :
    SegWalk.StreamNameIn R wmem (A wkStA + BitVec.ofNat 64 (40 * 0)) :=
  ⟨0, 0, dataWord (o := 0x960) (by waddr) (by omega) (by decide) (by decide),
    dataWord (o := 0x968) (by waddr) (by omega) (by decide) (by decide), by decide,
    by unfold NoWrap; decide, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩

/-- A byte of the entries' 48 bytes is a shared read. -/
theorem ent_reads {p : BitVec 64} (h1 : wkEsA ≤ p.toNat) (h2 : p.toNat < wkEsA + 0x30) : wwReads p :=
  .inr (.inr (inRange_of (by rw [toNat_A (by decide)]; exact h1) (by rw [toNat_A (by decide)]; exact h2)))

/-- A word of the entries' bytes, in a memory that agrees with `wmem` on the shared reads. -/
theorem entWord {d : DataMem} (hd : SegWalk.Kit.Agree wwReads d wmem) {a : BitVec 64} {o n v : Nat}
    (ha : a.toNat = dBase + o) (h1 : 0x988 ≤ o) (h2 : o + n ≤ 0x9B8) (hv : v < 256 ^ n)
    (h : ∀ i < n, dataByte (o + i) = wb v i) : WordAt d a n v :=
  wordAt_of_byteAt (by simp only [dBase] at ha; omega)
    (fun i hi ↦ hd _ (ent_reads (by rw [toNat_add_ofNat _ _ (by simp only [dBase] at ha; omega)]; waddr)
      (by rw [toNat_add_ofNat _ _ (by simp only [dBase] at ha; omega)]; waddr))) hv
    fun i hi ↦ by rw [ha, Nat.add_assoc, byteAt_data (by omega), h i hi]

/-- **The stream's entries**, as the kit asks them: the entry a `Vec<F192>` of the one value `0`,
its header and its value among the shared reads. -/
theorem entriesAt_w : wwKit.Entries wmem (wEs 0) wSt := by
  intro d hd
  refine ⟨trivial, fun es hes j hj ↦ ?_⟩
  obtain rfl : es = #[[0]] := (Option.some.inj hes).symm
  obtain rfl : j = 0 := by simp at hj; omega
  show SegWalk.EntryVecAt wwReads d (A wkEsA + BitVec.ofNat 64 (24 * 0)) [0]
  refine ⟨⟨1, A wkEvA⟩, ⟨entWord hd (o := 0x988) (by waddr) (by omega) (by omega) (by decide) (by decide),
    entWord hd (o := 0x990) (by waddr) (by omega) (by omega) (lt256 _) (by decide),
    entWord hd (o := 0x998) (by waddr) (by omega) (by omega) (by decide) (by decide), by decide⟩,
    by unfold NoWrap; waddr, fun q hq ↦ ent_reads (by waddr) (by waddr), by unfold NoWrap; waddr,
    fun v hv ↦ ?_⟩
  obtain rfl : v = 0 := by simp at hv; omega
  show SegWalk.WordE d (A wkEvA + BitVec.ofNat 64 (24 * 0)) 0 ∧
    ∀ q < 24, wwReads (A wkEvA + BitVec.ofNat 64 (24 * 0) + BitVec.ofNat 64 q)
  refine ⟨⟨entWord hd (o := 0x9A0) (by waddr) (by omega) (by omega) (by decide) (by decide),
    entWord hd (o := 0x9A8) (by waddr) (by omega) (by omega) (by decide) (by decide),
    entWord hd (o := 0x9B0) (by waddr) (by omega) (by omega) (by decide) (by decide)⟩,
    fun q hq ↦ ent_reads (by waddr) (by waddr)⟩


theorem countsAt : VecHdrAt wmem (A wkCvA) wHcv 1 :=
  ⟨dataWord (o := 0x938) (by waddr) (by omega) (by decide) (by decide),
    dataWord (o := 0x940) (by waddr) (by omega) (by decide) (by decide),
    dataWord (o := 0x948) (by waddr) (by omega) (by decide) (by decide), by decide⟩

/-! ## The shared reads -/

/-- The g-power table's blocks: blocks `0` to `4`. -/
theorem gh_blocks : wGh.blocks wGPow = [(A (blkAddr 0), 8), (A (blkAddr 1), 256),
    (A (blkAddr 2), 16), (A (blkAddr 3), 256), (A (blkAddr 4), 16)] := by
  rfl

/-- A `GPow`'s header is read off its words. -/
theorem gpowHdr_uniq {d : DataMem} {a : BitVec 64} {h h' : GPowHdr} {t : GPow} (H : GPowAt d a h t)
    (H' : GPowAt d a h' t) : h = h' := by
  have e : ∀ {b x y : BitVec 64}, WordAt d b 8 x.toNat → WordAt d b 8 y.toNat → x = y :=
    fun h1 h2 ↦ BitVec.eq_of_toNat_eq (WordAt.uniq h1 h2)
  obtain ⟨cap, str, ⟨sl, tg⟩, ⟨sl', tg'⟩⟩ := h
  obtain ⟨cap2, str2, ⟨sl2, tg2⟩, ⟨sl2', tg2'⟩⟩ := h'
  obtain ⟨⟨c1, s1, -⟩, -, -, ⟨⟨-, i1, -⟩, ⟨-, t1, -⟩, -⟩, ⟨⟨-, j1, -⟩, ⟨-, u1, -⟩, -⟩, -⟩ := H
  obtain ⟨⟨c2, s2, -⟩, -, -, ⟨⟨-, i2, -⟩, ⟨-, t2, -⟩, -⟩, ⟨⟨-, j2, -⟩, ⟨-, u2, -⟩, -⟩, -⟩ := H'
  obtain rfl : cap = cap2 := e c1 c2
  obtain rfl : str = str2 := e s1 s2
  obtain rfl : sl = sl2 := e i1 i2
  obtain rfl : tg = tg2 := e t1 t2
  obtain rfl : sl' = sl2' := e j1 j2
  obtain rfl : tg' = tg2' := e u1 u2
  rfl

/-- A byte of a live block. -/
theorem inBlk_of_mem {b : Region} (hb : b ∈ wBl) {p : BitVec 64} (h : InRange b.1 b.2 p) : InBlk p := by
  have hp := inBlk_of_wBl hb (i := (p - b.1).toNat) h
  have e : b.1 + BitVec.ofNat 64 (p - b.1).toNat = p := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub]
    have := p.isLt
    have := b.1.isLt
    omega
  rwa [e] at hp

/-- The shared reads' bytes: the g-power table's header, the plan's and the entries' in the
objects' zone (apart from the worker's other objects), the g-power table's blocks in the heap. -/
theorem wwReads_loc {p : BitVec 64} (h : wwReads p) :
    (dBase + 0x130 ≤ p.toNat ∧ p.toNat < dBase + 0x9B8 ∧
      ¬ (dBase + 0x800 ≤ p.toNat ∧ p.toNat < dBase + 0x988)) ∨ InBlk p := by
  rcases h with h | ⟨r, hr, hin⟩ | h
  · have := wReads_iff.mp h
    left; waddr
  rotate_left
  · have := toNat_of_inRange (by waddr) h
    left; waddr
  · simp only [SegWalk.Loop.gpowRegions, gh_blocks, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · have := toNat_of_inRange (by waddr) hin
      left; waddr
    all_goals exact .inr (inBlk_of_mem (by decide) hin)

/-- **The plan**, in a memory that agrees with `wmem` on the shared reads. -/
theorem planOk_w {d : DataMem} (hd : SegWalk.Kit.Agree wwReads d wmem) :
    SegWalk.Kit.PlanOk wwReads d (A planA) wPh wPlan := by
  have h := planAt fun p hp ↦ hd p (.inl hp)
  refine ⟨⟨h.atPtr, h.atLen, h.listsPtr, h.listsLen, h.streamsPtr, h.streamsLen, h.program, h.opsPtr,
    h.opsLen, h.atEntry, h.ops, h.nonempty, h.fits⟩, ?_, fun _ _ l hl ↦ absurd hl (by simp [wPlan])⟩
  rintro c hpl hph hplan - q hq
  have ok : ∀ {a : BitVec 64} {o n : Nat}, a.toNat = dBase + o → 0x600 ≤ o → o + n ≤ 0x800 →
      NoWrap a n ∧ ∀ j < n, wwReads (a + BitVec.ofNat 64 j) := fun ha h1 h2 ↦
    (reads_of ha h1 h2).imp id fun hr j hj ↦ .inl (hr j hj)
  rcases hq with rfl | rfl | ⟨pc, hpc, rfl | rfl⟩ | ⟨i, hi, rfl⟩ | ⟨pc, hpc, l, hl, -⟩
  · rw [hpl]; exact ok (o := 0x608) (by addr) (by omega) (by omega)
  · rw [hph]; exact ok (o := 0x688) (by paddr) (by omega) (by omega)
  · rw [hplan] at hpc
    obtain rfl : pc = 0 := by simp [wPlan] at hpc; omega
    rw [hph]; exact ok (o := 0x700) (by paddr) (by omega) (by omega)
  · rw [hplan] at hpc
    obtain rfl : pc = 0 := by simp [wPlan] at hpc; omega
    rw [hph]; exact ok (o := 0x740) (by paddr) (by omega) (by omega)
  · rw [hph] at hi; exact absurd hi (Nat.not_lt_zero _)
  · rw [hplan] at hl; exact absurd hl (by simp [wPlan])

/-- **The g-power table**, in a memory that agrees with `wmem` on the shared reads. -/
theorem gOk_w {d : DataMem} (hd : SegWalk.Kit.Agree wwReads d wmem) :
    SegWalk.Kit.GOk wwReads d wGa wGPow wGh := by
  refine ⟨gpowAt.of_agree fun p hp ↦ hd p (.inr (.inl ?_)), wGPow_inv, ?_, ?_,
    fun r hr p hp ↦ .inr (.inl ⟨r, hr, hp⟩)⟩
  · rcases hp with hp | ⟨r, hr, hp⟩
    · exact ⟨_, List.mem_cons_self .., hp⟩
    · exact ⟨r, List.mem_cons_of_mem _ hr, hp⟩
  · unfold ProverAsm.Statement.TranscriptTier.Disjoint SegWalk.Loop.gpowRegions
    rw [gh_blocks]
    unfold Apart NoWrap
    decide
  · rw [gh_blocks]; decide

theorem shared_w : SegWalk.Kit.SharedAt wwReads wmem (A planA) wGa wPlan wGPow :=
  ⟨⟨wPh, fun _ hd ↦ planOk_w hd, by decide, by unfold Apart; decide⟩, ⟨wGh, fun _ hd ↦ gOk_w hd⟩⟩

/-- **The g-power table's blocks** the kit names: blocks `0` to `4`. -/
theorem gBlocks_w : wwKit.gBlocks wmem wGa wGPow = wGh.blocks wGPow := by
  show SegWalk.Kit.gBlocksOf wwReads wmem wGa wGPow = _
  have hex : ∃ gh, SegWalk.Kit.Stable wwReads (fun d ↦ SegWalk.Kit.GOk wwReads d wGa wGPow gh) wmem :=
    ⟨wGh, fun _ hd ↦ gOk_w hd⟩
  unfold SegWalk.Kit.gBlocksOf
  simp only [hex, ↓reduceDIte]
  rw [gpowHdr_uniq (Classical.choose_spec hex).now.1 gpowAt]

theorem gBlocks_inBlk {p : BitVec 64} (h : InRegions (wwKit.gBlocks wmem wGa wGPow) p) : InBlk p := by
  rw [gBlocks_w, gh_blocks] at h
  obtain ⟨r, hr, hp⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact inBlk_of_mem (by decide) hp

/-! ## `TABLE` -/

/-- `TABLE` is not built in `wmem`. -/
theorem dlog_none {tb : Option GPowHdr} (h : DlogTableAt wσ wmem tb) : tb = none := by
  match tb, h with
  | none, _ => rfl
  | some _, h => exact absurd (WordAt.uniq h.2.2.2.2.1 dlogTableAt.2.2.2.2) (by decide)

/-! ## The regions by address -/

/-- The slots `0..hi`, `hi ≤ 1`. -/
theorem slots_loc {hi : Nat} (hhi : hi ≤ 1) {q : BitVec 64} (h : Slots wkE.base 0 hi q) :
    dBase + 0xA00 ≤ q.toNat ∧ q.toNat < dBase + 0xC48 := by
  obtain ⟨c, -, hc, hin⟩ := h
  obtain rfl : c = 0 := by omega
  have := toNat_of_inRange (by simp only [slot, wkE]; waddr) hin
  simp only [slot, wkE] at this
  waddr

/-- What the worker writes: its slot, if any (from `wkBaseA`), and its segment's own cell. -/
theorem workerW_loc {hi : Nat} (hhi : hi ≤ 1) {q : BitVec 64}
    (h : WorkerW wS wPred wBs wkE.base 0 hi wPg 2 q) :
    (dBase + 0xA00 ≤ q.toNat ∧ q.toNat < dBase + 0xC48) ∨
      (∃ k < pageCells * 2, segOwn (seg0 wS wPred wBs 0) k = true ∧
        wkPageA + 32 * k ≤ q.toNat ∧ q.toNat < wkPageA + 32 * k + 32) := by
  rcases h with h | ⟨c, -, hc, k, hk, ho, hin⟩
  · exact .inl (slots_loc hhi h)
  · obtain rfl : c = 0 := by omega
    have e := cellAddr_toNat hk
    have := toNat_of_inRange (by rw [e]; waddr) hin
    rw [e] at this
    right
    exact ⟨k, hk, ho, by simp only [cellBytes] at this; omega, by simp only [cellBytes] at this; omega⟩

/-- **The worker's own reads' regions** (`workerReads`): empty ones, those of its objects from
`dBase + 0x800`, and `emptyTable` and the constants, in sections `24` to `30`. -/
theorem workerReads_regs : ∀ r ∈ workerReads wS wPred wBs wkE wHd wHd wHd wHp wHs 2,
    (r.2 = 0 ∧ r.1.toNat = 8) ∨ (dBase + 0x800 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ dBase + 0x9B8) ∨
      ∃ j, 24 ≤ j ∧ j < 31 ∧ InSec j r := by
  intro r hr
  have sec : ∀ {l : Label} {n j : Nat}, addrOf l = A (roAddr j) → 24 ≤ j → j < 31 → n ≤ 0x2000 →
      (r = (addrOf l, n)) → (r.2 = 0 ∧ r.1.toNat = 8) ∨
        (dBase + 0x800 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ dBase + 0x9B8) ∨
        ∃ j, 24 ≤ j ∧ j < 31 ∧ InSec j r := fun ha h1 h2 hn e ↦ by
    subst e
    rw [ha]
    exact .inr (.inr ⟨_, h1, h2, inSec_at (by omega) hn⟩)
  simp only [workerReads, workerConsts, Args.argsConsts, List.mem_cons,
    List.not_mem_nil, or_false, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | e | e | e | e | e | e | e
  · exact .inr (.inl ⟨by waddr, by waddr⟩)
  · exact .inr (.inl ⟨by waddr, by waddr⟩)
  · exact .inr (.inl ⟨by waddr, by waddr⟩)
  · exact .inr (.inl ⟨by waddr, by waddr⟩)
  · exact .inr (.inl ⟨by waddr, by waddr⟩)
  · exact .inr (.inl ⟨by waddr, by waddr⟩)
  · exact .inl ⟨by decide, by decide⟩
  · exact .inl ⟨by decide, by decide⟩
  · exact .inl ⟨by decide, by decide⟩
  · exact .inr (.inl ⟨by waddr, by waddr⟩)
  · exact .inr (.inl ⟨by waddr, by waddr⟩)
  · exact .inr (.inl ⟨by waddr, by waddr⟩)
  · exact .inr (.inl ⟨by waddr, by waddr⟩)
  · exact .inr (.inl ⟨by waddr, by waddr⟩)
  · exact .inr (.inl ⟨by waddr, by waddr⟩)
  · exact sec addr_emptyTable (by omega) (by omega) (by omega) e
  · exact sec addr_emptyGroup (by omega) (by omega) (by decide) e
  · exact sec addr_mulLookup (by omega) (by omega) (by decide) e
  · exact sec addr_lanesLookup (by omega) (by omega) (by decide) e
  · exact sec addr_step (by omega) (by omega) (by decide) e
  · exact sec addr_seedsPool (by omega) (by omega) (by decide) e
  · exact sec addr_ownLow (by omega) (by omega) (by decide) e

/-- The worker's own reads' bytes. -/
theorem workerReads_loc {q : BitVec 64}
    (h : InRegions (workerReads wS wPred wBs wkE wHd wHd wHd wHp wHs 2) q) :
    (dBase + 0x800 ≤ q.toNat ∧ q.toNat < dBase + 0x9B8) ∨
      (roAddr 24 ≤ q.toNat ∧ q.toNat < roAddr 31) := by
  obtain ⟨r, hr, hin⟩ := h
  rcases workerReads_regs r hr with ⟨h0, -⟩ | ⟨h1, h2⟩ | ⟨j, h1, h2, hs⟩
  · rw [h0] at hin; exact absurd hin (Nat.not_lt_zero _)
  · have := toNat_of_inRange (by simp only [dBase] at h2; omega) hin
    left; omega
  · have := inSec_toNat hs (by omega) hin
    right; simp only [roAddr, roBase] at *; omega

/-- **What the worker reads**: its own reads, the shared reads, and the cells its segment reads
but does not own. -/
theorem workerR_loc {hi : Nat} (hhi : hi ≤ 1) {q : BitVec 64}
    (h : WorkerR wwKit wS wPred wBs wkE wHd wHd wHd wHp wHs 0 hi wPg 2 q) :
    (dBase + 0x130 ≤ q.toNat ∧ q.toNat < dBase + 0x9B8) ∨
      (roAddr 24 ≤ q.toNat ∧ q.toNat < roAddr 31) ∨ InBlk q ∨
      (∃ k < pageCells * 2, segOwn (seg0 wS wPred wBs 0) k = false ∧
        wkPageA + 32 * k ≤ q.toNat ∧ q.toNat < wkPageA + 32 * k + 32) := by
  rcases h with h | h | ⟨c, -, hc, k, hk, -, ho, hin⟩
  · rcases workerReads_loc h with h | h
    · left; waddr
    · exact .inr (.inl h)
  · rcases wwReads_loc h with h | h
    · left; waddr
    · exact .inr (.inr (.inl h))
  · obtain rfl : c = 0 := by omega
    have e := cellAddr_toNat hk
    have := toNat_of_inRange (by rw [e]; waddr) hin
    rw [e] at this
    exact .inr (.inr (.inr ⟨k, hk, ho, by simp only [cellBytes] at this; omega,
      by simp only [cellBytes] at this; omega⟩))

/-- The page pointers' and the pages' bytes. -/
theorem pages_loc {q : BitVec 64}
    (h : InRange wHp.ptr (8 * 2) q ∨ ∃ i < 2, InRange (wPg i) (cellBytes * pageCells) q) :
    (dBase + 0x908 ≤ q.toNat ∧ q.toNat < dBase + 0x918) ∨
      (wkPageA ≤ q.toNat ∧ q.toNat < wkPageA + 0x400000) := by
  rcases h with h | ⟨i, hi, h⟩
  · have := toNat_of_inRange (by waddr) h
    left; waddr
  · have := toNat_of_inRange (by waddr) h
    right; waddr

/-- **What the worker writes, and the page pointers and the pages.** -/
theorem workerT_loc {hi : Nat} (hhi : hi ≤ 1) {q : BitVec 64}
    (h : WorkerT wS wPred wBs wkE.base 0 hi wPg 2 wHp.ptr q) :
    (dBase + 0x908 ≤ q.toNat ∧ q.toNat < dBase + 0xC48) ∨
      (wkPageA ≤ q.toNat ∧ q.toNat < wkPageA + 0x400000) := by
  rcases h with h | h | h
  · rcases workerW_loc hhi h with h | ⟨k, hk, -, h1, h2⟩
    · left; waddr
    · right; waddr
  · rcases pages_loc (.inl h) with h | h
    · left; waddr
    · right; exact h
  · rcases pages_loc (.inr h) with h | h
    · left; waddr
    · right; exact h

/-! ## Read-only data -/

/-- A region of a section `j`, not `TABLE`'s, is read-only data: not the stack's, not the
runtime's, not a GOT slot, none of what the worker writes, the page pointers, the pages or the
shared reads, off `TABLE`. -/
theorem secOk {S hi : Nat} (hS : S + 8 ≤ 0x40000000) (hhi : hi ≤ 1) {j : Nat} {r : Region}
    (hj : j < 37) (hj' : j ≠ 19) (hr : InSec j r) :
    ConstArea wσ (wwm hi) S r.1 r.2 ∧ GotApart r.1 r.2 ∧
      (∀ q, InRange r.1 r.2 q → ¬ WorkerT wS wPred wBs wkE.base 0 hi wPg 2 wHp.ptr q ∧ ¬ wwReads q) ∧
      ∀ tb, DlogTableAt wσ (wwm hi).dmem tb → OffTable tb [r] := by
  have hb := hr
  unfold InSec at hb
  refine ⟨constArea hS (by simp only [roAddr, roBase] at hb ⊢; omega)
    (by simp only [roAddr, roBase] at hb ⊢; omega),
    fun l hl i hi hin ↦ ?_, fun q hq ↦ ?_, fun tb htb ↦ ?_⟩
  · have := gotAddr_toNat hl hi
    have := (runtimeSyms_idx l hl).1
    have := inSec_toNat hr hj hin
    simp only [roAddr, roBase] at *
    omega
  · have := inSec_toNat hr hj hq
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · rcases workerT_loc hhi hw with h | h <;> waddr
    · rcases wwReads_loc hw with h | h
      · waddr
      · have := inBlk_toNat h; waddr
  · rw [dlog_none htb]
    exact offTable_of fun r' hr' ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      exact ⟨j, hj, hj', hr' ▸ hr⟩

/-- The sections of `walkConsts` and `segConsts`: the lookups (`10`–`16`), `FROBENIUS` (`17`), the
vtable (`18`), the strings (`20`, `21`), the static empty group (`25`), the pools (`31`–`36`). -/
theorem segPool_sec : ∀ r ∈ SegWalk.segPoolRegions, ∃ j < 37, j ≠ 19 ∧ InSec j r := by
  intro r hr
  have at_ : ∀ {l : Label} {j n : Nat}, addrOf l = A (roAddr j) → j < 37 → j ≠ 19 → n ≤ 0x2000 →
      ∃ j < 37, j ≠ 19 ∧ InSec j (addrOf l, n) := fun ha h1 h2 hn ↦
    ⟨_, h1, h2, by rw [ha]; exact inSec_at h1 hn⟩
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · simp only [SegWalk.poolRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact at_ addr_overPool (by decide) (by decide) (by decide)
      · exact at_ addr_linkPool (by decide) (by decide) (by decide)
      · exact at_ addr_unwritten (by decide) (by decide) (by decide)
    · simp only [HashTable.poolRegions, SegWalk.cachePools, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact at_ addr_cachePool (by decide) (by decide) (by decide)
      · exact at_ addr_cacheRehashPool (by decide) (by decide) (by decide)
  · simp only [HashTable.poolRegions, SegWalk.segConsts, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact at_ addr_segConst (by decide) (by decide) (by decide)
    · refine ⟨9, by decide, by decide, ?_⟩
      show InSec 9 (addrOf HashTable.linksPoolLabel, _)
      rw [addr_linksRehashPool]; exact inSec_link (by decide) (by decide)
    · refine ⟨9, by decide, by decide, ?_⟩
      show InSec 9 (addrOf SegWalk.overRehashPoolLabel, _)
      rw [addr_overRehashPool]; exact inSec_link (by decide) (by decide)

/-- The sections of `walkConsts` and `segConsts`: `KECCAK`'s tables (`7`–`9`, `place_value`'s pools
in `9`'s slot), the lookups
(`10`–`16`), `FROBENIUS` (`17`), the vtable (`18`), the strings (`20`, `21`), the static empty group
(`25`), the pools (`31`–`36`). -/
theorem walkConsts_sec : ∀ r ∈ SegRun.walkConsts ++ HashTable.poolRegions SegWalk.segConsts,
    ∃ j < 37, j ≠ 19 ∧ InSec j r := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨j, h1, h2, hs⟩ := constRegs_sec r hr
          exact ⟨j, by omega, by omega, hs⟩
        · exact segPool_sec r hr
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨25, by decide, by decide, by rw [addr_emptyGroup]; exact inSec_at (by decide) (by decide)⟩
        · simp only [SegRun.keccakRoRegions, keccakRoLabels_eq, List.map_cons, List.map_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨7, by decide, by decide, by rw [addr_cellParts]; exact inSec_at (by decide) (by decide)⟩
          · exact ⟨8, by decide, by decide, by rw [addr_rc]; exact inSec_at (by decide) (by decide)⟩
          · exact ⟨9, by decide, by decide, by rw [addr_zeroWord]; exact inSec_at (by decide) (by decide)⟩
          · exact ⟨9, by decide, by decide, by rw [addr_pv0]; exact inSec_pv (by decide) (by decide)⟩
          · exact ⟨9, by decide, by decide, by rw [addr_pv1]; exact inSec_pv (by decide) (by decide)⟩
          · exact ⟨9, by decide, by decide, by rw [addr_pv2]; exact inSec_pv (by decide) (by decide)⟩
          · exact ⟨9, by decide, by decide, by rw [addr_pv3]; exact inSec_pv (by decide) (by decide)⟩
          · exact ⟨9, by decide, by decide, by rw [addr_pv4]; exact inSec_pv (by decide) (by decide)⟩
          · exact ⟨9, by decide, by decide, by rw [addr_pv5]; exact inSec_pv (by decide) (by decide)⟩
    · obtain ⟨j, hj1, hj2, hs⟩ := errConstRegions_sec r hr
      exact ⟨j, by omega, by omega, hs⟩
  · exact segPool_sec r (List.mem_append_right _ hr)

/-! ## Section bytes -/

theorem roByte_22 (o : Nat) :
    roByte 22 o = if o < 4 * 16 then wb (segJtVal 0 (o / 4)).toNat (o % 4) else 0 := rfl
theorem roByte_23 (o : Nat) :
    roByte 23 o = if o < 4 * 6 then wb (segJtVal 1 (o / 4)).toNat (o % 4) else 0 := rfl
theorem roByte_24 (o : Nat) : roByte 24 o = if o < 8 then wb (roAddr 25) o else 0 := rfl
theorem roByte_wk {j : Nat} (h1 : 25 ≤ j) (h2 : j < 37) (o : Nat) :
    roByte j o = (workerBytes.getD (j - 25) []).getD o 0 := by
  unfold roByte
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

/-- Section `j`'s bytes `bs`, `workerBytes`' entry `j - 25`. -/
theorem wkBytes {j : Nat} (h1 : 25 ≤ j) (h2 : j < 37) {bs : List UInt8}
    (hb : workerBytes.getD (j - 25) [] = bs) (hl : bs.length ≤ 0x2000) : BytesAt wmem (A (roAddr j)) bs :=
  bytesAt_sec h2 hl fun i _ ↦ by rw [roByte_wk h1 h2, hb]

/-! ## The fields -/


theorem offStk_w {S : Nat} (hS : S + workerFrame + 8 ≤ 0x40000000) {hi : Nat} {q : BitVec 64} (hq : q.toNat < 0x40000000) :
    ¬ scratchRet (wwm hi) (S + workerFrame) q := fun h ↦ by
  have := scratchRet_toNat' (wwm_rsp hi) (by omega) h
  omega

theorem jt_w {S : Nat} (hS : S + workerFrame + 8 ≤ 0x40000000) {hi : Nat} (hhi : hi ≤ 1) : SegJtAt (wwm hi).dmem ∧ ∀ r ∈ segJtRegions, ConstArea wσ (wwm hi) (S + workerFrame) r.1 r.2 ∧
    GotApart r.1 r.2 ∧
    (∀ q, InRange r.1 r.2 q → ¬ WorkerT wS wPred wBs wkE.base (reg (wwm hi) .rsi).toNat
      (reg (wwm hi) .rdx).toNat wPg 2 wHp.ptr q ∧ ¬ wwKit.reads q) ∧
    ∀ tb, DlogTableAt wσ (wwm hi).dmem tb → OffTable tb [r] := by
  rw [wwm_lo, wwm_hi hhi]
  refine ⟨fun t ht j hj ↦ ⟨segJtVal t j, ?_, ?_⟩, fun r hr ↦ ?_⟩
  · rw [addr_segJt ht]
    match t, ht with
    | 0, _ =>
      have hj' : j < 16 := hj
      exact roWord (o := 4 * j) (j := 22) (by waddr) (by decide) (by omega) (segJtVal 0 j).isLt
        fun i hi ↦ by
          rw [roByte_22, ite_eq_left (by omega), show (4 * j + i) / 4 = j by omega,
            show (4 * j + i) % 4 = i by omega]
    | 1, _ =>
      have hj' : j < 6 := hj
      exact roWord (o := 4 * j) (j := 23) (by waddr) (by decide) (by omega) (segJtVal 1 j).isLt
        fun i hi ↦ by
          rw [roByte_23, ite_eq_left (by omega), show (4 * j + i) / 4 = j by omega,
            show (4 * j + i) % 4 = i by omega]
  · rw [addr_segJt ht, segJt_val t ht j hj, getD_of_lt _ hj]
  · have hs : ∃ j, 22 ≤ j ∧ j < 24 ∧ InSec j r := by
      simp only [segJtRegions, segJtTargets, List.mem_cons, List.not_mem_nil, or_false,
        List.length_map, List.length_cons, List.length_nil] at hr
      rcases hr with rfl | rfl
      · exact ⟨22, by decide, by decide, by rw [addr_segJt (t := 0) (by decide)]; exact inSec_at (by decide) (by decide)⟩
      · exact ⟨23, by decide, by decide, by rw [addr_segJt (t := 1) (by decide)]; exact inSec_at (by decide) (by decide)⟩
    obtain ⟨j, h1, h2, hs⟩ := hs
    exact secOk (by omega) hhi (by omega) (by omega) hs

/-- A byte of the worker's zone, the pages' or the objects': not the runtime's, off the stack. -/
theorem zone_ok {S : Nat} (hS : S + workerFrame + 8 ≤ 0x40000000) {hi : Nat} {q : BitVec 64} (h : 0x20000000 ≤ q.toNat ∧ q.toNat < 0x40000000) :
    ¬ wσ.own q ∧ ¬ scratchRet (wwm hi) (S + workerFrame) q :=
  ⟨offOwn (.inr (.inl h)), offStk_w hS h.2⟩

theorem readsOk_ww {hi : Nat} : ∀ q, wwKit.reads q → (∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i) ∧
    ∀ tb, DlogTableAt wσ (wwm hi).dmem tb → ¬ TableMem tb q := fun q hq ↦ by
  have hl := wwReads_loc hq
  refine ⟨fun l hl' i hi he ↦ ?_, fun tb htb ht ↦ ?_⟩
  · have hg := gotAddr_toNat hl' hi
    have := (runtimeSyms_idx l hl').1
    rw [← he] at hg
    rcases hl with h | h
    · waddr
    · have := inBlk_toNat h; waddr
  · rw [dlog_none htb] at ht
    have := table_bytes ht
    rcases hl with h | h
    · waddr
    · have := inBlk_toNat h; waddr

theorem gLive_w {hi : Nat} : BlocksLive wσ (wwm hi).dmem (wwKit.gBlocks (wwm hi).dmem wkE.ga wS.1.g) := by
  show BlocksLive wσ wmem (wwKit.gBlocks wmem wGa wGPow)
  rw [gBlocks_w, gh_blocks]
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by show _ ∈ wBl; decide, wmem_mapped _ _, by unfold NoWrap; decide⟩

theorem pagesOk_w {S : Nat} (hS : S + workerFrame + 8 ≤ 0x40000000) {hi : Nat} : 0 < 2 ∧ (∀ i < 2, Apart wHp.ptr (8 * 2) (wPg i) (cellBytes * pageCells)) ∧
    ∀ q, (InRange wHp.ptr (8 * 2) q ∨ ∃ i < 2, InRange (wPg i) (cellBytes * pageCells) q) →
      ((wwm hi).dmem.get? q).isSome ∧ ¬ wσ.own q ∧ ¬ scratchRet (wwm hi) (S + workerFrame) q ∧
      ¬ wwKit.reads q ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i := by
  refine ⟨by decide, fun i hi ↦ by unfold Apart; waddr, fun q hq ↦ ?_⟩
  have hl := pages_loc hq
  have hz : 0x20000000 ≤ q.toNat ∧ q.toNat < 0x40000000 := by rcases hl with h | h <;> waddr
  refine ⟨by rw [wwm_dmem, wmem_get]; rfl, (zone_ok (hi := hi) hS hz).1, (zone_ok (hi := hi) hS hz).2,
    fun hr ↦ ?_, fun l hl' i hi he ↦ ?_⟩
  · rcases wwReads_loc hr with h | h
    · rcases hl with h' | h' <;> waddr
    · have := inBlk_toNat h; waddr
  · have hg := gotAddr_toNat hl' hi
    have := (runtimeSyms_idx l hl').1
    rw [← he] at hg
    waddr

theorem rOk_w {S : Nat} (hS : S + workerFrame + 8 ≤ 0x40000000) {hi : Nat} (hhi : hi ≤ 1) : ∀ q, WorkerR wwKit wS wPred wBs wkE wHd wHd wHd wHp wHs (reg (wwm hi) .rsi).toNat
    (reg (wwm hi) .rdx).toNat wPg 2 q →
    ((wwm hi).dmem.get? q).isSome ∧ ¬ wσ.own q ∧ ¬ scratchRet (wwm hi) (S + workerFrame) q := by
  rw [wwm_lo, wwm_hi hhi]
  intro q hq
  refine ⟨by rw [wwm_dmem, wmem_get]; rfl, ?_⟩
  rcases workerR_loc hhi hq with h | h | h | ⟨k, hk, -, h1, h2⟩
  · exact zone_ok hS (by waddr)
  · exact ⟨offOwn (.inl (by waddr)), offStk_w hS (by waddr)⟩
  · exact ⟨offOwn (.inr (.inr h)), offStk_w hS (by have := inBlk_toNat h; waddr)⟩
  · exact zone_ok hS (by waddr)

theorem rNoWrap_w : ∀ r ∈ workerReads wS wPred wBs wkE wHd wHd wHd wHp wHs 2, NoWrap r.1 r.2 := by
  intro r hr
  unfold NoWrap
  rcases workerReads_regs r hr with ⟨h0, h8⟩ | ⟨h1, h2⟩ | ⟨j, h1, h2, hs⟩
  · rw [h0, h8]; decide
  · waddr
  · unfold InSec at hs; simp only [roAddr, roBase] at hs; omega

theorem readsTable_w {hi : Nat} : ∀ tb, DlogTableAt wσ (wwm hi).dmem tb →
    OffTable tb (workerReads wS wPred wBs wkE wHd wHd wHd wHp wHs 2) := by
  intro tb htb
  rw [dlog_none htb]
  intro r hr
  rcases workerReads_regs r hr with ⟨h0, h8⟩ | ⟨h1, h2⟩ | ⟨j, h1, h2, hs⟩
  · refine ⟨?_, fun _ h ↦ nomatch h⟩
    unfold Apart
    rw [table_toNat, h0, h8]
    left
    waddr
  · refine ⟨?_, fun _ h ↦ nomatch h⟩
    unfold Apart
    rw [table_toNat]
    right
    waddr
  · exact offTable_of (rs := [r]) (fun r' hr' ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      exact ⟨j, by omega, by omega, hr' ▸ hs⟩) r (List.mem_singleton_self _)


theorem owned_w {hi : Nat} (hhi : hi ≤ 1) : ∀ c, (reg (wwm hi) .rsi).toNat ≤ c → c < (reg (wwm hi) .rdx).toNat → ∀ k,
    wPred.Owns (wBs.getD c 0) (wBs.getD (c + 1) 0) k → k < pageCells * 2 := by
  rw [wwm_lo, wwm_hi hhi]
  intro c _ hc k hk
  obtain rfl : c = 0 := by omega
  rw [wPred_owns.mp hk]
  decide

theorem ownApart_w {hi : Nat} (hhi : hi ≤ 1) : ∀ c, (reg (wwm hi) .rsi).toNat ≤ c → c < (reg (wwm hi) .rdx).toNat →
    ∀ k < pageCells * 2, segOwn (seg0 wS wPred wBs c) k = true → ∀ q,
    InRange (cellAddr wPg k) cellBytes q →
    ¬ Slots wkE.base (reg (wwm hi) .rsi).toNat (reg (wwm hi) .rdx).toNat q ∧
    ∀ c', (reg (wwm hi) .rsi).toNat ≤ c' → c' < (reg (wwm hi) .rdx).toNat → c' ≠ c →
      ¬ OwnCells (seg0 wS wPred wBs c') wPg 2 q := by
  rw [wwm_lo, wwm_hi hhi]
  intro c _ hc k hk _ q hq
  have e := cellAddr_toNat hk
  have hin := toNat_of_inRange (by rw [e]; waddr) hq
  rw [e] at hin
  refine ⟨fun hs ↦ ?_, fun c' _ hc' hne ↦ absurd (by omega : c' = c) hne⟩
  have := slots_loc hhi hs
  simp only [cellBytes] at hin
  waddr

theorem wOk_ww {S : Nat} (hS : S + workerFrame + 8 ≤ 0x40000000) {hi : Nat} (hhi : hi ≤ 1) : ∀ q, WorkerW wS wPred wBs wkE.base (reg (wwm hi) .rsi).toNat (reg (wwm hi) .rdx).toNat
    wPg 2 q →
    ¬ WorkerR wwKit wS wPred wBs wkE wHd wHd wHd wHp wHs (reg (wwm hi) .rsi).toNat
      (reg (wwm hi) .rdx).toNat wPg 2 q ∧
    ¬ wσ.own q ∧ ¬ scratchRet (wwm hi) (S + workerFrame) q := by
  rw [wwm_lo, wwm_hi hhi]
  intro q hw
  have hl := workerW_loc hhi hw
  have hz : 0x20000000 ≤ q.toNat ∧ q.toNat < 0x40000000 := by
    rcases hl with h | ⟨k, hk, -, h1, h2⟩ <;> waddr
  refine ⟨fun hr ↦ ?_, (zone_ok (hi := hi) hS hz).1, (zone_ok (hi := hi) hS hz).2⟩
  rcases hl with h | ⟨k, hk, ho, h1, h2⟩ <;>
    rcases workerR_loc hhi hr with h' | h' | h' | ⟨k', hk', ho', h1', h2'⟩ <;>
    first
      | waddr
      | (have := inBlk_toNat h'; waddr)
      | (have : k ≠ k' := fun e ↦ by rw [e, ho'] at ho; exact Bool.false_ne_true ho
         omega)

theorem wGot_ww {hi : Nat} (hhi : hi ≤ 1) : ∀ l ∈ runtimeSyms, ∀ i < 8,
    ¬ WorkerW wS wPred wBs wkE.base (reg (wwm hi) .rsi).toNat (reg (wwm hi) .rdx).toNat wPg 2
      (gotAddr l + BitVec.ofNat 64 i) := by
  rw [wwm_lo, wwm_hi hhi]
  intro l hl i hi hw
  have := gotAddr_toNat hl hi
  have := (runtimeSyms_idx l hl).1
  rcases workerW_loc hhi hw with h | ⟨k, hk, -, h1, h2⟩ <;> waddr

theorem table_w {S : Nat} (hS : S + workerFrame + 8 ≤ 0x40000000) {hi : Nat} (hhi : hi ≤ 1) : ∃ tb, DlogTableAt wσ (wwm hi).dmem tb ∧ TableOffStack (wwm hi) (S + workerFrame) ∧
    TableBlocksOffStack tb (wwm hi) (S + workerFrame) ∧
    (∀ hb, tb = some hb → ∀ b ∈ hb.blocks ProverAsm.Model.Hints.babyTable, 0 < b.2) ∧
    OffTable tb [(addrOf Args.emptyGroupLabel, 16)] ∧
    ∀ q, TableMem tb q →
      ¬ WorkerT wS wPred wBs wkE.base (reg (wwm hi) .rsi).toNat (reg (wwm hi) .rdx).toNat wPg 2 wHp.ptr q := by
  rw [wwm_lo, wwm_hi hhi]
  refine ⟨none, dlogTableAt, ?_, ?_, ?_, ?_, fun q hq hw ↦ ?_⟩
  · unfold TableOffStack Apart
    rw [table_toNat, wwm_rsp]
    have e : (A rspA - BitVec.ofNat 64 (S + workerFrame)).toNat = rspA - (S + workerFrame) :=
      toNat_A_sub (by decide) (by simp only [rspA]; omega)
    rw [e]
    left
    waddr
  · intro _ h; cases h
  · intro _ h; cases h
  · exact offTable_of fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      exact ⟨25, by decide, by decide, by rw [addr_emptyGroup]; exact inSec_at (by decide) (by decide)⟩
  · have := table_bytes hq
    rcases workerT_loc hhi hw with h | h <;> waddr

/-- A region of `walkConsts` or `segConsts` is read-only data apart from everything the worker
writes. -/
theorem constOk {S : Nat} (hS : S + workerFrame + 8 ≤ 0x40000000) {hi : Nat} (hhi : hi ≤ 1) {r : Region} (hr : r ∈ SegRun.walkConsts ++ HashTable.poolRegions SegWalk.segConsts) :
    ConstArea wσ (wwm hi) (S + workerFrame) r.1 r.2 ∧ GotApart r.1 r.2 ∧
      (∀ q, InRange r.1 r.2 q → ¬ WorkerT wS wPred wBs wkE.base 0 hi wPg 2 wHp.ptr q ∧ ¬ wwReads q) ∧
      ∀ tb, DlogTableAt wσ (wwm hi).dmem tb → OffTable tb [r] := by
  obtain ⟨j, hj, hj', hs⟩ := walkConsts_sec r hr
  exact secOk (by omega) hhi hj hj' hs

/-- `segPoolRegions` is among `walkConsts`. -/
theorem segPool_mem {r : Region} (hr : r ∈ SegWalk.segPoolRegions) :
    r ∈ SegRun.walkConsts ++ HashTable.poolRegions SegWalk.segConsts :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr)))

theorem pools_w {S : Nat} (hS : S + workerFrame + 8 ≤ 0x40000000) {hi : Nat} (hhi : hi ≤ 1) : (∀ l ∈ [SegWalk.overPoolLabel, SegWalk.linkPoolLabel],
      BytesAt (wwm hi).dmem (addrOf l) SegWalk.poolBytes ∧ (addrOf l).toNat % 16 = 0) ∧
    BytesAt (wwm hi).dmem (addrOf SegWalk.unwrittenLabel) (List.replicate 32 0) ∧
    HashTable.PoolsAt (wwm hi).dmem SegWalk.cachePools ∧
    ProverAsm.Statement.TranscriptTier.Disjoint (HashTable.poolRegions SegWalk.cachePools) ∧
    (∀ r ∈ SegWalk.poolRegions ++ HashTable.poolRegions SegWalk.cachePools,
      ConstArea wσ (wwm hi) (S + workerFrame) r.1 r.2) ∧
    ConstArea wσ (wwm hi) (S + workerFrame) (addrOf Args.emptyGroupLabel) 16 ∧
    GotApart (addrOf Args.emptyGroupLabel) 16 := by
  have eg : (addrOf Args.emptyGroupLabel, 16) ∈ SegRun.walkConsts ++ HashTable.poolRegions SegWalk.segConsts :=
    List.mem_append_left _ SegWalk.Kit.group_mem_walkConsts
  refine ⟨fun l hl ↦ ?_, ?_, fun q hq ↦ ?_, ?_, fun r hr ↦ (constOk hS hhi (segPool_mem
    (List.mem_append_left _ hr))).1, (constOk hS hhi eg).1, (constOk hS hhi eg).2.1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · rw [addr_overPool]; exact ⟨wkBytes (j := 31) (by omega) (by omega) rfl (by decide), by decide⟩
    · rw [addr_linkPool]; exact ⟨wkBytes (j := 32) (by omega) (by omega) rfl (by decide), by decide⟩
  · rw [addr_unwritten]; exact wkBytes (j := 33) (by omega) (by omega) rfl (by decide)
  · simp only [SegWalk.cachePools, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show BytesAt wmem (addrOf SegWalk.cachePoolLabel) _ ∧ (addrOf SegWalk.cachePoolLabel).toNat % 16 = 0
      rw [addr_cachePool]; exact ⟨wkBytes (j := 34) (by omega) (by omega) rfl (by decide), by decide⟩
    · show BytesAt wmem (addrOf SegWalk.cacheRehashPoolLabel) _ ∧
        (addrOf SegWalk.cacheRehashPoolLabel).toNat % 16 = 0
      rw [addr_cacheRehashPool]
      exact ⟨wkBytes (j := 35) (by omega) (by omega) rfl (by decide), by decide⟩
  · show ProverAsm.Statement.TranscriptTier.Disjoint
      [(addrOf SegWalk.cachePoolLabel, _), (addrOf SegWalk.cacheRehashPoolLabel, _)]
    rw [addr_cachePool, addr_cacheRehashPool]
    unfold ProverAsm.Statement.TranscriptTier.Disjoint Apart NoWrap
    decide

theorem roOff_w {S : Nat} (hS : S + workerFrame + 8 ≤ 0x40000000) {hi : Nat} (hhi : hi ≤ 1) : ConstsOffTable ∧ ∀ tb, DlogTableAt wσ (wwm hi).dmem tb →
    OffTable tb SegWalk.walkRo := by
  refine ⟨constsOffTable_w, fun tb htb r hr ↦ ?_⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · rw [dlog_none htb]
    exact offTable_of (rs := [(addrOf vtableLabel + 32#64, 8)]) (fun r' hr' ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      subst hr'
      obtain ⟨j, h1, h2, hs⟩ := constRegs_sec _
        (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      exact ⟨j, by omega, by omega, hs⟩) _ (List.mem_singleton_self _)
  · exact (constOk hS hhi (segPool_mem hr)).2.2.2 tb htb r (List.mem_singleton_self _)

theorem segConsts_w {S : Nat} (hS : S + workerFrame + 8 ≤ 0x40000000) {hi : Nat} (hhi : hi ≤ 1) : HashTable.PoolsAt (wwm hi).dmem SegWalk.segConsts ∧
    ∀ r ∈ HashTable.poolRegions SegWalk.segConsts, ConstArea wσ (wwm hi) (S + workerFrame) r.1 r.2 := by
  refine ⟨fun q hq ↦ ?_, fun r hr ↦ (constOk hS hhi (List.mem_append_right _ hr)).1⟩
  simp only [SegWalk.segConsts, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · show BytesAt wmem (addrOf ".LCPI520_1") _ ∧ (addrOf ".LCPI520_1").toNat % 16 = 0
    rw [addr_segConst]
    exact ⟨wkBytes (j := 36) (by omega) (by omega) rfl (by decide), by decide⟩
  · show BytesAt wmem (addrOf HashTable.linksPoolLabel) _ ∧
      (addrOf HashTable.linksPoolLabel).toNat % 16 = 0
    rw [addr_linksRehashPool]; exact linkPool_w (k := 1) (by decide) rfl (by decide)
  · show BytesAt wmem (addrOf SegWalk.overRehashPoolLabel) _ ∧
      (addrOf SegWalk.overRehashPoolLabel).toNat % 16 = 0
    rw [addr_overRehashPool]; exact linkPool_w (k := 2) (by decide) rfl (by decide)

theorem errConsts_w {S : Nat} (hS : S + workerFrame + 8 ≤ 0x40000000) {hi : Nat} : ErrConstsAt wσ (wwm hi) (S + workerFrame) ∧
    ∀ tb, DlogTableAt wσ (wwm hi).dmem tb → OffTable tb errConstRegions := by
  refine ⟨errConstsAt (by omega), fun tb htb ↦ ?_⟩
  rw [dlog_none htb]
  exact offTable_of fun r hr ↦ by
    obtain ⟨j, hj1, hj2, hs⟩ := errConstRegions_sec r hr
    exact ⟨j, by omega, by omega, hs⟩

/-- `KECCAK`'s tables: `walkConsts`' bytes in sections `7`–`9`, read-only data off `TABLE`. -/
theorem keccakConsts_w {S : Nat} (hS : S + workerFrame + 8 ≤ 0x40000000) {hi : Nat} (hhi : hi ≤ 1) :
    KeccakConsts (wwm hi).dmem ∧
      (∀ r ∈ SegRun.keccakRoRegions, ConstArea wσ (wwm hi) (S + workerFrame) r.1 r.2) ∧
      ∀ tb, DlogTableAt wσ (wwm hi).dmem tb → OffTable tb SegRun.keccakRoRegions := by
  have km : ∀ {r : Region}, r ∈ SegRun.keccakRoRegions →
      r ∈ SegRun.walkConsts ++ HashTable.poolRegions SegWalk.segConsts := fun hr ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ hr)))
  refine ⟨by rw [wwm_dmem]; exact Witness.walkConsts.2.2.2.2.1, fun r hr ↦ (constOk hS hhi (km hr)).1,
    fun tb htb r hr ↦ (constOk hS hhi (km hr)).2.2.2 tb htb r (List.mem_singleton_self _)⟩

theorem roApart_w {S : Nat} (hS : S + workerFrame + 8 ≤ 0x40000000) {hi : Nat} (hhi : hi ≤ 1) : ∀ r ∈ SegRun.walkConsts ++ HashTable.poolRegions SegWalk.segConsts, ∀ q, InRange r.1 r.2 q →
    ¬ WorkerT wS wPred wBs wkE.base (reg (wwm hi) .rsi).toNat (reg (wwm hi) .rdx).toNat wPg 2 wHp.ptr q ∧
      ¬ wwKit.reads q := by
  rw [wwm_lo, wwm_hi hhi]
  exact fun r hr ↦ (constOk hS hhi hr).2.2.1

theorem sites_w {S : Nat} (hS : S + workerFrame + 8 ≤ 0x40000000) {hi : Nat} (hhi : hi ≤ 1) : ∃ prog : Nat, WordAt (wwm hi).dmem (wkE.pl + 72#64) 8 prog ∧
    SegWalk.SitesAt (wwm hi).dmem (BitVec.ofNat 64 prog) ∧
    ∀ q, (InRange (wkE.pl + 72#64) 8 q ∨ SegWalk.sitesFoot (wwm hi).dmem (BitVec.ofNat 64 prog) q) →
      ¬ wσ.own q ∧ ¬ WorkerT wS wPred wBs wkE.base (reg (wwm hi) .rsi).toNat (reg (wwm hi) .rdx).toNat
        wPg 2 wHp.ptr q ∧
      ¬ InRegions ((wkE.ga, gpowBytes) :: wwKit.gBlocks (wwm hi).dmem wkE.ga wS.1.g) q ∧
      (∀ tb, DlogTableAt wσ (wwm hi).dmem tb → ¬ TableMem tb q) ∧
      ¬ scratchRet (wwm hi) (S + workerFrame) q := by
  rw [wwm_lo, wwm_hi hhi]
  refine ⟨progA, dataWord (o := 0x648) (by waddr) (by omega) (by decide) (by decide),
    sitesAt (d := wmem) fun _ _ ↦ rfl, fun q hq ↦ ?_⟩
  have hl : planA ≤ q.toNat ∧ q.toNat < planA + 0x200 := by
    rcases hq with h | h
    · have := toNat_of_inRange (by waddr) h
      waddr
    · exact wReads_iff.mp (sitesReads wKit_shared q h)
  refine ⟨offOwn (.inr (.inl (by waddr))), fun hw ↦ ?_, fun ⟨r, hr, hin⟩ ↦ ?_, fun tb htb ht ↦ ?_,
    offStk_w hS (by waddr)⟩
  · rcases workerT_loc hhi hw with h | h <;> waddr
  · rcases List.mem_cons.mp hr with rfl | hr
    · have := toNat_of_inRange (by waddr) hin
      waddr
    · have := inBlk_toNat (gBlocks_inBlk ⟨r, hr, hin⟩)
      waddr
  · rw [dlog_none htb] at ht
    have := table_bytes ht
    waddr

theorem empty_w' {hi : Nat} : WordAt (wwm hi).dmem (addrOf Args.emptyTableLabel) 8 (addrOf Args.emptyGroupLabel).toNat ∧
    WordAt (wwm hi).dmem (addrOf Args.emptyTableLabel + 8#64) 8 0 ∧
    WordAt (wwm hi).dmem (addrOf Args.emptyTableLabel + 16#64) 8 0 ∧
    WordAt (wwm hi).dmem (addrOf Args.emptyTableLabel + 24#64) 8 0 := by
  rw [addr_emptyTable, addr_emptyGroup]
  have z : ∀ o, 8 ≤ o → o + 8 ≤ 32 → WordAt wmem (A (roAddr 24) + BitVec.ofNat 64 o) 8 0 := fun o h1 h2 ↦
    roWord (o := o) (j := 24) (by waddr) (by decide) (by omega) (by decide) fun i hi ↦ by
      rw [roByte_24, ite_eq_right (by omega)]; simp [wb]
  refine ⟨roWord (o := 0) (j := 24) (by waddr) (by decide) (by omega) (lt256 _) fun i hi ↦ ?_,
    z 8 (by omega) (by omega), z 16 (by omega) (by omega), z 24 (by omega) (by omega)⟩
  rw [roByte_24, ite_eq_left (by omega), toNat_A (by decide), Nat.zero_add]

theorem consts_w {hi : Nat} : ∀ q ∈ workerConsts, BytesAt (wwm hi).dmem (addrOf q.1) q.2 := by
  intro q hq
  simp only [workerConsts, Args.argsConsts, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with (rfl | rfl | rfl | rfl | rfl) | rfl
  · rw [addr_emptyGroup]; exact wkBytes (j := 25) (by omega) (by omega) rfl (by decide)
  · rw [addr_mulLookup]; exact wkBytes (j := 26) (by omega) (by omega) rfl (by decide)
  · rw [addr_lanesLookup]; exact wkBytes (j := 27) (by omega) (by omega) rfl (by decide)
  · rw [addr_step]; exact wkBytes (j := 28) (by omega) (by omega) rfl (by decide)
  · rw [addr_seedsPool]; exact wkBytes (j := 29) (by omega) (by omega) rfl (by decide)
  · rw [addr_ownLow]; exact wkBytes (j := 30) (by omega) (by omega) rfl (by decide)

theorem aligned_w : ∀ q ∈ Args.argsConsts, (addrOf q.1).toNat % 16 = 0 := by
  intro q hq
  simp only [Args.argsConsts, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · rw [addr_emptyGroup]; decide
  · rw [addr_mulLookup]; decide
  · rw [addr_lanesLookup]; decide
  · rw [addr_step]; decide
  · rw [addr_seedsPool]; decide

theorem groupPool_w : Apart (addrOf Args.emptyGroupLabel) 16 (addrOf Args.seedsPoolLabel) 16 := by
  rw [addr_emptyGroup, addr_seedsPool]; unfold Apart; decide

/-- **The segment worker's precondition holds** on the witness, for the segments `0..hi`
(`hi ≤ 1`) and any stack budget `S` the witness's stack holds. -/
theorem workerPre_sat {S : Nat} (hS : S + workerFrame + 8 ≤ 0x40000000) {hi : Nat} (hhi : hi ≤ 1) : WorkerPre wwKit wrt S wσ wPlan wS wPred wBs wkE wHd wHd wHd wHp wHs wHcv
    wEs 1 wPg 2 (wwm hi) where
  rt := rtPre' (wwm_dmem hi) (wwm_rsp hi) (by omega)
  df := rfl
  align := by rw [wwm_rsp]; decide
  envReg := rfl
  hi := by rw [wwm_hi hhi]; show hi < 2; omega
  incr i j hij hj := by
    have hj' : j < 2 := hj
    obtain rfl : j = 1 := by omega
    obtain rfl : i = 0 := by omega
    decide
  two := by decide
  env := envAt hi
  bounds := boundsAt
  pred := predAt
  args := argsAt
  nodup := List.nodup_nil
  offs _ h := by simp [wPred] at h
  fits := by decide
  pages := wkPagesAt
  pageCount := rfl
  owned := owned_w hhi
  page := pageAt
  pageNoWrap i hi := by unfold NoWrap; waddr
  pagesApart i hi j hj hij := by unfold Apart; waddr
  parLo := parLoAt
  streams := streamsAt
  stream i hi := by
    obtain rfl : i = 0 := by rw [wS_streams_size] at hi; omega
    exact ⟨wkStreamAt, entriesAt_w⟩
  names i hi := by
    obtain rfl : i = 0 := by rw [wS_streams_size] at hi; omega
    exact wkStreamNameIn _
  counts := countsAt
  countsLow := by decide
  countsLen := by decide
  streamsLen := Nat.zero_le _
  planWF := ⟨fun _ _ h ↦ absurd h (by simp [wPlan]), fun _ _ h ↦ absurd h (by simp [wPlan]),
    fun _ _ h ↦ absurd h (by simp [wPlan])⟩
  readsOk := readsOk_ww
  gLive := gLive_w
  pagesOk := pagesOk_w hS
  shared := shared_w
  cells _ _ _ _ hk _ := cellAt_page hk
  rOk := rOk_w hS hhi
  rNoWrap := rNoWrap_w
  readsTable tb htb q hq ht := by
    obtain ⟨r, hr, hin⟩ := hq
    obtain rfl := dlog_none htb
    rcases ht with ht | ⟨_, h, -⟩
    · exact ProverAsm.Runtime.not_both_of_apart (readsTable_w none htb r hr).1
        (rNoWrap_w r hr) htb.2.1 hin ht
    · cases h
  empty := empty_w'
  consts := consts_w
  aligned := aligned_w
  groupPool := groupPool_w
  wMapped _ _ := by rw [wwm_dmem, wmem_get]; rfl
  ownApart := ownApart_w hhi
  wOk := wOk_ww hS hhi
  wGot := wGot_ww hhi
  slotsLow := by
    rw [wwm_hi hhi]
    have h : wkE.base.toNat + outBytes * 2 < 2 ^ 63 := by decide
    unfold outBytes at h ⊢
    omega
  table := table_w hS hhi
  hints := ⟨hintsConsts (by omega), vtableAt,
    vtableOffStack (by omega)⟩
  pools := pools_w hS hhi
  roOff := roOff_w hS hhi
  segConsts := segConsts_w hS hhi
  kitRo _ h := h
  kitGroup _ hq := ⟨_, SegWalk.Kit.group_mem_walkConsts, hq⟩
  errConsts := errConsts_w hS
  keccakConsts := keccakConsts_w hS hhi
  roApart := roApart_w hS hhi
  jt := jt_w hS hhi
  sites := sites_w hS hhi


/-! ## Room for the walks -/

/-- A segment's memory of unwritten cells, with no seed and an empty overlay: `slot` gives an
unwritten cell, its own or the one `over` enters. -/
theorem slot_unwritten {T : Type} (s : ProverAsm.Model.Segments.SegMem T)
    (hm : ∀ i, s.mem.cells i = Cell.unwritten) (hs : s.seg.seeds = [])
    (ho : ∀ i, s.seg.overlay i = none) (k : Nat) : (s.slot k).1 = Cell.unwritten := by
  unfold ProverAsm.Model.Segments.SegMem.slot
  split
  · exact hm k
  · cases hf : s.foreign k <;>
      simp [ProverAsm.Model.Segments.SegMem.over, ProverAsm.Model.Segments.SegMem.fresh,
        ProverAsm.Model.Segments.SegMem.abandon, hf, ho, hs, hm]

/-- **`WorkerRoom`**: every segment starts from `wS`'s unwritten cells (`wPred` has no argument,
so no seed), each of count `0`, and `cellBumps` bumps for each of `maxSteps` steps stay below `2^32`. -/
theorem workerRoom (m : MachineData) : WorkerRoom wPlan wS wPred wBs m := by
  intro c _ _
  have hm : ∀ i, (segInit wS wPred wBs c).1.1.cells i = Cell.unwritten := fun i ↦ by
    unfold segInit
    dsimp only
    split <;> rfl
  have hu := slot_unwritten
    (⟨(segInit wS wPred wBs c).1.1, (segInit wS wPred wBs c).2.2.1⟩ : ProverAsm.Model.Segments.SegMem GPow)
    hm rfl (fun _ ↦ rfl)
  intro k
  show (ProverAsm.Model.Segments.SegMem.slot
      ⟨(segInit wS wPred wBs c).1.1, (segInit wS wPred wBs c).2.2.1⟩ k).1.count +
      ProverAsm.Model.Execute.cellBumps *
        (ProverAsm.Model.Execute.maxSteps - (segInit wS wPred wBs c).2.1.steps) < 2 ^ 32
  rw [hu k]
  exact Nat.lt_of_le_of_lt
    (Nat.add_le_add_left (Nat.mul_le_mul_left ProverAsm.Model.Execute.cellBumps (Nat.sub_le _ _)) _)
    (by decide)

/-- **The empty range** (`lo = hi = 0`): `WorkerSpec`'s precondition, `WorkerPre` and
`WorkerRoom`, holds. -/
theorem workerPre_empty {S : Nat} (hS : S + workerFrame + 8 ≤ 0x40000000) :
    WorkerPre wwKit wrt S wσ wPlan wS wPred wBs wkE wHd wHd wHd wHp wHs wHcv wEs 1 wPg 2
      (wwm 0) ∧ WorkerRoom wPlan wS wPred wBs (wwm 0) :=
  ⟨workerPre_sat hS (Nat.zero_le _), workerRoom _⟩

/-- **One segment** (`0..1`): `WorkerSpec`'s precondition, `WorkerPre` and `WorkerRoom`, holds,
the range not empty and the segment owning the cell `LOW` in the second page, which it writes with
its slot. -/
theorem workerPre_one {S : Nat} (hS : S + workerFrame + 8 ≤ 0x40000000) :
    WorkerPre wwKit wrt S wσ wPlan wS wPred wBs wkE wHd wHd wHd wHp wHs wHcv wEs 1 wPg 2
      (wwm 1) ∧ WorkerRoom wPlan wS wPred wBs (wwm 1) :=
  ⟨workerPre_sat hS (Nat.le_refl _), workerRoom _⟩

/-- The one segment's range is not empty, and it owns a cell of the pages. -/
theorem one_owns : (reg (wwm 1) .rsi).toNat < (reg (wwm 1) .rdx).toNat ∧
    ∃ k < pageCells * 2, segOwn (seg0 wS wPred wBs 0) k = true :=
  ⟨by rw [wwm_lo, wwm_hi (Nat.le_refl _)]; decide, ⟨_, by decide, seg0_own.mpr rfl⟩⟩

#guard_axioms workerPre_empty
#guard_axioms workerPre_one
#guard_axioms workerRoom

end ProverX64V3Clmul.Execute.WalkMem.Witness

end
