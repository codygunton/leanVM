module

public import ProverAsm.Runtime.X64.DrainCause
public import ProverAsm.Runtime.BlocksSite
public import ProverAsm.Runtime.ClaimAlloc
public import ProverAsm.Witness.X64.Tramp.Run.Claim
public import ProverAsm.Witness.X64.Lanes.Spec
public import ProverAsm.Witness.X64.Linear.Spec

/-!
# `run`'s dispatch from the pool's one contract (x86-64)

`run_claim`: each claim of `witness::run`'s trampoline runs confined to its bytes and its blocks, holds no block at its return, and
leaves the column's blocks of its tasks the model's (`runVal`), with the pieces' contracts from the placements of the `lanes` closure
(`lanes_spec`) and of `positions::linear` (`linear_in`). `run_dispatch`: the dispatch of `run`'s job under `DrainSpecMachine`, from the
opening of the dispatch to the end of the site's wait. `run_end`: then each byte outside `drain`'s unstated bytes is the column's model
byte or as at `drain`'s call. `run_kept`: a block live at the dispatch and no scratch line is live after it and no scratch line.

The job (`RunEnv`): the environment's words (`RunEnv.ws`, no extent), the column, the padding lanes, the inputs and the model's shape.
Its invariant (`RunEnv.Inv`) is `SiteInv` of the words, the regions that the trampoline reads (`RunEnv.rs`: the inputs, the padding
lanes, the constants) and the column, with the padding lanes holding the model's padding block and the constants at their labels.
`RunEnv.Ok` is what does not depend on memory: the regions do not wrap and are apart, the model's shape, the stacks. A claim reads
`RunEnv.Rd` and the column's blocks of its tasks, which alone it writes (`blocksW`). It calls the allocator four times for each of its
tasks below `written` (`RunEnv.calls`).

Only the job without an extent (`runWords … none`, the capacity word `-1`) is proved. The prover calls `run` through
`Witness::write_committed` alone (`lean_vm_core`'s `keccak.rs`), which passes `None`. `Witness::generate`, which passes an extent, is
called only from tests and benches. The trampoline's extent path (directives `514` to `549` and `594` to `638`, the rounds' stores into
the slots) is therefore never reached from the prover.
-/

namespace ProverAsm.Witness.X64.Tramp.Run

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.Lanes (LanesSpec Table tableAddr TablesIn InTables)
open ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0

@[expose] public section

/-- **`run`'s job**: the environment's words, the inputs, the column, the padding lanes, the
model's shape. -/
structure RunEnv where
  data : BitVec 64
  c : BitVec 64
  w : BitVec 64
  dp : BitVec 64
  sl : BitVec 64
  cp : BitVec 64
  pd : BitVec 64
  inp : BitVec 64
  col : BitVec 64
  pad : BitVec 64
  written : Nat
  depth : Nat
  nInputs : Nat
  n : Nat
  slots : Nat
  padLen : Nat
  nBlocks : Nat
  shape : ProverAsm.Model.KeccakGkr.Witness.Shape

namespace RunEnv

variable (e : RunEnv)

/-- The padding lanes' words that the claims read: none without a task past the inputs. -/
def padWords : Nat := if e.written < e.nBlocks then e.padLen else 0

/-- The environment's words (no extent). -/
def ws : List (BitVec 64 × Nat) :=
  runWords e.data e.c e.w e.dp e.sl e.cp e.pd e.written e.depth e.nInputs e.n e.slots e.inp e.col
    e.pad e.padLen none

section
variable [Host]

/-- The regions the trampoline reads: the inputs, the padding lanes, the constants. -/
def rs : List (BitVec 64 × Nat) :=
  [(e.inp, 200 * e.nInputs), (e.pad, 8 * e.padWords)] ++
    rdTables.map fun t ↦ (tableAddr t, t.2.1.length)

end

/-- The buffer it writes: the column. -/
def bufs : List Buf := [colBuf e.col e.slots e.nBlocks]

/-- The column's bytes. -/
def colBytes : Nat := 8 * (e.slots * e.n)

/-- The padding lanes, if a task is past the inputs, hold the model's padding block. -/
def PadIn (d : DataMem) : Prop :=
  e.written < e.nBlocks → ∀ s < e.slots, ∀ i < 512,
    WordAt d (e.pad + BitVec.ofNat 64 (8 * (512 * s + i))) 8
      ((ProverAsm.Model.KeccakGkr.Witness.blockLanesInto e.shape.depth #[] none
        ⟨fun _ ↦ 0, fun _ ↦ 0⟩).col (s * 512 + i)).toNat

section
variable [Host]

/-- **The job's invariant**: `SiteInv`, the padding lanes, the constants. -/
def Inv (d : DataMem) : Prop :=
  SiteInv e.ws e.rs e.bufs d ∧ e.PadIn d ∧ TablesIn d rdTables

/-- The job's bytes. -/
def J : BitVec 64 → Prop := SiteJ e.ws e.rs e.bufs

end

/-- The claims' effect: the column's blocks, the model's values of the inputs. -/
def eff : Claim → DataMem → DataMem :=
  blocksEff (bufsRanges e.bufs) (decodeInputs e.inp e.nInputs) (runVal e.shape e.col)

section
variable [Host]

/-- **What does not depend on memory**: the stacks, the regions not wrapping and apart, the model's
shape. -/
structure Ok (S S' : Nat) : Prop where
  big : S' + 1400 ≤ S
  linStack : ProverAsm.Statement.Keccak.linearStack ≤ S'
  noWrap : ∀ q ∈ e.ws, NoWrap q.1 8
  closure : NoWrap e.c 56
  pdNoWrap : NoWrap e.pd 16
  cpNoWrap : NoWrap e.cp 24
  hn : e.n = 512 * e.nBlocks
  colNoWrap : NoWrap e.col (8 * (e.slots * e.n))
  slotsPos : 0 < e.slots
  padOk : e.written < e.nBlocks → e.padLen = 512 * e.slots ∧ NoWrap e.pad (8 * e.padLen) ∧
    Apart e.col (8 * (e.slots * e.n)) e.pad (8 * e.padLen)
  padNe : e.written < e.nBlocks → e.pad ≠ 0
  inpNoWrap : NoWrap e.inp (200 * e.nInputs)
  inpCol : ∀ p, InRange e.inp (200 * e.nInputs) p → ¬ InRange e.col (8 * (e.slots * e.n)) p
  tabCol : ∀ p, InTables rdTables p → ¬ InRange e.col (8 * (e.slots * e.n)) p
  valid : e.shape.Valid
  slots_eq : e.slots = e.shape.slots
  depth_eq : e.depth = e.shape.depth
  n_eq : e.n = e.shape.n
  nBlocks_eq : e.nBlocks = e.shape.nBlocks
  written_eq : e.written = (e.nInputs + 511) / 512

end

/-- **What a claim reads** but the column's blocks of its tasks: the environment's words, the inputs, the padding lanes, the constants. -/
def Rd [Host] (p : BitVec 64) : Prop := (∃ w ∈ e.ws, InRange w.1 8 p) ∨ ∃ r ∈ e.rs, InRange r.1 r.2 p

/-- A claim's calls of the allocator. -/
def calls (cl : Claim) : Nat := 4 * (min cl.stop e.written - cl.start)

/-- **A claim of the job**, as the cut proof's `Ctx`. -/
def ctx (m : MachineData) (rt : Runtime) (S S' : Nat) (R W : BitVec 64 → Prop) (cl : Claim) : Ctx where
  m0 := m
  rt := rt
  S := S
  S' := S'
  R := R
  W := W
  start := cl.start
  stop := cl.stop
  data := e.data
  c := e.c
  w := e.w
  dp := e.dp
  sl := e.sl
  cp := e.cp
  pd := e.pd
  inp := e.inp
  col := e.col
  pad := e.pad
  written := e.written
  depth := e.depth
  nInputs := e.nInputs
  n := e.n
  slots := e.slots
  padLen := e.padLen
  nBlocks := e.nBlocks
  shape := e.shape

end RunEnv

section
variable [Host] {k : Nat} {e : RunEnv} {S S' : Nat}

omit [Host] in
theorem colBuf_size (hn : e.n = 512 * e.nBlocks) :
    (colBuf e.col e.slots e.nBlocks).size = 8 * (e.slots * e.n) := by
  simp only [Buf.size, colBuf, hn]

omit [Host] in
/-- A byte of block `t`'s words of the column is in block `t`'s ranges of the job's buffer. -/
theorem colBlock_ranges (hn : e.n = 512 * e.nBlocks) {t : Nat} (ht : t < e.nBlocks) {p : BitVec 64}
    (h : ColBlock e.col e.n e.slots t p) : InRanges (bufsRanges e.bufs t) p := by
  obtain ⟨s, hs, hp⟩ := h
  refine inRanges_bufs.mpr ⟨_, List.mem_singleton_self _, ?_⟩
  simp only [Buf.ranges, colBuf, ht, ↓reduceIte, strideRanges]
  exact ⟨_, List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩, by rw [← hn]; exact hp⟩

/-- A byte of the padding lanes is not the column's. -/
theorem RunEnv.Ok.padByte (he : e.Ok S S') {j : Nat} (hj : j < 8 * e.padWords) :
    ¬ InRange e.col (8 * (e.slots * e.n)) (e.pad + BitVec.ofNat 64 j) := by
  unfold RunEnv.padWords at hj
  split at hj
  · rename_i hw
    obtain ⟨-, h2, h3⟩ := he.padOk hw
    exact Round.not_inRange_apart h3 he.colNoWrap h2 hj
  · omega

omit [Host] in
/-- A byte of the padding lanes' word `512·s + i`. -/
theorem padWord_lt (hpl : e.padLen = 512 * e.slots) {s i j : Nat} (hs : s < e.slots) (hi : i < 512)
    (hj : j < 8) : 8 * (512 * s + i) + j < 8 * e.padLen := by
  rw [hpl]; omega

omit [Host] in
/-- The column as the job's buffer. -/
theorem RunEnv.Ok.bufsOk [Host] (he : e.Ok S S') : BufsOk e.bufs := by
  have hsize := colBuf_size he.hn
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb b' hb' hne ↦ ?_⟩ <;>
    simp only [RunEnv.bufs, List.mem_singleton] at hb
  · subst hb; rw [hsize]; exact he.colNoWrap
  · subst hb; exact (by decide : 0 < 512)
  · subst hb; exact (by decide : 8 * 512 ≤ 2 ^ 64)
  · simp only [RunEnv.bufs, List.mem_singleton] at hb'; subst hb hb'; exact absurd rfl hne

/-- **What a claim reads is off the column**, the environment's words by the job's invariant. -/
theorem RunEnv.Ok.rd_off (he : e.Ok S S') {d : DataMem} (hinv : e.Inv d) {p : BitVec 64} (h : e.Rd p) :
    ¬ InRange e.col (8 * (e.slots * e.n)) p := by
  rcases h with ⟨w, hw, h⟩ | ⟨r, hr, h⟩
  · obtain ⟨o, hj⟩ := eq_add_of_inRange h
    have := hinv.1.apart w hw _ (List.mem_singleton_self _) _ hj
    rw [show (colBuf e.col e.slots e.nBlocks).size = _ from colBuf_size he.hn] at this
    rw [o]; exact this
  · simp only [RunEnv.rs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hr
    rcases hr with (rfl | rfl) | ⟨t, ht, rfl⟩
    · exact he.inpCol p h
    · obtain ⟨o, hj⟩ := eq_add_of_inRange h
      rw [o]; exact he.padByte hj
    · exact he.tabCol p ⟨t, ht, h⟩

/-- **The job's blocks**: each task writes its block of the column, and reads what `RunEnv.Rd` says. -/
theorem RunEnv.Ok.blocksOk (he : e.Ok S S') {cell : BitVec 64} {d : DataMem} (hinv : e.Inv d)
    (hcell : ∀ i < 8, ¬ InRange e.col (8 * (e.slots * e.n)) (cell + BitVec.ofNat 64 i) ∧ ¬ e.Rd (cell + BitVec.ofNat 64 i)) :
    BlocksOk (bufsRanges e.bufs) (decodeInputs e.inp e.nInputs) e.Rd cell := by
  have hsize := colBuf_size he.hn
  refine blocksOk_bufs he.bufsOk (fun b hb p h hr ↦ ?_) (fun d d' h ↦ decodeInputs_congr e.inp (by
    have := he.inpNoWrap; unfold NoWrap at this; omega) d d' fun p hp ↦ h p (.inr ⟨(e.inp, 200 * e.nInputs), by simp [RunEnv.rs], hp⟩)) (fun b hb i hi h ↦ ?_)
    fun i hi ↦ (hcell i hi).2
  all_goals
    simp only [RunEnv.bufs, List.mem_singleton] at hb
    subst hb
    rw [hsize] at h
  · exact he.rd_off hinv hr h
  · exact (hcell i hi).1 h

/-- The invariant holds in each memory that has the bytes that a claim reads, the job's bytes mapped. -/
theorem RunEnv.inv_of_agree {d d' : DataMem} (hpl : e.written < e.nBlocks → e.padLen = 512 * e.slots) (h : e.Inv d) (hag : ∀ p, e.Rd p → d'.get? p = d.get? p)
    (hm : ∀ p, e.J p → (d'.get? p).isSome) : e.Inv d' := by
  obtain ⟨hsi, hpad, htab⟩ := h
  refine ⟨⟨fun w hw ↦ (hsi.words w hw).of_agree fun i hi ↦ hag _ (.inl ⟨w, hw, inRange_add hi⟩),
    fun r hr i hi ↦ hm _ (.inr (.inr ⟨r, hr, inRange_add hi⟩)), fun b hb i hi ↦ hm _ (.inl ⟨b, hb, inRange_add hi⟩), hsi.apart⟩,
    fun hw s hs i hi ↦ (hpad hw s hs i hi).of_agree fun j hj ↦ ?_, fun t ht ↦ ⟨fun i hi ↦ ?_, (htab t ht).2⟩⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hag _ (.inr ⟨(e.pad, 8 * e.padWords), by simp [RunEnv.rs], inRange_add (by
      rw [RunEnv.padWords, ite_eq_left hw]; exact padWord_lt (hpl hw) hs hi hj)⟩)
  · rw [hag _ (.inr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩), inRange_add hi⟩)]
    exact (htab t ht).1 i hi

/-- **A claim's `Ok`**, from the job's facts and the claim's precondition. -/
theorem RunEnv.ok (he : e.Ok S S') {rt : Runtime} (hbud : rt.budget + 1328 ≤ S') (hgot : ∀ p, e.J p → GotApart p 1) {T : Nat}
    {vt cell tb : BitVec 64} {ids : Prop} {cl : Claim} (hcl : ClaimOf T e.nBlocks cl) {m : MachineData}
    (hpre : ClaimPre S (forEachJob runTrampoline e.data vt e.nBlocks) cell e.Inv e.J (fun _ _ ↦ True) cl m) (hgs : GotSeen m S) :
    _root_.ProverAsm.Witness.X64.Tramp.Run.Ok (e.ctx m rt S S' (RdNum ids tb e.Rd) (blocksW (bufsRanges e.bufs) cl) cl) := by
  obtain ⟨hrdi, hrsi, hrdx, hst, hal, hJ, -, ⟨hsi, hpadIn, htab⟩, -, hdf⟩ := hpre
  have hsize := colBuf_size he.hn
  have hcolJ : ∀ p, InRange e.col (8 * (e.slots * e.n)) p → e.J p := fun p h ↦
    .inl ⟨_, List.mem_singleton_self _, by rw [hsize]; exact h⟩
  have hoff : ∀ p, e.Rd p →
      ¬ scratchRet m S p ∧ (e.ctx m rt S S' (RdNum ids tb e.Rd) (blocksW (bufsRanges e.bufs) cl) cl).Off p := fun p h ↦
    ⟨fun hs ↦ hJ p hs (.inr h), fun hn ↦ hn (.inl (.inl h)), hgot p (.inr h)⟩
  have hw : ∀ q ∈ e.ws, ∀ i < 8, e.Rd (q.1 + BitVec.ofNat 64 i) := fun q hq i hi ↦ .inl ⟨q, hq, inRange_add hi⟩
  have hinp : (e.inp, 200 * e.nInputs) ∈ e.rs := by simp [RunEnv.rs]
  have hpad : (e.pad, 8 * e.padWords) ∈ e.rs := by simp [RunEnv.rs]
  have htabR : ∀ p, InTables rdTables p → e.Rd p := fun p ⟨t, ht, h⟩ ↦
    .inr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩), h⟩
  exact
    { rdi := hrdi, rsi := hrsi, rdx := hrdx, claim := hcl.1, stack := hst, align := hal,
      big := he.big, budget := hbud, words := hsi.words, noWrap := he.noWrap,
      wordsOff := fun q hq i hi ↦ (hoff _ (hw q hq i hi)).1, closure := he.closure, got := hgs,
      offWords := fun q hq i hi ↦ (hoff _ (hw q hq i hi)).2, df := hdf, hn := he.hn, stopLe := hcl.2.1,
      colNoWrap := he.colNoWrap,
      wordsCol := fun q hq i hi h ↦ hsi.apart q hq _ (List.mem_singleton_self _) i hi
        (by rw [hsize]; exact h),
      colOff := fun p h ↦ ⟨fun hs ↦ hJ p hs (hcolJ p h), hgot p (hcolJ p h)⟩,
      mineW := fun p ⟨t, h1, h2, h3⟩ ↦ ⟨t, List.mem_range'_1.mpr ⟨h1, by
        have h2' : t < cl.stop := h2
        have := hcl.1; omega⟩, colBlock_ranges he.hn (Nat.lt_of_lt_of_le h2 hcl.2.1) h3⟩,
      colMapped := by
        have := hsi.bufs _ (List.mem_singleton_self _); rw [hsize] at this; exact this,
      slotsPos := he.slotsPos,
      padOk := fun hw ↦ by
        have hw : e.written < e.nBlocks := hw
        rw [RunEnv.padWords, ite_eq_left hw] at hpad
        obtain ⟨h1, h2, h3⟩ := he.padOk hw
        exact ⟨he.padNe hw, h1, h2, hsi.reads _ hpad, h3, fun p h ↦ hoff p (.inr ⟨_, hpad, h⟩), hpadIn hw⟩,
      inpNoWrap := he.inpNoWrap, inpMapped := hsi.reads _ hinp,
      inpOff := fun p h ↦ ⟨(hoff p (.inr ⟨_, hinp, h⟩)).1, (hoff p (.inr ⟨_, hinp, h⟩)).2, he.inpCol p h⟩,
      tables := htab,
      tabOff := fun p h ↦ ⟨(hoff p (htabR p h)).1, (hoff p (htabR p h)).2, he.tabCol p h⟩,
      linStack := he.linStack, pdNoWrap := he.pdNoWrap, cpNoWrap := he.cpNoWrap,
      valid := he.valid, slots_eq := he.slots_eq, depth_eq := he.depth_eq, n_eq := he.n_eq,
      nBlocks_eq := he.nBlocks_eq, written_eq := he.written_eq }

/-- **`run`'s claims run confined and leave no block**: the column's blocks of the claim's tasks hold the model's values. The closure
`lanes` is placed at `kL`, `positions::linear` at `kLin`; `S''` bytes of stack serve the C library's calls. -/
theorem run_claim (hp : Placed code k) {kL kLin S'' : Nat} (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin) (he : e.Ok S (S'' + 1328)) {rt : Runtime} (hbud : rt.budget ≤ S'')
    (hgot : ∀ p, e.J p → GotApart p 1) {T : Nat} {tbs : Nat → BitVec 64} {ids : Prop} {vt cell : BitVec 64}
    {stop : MachineState → Prop} (hstop : ∀ st, ClaimNull (runCalls k) st → stop st) :
    ClaimRunAlloc rt S T tbs ids (forEachJob runTrampoline e.data vt e.nBlocks) cell e.Inv e.J e.eff (blocksW (bufsRanges e.bufs))
      (fun _ ↦ e.Rd) e.calls stop := by
  intro cl hcl m hpre hgs _ _
  have hx := RunEnv.ok (tb := tbs cl.worker) (ids := ids) he (Nat.add_le_add_right hbud 1328) hgot hcl hpre hgs
  have hentry : (forEachJob runTrampoline e.data vt e.nBlocks).entry = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hentry]
  refine AllocGo.mono (fun _ _ h ↦ h) (fun bs st h ↦ ?_) _ _ _ (run_go (tb := tbs cl.worker) hstop hp hx
    (ProverAsm.Witness.X64.Lanes.lanes_spec hpL hbud) (ProverAsm.Witness.X64.Linear.linear_in hpLin))
  obtain ⟨hbs, hpc, hsp, hsv, hdf, hcol⟩ := h
  refine ⟨hbs, hpc, hsp, hsv, hdf, fun p hw ↦ ?_⟩
  have hok : RangesOk (bufsRanges e.bufs) := fun g r hr ↦ by
    obtain ⟨b, hb, hr⟩ := List.mem_flatMap.1 hr
    simp only [RunEnv.bufs, List.mem_singleton] at hb
    subst hb
    unfold Buf.ranges at hr
    split at hr
    · exact strideRanges_ok _ _ _ _ _ (by decide : 8 * 512 ≤ 2 ^ 64) r hr
    · simp at hr
  rw [RunEnv.eff, get?_blocksEff hok, ite_eq_left hw]
  obtain ⟨t, htm, hin⟩ := hw
  rw [List.mem_range'_1] at htm
  obtain ⟨b, hb, hin⟩ := inRanges_bufs.mp hin
  simp only [RunEnv.bufs, List.mem_singleton] at hb
  subst hb
  have hst : cl.stop ≤ e.nBlocks := hcl.2.1
  have hts' : t < cl.stop := by have := hcl.1; omega
  have hcw : e.col.toNat + 8 * (e.slots * (512 * e.nBlocks)) ≤ 2 ^ 64 := by
    have := he.colNoWrap; unfold NoWrap at this; rw [← he.hn]; exact this
  rw [colBlock_bytes (f := colVal (e.ctx m rt S (S'' + 1328) (RdNum ids (tbs cl.worker) e.Rd) (blocksW (bufsRanges e.bufs) cl) cl))
    hcw (Nat.lt_of_lt_of_le hts' hst) (fun s hs i hi ↦ by
      have := hcol t htm.1 hts' s hs i hi
      rwa [show (e.ctx m rt S (S'' + 1328) (RdNum ids (tbs cl.worker) e.Rd) (blocksW (bufsRanges e.bufs) cl) cl).n = 512 * e.nBlocks
        from he.hn] at this) hin]
  rfl

/-- What the job asks does not name the cause of a refused request. -/
theorem RunEnv.Ok.because {S' : Nat} (he : e.Ok S S') (short : Prop) : @RunEnv.Ok e (Host.because short) S S' := by
  because_of he at short

/-- **`run`'s dispatch from the pool's one contract**, from the opening of the dispatch to the end of the site's wait. -/
theorem run_dispatch (hp : Placed code k) {kL kLin S'' : Nat} (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin) (he : e.Ok S (S'' + 1328)) {rt : Runtime} (hbud : rt.budget ≤ S'')
    {T off : Nat} {cell wp vt : BitVec 64} (hd : DrainSpecMachine rt S cell off) {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64}
    {J₀ I stop : MachineState → Prop} (hstop : ∀ st, ClaimNull (runCalls k) st → stop st)
    (hA : DispatchAt rt S T tbs off (forEachJob runTrampoline e.data vt e.nBlocks) cell σ lines wp o m slot priv out J₀ I stop)
    (hinv : e.Inv m.dmem) (hhu : HoleUnmapped m.dmem)
    (hcell : ∀ i < 8, ¬ InRange e.col (8 * (e.slots * e.n)) (cell + BitVec.ofNat 64 i) ∧ ¬ e.Rd (cell + BitVec.ofNat 64 i))
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off (forEachJob runTrampoline e.data vt e.nBlocks) cell σ lines 0 m slot priv stop stk mem)
      e.J (fun _ ↦ e.Rd) (blocksW (bufsRanges e.bufs))) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T (forEachJob runTrampoline e.data vt e.nBlocks) 0 e.eff (LateFree σ wp T tbs) rt σ tbs off lines m
        { m with dmem := st.data.dmem } σ' lines') ∧ Woken T wp σ.thr m.dmem st.data.dmem) o := by
  have hB := he.blocksOk hinv hcell
  have hC : CauseStops (fun short ↦ nullN (fun h ↦ @runCalls h k) (Host.because short)) stop :=
    (CauseStops.null (calls := fun h ↦ @runCalls h k) (fun h ↦ @runCalls_exits h k) fun short hs ↦ .cons (LibSite.vecTo short hs) (.cons (LibSite.vecTo short hs) .nil)).mono hstop
  refine (ClaimRunAlloc.dispatch (ids := False) hd hA (hC.ok hA.stops) (fun short ↦ by
      have h := @run_claim (Host.because short)
      exact h (tbs := tbs) (ids := False) hp hpL hpLin (he.because short) hbud (fun p hp ↦ ((hJ (fun _ ↦ 0) m.dmem).off p hp).2.2.2.2.1) fun _ ↦ .inl) (blocks_confined hB)
    (fun c c' _ _ ha q ⟨g, hg, hq⟩ ↦ ⟨fun ⟨g', hg', hq'⟩ ↦ ?_, hB.apart g q hq⟩) hJ
    (fun c d _ hag hm ↦ RunEnv.inv_of_agree (fun hw ↦ (he.padOk hw).1) hinv (fun q hq ↦ hag q (.inl hq)) hm) hhu
    (fun h ↦ h.elim)).mono fun _ h ↦ h.imp_left hC.drain
  simp only [List.mem_range'_1] at hg hg'
  exact hB.disjoint g g' q (by rcases ha with h | h <;> omega) hq hq'

open Classical in
/-- **Memory after `run`'s dispatch**, but for `drain`'s stack, the pool's counts, `Free` and the runtime's memory: the column is the
model's, every other byte as at `drain`'s call. -/
theorem run_end (he : e.Ok S S') {rt : Runtime} {Sd T off : Nat} {vt cell : BitVec 64} {Free : BitVec 64 → Prop} {σ σ' : RtState}
    {tbs : Nat → BitVec 64} {lines lines' : Nat → BitVec 64 × Nat} {m m' : MachineData} (hinv : e.Inv m.dmem)
    (hcell : ∀ i < 8, ¬ InRange e.col (8 * (e.slots * e.n)) (cell + BitVec.ofNat 64 i) ∧ ¬ e.Rd (cell + BitVec.ofNat 64 i))
    (h : DrainEnd Sd T (forEachJob runTrampoline e.data vt e.nBlocks) 0 e.eff Free rt σ tbs off lines m m' σ' lines') {p : BitVec 64}
    (hp : ¬ (scratch m (Sd + drainFrame) p ∨ (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 p ∨ Counts (reg m .rdi) p) ∨ Free p ∨
      RtMem σ T lines m.dmem p)) :
    m'.dmem.get? p = if InRange e.col (8 * (e.slots * e.n)) p then
      some (runVal e.shape e.col (decodeInputs e.inp e.nInputs m.dmem) p) else m.dmem.get? p := by
  have hB := he.blocksOk hinv hcell
  obtain ⟨⟨cs, d, ht, rfl, hso⟩, -⟩ := (h.post (Keep := True)).inOrder (upToBlocks_eq _) (blocks_commute hB).upTo
  have hcov := bufs_cover (p := p) he.bufsOk (n := (forEachJob runTrampoline e.data vt e.nBlocks).tasks) fun b hb ↦ by
    simp only [RunEnv.bufs, List.mem_singleton] at hb; subst hb; exact le_rfl
  have hiff : (∃ b ∈ e.bufs, InRange b.base b.size p) ↔ InRange e.col (8 * (e.slots * e.n)) p := by
    simp only [RunEnv.bufs, List.mem_singleton, exists_eq_left, colBuf_size he.hn]; rfl
  rw [hso p hp, runClaims_blocks hB ht, get?_blocksLoop hB.ok]
  by_cases hc : InRange e.col (8 * (e.slots * e.n)) p
  · rw [ite_eq_left (hcov.mpr (hiff.mpr hc)), ite_eq_left hc]
  · rw [ite_eq_right fun h' ↦ hc (hiff.mp (hcov.mp h')), ite_eq_right hc]

end

/-- **A block that is live at a dispatch and is no scratch line is live after it and no scratch line there**: a new line is one of the
bytes that the runtime or the old lines had. -/
theorem run_kept [Host] {rt : Runtime} {Sd T c off : Nat} {job : Job} {eff : Claim → DataMem → DataMem} {Free : BitVec 64 → Prop}
    {σ σ' : RtState} {tbs : Nat → BitVec 64} {lines lines' : Nat → BitVec 64 × Nat} {m m' : MachineData} (hla : LiveApart σ m.dmem)
    (htls : TlsScratch σ T tbs off lines m.dmem) (h : DrainEnd Sd T job c eff Free rt σ tbs off lines m m' σ' lines')
    {b : BitVec 64 × Nat} (hb : b ∈ σ.live) (hn : ∀ i < T, b ≠ lineBlock (lines i)) :
    b ∈ σ'.live ∧ ∀ i < T, b ≠ lineBlock (lines' i) := by
  refine ⟨h.step.2.2.2.1 b hb hn, fun i hi e ↦ ?_⟩
  obtain ⟨hm, hw, -, -, hpos, -⟩ := hla.2.2 b hb
  have hin : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 0) := inRange_add hpos
  rcases h.step.2.2.1 i hi _ (by rw [← e]; exact hin) with h1 | h1 | ⟨j, hj, h1⟩
  · exact hla.1 b hb 0 hpos h1
  · have := hm 0 hpos; rw [Option.isNone_iff_eq_none.mp h1] at this; cases this
  · have hl := (htls j hj).2.1 (line_pos h1)
    exact apart_off (live_one hla hb hl (hn j hj)) hw (hla.2.2 _ hl).2.1 hin h1

#guard_axioms run_claim
#guard_axioms run_dispatch
#guard_axioms run_end
#guard_axioms run_kept

end

end ProverAsm.Witness.X64.Tramp.Run
