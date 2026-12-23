module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Call
public import ProverX64V3Clmul.Hints.Words

/-!
# The segment worker (x86-64): between two segments

`Between c cc σ' bl d`: segments `lo` to `cc - 1` of the range ran (`SegDone`), each output that is
`Some` owning the blocks `bl c'` (`Heap`); `bounded_dlog`'s `TABLE` in a state its walks reached
from the entry's (`TabNow`), the blocks of the table they built `bl tabIdx`; the runtime at `σ'`
with those blocks live (`Fr.RtNow`); memory as at the entry but in what the runtime may hand out
(`Heapish`), the stack below the entry's RSP, the done segments' writes (`SegW`: their slots and
own cells) and `TABLE`'s memory at the entry (`TabW`).

- `Between.start`: at the entry, with no segment done;
- `Between.read`: a byte the worker reads (`WorkerR`) is as at the entry;
- `TabNow.keep`: `TABLE` stays across writes off the done footprint (`DoneFoot`);
- `done_keepS`: the done segments' results stay across writes off their own footprint
  (`SegFoot`), which leaves `TABLE` out.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region)
open ProverAsm.Model.Execute (Plan WalkState GPowTable)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable)
open ProverX64V3Clmul.Execute.SegRun

@[expose] public section

variable {T : Type}

/-- Segment `c'`'s writes outside the frame and the heap: its slot and its own cells. -/
def SegW (c : Call T) (c' : Nat) (q : BitVec 64) : Prop :=
  InRange (SegRun.slot c.E.base c') outBytes q ∨ OwnCells (seg0 c.s c.p c.bs c') c.pg c.n q

/-- The index of the blocks of `TABLE`'s table among the outputs' blocks `bl`: above every
segment's, which are below `2 ^ 64`. -/
def tabIdx : Nat := 2 ^ 64

/-- The blocks of the outputs of segments `lo` to `cc - 1`. -/
def segBlocks (bl : Nat → List Region) (lo cc : Nat) : List Region :=
  (List.range' lo (cc - lo)).flatMap bl

/-- The blocks the worker holds after segments `lo` to `cc - 1`: their outputs' (`segBlocks`) and
those of the table their walks built in `TABLE` (`bl tabIdx`). -/
def doneBlocks (bl : Nat → List Region) (lo cc : Nat) : List Region :=
  segBlocks bl lo cc ++ bl tabIdx

/-- **`TABLE`'s memory at the entry**: `TableMem` of its state then, `TABLE`'s bytes and the blocks
of the table built in it. The walks may write it. -/
def Call.TabW [Kraken.Labels] (c : Call T) (q : BitVec 64) : Prop :=
  ∃ tb, Hints.DlogTableAt c.σ c.m0.dmem tb ∧ Hints.TableMem tb q

/-- **`TABLE` now**: in the state `tb` (`DlogTableAt`, the runtime at `σ'`), reached from the
entry's `tb0` (`TableStep`), the blocks of the table built since `bl tabIdx` (`tableNew`). -/
def TabNow [Kraken.Labels] (c : Call T) (σ' : RtState) (bl : Nat → List Region)
    (d : MachineData) : Prop :=
  ∃ tb0 tb, Hints.DlogTableAt c.σ c.m0.dmem tb0 ∧ Hints.DlogTableAt σ' d.dmem tb ∧
    Hints.TableStep tb0 tb ∧ bl tabIdx = Hints.tableNew tb0 tb

/-- The cells segment `c'` owns (`Prediction.Owns`, `SegDone`'s), as bytes. -/
def OwnedCells (c : Call T) (c' : Nat) (q : BitVec 64) : Prop :=
  ∃ k, c.p.Owns (c.bs.getD c' 0) (c.bs.getD (c' + 1) 0) k ∧ InRange (cellAddr c.pg k) cellBytes q

/-- **What the done segments' results read**: their slots and owned cells, their outs' blocks, the
shared reads. A write elsewhere keeps them (`done_keepS`). -/
def SegFoot (c : Call T) (cc : Nat) (bl : Nat → List Region) (q : BitVec 64) : Prop :=
  (∃ c', c.lo ≤ c' ∧ c' < cc ∧ (InRange (SegRun.slot c.E.base c') outBytes q ∨ OwnedCells c c' q)) ∨
    InRegions (segBlocks bl c.lo cc) q ∨ c.K.reads q

/-- **What the worker keeps between segments**: the done segments' footprint (`SegFoot`), the
table's blocks (`bl tabIdx`) and `TABLE`'s memory at the entry (`TabW`). A write elsewhere keeps
the done segments and `TABLE` (`Between.keep`). -/
def DoneFoot [Kraken.Labels] (c : Call T) (cc : Nat) (bl : Nat → List Region) (q : BitVec 64) :
    Prop :=
  (∃ c', c.lo ≤ c' ∧ c' < cc ∧ (InRange (SegRun.slot c.E.base c') outBytes q ∨ OwnedCells c c' q)) ∨
    InRegions (doneBlocks bl c.lo cc) q ∨ c.K.reads q ∨ c.TabW q

/-- **Between two segments**: segments `lo` to `cc - 1` done, each `Some` output owning `bl c'`
(`SegRan`); `TABLE` now (`TabNow`); the runtime at `σ'` with their blocks and the table's live;
memory as at the entry but in `Heapish`, the stack below the entry's RSP, the done segments' writes
and `TABLE`'s memory at the entry. -/
structure Between [GPowTable T] [SharedGPowTable T] [Kraken.Labels] (c : Call T) (cc : Nat)
    (σ' : RtState) (bl : Nat → List Region) (d : MachineData) : Prop where
  rt : c.fr.RtNow σ' (doneBlocks bl c.lo cc) d
  kept : Kept c.m0.dmem d.dmem
  frame : SameOutside c.m0.dmem d.dmem fun q =>
    c.fr.Heapish q ∨ scratch c.m0 (c.S + workerFrame) q ∨
      (∃ c', c.lo ≤ c' ∧ c' < cc ∧ SegW c c' q) ∨ c.TabW q
  done : ∀ c', c.lo ≤ c' → c' < cc → SegRan c.K c.plan c.s c.p c.bs c' c.E.base c.pg (bl c') d.dmem
  table : TabNow c σ' bl d

end

public section

variable {T : Type}

/-- A word whose bytes are unchanged. -/
theorem wordAt_of_same {d d' : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (he : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    WordAt d' a n v := by
  refine ⟨fun i hi ↦ by rw [he i hi]; exact h.1 i hi, ?_⟩
  rw [← h.2]
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [he i (List.mem_range.mp hi)]

theorem mem_segBlocks {bl : Nat → List Region} {lo cc : Nat} {b : Region} :
    b ∈ segBlocks bl lo cc ↔ ∃ c', lo ≤ c' ∧ c' < cc ∧ b ∈ bl c' := by
  simp only [segBlocks, List.mem_flatMap, List.mem_range'_1]
  constructor
  · rintro ⟨c', ⟨h1, h2⟩, h3⟩; exact ⟨c', h1, by omega, h3⟩
  · rintro ⟨c', h1, h2, h3⟩; exact ⟨c', ⟨h1, by omega⟩, h3⟩

theorem mem_doneBlocks {bl : Nat → List Region} {lo cc : Nat} {b : Region} :
    b ∈ doneBlocks bl lo cc ↔ (∃ c', lo ≤ c' ∧ c' < cc ∧ b ∈ bl c') ∨ b ∈ bl tabIdx := by
  rw [doneBlocks, List.mem_append, mem_segBlocks]

theorem mem_doneBlocks_tab {bl : Nat → List Region} {lo cc : Nat} {b : Region} (h : b ∈ bl tabIdx) :
    b ∈ doneBlocks bl lo cc :=
  mem_doneBlocks.mpr (.inr h)

theorem doneBlocks_self (bl : Nat → List Region) (lo : Nat) : doneBlocks bl lo lo = bl tabIdx := by
  simp [doneBlocks, segBlocks]

/-- A segment of the range is not `tabIdx`. -/
theorem ne_tabIdx {c : Call T} {c' : Nat} (h : c' < c.hi) : c' ≠ tabIdx := by
  have := (reg c.m0 .rdx).isLt
  unfold tabIdx Call.hi at *
  omega

/-- The done segments' footprint is the worker's. -/
theorem SegFoot.done [Kraken.Labels] {c : Call T} {cc : Nat} {bl : Nat → List Region}
    {q : BitVec 64} (h : SegFoot c cc bl q) : DoneFoot c cc bl q := by
  rcases h with h | ⟨b, hb, hin⟩ | h
  · exact .inl h
  · exact .inr (.inl ⟨b, List.mem_append_left _ hb, hin⟩)
  · exact .inr (.inr (.inl h))

/-- Two apart ranges that do not wrap share no byte. -/
theorem apart_not_both {a b p : BitVec 64} {n m : Nat} (hap : Apart a n b m) (ha : NoWrap a n)
    (hb : NoWrap b m) (h1 : InRange a n p) (h2 : InRange b m p) : False := by
  rw [inRange_iff ha] at h1
  rw [inRange_iff hb] at h2
  unfold Apart at hap
  omega

/-- A byte of a cell is a byte of its page. -/
theorem cell_inPage {pg : Nat → BitVec 64} {n k : Nat} (hk : k < pageCells * n) {q : BitVec 64}
    (hq : InRange (cellAddr pg k) cellBytes q) : ∃ i < n, InRange (pg i) (cellBytes * pageCells) q := by
  have hj : k / pageCells < n := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hk
  refine ⟨k / pageCells, hj, ?_⟩
  obtain ⟨i, hi, rfl⟩ := inRange_addr hq
  have hm := Nat.mod_lt k (show 0 < pageCells by decide)
  have hle := Nat.mul_le_mul_left cellBytes (show k % pageCells + 1 ≤ pageCells by omega)
  rw [Nat.mul_add, Nat.mul_one] at hle
  unfold cellAddr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_of_lt _ (by omega)

variable [GPowTable T] [SharedGPowTable T] [Kraken.Labels] {c : Call T}

omit [GPowTable T] [SharedGPowTable T] [Kraken.Labels] in
/-- A segment's writes are the worker's. -/
theorem segW_workerW {c' : Nat} (h1 : c.lo ≤ c') (h2 : c' < c.hi) {q : BitVec 64}
    (h : SegW c c' q) : WorkerW c.s c.p c.bs c.E.base c.lo c.hi c.pg c.n q := by
  rcases h with h | h
  · exact .inl ⟨c', h1, h2, h⟩
  · exact .inr ⟨c', h1, h2, h⟩

omit [GPowTable T] [SharedGPowTable T] in
/-- **`TABLE`'s bytes fix its state**: two states of `bounded_dlog`'s table in memories that agree
on `TABLE`'s bytes are one. -/
theorem dlog_unique {σ1 σ2 : RtState} {d1 d2 : DataMem} {tb1 tb2 : Option Hints.GPowHdr}
    (h1 : Hints.DlogTableAt σ1 d1 tb1) (h2 : Hints.DlogTableAt σ2 d2 tb2)
    (hag : ∀ p, InRange (addrOf Hints.tableLabel) Hints.tableBytes p → d2.get? p = d1.get? p) :
    tb1 = tb2 := by
  set a := addrOf Hints.tableLabel with ha
  have W : ∀ {o v v' : Nat} {n : Nat}, o + n ≤ Hints.tableBytes →
      WordAt d1 (a + BitVec.ofNat 64 o) n v → WordAt d2 (a + BitVec.ofNat 64 o) n v' → v = v' :=
    fun ho w1 w2 ↦ (Hints.WordAt.of_agreeIn w1 ho hag).2.symm.trans w2.2
  have e : ∀ x y : Nat, a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) :=
    fun x y ↦ addr_add a x y
  have e0 : a = a + BitVec.ofNat 64 0 := (BitVec.add_zero a).symm
  obtain ⟨-, -, -, -, hw1⟩ := h1
  obtain ⟨-, -, -, -, hw2⟩ := h2
  have bv : ∀ {x y : BitVec 64}, x.toNat = y.toNat → x = y := BitVec.eq_of_toNat_eq
  cases tb1 with
  | none =>
    cases tb2 with
    | none => rfl
    | some h => exact absurd (W (o := 656) (n := 4) (by decide) hw1 hw2.1) (by decide)
  | some x =>
    cases tb2 with
    | none => exact absurd (W (o := 656) (n := 4) (by decide) hw1.1 hw2) (by decide)
    | some y =>
      obtain ⟨xc, xs, ⟨xis, xit⟩, ⟨xcs, xct⟩⟩ := x
      obtain ⟨yc, ys, ⟨yis, yit⟩, ⟨ycs, yct⟩⟩ := y
      obtain ⟨-, ⟨hv1, -, -, hi1, hc1, -⟩, -⟩ := hw1
      obtain ⟨-, ⟨hv2, -, -, hi2, hc2, -⟩, -⟩ := hw2
      have v1 : WordAt d1 (a + BitVec.ofNat 64 0) 8 xc.toNat := by rw [← e0]; exact hv1.1
      have v2 : WordAt d2 (a + BitVec.ofNat 64 0) 8 yc.toNat := by rw [← e0]; exact hv2.1
      have p1 : WordAt d1 (a + BitVec.ofNat 64 8) 8 xs.toNat := hv1.2.1
      have p2 : WordAt d2 (a + BitVec.ofNat 64 8) 8 ys.toNat := hv2.2.1
      have s1 : WordAt d1 (a + BitVec.ofNat 64 24 + BitVec.ofNat 64 8) 8 xis.toNat := hi1.1.2.1
      have s2 : WordAt d2 (a + BitVec.ofNat 64 24 + BitVec.ofNat 64 8) 8 yis.toNat := hi2.1.2.1
      have t1 : WordAt d1 (a + BitVec.ofNat 64 24 + BitVec.ofNat 64 24 + BitVec.ofNat 64 8) 8
        xit.toNat := hi1.2.1.2.1
      have t2 : WordAt d2 (a + BitVec.ofNat 64 24 + BitVec.ofNat 64 24 + BitVec.ofNat 64 8) 8
        yit.toNat := hi2.2.1.2.1
      have u1 : WordAt d1 (a + BitVec.ofNat 64 80 + BitVec.ofNat 64 8) 8 xcs.toNat := hc1.1.2.1
      have u2 : WordAt d2 (a + BitVec.ofNat 64 80 + BitVec.ofNat 64 8) 8 ycs.toNat := hc2.1.2.1
      have w1 : WordAt d1 (a + BitVec.ofNat 64 80 + BitVec.ofNat 64 24 + BitVec.ofNat 64 8) 8
        xct.toNat := hc1.2.1.2.1
      have w2 : WordAt d2 (a + BitVec.ofNat 64 80 + BitVec.ofNat 64 24 + BitVec.ofNat 64 8) 8
        yct.toNat := hc2.2.1.2.1
      rw [e, e] at t1 t2 w1 w2
      rw [e] at s1 s2 u1 u2
      have hcap : xc = yc := bv (W (o := 0) (n := 8) (by decide) v1 v2)
      have hstr : xs = ys := bv (W (o := 8) (n := 8) (by decide) p1 p2)
      have hxis : xis = yis := bv (W (n := 8) (by decide) s1 s2)
      have hxit : xit = yit := bv (W (n := 8) (by decide) t1 t2)
      have hxcs : xcs = ycs := bv (W (n := 8) (by decide) u1 u2)
      have hxct : xct = yct := bv (W (n := 8) (by decide) w1 w2)
      subst hcap hstr hxis hxit hxcs hxct
      rfl

omit [GPowTable T] [SharedGPowTable T] in
/-- A byte of a range apart from the worker's stack is not on it. -/
theorem not_scratchRet_of_apart (he : c.Entry) {a q : BitVec 64} {n : Nat}
    (h : Apart a n (rspOf c.m0 - BitVec.ofNat 64 (c.S + workerFrame)) (c.S + workerFrame + 8))
    (hnw : NoWrap a n) (hq : InRange a n q) : ¬scratchRet c.m0 (c.S + workerFrame) q := by
  obtain ⟨r1, r2, r3, -⟩ := he.ok.rsp_toNat
  have r1' : c.S + workerFrame ≤ (rspOf c.m0).toNat := r1
  have r3' : (rspOf c.m0 - BitVec.ofNat 64 (c.S + workerFrame)).toNat =
      (rspOf c.m0).toNat - (c.S + workerFrame) := r3
  have r2' : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := r2
  exact fun hs ↦ apart_not_both h hnw (by unfold NoWrap; rw [r3']; omega) hq hs

omit [GPowTable T] [SharedGPowTable T] in
/-- **A byte of `TABLE`'s memory at the entry** is data memory then, not the runtime's, off the
worker's stack and not what it writes. -/
theorem Call.Entry.tabW (he : c.Entry) {q : BitVec 64} (hq : c.TabW q) :
    (c.m0.dmem.get? q).isSome ∧ ¬c.σ.own q ∧ ¬scratchRet c.m0 (c.S + workerFrame) q ∧ ¬c.W q := by
  obtain ⟨tb, h1, hq⟩ := hq
  obtain ⟨tb0, h0, hst, hbst, -, -, hTW⟩ := he.table
  rw [← dlog_unique h0 h1 fun _ _ ↦ rfl] at hq
  have nw : ¬c.W q := fun hw ↦ hTW q hq (.inl hw)
  rcases hq with hin | ⟨h, rfl, b, hb, hin⟩
  · obtain ⟨hm, hnw, hno, -, -⟩ := h0
    obtain ⟨i, hi, rfl⟩ := inRange_addr hin
    exact ⟨hm i hi, hno _ ⟨_, List.mem_singleton_self _, hin⟩,
      not_scratchRet_of_apart he hst hnw hin, nw⟩
  · obtain ⟨-, -, -, -, -, -, -, hbl, -⟩ := h0
    obtain ⟨hlv, hm, hnw⟩ := hbl b hb
    obtain ⟨i, hi, rfl⟩ := inRange_addr hin
    exact ⟨hm i hi, he.ok.2.2.1.1 b hlv i hi,
      not_scratchRet_of_apart he (hbst h rfl b hb) hnw hin, nw⟩

omit [GPowTable T] [SharedGPowTable T] in
/-- **What the worker reads is none of `TABLE`'s memory at the entry** (`readsTable`, `readsOk`,
`table`). -/
theorem Call.Entry.read_notTab (he : c.Entry) {q : BitVec 64}
    (hq : WorkerR c.K c.s c.p c.bs c.E c.hc c.hd c.ha c.hp c.hs c.lo c.hi c.pg c.n q) :
    ¬c.TabW q := by
  rintro ⟨tb, h1, hT⟩
  obtain ⟨tb0, h0, -, -, -, -, hTW⟩ := he.table
  rw [← dlog_unique h0 h1 fun _ _ ↦ rfl] at hT
  rcases hq with ⟨r, hr, hin⟩ | hK | ⟨c', -, -, k, hk, -, -, hin⟩
  · have hoff := he.readsTable tb0 h0 r hr
    have hnw := he.rNoWrap r hr
    rcases hT with hT | ⟨g, rfl, b, hb, hT⟩
    · exact apart_not_both hoff.1 hnw h0.2.1 hin hT
    · have hb' := hoff.2 g rfl b hb
      obtain ⟨-, -, -, -, -, -, -, hbl, -⟩ := h0
      exact apart_not_both hb' hnw (hbl b hb).2.2 hin hT
  · exact (he.readsOk q hK).2 tb0 h0 hT
  · exact hTW q hT (.inr (.inr (cell_inPage hk hin)))

omit [GPowTable T] [SharedGPowTable T] in
/-- **`TABLE`'s memory now** (`TableMem` of its state) is in the worker's footprint. -/
theorem TabNow.foot {cc : Nat} {bl : Nat → List Region}
    {tb0 tb : Option Hints.GPowHdr} (h0 : Hints.DlogTableAt c.σ c.m0.dmem tb0)
    (hst : Hints.TableStep tb0 tb) (hnew : bl tabIdx = Hints.tableNew tb0 tb) {q : BitVec 64}
    (hq : Hints.TableMem tb q) : DoneFoot c cc bl q := by
  rcases hq with hin | ⟨g, rfl, b, hb, hin⟩
  · exact .inr (.inr (.inr ⟨tb0, h0, .inl hin⟩))
  · cases tb0 with
    | none =>
      exact .inr (.inl ⟨b, mem_doneBlocks_tab (by rw [hnew]; exact hb), hin⟩)
    | some g0 =>
      obtain rfl : g = g0 := Option.some.inj (hst rfl)
      exact .inr (.inr (.inr ⟨some g, h0, .inr ⟨g, rfl, b, hb, hin⟩⟩))

omit [GPowTable T] [SharedGPowTable T] in
/-- **`TABLE` stays** across writes off the worker's footprint (`DoneFoot`), the runtime then at
`σ''` with the done blocks live. -/
theorem TabNow.keep {cc : Nat} {σ' σ'' : RtState} {bl : Nat → List Region} {xb : List Region}
    {d d' : MachineData} (h : TabNow c σ' bl d)
    (hrt : c.fr.RtNow σ'' (xb ++ doneBlocks bl c.lo cc) d') (hk : Kept d.dmem d'.dmem)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ q, R q → ¬DoneFoot c cc bl q) : TabNow c σ'' bl d' := by
  obtain ⟨tb0, tb, h0, h1, hst, hnew⟩ := h
  have h1' : Hints.DlogTableAt σ' d'.dmem tb :=
    Hints.DlogTableAt.of_agree h1 hk fun p hp ↦ hs p fun hr ↦ hR p hr (TabNow.foot h0 hst hnew hp)
  refine ⟨tb0, tb, h0, Hints.DlogTableAt.swapσ h1' ?_ ?_, hst, hnew⟩
  · rintro p ⟨r, hr, hin⟩ ho
    rw [List.mem_singleton.mp hr] at hin
    obtain ⟨hm, -, hno, -, -⟩ := h0
    rcases hrt.own p ho with ho0 | hu
    · exact hno p ⟨_, List.mem_singleton_self _, hin⟩ ho0
    · obtain ⟨i, hi, rfl⟩ := inRange_addr hin
      have hm' := hm i hi
      unfold Unm at hu
      rw [Option.isNone_iff_eq_none.mp hu] at hm'
      cases hm'
  · intro g hg b hb
    refine (hrt.live b).mpr ?_
    cases tb0 with
    | none =>
      exact .inl (List.mem_append_right _ (mem_doneBlocks_tab (by rw [hnew, hg]; exact hb)))
    | some g0 =>
      obtain rfl : g = g0 := Option.some.inj (hg.symm.trans (hst rfl))
      obtain ⟨-, -, -, -, -, -, -, hbl, -⟩ := h0
      exact .inr (hbl b hb).1

omit [GPowTable T] [SharedGPowTable T] in
/-- `TabNow` reads `bl` at `tabIdx` only. -/
theorem TabNow.congr {σ' : RtState} {bl bl' : Nat → List Region} {d : MachineData}
    (h : TabNow c σ' bl d) (e : bl' tabIdx = bl tabIdx) : TabNow c σ' bl' d :=
  let ⟨tb0, tb, h0, h1, hst, hnew⟩ := h
  ⟨tb0, tb, h0, h1, hst, e.trans hnew⟩

/-- **At the entry**, no segment done. -/
theorem Between.start (he : c.Entry) : Between c c.lo c.σ (fun _ ↦ []) c.m0 where
  rt := by rw [doneBlocks_self]; exact he.ok.rtNow
  kept := Kept.refl _
  frame := SameOutside.refl _ _
  done _ h1 h2 := absurd h2 (by omega)
  table := by
    obtain ⟨tb0, h0, -⟩ := he.table
    exact ⟨tb0, tb0, h0, h0, fun _ ↦ rfl, by cases tb0 <;> rfl⟩

/-- **A byte the worker reads is as at the entry.** -/
theorem Between.read (he : c.Entry) {cc : Nat} (hcc : cc ≤ max c.lo c.hi) {σ' : RtState}
    {bl : Nat → List Region} {d : MachineData} (hb : Between c cc σ' bl d) {q : BitVec 64}
    (hq : WorkerR c.K c.s c.p c.bs c.E c.hc c.hd c.ha c.hp c.hs c.lo c.hi c.pg c.n q) :
    d.dmem.get? q = c.m0.dmem.get? q := by
  obtain ⟨hmap, hown, hscr⟩ := he.rOk q hq
  refine hb.frame q fun h => ?_
  rcases h with (h | h) | h | ⟨c', h1, h2, h⟩ | h
  · exact hown h
  · unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at hmap
    cases hmap
  · refine hscr ?_
    unfold scratch at h
    unfold scratchRet InRange at *
    omega
  · exact (he.wOk q (segW_workerW h1 (by omega) h)).1 hq
  · exact he.read_notTab hq h

omit [GPowTable T] [SharedGPowTable T] [Kraken.Labels] in
/-- A cell whose bytes are unchanged. -/
theorem cellAt_of_same {d d' : DataMem} {a : BitVec 64} {x : ProverAsm.Model.Execute.Cell}
    (h : CellAt d a x) (he : ∀ i < cellBytes, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    CellAt d' a x := by
  have w : ∀ (o n v : Nat), o + n ≤ cellBytes → WordAt d (a + BitVec.ofNat 64 o) n v →
      WordAt d' (a + BitVec.ofNat 64 o) n v := fun o n v ho hw ↦ by
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · rw [addr_add, he _ (by omega), ← addr_add]; exact hw.1 i hi
    · rw [← hw.2]
      unfold wordOf
      congr 1
      exact List.map_congr_left fun i hi ↦ by
        rw [addr_add, he _ (by have := List.mem_range.mp hi; omega), ← addr_add]
  have z : ∀ (n v : Nat), WordAt d a n v → WordAt d (a + BitVec.ofNat 64 0) n v := fun _ _ h ↦ by
    rwa [BitVec.add_zero]
  have z' : ∀ (n v : Nat), WordAt d' (a + BitVec.ofNat 64 0) n v → WordAt d' a n v := fun _ _ h ↦ by
    rwa [BitVec.add_zero] at h
  exact ⟨z' _ _ (w 0 8 _ (by decide) (z _ _ h.c0)), w 8 8 _ (by decide) h.c1, w 16 8 _ (by decide) h.c2,
    w 24 4 _ (by decide) h.count, w 28 1 _ (by decide) h.state⟩

omit [Kraken.Labels] in
/-- **The done segments' results stay** under writes off their footprint (`SegFoot`). -/
theorem done_keepS {cc : Nat} {bl : Nat → List Region} {d d' : MachineData}
    (hdone : ∀ c', c.lo ≤ c' → c' < cc →
      SegRan c.K c.plan c.s c.p c.bs c' c.E.base c.pg (bl c') d.dmem)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ q, R q → ¬SegFoot c cc bl q) :
    ∀ c', c.lo ≤ c' → c' < cc → SegRan c.K c.plan c.s c.p c.bs c' c.E.base c.pg (bl c') d'.dmem := by
  intro c' h1 h2
  have eq : ∀ q, SegFoot c cc bl q → d'.dmem.get? q = d.dmem.get? q := fun q hq ↦
    hs q fun h ↦ hR q h hq
  have sl : ∀ q, InRange (SegRun.slot c.E.base c') outBytes q → d'.dmem.get? q = d.dmem.get? q :=
    fun q hq ↦ eq q (.inl ⟨c', h1, h2, .inl hq⟩)
  have blk : ∀ q, InRegions (bl c') q → d'.dmem.get? q = d.dmem.get? q := fun q ⟨b, hb', hq⟩ ↦
    eq q (.inr (.inl ⟨b, mem_segBlocks.mpr ⟨c', h1, h2, hb'⟩, hq⟩))
  obtain ⟨r, hw, hsl, hcells, hheap, hnone, hpos⟩ := hdone c' h1 h2
  refine ⟨r, hw, ?_, fun x g hxg k hk ↦ cellAt_of_same (hcells x g hxg k hk) fun i hi ↦
      eq _ (.inl ⟨c', h1, h2, .inr ⟨k, hk, inRange_of_lt _ hi⟩⟩), fun g hg ↦ ⟨?_, ?_⟩, hnone, hpos⟩
  · revert hheap hsl
    generalize (ProverAsm.Model.Segments.segOut (ProverAsm.Model.Segments.segMachine c.plan) r).map
      (·.2) = o
    intro hsl hheap
    match o, hsl with
    | none, hsl => exact wordAt_of_same hsl fun i hi ↦ sl _ (inRange_of_lt _ (by
        simp only [outBytes]; omega))
    | some g, ⟨x, hx⟩ =>
      exact ⟨x, c.K.out_frame _ _ _ x g (bl c') (hheap g rfl).1 hx fun p hp ↦ by
        rcases hp with hp | hp | hp
        · exact sl p hp
        · exact blk p hp
        · exact eq p (.inr (.inr hp))⟩
  · refine c.K.heap_move _ _ _ _ _ _ _ _ _ _ _ _ (hheap g hg).1 (fun i hi ↦ sl _ ?_)
      (fun i hi ↦ sl _ ?_) (fun i hi ↦ sl _ ?_) blk
    · exact inRange_of_lt _ (by simp only [runBytes, outBytes] at hi ⊢; omega)
    · rw [addr_add]; exact inRange_of_lt _ (by simp only [segBytes, outBytes] at hi ⊢; omega)
    · rw [addr_add]; exact inRange_of_lt _ (by simp only [outBytes] at hi ⊢; omega)
  · obtain ⟨v, hv, hlt⟩ := (hheap g hg).2
    exact ⟨v, wordAt_of_same hv fun i hi ↦ sl _ (inRange_of_lt _ (by
      simp only [outBytes]; omega)), hlt⟩

/-- **The done segments' results stay** under writes off the worker's footprint (`DoneFoot`). -/
theorem done_keep {cc : Nat} {bl : Nat → List Region} {d d' : MachineData}
    (hdone : ∀ c', c.lo ≤ c' → c' < cc →
      SegRan c.K c.plan c.s c.p c.bs c' c.E.base c.pg (bl c') d.dmem)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ q, R q → ¬DoneFoot c cc bl q) :
    ∀ c', c.lo ≤ c' → c' < cc → SegRan c.K c.plan c.s c.p c.bs c' c.E.base c.pg (bl c') d'.dmem :=
  done_keepS hdone hs fun q hq hf ↦ hR q hq hf.done

/-- **The done segments' results stay**, for `Between`. -/
theorem Between.keep_done {cc : Nat} {σ' : RtState} {bl : Nat → List Region} {d d' : MachineData}
    (hb : Between c cc σ' bl d) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ q, R q → ¬DoneFoot c cc bl q) :
    ∀ c', c.lo ≤ c' → c' < cc → SegRan c.K c.plan c.s c.p c.bs c' c.E.base c.pg (bl c') d'.dmem :=
  done_keep hb.done hs hR

omit [GPowTable T] [SharedGPowTable T] in
/-- **A cell a segment owns is one of its own cells in the pages.** -/
theorem owned_own (he : c.Entry) {c' : Nat} (h1 : c.lo ≤ c') (h2 : c' < c.hi) {q : BitVec 64}
    (h : OwnedCells c c' q) : OwnCells (seg0 c.s c.p c.bs c') c.pg c.n q := by
  obtain ⟨k, hk, hq⟩ := h
  refine ⟨k, he.owned c' h1 h2 k hk, ?_, hq⟩
  simp only [SegRun.segOwn, seg0, ProverAsm.Model.Segments.segInit,
    ProverAsm.Model.Segments.inRange, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
  exact hk

omit [GPowTable T] [SharedGPowTable T] in
/-- A byte on the worker's stack is none of what it reads, writes outside its frame, or what the
runtime may hand out. -/
theorem stack_apart (he : c.Entry) {q : BitVec 64} (hq : scratchRet c.m0 (c.S + workerFrame) q) :
    ¬c.W q ∧ ¬WorkerR c.K c.s c.p c.bs c.E c.hc c.hd c.ha c.hp c.hs c.lo c.hi c.pg c.n q ∧
      ¬c.fr.Heapish q :=
  ⟨fun hw ↦ (he.wOk q hw).2.2.1 hq, fun hr ↦ (he.rOk q hr).2.2 hq,
    fun hh ↦ he.ok.not_scratchRet_of_heapish hh hq⟩

/-- **A byte on the worker's stack is off the done segments' footprint.** -/
theorem Between.stack_foot (he : c.Entry) {cc : Nat} (hcc : cc ≤ max c.lo c.hi) {σ' : RtState}
    {bl : Nat → List Region} {d : MachineData} (hb : Between c cc σ' bl d) {q : BitVec 64}
    (hq : scratchRet c.m0 (c.S + workerFrame) q) : ¬DoneFoot c cc bl q := by
  obtain ⟨hw, hr, hh⟩ := stack_apart he hq
  rintro (⟨c', h1, h2, hs | ho⟩ | ⟨b, hbm, hin⟩ | hk | hk)
  · exact hw (.inl ⟨c', h1, by omega, hs⟩)
  · exact hw (.inr ⟨c', h1, by omega, owned_own he h1 (by omega) ho⟩)
  · obtain ⟨i, hi, rfl⟩ := inRange_addr hin
    exact hh (hb.rt.heapish hbm i hi)
  · exact hr (.inr (.inl hk))
  · exact (he.tabW hk).2.2.1 hq

/-- **Between, after writes** the runtime allows (`Safe`), off the done segments' footprint, into
what the runtime may hand out or the stack below the entry's RSP. -/
theorem Between.keep {cc : Nat} {σ' : RtState} {bl : Nat → List Region} {d d' : MachineData}
    (hb : Between c cc σ' bl d) (hk : Kept d.dmem d'.dmem) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hsafe : ∀ q, R q → Safe σ' q)
    (hfoot : ∀ q, R q → ¬DoneFoot c cc bl q)
    (hR : ∀ q, R q → c.fr.Heapish q ∨ scratch c.m0 (c.S + workerFrame) q) :
    Between c cc σ' bl d' where
  rt := hb.rt.keep hs hk hsafe
  kept := hb.kept.trans hk
  frame := (hb.frame.trans hs).mono fun q h ↦ by
    rcases h with h | h
    · exact h
    · rcases hR q h with h | h
      · exact .inl h
      · exact .inr (.inl h)
  done := hb.keep_done hs hfoot
  table := hb.table.keep (xb := []) (hb.rt.keep hs hk hsafe) hk hs hfoot

end

end ProverX64V3Clmul.Execute.SegRun.Worker
