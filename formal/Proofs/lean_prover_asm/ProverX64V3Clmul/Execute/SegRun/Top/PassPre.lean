module

public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Pool.FinishCall.Entry
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Heap

/-!
# What `finish`'s two passes need, from the segments' run (x86-64)

`AtFin.passPre`: from the cut `AtFin` of `segments::run` and the call's own precondition at its entry (`SegRunPre`), `finish`'s values
`F` that name the cut's memory, frame, blocks and counts (`FinIs`) have `FinEntry`, `FixPre` and `CntPre`.

What `AtFin` does not give is stated apart, as `PassOff`: where `IN_TASK` is, and that five ranges are none of the scratches' or the
pool's. Both are facts about the thread and the pool: `AtFin` has the pool's environment only as the abstract `DispatchEnv`.

- `Sofar.off_block`: a read-only byte is in no block of the call;
- `fix_in`: a fixup's count is in a chunk of its output's rows, so in the output's blocks;
- `AtFin.cntBlock`, `AtFin.totBlock`: the outputs' and the run's counts, in their blocks;
- `AtFin.finRo`: `finish`'s read-only objects, as they were at the entry (`Sofar.image`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverX64V3Clmul.Execute.WalkMem (RowsHdr RowsAt RowSetAt rowSetBlocks rowBytes tableHdr)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre FinishRoAt segRunRoRegions segRunImageRegions)
open ProverX64V3Clmul.Execute.SegRun (slot outBytes outsBlocks)
open ProverX64V3Clmul.Pool.FinishCall (FinG outA live_eq inRange_first)
open ProverX64V3Clmul.Trace.Append (Tbl InLive)
open ProverX64V3Clmul.Trace.Append.Body (inRange_of_add)
open ProverX64V3Clmul.Hints (GPowHdr)

@[expose] public section

variable [Kraken.Labels]

/-- **`finish`'s values are the cut's**: its memory, frame, runtime, headers and blocks are `AtFin`'s; its counts' addresses `fx`, `tot` and
`P` and its outputs' blocks `obl` are those that `AtFin.passPre` names. A choice of `F`, no fact of the machine. -/
structure FinIs (c : Ctx) (σ : RtState) (d : DataMem) (obl : Nat → List Region) (fx : Nat → List (BitVec 64 × Nat))
    (tot : BitVec 64) (P : Nat) (F : FinG) : Prop where
  d : F.d = d
  R : F.R = c.R
  rt : F.σ = σ
  sv : F.sv = c.la
  rows : F.rows = c.ra + 48#64
  fx : F.fx = fx
  tot : F.tot = tot
  P : F.P = P
  seg : ∀ j < F.L, F.seg j = F.A.op j
  Bs : F.A.Bs = (F.base, 584 * F.L) :: outsBlocks obl F.L

/-- **What `finish` takes from the call's entry**: the values of the read-only objects (`SegRunRoAt`), that no live block holds a byte of them, and `TABLE`. A setup of the
pool in the call keeps it (`EntryHeld.rebase`), as it does not keep `SegRunPre`. -/
structure EntryHeld (c : Ctx) : Prop where
  ro : ExecOnce.SegRunRoAt c.m0.dmem
  live : ∀ r ∈ segRunRoRegions, ∀ q, InRange r.1 r.2 q → ∀ b ∈ c.σ0.live, ¬ InRange b.1 b.2 q
  table : Hints.DlogTableAt c.σ0 c.m0.dmem c.tb0

/-- The ranges that the passes read or write outside the outputs: the fixups' jump table, the two jobs' vtables' `call` slots, the run's
counts' pointer and length, the run's counts. -/
def PassFixed (F : FinG) (rs q : BitVec 64) : Prop :=
  InRange (addrOf fixupsJT) 24 q ∨ InRange (addrOf Pool.FinishCall.Fix.fixVt + BitVec.ofNat 64 vtableCall) 8 q ∨
    InRange (addrOf Pool.FinishCall.Cnt.cntVt + BitVec.ofNat 64 vtableCall) 8 q ∨ InRange (rs + 32#64) 16 q ∨ InRange F.tot (4 * F.P) q

/-- **What `AtFin` does not give of the passes' premises.** Expected from the instance of `DispatchEnv` that the program's composition
chooses:
- `wIt`: the frame's word at `64` is `IN_TASK`'s address, as `F` names it (`F.tbs 0` and the `@DTPOFF` operand): `segments::run` stores
  `__tls_get_addr`'s result there before the loop;
- `off`, `pool`, `scr`: the ranges `PassFixed` are in no scratch, none of the pool's or its threads', and off the stack of the call that the
  pool's precondition is stated for. -/
structure PassOff (F : FinG) (rs : BitVec 64) : Prop where
  wIt : WordAt F.d (F.R + BitVec.ofNat 64 64) 8 F.it.toNat
  off : ∀ q, PassFixed F rs q → F.Still q
  pool : 2 ≤ F.T → ∀ q, PassFixed F rs q → ¬ PoolBytes F.σ F.T F.p F.wp F.cell F.tbs F.d q
  scr : ∀ q, PassFixed F rs q → ¬ scratchRet F.m0 F.S0 q

end

public section

/-! ## Blocks -/

theorem ne_of_apart {a b : Region} (h : Apart a.1 a.2 b.1 b.2) (ha : 0 < a.2) : a ≠ b := by
  rintro rfl
  unfold Apart at h
  omega

theorem mem_vecBlock (h : VecHdr) (size : Nat) (hc : h.cap ≠ 0) : (h.ptr, size * h.cap.toNat) ∈ h.block size := by
  simp only [VecHdr.block, hc, ↓reduceIte, List.mem_singleton]

theorem hdr_eq {d : DataMem} {a : BitVec 64} {h h' : VecHdr} (c1 : WordAt d a 8 h.cap.toNat) (p1 : WordAt d (a + 8#64) 8 h.ptr.toNat)
    (c2 : WordAt d a 8 h'.cap.toNat) (p2 : WordAt d (a + 8#64) 8 h'.ptr.toNat) : h = h' := by
  obtain ⟨_, _⟩ := h
  obtain ⟨_, _⟩ := h'
  obtain rfl := BitVec.eq_of_toNat_eq (c1.2.symm.trans c2.2)
  obtain rfl := BitVec.eq_of_toNat_eq (p1.2.symm.trans p2.2)
  rfl

theorem rowBytes_getD {t : Nat} (ht : t < 6) : rowBytes.getD t 0 = rowSize t := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- A table's blocks are the `RowSet`'s. -/
theorem tab_blocks {rh : List RowsHdr} (hl : rh.length = 6) {t : Nat} (ht : t < 6) {b : Region}
    (hb : b ∈ (tableHdr rh t).blocks (rowSize t)) : b ∈ rowSetBlocks rh := by
  have h1 : t < rh.length := by omega
  have h2 : t < rowBytes.length := ht
  refine List.mem_flatMap.2 ⟨(tableHdr rh t, rowSize t), ?_, hb⟩
  have e : (rh.zip rowBytes)[t]? = some (tableHdr rh t, rowSize t) := by
    rw [List.getElem?_zip_eq_some]
    refine ⟨?_, ?_⟩
    · unfold WalkMem.tableHdr
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
      rfl
    · rw [← rowBytes_getD ht, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
      rfl
  exact List.mem_of_getElem? e

/-! ## The fixups' counts -/

/-- **A fixup's count is in its output's rows**: in a chunk of the `RowSet` at the output's byte `48`. -/
theorem fix_in {d : DataMem} {o : BitVec 64} {s : ProverAsm.Model.Segments.Segment} {fp ctrl : BitVec 64}
    {t : ProverAsm.Model.Segments.RawTable ProverAsm.Model.Segments.Over} {cp : Nat → BitVec 64} {nch : Nat → Nat}
    {addr : Nat → BitVec 64} {l : List (BitVec 64 × Nat)} {rh : List RowsHdr} (hl : rh.length = 6)
    (hR : ∀ j < 6, ∃ N, RowsAt d (o + 48#64 + BitVec.ofNat 64 (32 * j)) (tableHdr rh j) N)
    (h : SegFixupsAt d o s fp ctrl t cp nch addr l) {x : BitVec 64 × Nat} (hx : x ∈ l) {q : BitVec 64} (hq : InRange x.1 4 q) :
    ∃ b ∈ rowSetBlocks rh, InRange b.1 b.2 q := by
  rw [h.list] at hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  have ht := (h.fixup i i.2).tableLt
  obtain ⟨hc, hf, dp, len, hdp, hlen, hlt, ha⟩ := h.count i i.2
  obtain ⟨w1, w2⟩ := h.chunks _ ht
  generalize s.fixups[i.1] = f at *
  obtain ⟨N, hN⟩ := hR _ ht
  have ea : ∀ k, o + 48#64 + BitVec.ofNat 64 (32 * f.table) + BitVec.ofNat 64 k = o + BitVec.ofNat 64 (48 + k + 32 * f.table) := fun k ↦ by
    rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2
    omega
  have hp := hN.1.2.1
  have hn := hN.1.2.2.1
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ea] at hp
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ea] at hn
  have ecp : cp f.table = (tableHdr rh f.table).outer.ptr := BitVec.eq_of_toNat_eq (w1.2.symm.trans hp.2)
  have enc : nch f.table = (tableHdr rh f.table).chunks.length := w2.2.symm.trans hn.2
  have hc' : f.row / 2 ^ 14 < (tableHdr rh f.table).chunks.length := enc ▸ hc
  obtain ⟨hcap, hv⟩ := hN.2.2.2 _ hc'
  have ev : ∀ k, (tableHdr rh f.table).outer.ptr + BitVec.ofNat 64 (24 * (f.row / 2 ^ 14)) + BitVec.ofNat 64 k =
      cp f.table + BitVec.ofNat 64 (24 * (f.row / 2 ^ 14) + k) := fun k ↦ by
    rw [ecp, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hv1 := hv.2.1
  have hv2 := hv.2.2.1
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ev] at hv1
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ev] at hv2
  have edp := hdp.2.symm.trans hv1.2
  have elen := hlen.2.symm.trans hv2.2
  have h0 : (tableHdr rh f.table).chunks[f.row / 2 ^ 14].cap ≠ 0 := fun h0 ↦ by
    rw [h0] at hcap
    exact absurd hcap (by decide)
  refine ⟨_, tab_blocks hl ht (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.getElem_mem hc', mem_vecBlock _ (rowSize f.table) h0⟩)), ?_⟩
  have hco := countOff_add_four hf
  have hle : len ≤ 16384 := elen ▸ Nat.min_le_left _ _
  have hs : rowSize f.table ≤ 176 := by unfold rowSize; split_ifs <;> decide
  have hr : rowSize f.table * (f.row % 2 ^ 14) + rowSize f.table ≤ rowSize f.table * 16384 := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  dsimp only at hq
  rw [ha, edp, Nat.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hq
  show InRange _ (rowSize f.table * _) q
  rw [hcap]
  exact inRange_of_add hq (by show _ ≤ rowSize f.table * 16384; omega) (by show rowSize f.table * 16384 ≤ _; omega)

section
variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr} {st : MachineState}

/-! ## The call's blocks -/

/-- **A read-only byte is in no block of the call**: a block is one of the entry's, or was the runtime's or unmapped there. -/
theorem Sofar.off_block {lv : List Region} {d : DataMem} (h : Sofar c σ lv tb d) {q : BitVec 64} (hq : RoByte c q) {b : Region} (hb : b ∈ lv) :
    ¬ InRange b.1 b.2 q := fun hin ↦ by
  obtain ⟨⟨h1, h2, -, h4⟩, -, -⟩ := h.image q hq
  have off0 : ¬ InRegions c.bl0 q := fun ⟨r, hr, hq⟩ ↦ h4 ⟨r, List.mem_append_right _ hr, hq⟩
  rcases h.handed b hb with hb0 | hh
  · exact off0 ⟨b, hb0, hin⟩
  · have := (hh.2.2 _ hin).1
    rw [addr_of_sub'] at this
    rcases this with h' | h' | h'
    · exact h1 h'
    · rw [Option.isNone_iff_eq_none.mp h'] at h2
      exact absurd h2 (by simp)
    · exact off0 h'

/-- `segments::run`'s own read-only objects are read-only bytes. -/
theorem roByte_of {r : Region} (hr : r ∈ segRunRoRegions) {q : BitVec 64} (hq : InRange r.1 r.2 q) : RoByte c q :=
  .inl ⟨r, List.mem_append_right _ (List.mem_append_left _ hr), hq⟩

theorem ro_fixVt : (addrOf Pool.FinishCall.Fix.fixVt + BitVec.ofNat 64 vtableCall, 8) ∈ segRunRoRegions :=
  List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.head _))))

theorem ro_cntVt : (addrOf Pool.FinishCall.Cnt.cntVt + BitVec.ofNat 64 vtableCall, 8) ∈ segRunRoRegions :=
  List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

theorem ro_jt : (addrOf fixupsJT, 24) ∈ segRunRoRegions :=
  List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

/-- They are so by the call's precondition. -/
theorem entryHeld_of_pre (h0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0) : EntryHeld c where
  ro := h0.segRo.1
  table := h0.table.1
  live r hr q hq b hb hin := by
    have h := (h0.segRo.2.1 r hr).2.2.2 (q - r.1).toNat hq
    rw [ProverX64V3Clmul.Runtime.addr_of_sub'] at h
    exact h.2.2.2.2.2.2 b hb hin

/-- **`finish`'s read-only objects at `AtFin`** are as at the entry. -/
theorem AtFin.finRo (h : AtFin c s t yp p n es' bl own σ tb st)
    (h0 : EntryHeld c) : FinishRoAt st.data.dmem := by
  have same : ∀ {a : BitVec 64} {k v : Nat}, (∀ i < k, RoByte c (a + BitVec.ofNat 64 i)) → WordAt c.m0.dmem a k v →
      WordAt st.data.dmem a k v := fun hq hw ↦ hw.of_agree fun i hi ↦ (h.base.sofar.image _ (hq i hi)).2.2
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h0.ro.2.2.2.2.1
  refine ⟨same (fun i hi ↦ roByte_of ro_fixVt (inRange_ofLt hi)) h1, h2, same (fun i hi ↦ roByte_of ro_cntVt (inRange_ofLt hi)) h3, h4,
    fun i hi ↦ ?_, h6⟩
  obtain ⟨v, hv, he⟩ := h5 i hi
  refine ⟨v, same (fun j hj ↦ roByte_of ro_jt ?_) hv, he⟩
  rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
  exact inRange_ofLt (by omega)

/-! ## The cut's outputs and counts -/

/-- **What `finish` takes of `AtFin`**, for the outputs' array `ob` of `L` outputs, output `i` owning the blocks `obl i`; `fx` the fixups'
counts and deltas, `sb` what the fixups read besides the outputs; the run's `P` counts at `tot`; the run's `RowSet` of shape `rh`. -/
structure Parts (c : Ctx) (d : DataMem) (bl own : List Region) (ob : BitVec 64) (obl : Nat → List Region) (L : Nat)
    (fx : Nat → List (BitVec 64 × Nat)) (sb : BitVec 64 → Prop) (tot : BitVec 64) (P : Nat) (rh : List RowsHdr) : Prop where
  outs : Pool.FinishCall.FixOuts fx ob L sb d
  segIn : ∀ q, sb q → InRange ob (584 * L) q ∨ ∃ i < L, InRegions (obl i) q
  arr : (ob, 584 * L) ∈ own
  sub : ∀ i < L, obl i ⊆ own
  ne : ∀ i < L, ∀ j < L, i ≠ j → ∀ a ∈ obl i, a ∉ obl j
  fix : ∀ k < L, ∀ q, segReg fx k q → ∃ b ∈ obl k, InRange b.1 b.2 q
  cnt : ∀ j < L, P ≠ 0 → ∃ (op : BitVec 64) (m : Nat), WordAt d (outA ob j + 32#64) 8 op.toNat ∧ (op, m) ∈ obl j ∧ 4 * P ≤ m
  totW : WordAt d (c.ra + 32#64) 8 tot.toNat ∧ WordAt d (c.ra + 40#64) 8 P
  tot : P ≠ 0 → ∃ m, (tot, m) ∈ bl ∧ 4 * P ≤ m ∧ (tot, m) ∉ rowSetBlocks rh
  rows : RowSetAt d (c.ra + 48#64) rh
  wBase : WordAt d (c.R + 24#64) 8 ob.toNat
  wL : WordAt d (c.R + 16#64) 8 L

/-- **The six tables of the `RowSet` at `a` are aligned** (`RhAligned`), whatever headers the memory is read by. -/
@[expose] def RowsAligned (d : DataMem) (a : BitVec 64) : Prop :=
  ∀ t < 6, ∀ h n, RowsAt d (a + BitVec.ofNat 64 (32 * t)) h n →
    (h.outer.ptr ≠ 0 ∧ h.outer.ptr.toNat % 8 = 0) ∧ ∀ v ∈ h.chunks, v.ptr.toNat % 8 = 0

omit [Host] in
/-- The words of a `RowSet` fix its headers' addresses, so one set of aligned headers is enough. -/
theorem rowsAligned {d : DataMem} {a : BitVec 64} {rh : List RowsHdr} (h : RowSetAt d a rh) (al : RhAligned rh) : RowsAligned d a := fun t ht x n hx ↦ by
  have ht' : t < rh.length := by rw [h.1]; exact ht
  obtain ⟨N, hN⟩ := h.2 t ht'
  obtain ⟨a1, a2⟩ := al _ (List.getElem_mem ht')
  have e1 : x.outer = rh[t].outer := hdr_eq hx.1.1 hx.1.2.1 hN.1.1 hN.1.2.1
  have e2 : x.chunks.length = rh[t].chunks.length := hx.1.2.2.1.2.symm.trans hN.1.2.2.1.2
  refine ⟨e1 ▸ a1, fun v hv ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have h1 := (hx.2.2.2 i hi).2.2.1
  have h2 := (hN.2.2.2 i (e2 ▸ hi)).2.2.1
  rw [e1] at h1
  rw [BitVec.eq_of_toNat_eq (h1.2.symm.trans h2.2)]
  exact a2 _ (List.getElem_mem _)

/-- **The rest of what `finish` takes of `AtFin`**: each output's heap, its blocks `obl i` apart from the others' and from the outputs' array; the
program's `P` instructions; the steps' `Vec` at `la`; the objects' blocks by place (`steps`): the run's counts among the first, then the rows', then
the steps'; the outputs' array's end and capacity in the frame. -/
structure PartsHeap (c : Ctx) (d : DataMem) (bl : List Region) (ob : BitVec 64) (obl : Nat → List Region) (L : Nat) (tot : BitVec 64) (P : Nat)
    (rh : List RowsHdr) : Prop where
  heap : ∀ i < L, ∃ ro r g ks, SegWalk.Kit.HeapAt ro d (outA ob i) (outA ob i + 288#64) (outA ob i + 560#64) r g ks (obl i)
  pcs : ∀ i < L, WordAt d (outA ob i + 40#64) 8 P
  size : P = c.plan.prog.size
  apart : Disjoint (outsBlocks obl L)
  fresh : ∀ i < L, ∀ x ∈ obl i, x ≠ (ob, 584 * L)
  steps : ∃ pre hk nk, VecHdrAt d c.la hk nk ∧ bl = pre ++ rowSetBlocks rh ++ hk.block 200 ∧ (P ≠ 0 → ∃ m, (tot, m) ∈ pre ∧ 4 * P ≤ m)
  wEnd : WordAt d (c.R + 104#64) 8 (outA ob L).toNat
  wCap : WordAt d (c.R + 192#64) 8 L
  pos : 0 < L
  /-- The run's rows and the outputs' are aligned. -/
  runAl : RowsAligned d (c.ra + 48#64)
  outAl : ∀ i < L, RowsAligned d (outA ob i + 48#64)

omit [Host] in
/-- Blocks at two places of a list of blocks that are apart are not one. -/
theorem not_mem_of_pairwise {xs ys : List Region} (h : (xs ++ ys).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) {a : Region} (ha : a ∈ xs)
    (hp : 0 < a.2) : a ∉ ys := fun hb ↦ ne_of_apart ((List.pairwise_append.1 h).2.2 a ha a hb) hp rfl

theorem AtFin.pos (h : AtFin c s t yp p n es' bl own σ tb st) {b : Region} (hb : b ∈ bl ++ own) : 0 < b.2 :=
  (h.base.sofar.apart.2.2 b (h.base.sofar.live_of_lv hb)).2.2.2.2.1

theorem AtFin.parts (h : AtFin c s t yp p n es' bl own σ tb st) :
    ∃ ob obl L fx sb tot P rh, Parts c st.data.dmem bl own ob obl L fx sb tot P rh ∧ PartsHeap c st.data.dmem bl ob obl L tot P rh := by
  obtain ⟨_, gs, w, ob, obl, -, -, hpos, -, hobj, hout, harr, hobl, h24, h104, h16, h192, it, fx, sb, hcut, hsb⟩ := h.model
  obtain ⟨_, _, _, hc, pcs, rh, hk, -, hrun, -, -, hrs, hkv, -, hbl, -, hral⟩ := hobj
  have hdis := h.disj.2
  have hsub := hobl.sub
  have hpc : pcs = c.plan.prog.size := by
    obtain ⟨_, _, hown, -⟩ := hobl.held
    have e := hrun.counts.2.2.1
    rw [show c.ra + 24#64 + 16#64 = c.ra + 40#64 by rw [BitVec.add_assoc]; rfl] at e
    exact e.2.symm.trans hown.len.2
  refine ⟨ob, obl, gs.length, fx, sb, hc.ptr, pcs, rh,
    { outs := hcut.outs, segIn := hsb, arr := harr, sub := hsub, ne := fun i hi j hj hij a ha ha' ↦ ?_, fix := fun k hk q hq ↦ ?_
      cnt := fun j hj hP ↦ ?_, totW := ⟨?_, ?_⟩, tot := fun hP ↦ ?_, rows := hrs, wBase := h24, wL := h16 },
    { heap := fun i hi ↦ ⟨_, _, _, _, (hout i gs[i] (List.getElem?_eq_getElem hi)).2.1⟩
      pcs := fun i hi ↦ ?_
      size := hpc
      apart := hobl.apart
      fresh := hobl.fresh
      steps := ⟨_, hk, _, hkv, hbl, fun hP ↦ ?_⟩
      wEnd := h104
      wCap := h192
      pos := hpos
      runAl := rowsAligned hrs hral.1
      outAl := fun i hi ↦ ?_ }⟩
  · -- two outputs' blocks
    have hp := (List.pairwise_flatMap.1 hobl.apart.2).2
    have hpos := h.pos (List.mem_append_right _ (hsub i hi ha))
    have key : ∀ i j, i < j → j < gs.length → ∀ a ∈ obl i, ∀ b ∈ obl j, Apart a.1 a.2 b.1 b.2 := fun i j hij hj a ha b hb ↦ by
      have := List.pairwise_iff_getElem.1 hp i j (by rw [List.length_range]; omega) (by rw [List.length_range]; exact hj) hij
      rw [List.getElem_range, List.getElem_range] at this
      exact this a ha b hb
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · exact ne_of_apart (key i j hlt hj a ha a ha') hpos rfl
    · exact ne_of_apart (key j i hlt hi a ha' a ha) hpos rfl
  · -- a fixup's count
    obtain ⟨_, _, _, _, _, _, _, hS, -⟩ := hcut.outs.segs k hk
    obtain ⟨x, hx, hin⟩ := hq
    obtain ⟨rs, rk, -, hro, hsl, -⟩ := hobl.rows k hk c.prog h.ins
    obtain ⟨b, hb, hq⟩ := fix_in hro.1 (fun j hj ↦ ⟨_, (hro.2 j hj).1⟩) hS hx hin
    exact ⟨b, hsl.subset hb, hq⟩
  · -- output `j`'s counts
    obtain ⟨⟨x, hx⟩, hheap, -⟩ := hout j gs[j] (List.getElem?_eq_getElem hj)
    have hcv := hx.run.counts
    obtain ⟨m, hm0, hmj⟩ := hobl.counts
    have e40 : slot ob j + 24#64 + 16#64 = slot ob j + 40#64 := by rw [BitVec.add_assoc]; rfl
    have e32 : slot ob j + 24#64 + 8#64 = outA ob j + 32#64 := by rw [BitVec.add_assoc]; rfl
    have hn := hcv.2.2.1
    have hp := hcv.2.1
    rw [e40] at hn
    rw [e32] at hp
    have em : x.pcs = pcs := by
      have e := hrun.counts.2.2.1
      rw [show c.ra + 24#64 + 16#64 = c.ra + 40#64 by rw [BitVec.add_assoc]; rfl] at e
      exact (hn.2.symm.trans (hmj j hj).2).trans (hm0.2.symm.trans e.2)
    have hle : pcs ≤ x.counts.cap.toNat := em ▸ hcv.2.2.2
    have h0 : x.counts.cap ≠ 0 := fun h0 ↦ by
      rw [h0] at hle
      exact hP (Nat.eq_zero_of_le_zero hle)
    exact ⟨x.counts.ptr, _, hp, c.KS.heap_counts _ _ _ _ _ _ _ _ _ _ hheap hcv _ (mem_vecBlock _ 4 h0), Nat.mul_le_mul_left 4 hle⟩
  · have e := hrun.counts.2.1
    rwa [show c.ra + 24#64 + 8#64 = c.ra + 32#64 by rw [BitVec.add_assoc]; rfl] at e
  · have e := hrun.counts.2.2.1
    rwa [show c.ra + 24#64 + 16#64 = c.ra + 40#64 by rw [BitVec.add_assoc]; rfl] at e
  · -- the run's counts
    have hle := hrun.counts.2.2.2
    have h0 : hc.cap ≠ 0 := fun h0 ↦ by
      rw [h0] at hle
      exact hP (Nat.eq_zero_of_le_zero hle)
    have hm := mem_vecBlock hc 4 h0
    have hmbl : (hc.ptr, 4 * hc.cap.toNat) ∈ bl := by
      rw [hbl]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hm))
    refine ⟨_, hmbl, Nat.mul_le_mul_left 4 hle, ?_⟩
    have hpb := (List.pairwise_append.1 hdis).1
    rw [hbl] at hpb
    exact not_mem_of_pairwise (List.pairwise_append.1 hpb).1 (List.mem_append_right _ hm) (h.pos (List.mem_append_left _ hmbl))
  · obtain ⟨m, hm0, hmj⟩ := hobl.counts
    have e := hrun.counts.2.2.1
    rw [show c.ra + 24#64 + 16#64 = c.ra + 40#64 by rw [BitVec.add_assoc]; rfl] at e
    have em : pcs = m := e.2.symm.trans hm0.2
    exact em ▸ hmj i hi
  · have hle := hrun.counts.2.2.2
    have h0 : hc.cap ≠ 0 := fun h0 ↦ by
      rw [h0] at hle
      exact hP (Nat.eq_zero_of_le_zero hle)
    exact ⟨_, List.mem_append_right _ (mem_vecBlock hc 4 h0), Nat.mul_le_mul_left 4 hle⟩
  · obtain ⟨rs, rk, -, hro, -, al⟩ := hobl.rows i hi c.prog h.ins
    refine rowsAligned ⟨hro.1, fun t ht ↦ ?_⟩ al
    have h1 := (hro.2 t (hro.1 ▸ ht)).1
    unfold WalkMem.tableHdr at h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht] at h1
    exact ⟨_, h1⟩

/-! ## `finish`'s premises -/

omit [Host] in
/-- The `RowSet`'s blocks, as `finish` names them (`ASrc.sfBlk`), are those of the shape in memory. -/
theorem sf_blk {F : FinG} {rh : List RowsHdr} (hr : F.FinRows) (hrs : RowSetAt F.d F.rows rh) {b : Region} (hb : b ∈ F.A.sfBlks) :
    b ∈ rowSetBlocks rh := by
  obtain ⟨tb, -, hb⟩ := List.mem_flatMap.1 hb
  have ht : tb.idx < 6 := Nat.lt_succ_of_le tb.idx_le
  obtain ⟨N, hN⟩ := hrs.2 tb.idx (by rw [hrs.1]; exact ht)
  have e : rh[tb.idx]'(by rw [hrs.1]; exact ht) = tableHdr rh tb.idx := by
    unfold WalkMem.tableHdr
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hrs.1]; exact ht)]
    rfl
  rw [e] at hN
  have eH : F.A.hc0 tb = (tableHdr rh tb.idx).outer := hdr_eq (hr.vec tb).1 (hr.vec tb).2 hN.1.1 hN.1.2.1
  have eC : F.A.c0 tb = (tableHdr rh tb.idx).chunks.length := (hr.clen tb).2.symm.trans hN.1.2.2.1.2
  refine tab_blocks hrs.1 ht ?_
  rcases List.mem_append.1 hb with hb | hb
  · rw [eH] at hb
    exact List.mem_append_left _ hb
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
    have hi' : i < (tableHdr rh tb.idx).chunks.length := eC ▸ List.mem_range.1 hi
    obtain ⟨hcap, hv⟩ := hN.2.2.2 i hi'
    have hp := hr.ptrs tb i (List.mem_range.1 hi)
    rw [eH] at hp
    have ep : F.A.cp0 tb i = (tableHdr rh tb.idx).chunks[i].ptr := BitVec.eq_of_toNat_eq (hp.2.symm.trans hv.2.1.2)
    have h0 : (tableHdr rh tb.idx).chunks[i].cap ≠ 0 := fun h0 ↦ by
      rw [h0] at hcap
      exact absurd hcap (by decide)
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.getElem_mem hi', ?_⟩)
    have := mem_vecBlock _ (rowSize tb.idx) h0
    rw [hcap, Pool.FinishCall.rowSize_idx, Nat.mul_comm] at this
    rw [ep, Pool.FinishCall.rowSize_idx]
    exact this

/-- A byte of the `RowSet`'s or the outputs' blocks is none of the pool's. -/
theorem blk_pool {F : FinG} {rt : Runtime} (h : F.FinPre rt) {b : Region} (hb : b ∈ F.A.sfBlks ++ F.A.Bs) {q : BitVec 64}
    (hq : InRange b.1 b.2 q) : ¬ PoolBytes F.σ F.T F.p F.wp F.cell F.tbs F.d q := fun hp ↦
  ((h.pool.entry .xor).shared.2.2.2.1 _ hp).2.2.2 ⟨b, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_append_right _ hb)))), hq⟩

omit [Host] in
/-- Two words of one array with a common byte are one. -/
theorem word_eq {a q : BitVec 64} {P i j : Nat} (ha : a.toNat + 4 * P < 2 ^ 64) (hi : i < P) (hj : j < P)
    (h1 : InRange (a + BitVec.ofNat 64 (4 * i)) 4 q) (h2 : InRange (a + BitVec.ofNat 64 (4 * j)) 4 q) : i = j := by
  have e1 : (a + BitVec.ofNat 64 (4 * i)).toNat = a.toNat + 4 * i := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  have e2 : (a + BitVec.ofNat 64 (4 * j)).toNat = a.toNat + 4 * j := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e1] at h1
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e2] at h2
  omega

/-- **What `finish`'s passes need, from `AtFin`** and the call's read-only objects at its entry: `finish`'s values `F` that are the cut's (`Parts`, `FinIs`)
have `FinEntry`, `FixPre` and `CntPre`, given `FinPre` and what `AtFin` does not say (`PassOff`). -/
theorem AtFin.passPre (h : AtFin c s t yp p n es' bl own σ tb st)
    (h0 : EntryHeld c) {ob : BitVec 64} {obl : Nat → List Region} {L : Nat}
    {fx : Nat → List (BitVec 64 × Nat)} {sb : BitVec 64 → Prop} {tot : BitVec 64} {P : Nat} {rh : List RowsHdr}
    (hP : Parts c st.data.dmem bl own ob obl L fx sb tot P rh) {F : FinG} {rt : Runtime} (I : FinIs c σ st.data.dmem obl fx tot P F)
    (hF : F.FinPre rt) (O : PassOff F c.ra) : F.FinEntry ∧ F.FixPre sb ∧ F.CntPre c.ra := by
  have so := h.base.sofar
  have hro := h.finRo h0
  have hslot : ∃ it, HeadSlots c it st.data.dmem := h.slots
  have hrunW := hslot.choose_spec.ra
  have hra : NoWrap c.ra SegRun.runBytes := h.objs.1.1 _ (List.mem_append_left _ (List.mem_append_left _
    (.tail _ (.tail _ (.tail _ (.head _))))))
  generalize st.data.dmem = d at *
  obtain ⟨rfl, hR, rfl, hsv, hrows, rfl, rfl, rfl, hseg, hBs⟩ := I
  have wL := hF.stack.wL
  have wBase := hF.stack.wBase
  rw [hR] at wL wBase
  obtain rfl : F.L = L := wL.2.symm.trans hP.wL.2
  obtain rfl : F.base = ob := BitVec.eq_of_toNat_eq (wBase.2.symm.trans hP.wBase.2)
  have la := so.apart
  have lvl : ∀ {b}, b ∈ bl ++ own → b ∈ F.σ.live := fun hb ↦ so.live_of_lv hb
  -- an output's block
  have oBs : ∀ {k}, k < F.L → ∀ {b}, b ∈ obl k → b ∈ F.A.Bs := fun {_} hk {b} hb ↦ by
    rw [hBs]
    exact .tail _ (List.mem_flatMap.2 ⟨_, List.mem_range.2 hk, hb⟩)
  have oOwn : ∀ {k}, k < F.L → ∀ {b}, b ∈ obl k → b ∈ bl ++ own := fun {_} hk {_} hb ↦ List.mem_append_right _ (hP.sub _ hk hb)
  have aBs : (F.base, 584 * F.L) ∈ F.A.Bs := by rw [hBs]; exact .head _
  have blOwn : ∀ {b}, b ∈ bl → b ∉ own := fun hb ↦ not_mem_of_pairwise h.disj.2 hb (h.pos (List.mem_append_left _ hb))
  have BsOwn : ∀ {b}, b ∈ F.A.Bs → b ∈ own := fun {b} hb ↦ by
    rw [hBs] at hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hP.arr
    · obtain ⟨k, hk, hb⟩ := List.mem_flatMap.1 hb
      exact hP.sub k (List.mem_range.1 hk) hb
  -- the counts' blocks: the run's at `0`, output `k`'s at `k + 1`
  have cntB : F.P ≠ 0 → ∀ i < F.L + 1, ∃ m, 4 * F.P ≤ m ∧ (i = 0 ∧ (F.tot, m) ∈ bl ∨ ∃ k < F.L, i = k + 1 ∧ (F.A.op k, m) ∈ obl k) :=
    fun hp i hi ↦ by
      rcases i with _ | k
      · obtain ⟨m, h1, h2, -⟩ := hP.tot hp
        exact ⟨m, h2, .inl ⟨rfl, h1⟩⟩
      · have hk : k < F.L := by omega
        obtain ⟨op, m, h1, h2, h3⟩ := hP.cnt k hk hp
        obtain rfl : F.A.op k = op := BitVec.eq_of_toNat_eq ((hF.rows.op k hk).2.symm.trans h1.2)
        exact ⟨m, h3, .inr ⟨k, hk, rfl, h2⟩⟩
  have base_eq : ∀ i < F.L + 1, ∀ j, countAddr F.tot F.seg j i = (if i = 0 then F.tot else F.A.op (i - 1)) + BitVec.ofNat 64 (4 * j) :=
    fun i hi j ↦ by
      unfold countAddr
      split
      · rfl
      · rw [hseg _ (by omega)]
  -- word `i` of pc `j`'s counts: in the block of `i`
  have cntIn : ∀ j < F.P, ∀ i < F.L + 1, ∃ b, b ∈ bl ++ own ∧ b.1 = (if i = 0 then F.tot else F.A.op (i - 1)) ∧ 4 * F.P ≤ b.2 ∧
      (i = 0 ∧ b ∈ bl ∨ ∃ k < F.L, i = k + 1 ∧ b ∈ obl k) ∧ b.1.toNat + 4 * F.P < 2 ^ 64 ∧
      ∀ q, InRange (countAddr F.tot F.seg j i) 4 q → InRange b.1 (4 * F.P) q ∧ InRange b.1 b.2 q := fun j hj i hi ↦ by
    obtain ⟨m, hm, hb⟩ := cntB (by omega) i hi
    have key : ∀ {a : BitVec 64}, (a, m) ∈ bl ++ own → a = (if i = 0 then F.tot else F.A.op (i - 1)) →
        a.toNat + 4 * F.P < 2 ^ 64 ∧ ∀ q, InRange (countAddr F.tot F.seg j i) 4 q → InRange a (4 * F.P) q ∧ InRange a m q := fun {a} hb e ↦ by
      have hlt := (la.2.2 _ (lvl hb)).2.2.2.2.2
      dsimp only at hlt
      refine ⟨by omega, fun q hq ↦ ?_⟩
      rw [base_eq i hi, ← e] at hq
      exact ⟨inRange_of_add hq (by omega) (by omega), inRange_of_add hq (by omega) (by omega)⟩
    rcases hb with ⟨rfl, hb⟩ | ⟨k, hk, rfl, hb⟩
    · have hb' := List.mem_append_left own hb
      obtain ⟨k1, k2⟩ := key hb' (by simp)
      exact ⟨_, hb', by simp, hm, .inl ⟨rfl, hb⟩, k1, k2⟩
    · obtain ⟨k1, k2⟩ := key (oOwn hk hb) (by simp)
      exact ⟨_, oOwn hk hb, by simp, hm, .inr ⟨k, hk, rfl, hb⟩, k1, k2⟩
  -- where the passes write
  have cntW : ∀ {q}, F.CntW q → InRange F.tot (4 * F.P) q ∧ (∃ b ∈ bl ++ own, InRange b.1 b.2 q) ∨
      ∃ k < F.L, ∃ b ∈ obl k, InRange b.1 b.2 q := fun {q} hq ↦ by
    obtain ⟨j, hj, i, -, hi, -, hq⟩ := hq
    have hq : InRange (countAddr F.tot F.seg j i) 4 q := hq
    obtain ⟨b, hb, e, -, hk, -, hin⟩ := cntIn j hj i (by omega)
    obtain ⟨h1, h2⟩ := hin q hq
    rcases hk with ⟨rfl, -⟩ | ⟨k, hk, -, hb'⟩
    · rw [e] at h1
      exact .inl ⟨by simpa using h1, b, hb, h2⟩
    · exact .inr ⟨k, hk, b, hb', h2⟩
  have passB : ∀ {q}, F.PassW q → ∃ b ∈ bl ++ own, InRange b.1 b.2 q := fun {q} hq ↦ by
    rcases hq with ⟨k, hk, hq⟩ | hq
    · obtain ⟨b, hb, hq⟩ := hP.fix k hk q hq
      exact ⟨b, oOwn hk hb, hq⟩
    · rcases cntW hq with ⟨-, hq⟩ | ⟨k, hk, b, hb, hq⟩
      · exact hq
      · exact ⟨b, oOwn hk hb, hq⟩
  have roW : ∀ {r}, r ∈ segRunRoRegions → ∀ {q}, InRange r.1 r.2 q → ¬ F.PassW q := fun {_} hr {q} hq hw ↦ by
    obtain ⟨b, hb, hin⟩ := passB hw
    exact so.off_block (roByte_of hr hq) hb hin
  have fixBs : ∀ {q}, F.FixWrites q → ∃ b ∈ F.A.Bs, InRange b.1 b.2 q := fun ⟨k, hk, hq⟩ ↦ by
    obtain ⟨b, hb, hq⟩ := hP.fix k hk _ hq
    exact ⟨b, oBs hk hb, hq⟩
  have segBs : ∀ {q}, F.FixSegs sb q → ∃ b ∈ F.A.Bs, InRange b.1 b.2 q := fun {q} hq ↦ by
    rcases hq.elim .inl (hP.segIn q) with hq | ⟨k, hk, b, hb, hq⟩
    · exact ⟨_, aBs, hq⟩
    · exact ⟨b, oBs hk hb, hq⟩
  have bsStill : ∀ {q}, (∃ b ∈ F.A.Bs, InRange b.1 b.2 q) → F.Still q ∧ ¬ PoolBytes F.σ F.T F.p F.wp F.cell F.tbs F.d q :=
    fun ⟨b, hb, hq⟩ ↦ ⟨(hF.blk_still (List.mem_append_right _ hb) hq).1, blk_pool hF (List.mem_append_right _ hb) hq⟩
  have fixB : ∀ {q}, F.FixReads sb q ∨ F.FixWrites q → InRange (addrOf fixupsJT) 24 q ∨ ∃ b ∈ F.A.Bs, InRange b.1 b.2 q := fun {q} hq ↦ by
    rcases hq with (hq | hq | hq) | hq
    · exact .inr (segBs (.inl hq))
    · exact .inr (segBs (.inr hq))
    · exact .inl hq
    · exact .inr (fixBs hq)
  have rsIn : ∀ {q}, InRange (c.ra + 32#64) 16 q → InRange c.ra SegRun.runBytes q := fun hq ↦
    inRange_of_add (o := 32) hq (by decide) (by decide)
  have wRs : WordAt F.d (F.R + BitVec.ofNat 64 120) 8 c.ra.toNat := by rw [hR]; exact hrunW
  refine ⟨⟨fun j hj hp ↦ ?_, fun hp ↦ ?_, fun q hq ⟨b, hb, hin⟩ ↦ ?_⟩, ?_, ?_⟩
  · obtain ⟨m, hm, hb⟩ := cntB hp (j + 1) (by omega)
    rcases hb with ⟨h0, -⟩ | ⟨k, hk, e, hb⟩
    · omega
    · obtain rfl : j = k := by omega
      exact ⟨m, oBs hk hb, hm⟩
  · obtain ⟨m, h1, h2, h3⟩ := hP.tot hp
    refine ⟨_, lvl (List.mem_append_left _ h1), fun hb ↦ ?_, Nat.le_refl _, by dsimp only; omega⟩
    rcases List.mem_append.1 hb with hb | hb
    · exact h3 (sf_blk hF.rows (by rw [hrows]; exact hP.rows) hb)
    · exact blOwn h1 (BsOwn hb)
  · rw [hsv] at hq
    have hm : (c.la, 24) ∈ objRegions c := .tail _ (.tail _ (.tail _ (.head _)))
    have hnw : NoWrap c.la 24 := h.objs.1.1 _ (List.mem_append_left _ (List.mem_append_left _ (.tail _ hm)))
    exact not_inRange_of_apart (so.objsLive _ hm b hb) hnw (la.2.2 b hb).2.1 hin hq
  · -- the fixups' pass
    exact
    { wIt := O.wIt
      outLow := hP.outs.outLow
      segs := fun k hk ↦ by
        obtain ⟨s, fp, ctrl, t, cp, nch, addr, hs, hr⟩ := hP.outs.segs k hk
        exact ⟨s, fp, ctrl, t, cp, nch, addr, hs, fun q hq ↦ .inr (hr q hq)⟩
      jtNw := hro.2.2.2.2.2
      jt := hro.2.2.2.2.1
      apart := fun k k' hk hk' hne q h1 h2 ↦ by
        obtain ⟨b, hb, hq⟩ := hP.fix k hk q h1
        obtain ⟨b', hb', hq'⟩ := hP.fix k' hk' q h2
        obtain rfl := live_eq la (lvl (oOwn hk hb)) (lvl (oOwn hk' hb')) hq hq'
        exact hP.ne k hk k' hk' hne b hb hb'
      reads := fun q hq hw ↦ by
        obtain ⟨k, hk, hs⟩ := id hw
        rcases hq with hq | hq | hq
        · exact hP.outs.apart q (.inr hq) k hk hs
        · exact hP.outs.apart q (.inl hq) k hk hs
        · exact roW ro_jt hq (.inl hw)
      still := fun q hq ↦ (fixB hq).elim (fun hq ↦ O.off q (.inl hq)) fun hq ↦ (bsStill hq).1
      low := fun q hq ↦ by
        rcases hq with (hq | hq) | hq
        · have := hP.outs.outLow
          rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hq
          omega
        · exact hP.outs.low q (.inl hq)
        · exact hP.outs.low q (.inr hq)
      pool := fun hT q hq ↦ (fixB hq).elim (fun hq ↦ O.pool hT q (.inl hq)) fun hq ↦ (bsStill hq).2
      vt := hro.1
      vtNw := hro.2.1
      vtOff := fun q hq ↦ ⟨O.off q (.inr (.inl hq)), roW ro_fixVt hq, O.scr q (.inr (.inl hq))⟩ }
  · -- the count pass
    have hlow : F.tot.toNat + 4 * F.P < 2 ^ 64 := by
      rcases Nat.eq_zero_or_pos F.P with h0 | hp
      · rw [h0]
        exact F.tot.isLt
      · obtain ⟨b, -, e, -, -, h1, -⟩ := cntIn 0 hp 0 (by omega)
        rw [e] at h1
        simpa using h1
    exact
    { wRs := wRs
      rsTot := hP.totW.1
      rsP := hP.totW.2
      rsNw := by
        have e : (c.ra + 32#64).toNat = c.ra.toNat + 32 := NativeRustcX64.Sym.toNat_add_ofNat _ 32 (by unfold NoWrap SegRun.runBytes at hra; omega)
        unfold NoWrap SegRun.runBytes at hra
        unfold NoWrap
        omega
      rsFirm := fun q hq ↦ ⟨O.off q (.inr (.inr (.inr (.inl hq)))), fun hw ↦ by
        obtain ⟨b, hb, hin⟩ := passB hw
        exact not_inRange_of_apart (so.objsLive (c.ra, SegRun.runBytes) (.tail _ (.tail _ (.head _))) b (lvl hb)) hra
          (la.2.2 b (lvl hb)).2.1 hin (rsIn hq)⟩
      seg := hseg
      apart :=
        { apart := fun j j' i i' hj hj' hi hi' hne q h1 h2 ↦ by
            obtain ⟨b, hb, e, -, hk, hlt, hin⟩ := cntIn j hj i hi
            obtain ⟨b', hb', e', -, hk', -, hin'⟩ := cntIn j' hj' i' hi'
            obtain rfl := live_eq la (lvl hb) (lvl hb') (hin q h1).2 (hin' q h2).2
            have hii : i = i' := by
              rcases hk with ⟨rfl, hk⟩ | ⟨k, hk, rfl, hbk⟩ <;> rcases hk' with ⟨rfl, hk'⟩ | ⟨k', hk', rfl, hbk'⟩
              · rfl
              · exact absurd (hP.sub k' hk' hbk') (blOwn hk)
              · exact absurd (hP.sub k hk hbk) (blOwn hk')
              · by_contra hn
                exact hP.ne k hk k' hk' (fun e ↦ hn (by rw [e])) b hbk hbk'
            subst hii
            rw [base_eq i hi, ← e] at h1 h2
            exact hne (by rw [word_eq hlt hj hj' h1 h2])
          cell := fun j hj i hi k hk hq ↦ by
            obtain ⟨b, hb, -, -, -, -, hin⟩ := cntIn j hj i hi
            exact hF.bytes.noLive _ (.inr (.inr (.inr (.inr (.inl (inRange_ofLt hk)))))) ⟨b, lvl hb, (hin _ hq).2⟩ }
      totNw := hlow
      cntNw := fun j hj i hi ↦ by
        obtain ⟨b, -, e, -, -, hlt, -⟩ := cntIn j hj i hi
        rw [base_eq i hi, ← e, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
        omega
      cnt := fun q hq ↦ by
        rcases cntW hq with ⟨hq, -⟩ | ⟨k, hk, b, hb, hq⟩
        · exact O.off q (.inr (.inr (.inr (.inr hq))))
        · exact (bsStill ⟨b, oBs hk hb, hq⟩).1
      cntPool := fun hT q hq ↦ by
        rcases cntW hq with ⟨hq, -⟩ | ⟨k, hk, b, hb, hq⟩
        · exact O.pool hT q (.inr (.inr (.inr (.inr hq))))
        · exact (bsStill ⟨b, oBs hk hb, hq⟩).2
      vt := hro.2.2.1
      vtNw := hro.2.2.2.1
      vtOff := fun q hq ↦ ⟨O.off q (.inr (.inr (.inl hq))), roW ro_cntVt hq, O.scr q (.inr (.inr (.inl hq)))⟩ }

end

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.AtFin.passPre
