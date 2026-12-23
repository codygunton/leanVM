module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Drain
import ProverX64V3Clmul.Execute.SegRun.Own.Entry

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: the drain's head

At the drain's head (`loopCut`, pass `i`) region 3 is pending count `i`:

- `loop_cell`: its place and its cell, as the loads read them;
- `pend_fix_apart`, `slot_apart`: the pending counts' block and the fixups' are apart, so the
  fixup's slot is apart from pending count `i`;
- `loop_body`: the fixups with room, to a fixup's store (`bodyCut`);
- `loop_grow`: the fixups full, `grow_one<Fixup>` (which keeps the pending counts' bytes,
  `growVec_segK`) to `grownCut`, or a stop entry;
- `grown_body`: after `grow_one<Fixup>`, to a fixup's store.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (SegLoads eq64)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-- A byte's word below `256`. -/
theorem byte_lt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 1 v) : v < 256 := by
  have := ProverX64V3Clmul.Execute.SegRun.Own.wordOf_lt d a 1
  rw [h.2] at this; simpa using this

/-- `zext8` of a byte. -/
theorem zext8_eval {v : Nat} (h : v < 256) :
    UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 v) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, Sym.low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

variable [Kraken.Labels] {σ : RtState} {d : DataMem} {sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr}

/-- **The pending counts' block and the fixups' are apart.** -/
theorem pend_fix_apart (H : SegHeld σ d sa h s pg pgt ga n gh tb)
    (hp : 0 < h.x.pending.cap.toNat) (hf : 0 < h.x.fixups.cap.toNat) :
    Apart h.x.pending.ptr (8 * h.x.pending.cap.toNat) h.x.fixups.ptr (12 * h.x.fixups.cap.toNat) := by
  have hp0 : h.x.pending.cap ≠ 0 := fun e ↦ by rw [e] at hp; simp at hp
  have hf0 : h.x.fixups.cap ≠ 0 := fun e ↦ by rw [e] at hf; simp at hf
  refine H.rest_apart (SegVec.blocks_split .fixups h) (h.x.pending.ptr, 8 * h.x.pending.cap.toNat)
    ?_ (h.x.fixups.ptr, 12 * h.x.fixups.cap.toNat) ?_
  · simp [SegVec.after, VecHdr.block, show h.x.pending.cap ≠ 0#64 from hp0]
  · simp [SegVec.hdr, SegVec.size, VecHdr.block, show h.x.fixups.cap ≠ 0#64 from hf0]

omit [Kraken.Labels] in
/-- The fixups' block, with room for one more: a block of the tables. -/
theorem fix_block {j : Nat} (hj : j < h.x.fixups.cap.toNat) :
    (h.x.fixups.ptr, 12 * h.x.fixups.cap.toNat) ∈ h.blocks := by
  have hf0 : h.x.fixups.cap ≠ 0 := fun e ↦ by rw [e] at hj; simp at hj
  rw [SegVec.blocks_split .fixups h]
  simp [SegVec.hdr, SegVec.size, VecHdr.block, show h.x.fixups.cap ≠ 0#64 from hf0]

/-- **The fixup's slot is apart from pending count `i`.** -/
theorem slot_apart (H : SegHeld σ d sa h s pg pgt ga n gh tb) {i j : Nat}
    (hi : i < h.x.pending.cap.toNat) (hj : j < h.x.fixups.cap.toNat) :
    Apart (h.x.fixups.ptr + BitVec.ofNat 64 (12 * j)) 12
      (h.x.pending.ptr + BitVec.ofNat 64 (8 * i)) 8 := by
  have hap := pend_fix_apart H (by omega) (by omega)
  have hpb : (h.x.pending.ptr, 8 * h.x.pending.cap.toNat) ∈ h.blocks := RC.pend_block hi
  have hfb : (h.x.fixups.ptr, 12 * h.x.fixups.cap.toNat) ∈ h.blocks := by
    have hf0 : h.x.fixups.cap ≠ 0 := fun e ↦ by rw [e] at hj; simp at hj
    exact fix_block hj
  have nP : NoWrap h.x.pending.ptr (8 * h.x.pending.cap.toNat) := H.disj.1 _ (mem_segRegions hpb)
  have nF : NoWrap h.x.fixups.ptr (12 * h.x.fixups.cap.toNat) := H.disj.1 _ (mem_segRegions hfb)
  exact apart_sub nF (by omega) (by decide) (Hints.apart_symm
    (apart_sub nP (o := 8 * i) (len := 8) (by omega) (by decide) hap))

end

public section

variable [Host] {k : Nat} {r : RC}

namespace RC

variable {ph : VecHdr} {i : Nat} {g : Nat → BitVec 64} {st : MachineState}

/-- **Pending count `i` at the drain's head**: its place, its cell as the code reads them. -/
theorem loop_cell {T : Tbl} (hA : r.At k (loopCut T) (r.qLoop ph i) g st) :
    g 25 = ph.ptr + BitVec.ofNat 64 (8 * i) ∧
      (Sym.un (.zext .W8) .W32 (.load 3 0 1)).eval ((loopCut T).envAt k g st.data) =
        BitVec.ofNat 64 (r.P0[i]'hA.p.2.2.1).1 ∧
      (Sym.load 3 4 4).eval ((loopCut T).envAt k g st.data) =
        BitVec.ofNat 64 (r.P0[i]'hA.p.2.2.1).2 := by
  obtain ⟨hg, -, hi, ⟨σc, hc, tbc, hS, hph, ⟨-, hP⟩, -⟩, h41, -⟩ := hA.p
  set E := (loopCut T).envAt k g st.data
  have hreg := regions_gh (k := k) (B := loopCut T) (more := [(25, 8)]) rfl hg (d := st.data)
  have h3 : E.regions[3]? = some (g 25, 8) := by rw [hreg]; rfl
  have hal := hA.m.aliases (.var 41) 3 8 rfl
  rw [Env.base_eq h3] at hal
  have h25 : g 25 = ph.ptr + BitVec.ofNat 64 (8 * i) := by
    have e : g 41 = g 25 + BitVec.ofInt 64 8 := hal
    rw [h41, alias8] at e
    exact (add_right_cancel e).symm
  obtain ⟨w0, w4⟩ := hP i hi
  rw [← h25] at w0
  rw [show 8 * i + 4 = 8 * i + 4 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc, ← h25] at w4
  refine ⟨h25, ?_, Reads.load_of (Env.base_eq h3) w4⟩
  have w0' : WordAt st.data.dmem (g 25 + BitVec.ofNat 64 0) 1 (r.P0[i]'hi).1 := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact w0
  show UnOp.apply (.zext .W8) .W32 ((Sym.load 3 0 1).eval E) = _
  rw [Reads.load_of (Env.base_eq h3) w0', zext8_eval (byte_lt w0)]

/-- The ghosts `41` to `45` (`LoopG`) across an edge whose `σ` keeps them. -/
theorem loopG_keep {σ : List (Nat × Sym)} {E : Env} (hE : ∀ j, E.vars j = g j)
    (hσ : [41, 42, 43, 44, 45].all (fun j ↦ σ.lookup j == none) = true)
    (hL : r.LoopG ph i g) : r.LoopG ph i (gOf σ E) := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hσ
  obtain ⟨h1, h2, h3, h4, h5⟩ := hσ
  obtain ⟨l1, l2, l3, l4, l5⟩ := hL
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Reads.RC.gOf_keep h1, hE]; exact l1
  · rw [Reads.RC.gOf_keep h2, hE]; exact l2
  · rw [Reads.RC.gOf_keep h3, hE]; exact l3
  · rw [Reads.RC.gOf_keep h4, hE]; exact l4
  · rw [Reads.RC.gOf_keep h5, hE]; exact l5

/-- The fixup's slot as `σSlot` computes it, `fixups.ptr + 12 len`. -/
theorem slot_eval {E : Env} {hc : SegHdrs} {len : Nat}
    (hptr : (Sym.load 1 32 8).eval E = hc.x.fixups.ptr)
    (h43 : E.vars 43 = BitVec.ofNat 64 (12 * len + 9)) :
    fixSlotS.eval E = hc.x.fixups.ptr + BitVec.ofNat 64 (12 * len + 9) ∧
      (Sym.bin .add .W64 fixSlotS (.lit (2 ^ 64 - 9))).eval E =
        hc.x.fixups.ptr + BitVec.ofNat 64 (12 * len) := by
  have e : fixSlotS.eval E = hc.x.fixups.ptr + BitVec.ofNat 64 (12 * len + 9) := by
    simp only [fixSlotS, eval_mkAdd64]
    rw [hptr]
    exact congrArg _ h43
  refine ⟨e, ?_⟩
  show BinOp.apply .add .W64 (fixSlotS.eval E) (BitVec.ofNat 64 (2 ^ 64 - 9)) = _
  rw [e, slot9]

/-- The room test, `len ≠ cap`, with `len ≤ cap`: `len < cap`. -/
theorem room_of {E : Env} {len cap : Nat} (h42 : E.vars 42 = BitVec.ofNat 64 len)
    (hcap : (Sym.load 1 24 8).eval E = BitVec.ofNat 64 cap) (hle : len ≤ cap) (hc : cap < 2 ^ 64)
    (hz : roomC.eval E = true) : len < cap := by
  have hz' : (!CmpOp.apply .eq .W64 (E.vars 42) ((Sym.load 1 24 8).eval E)) = true := hz
  rw [h42, hcap, eq64 (by omega) hc] at hz'
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hz'
  omega

/-- The full test, `len = cap`. -/
theorem full_of {E : Env} {len cap : Nat} (h42 : E.vars 42 = BitVec.ofNat 64 len)
    (hcap : (Sym.load 1 24 8).eval E = BitVec.ofNat 64 cap) (hc : cap < 2 ^ 64) (hle : len ≤ cap)
    (hz : roomC.eval E = false) : len = cap := by
  have hz' : (!CmpOp.apply .eq .W64 (E.vars 42) ((Sym.load 1 24 8).eval E)) = false := hz
  rw [h42, hcap, eq64 (by omega) hc] at hz'
  simpa using hz'

/-- **The drain's head to a fixup's store**, the fixups with room. -/
theorem loop_body {T : Tbl} (P : r.Pre) (hT : T = mulT ∨ T = xorT) (W : TblW T) {st' : MachineState}
    (hA : r.At k (loopCut T) (r.qLoop ph i) g st)
    (hm : Match ((loopCut T).envAt k g st.data) W.loop0 st'.data)
    (hc : CondsOk ((loopCut T).envAt k g st.data) [(roomC, true)])
    (hpc : st'.pc = Host.addrOf (k + (bodyCut T).i)) :
    r.At k (bodyCut T) (r.qBody ph i) (gOf (σPc ++ σSlot) ((loopCut T).envAt k g st.data)) st' := by
  obtain ⟨hg, hdf, hi, ⟨σc, hc', tbc, hS, hph, hPI, -⟩, hL⟩ := hA.p
  obtain ⟨h25, h46, h47⟩ := loop_cell hA
  set E := (loopCut T).envAt k g st.data with hE
  have hrs : (loopCut T).rs = rs0 ++ [(25, 8)] := rfl
  have hchk := W.ok
  simp only [drainOk, drainChecks, List.all_cons, List.all_nil, id_eq, Bool.and_true,
    Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨-, -, ⟨hok, hcov⟩, -⟩ := hchk
  have hrsp : (loopCut T).S.reg .rsp = some (.ptr 0 8) :=
    rsp_cuts _ (by rcases hT with rfl | rfl <;> simp [cuts])
  obtain ⟨hSeg, hsame⟩ := leaf_seg0 P hrs hrsp hA hS hm hok
  have H := hS.step.held
  obtain ⟨f40, f24, f32, fle⟩ := fix_loads (k := k) (d := st.data) hrs hg H
  have hlt : (r.D i).seg.fixups.size < hc'.x.fixups.cap.toNat :=
    room_of hL.2.1 f24 fle (hc'.x.fixups.cap.isLt) hc.1
  set g' := gOf (σPc ++ σSlot) E with hg'
  have hg2 : r.Gh g' := gh_of (k := k) (A := loopCut T) (d := st.data) (by decide) hg
  obtain ⟨-, h26⟩ := slot_eval (len := (r.D i).seg.fixups.size) f32 hL.2.2.1
  have h26' : g' 26 = hc'.x.fixups.ptr + BitVec.ofNat 64 (12 * (r.D i).seg.fixups.size) := h26
  have h25' : g' 25 = ph.ptr + BitVec.ofNat 64 (8 * i) := (Reads.RC.gOf_keep (by decide)).trans h25
  have hpi : i < hc'.x.pending.cap.toNat := by rw [hph]; exact lt_of_lt_of_le hi hPI.1
  have hfresh := fresh2_blockCell (B := bodyCut T) (more := [(25, 8)]) (j := 26) (len := 12) P hSeg (by decide) rfl
    (by rcases hT with rfl | rfl <;> decide) (by rcases hT with rfl | rfl <;> decide) hg2
    (fun q hq ↦ by
      simp only [List.mem_singleton] at hq; subst hq
      rw [h26', h25', ← hph]; exact slot_apart H hpi hlt)
    (fix_block hlt) (o := 12 * (r.D i).seg.fixups.size) (by dsimp only; omega) h26'
  refine next hA hm hpc hok hcov (by rcases hT with rfl | rfl <;> decide) (by decide) hfresh ?_ rfl
    ⟨hi, ⟨σc, hc', tbc, hSeg, hph, ⟨hPI.1, fun j hj ↦ ⟨(hPI.2 j hj).1.of_agree fun _ _ ↦ hsame _,
      (hPI.2 j hj).2.of_agree fun _ _ ↦ hsame _⟩⟩, hlt, h26'⟩,
      loopG_keep (fun _ ↦ rfl) (by decide) hL, h46, h47⟩
  -- the aliases: R13 past pending count `i`, the fixup's tag byte
  have hreg := regions_gh (k := k) (B := bodyCut T) (more := [(25, 8), (26, 12)]) rfl hg2
    (d := st'.data)
  intro q hq
  simp only [bodyCut, mkCut, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with hq | hq <;> subst hq
  · show g' 41 = ((bodyCut T).envAt k g' st'.data).base 3 + BitVec.ofInt 64 8
    rw [Env.base_eq (by rw [hreg]; rfl), h25']
    show (Sym.var 41).eval E = _
    rw [show (Sym.var 41).eval E = g 41 from rfl, hL.1]; exact alias8 _ _
  · have L' := fix_loads (k := k) (B := bodyCut T) (more := [(25, 8), (26, 12)]) rfl hg2
      (d := st'.data) hSeg.step.held
    obtain ⟨e, -⟩ := slot_eval (E := (bodyCut T).envAt k g' st'.data)
      (len := (r.D i).seg.fixups.size) L'.2.2.1
      ((Reads.RC.gOf_keep (by decide)).trans hL.2.2.1)
    show fixSlotS.eval _ = ((bodyCut T).envAt k g' st'.data).base 4 + BitVec.ofInt 64 9
    rw [e, Env.base_eq (by rw [hreg]; rfl), h26', BitVec.add_assoc,
      show BitVec.ofInt 64 9 = BitVec.ofNat 64 9 from rfl, ← BitVec.ofNat_add]

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Row
