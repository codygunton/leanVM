module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Drain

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

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open ProverAsm.Runtime.X64.GrowOneCopies (fixupGrowOneSym)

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
  have := ProverX64V3Clmul.Trace.wordOf_lt' d a 1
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
  have hpb : (h.x.pending.ptr, 8 * h.x.pending.cap.toNat) ∈ h.blocks := pend_block hi
  have hfb : (h.x.fixups.ptr, 12 * h.x.fixups.cap.toNat) ∈ h.blocks := by
    have hf0 : h.x.fixups.cap ≠ 0 := fun e ↦ by rw [e] at hj; simp at hj
    exact fix_block hj
  have nP : NoWrap h.x.pending.ptr (8 * h.x.pending.cap.toNat) := H.disj.1 _ (mem_segRegions hpb)
  have nF : NoWrap h.x.fixups.ptr (12 * h.x.fixups.cap.toNat) := H.disj.1 _ (mem_segRegions hfb)
  exact apart_sub nF (by omega) (by decide) (Hints.apart_symm
    (apart_sub nP (o := 8 * i) (len := 8) (by omega) (by decide) hap))

end

public section

variable [Host] {k : Nat} {r : DC}

namespace DC

variable {ph : VecHdr} {i : Nat} {g : Nat → BitVec 64} {st : MachineState}

/-- **Pending count `i` at the drain's head**: its place, its cell as the code reads them. -/
theorem loop_cell {T : DT} (hA : r.At k (loopCut T) (r.qLoop ph i) g st) :
    g 25 = ph.ptr + BitVec.ofNat 64 (8 * i) ∧
      (Sym.un (.zext .W8) .W32 (.load 3 0 1)).eval ((loopCut T).envAt k g st.data) =
        BitVec.ofNat 64 (r.P0[i]'hA.p.2.2.1).1 ∧
      (Sym.load 3 4 4).eval ((loopCut T).envAt k g st.data) =
        BitVec.ofNat 64 (r.P0[i]'hA.p.2.2.1).2 := by
  obtain ⟨hg, -, hi, ⟨σc, hc, tbc, hS, hph, ⟨-, hP⟩, -⟩, h41, -⟩ := hA.p
  set E := (loopCut T).envAt k g st.data
  have hreg := RC.regions_gh (k := k) (B := loopCut T) (more := [(25, 8)]) rfl hg (d := st.data)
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
  refine ⟨h25, ?_, Arith.Reads.load_of (Env.base_eq h3) w4⟩
  have w0' : WordAt st.data.dmem (g 25 + BitVec.ofNat 64 0) 1 (r.P0[i]'hi).1 := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact w0
  show UnOp.apply (.zext .W8) .W32 ((Sym.load 3 0 1).eval E) = _
  rw [Arith.Reads.load_of (Env.base_eq h3) w0', zext8_eval (byte_lt w0)]

/-- The ghosts `41` to `45` (`LoopG`) across an edge whose `σ` keeps them. -/
theorem loopG_keep {σ : List (Nat × Sym)} {E : Env} (hE : ∀ j, E.vars j = g j)
    (hσ : [41, 42, 43, 44, 45].all (fun j ↦ σ.lookup j == none) = true)
    (hL : r.LoopG ph i g) : r.LoopG ph i (gOf σ E) := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hσ
  obtain ⟨h1, h2, h3, h4, h5⟩ := hσ
  obtain ⟨l1, l2, l3, l4, l5⟩ := hL
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Arith.Reads.RC.gOf_keep h1, hE]; exact l1
  · rw [Arith.Reads.RC.gOf_keep h2, hE]; exact l2
  · rw [Arith.Reads.RC.gOf_keep h3, hE]; exact l3
  · rw [Arith.Reads.RC.gOf_keep h4, hE]; exact l4
  · rw [Arith.Reads.RC.gOf_keep h5, hE]; exact l5

/-- A ghost `σ` gives. -/
theorem gOf_of {σ : List (Nat × Sym)} {E : Env} {j : Nat} {x : Sym} (h : σ.lookup j = some x) :
    gOf σ E j = x.eval E := by
  simp [gOf, sv, h]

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

/-- **To a fixup's store** (`bodyCut`) from a cut `A` whose region 3 is pending count `i`: the
machine at `D i` with room for the fixup, the leaf without writes, `σ` keeping the drain's ghosts
and giving the count's place and cell (46, 47) and the fixup's slot (26). -/
theorem to_body {T : DT} (P : r.Loc) {A : Cut2}
    (hrs : A.rs = rs0 ++ [(25, 8)]) (hrsp : A.S.reg .rsp = some (.ptr 0 8))
    {Q : (Nat → BitVec 64) → MachineData → Prop} (hA : r.At k A Q g st)
    {σc : RtState} {hc : SegHdrs} {tbc : Option GPowHdr} (hS : r.Seg σc hc (r.D i) tbc st.data)
    (hph : hc.x.pending = ph) (hPI : r.PendIn ph st.data) (hi : i < r.P0.size)
    (hlt : (r.D i).seg.fixups.size < hc.x.fixups.cap.toNat) (hL : r.LoopG ph i g)
    (h25 : g 25 = ph.ptr + BitVec.ofNat 64 (8 * i)) {σ : List (Nat × Sym)}
    (hσ : ghKeys.all (fun j ↦ σ.lookup j == none) = true)
    (hσL : [25, 41, 42, 43, 44, 45].all (fun j ↦ σ.lookup j == none) = true)
    (h26 : gOf σ (A.envAt k g st.data) 26 =
      hc.x.fixups.ptr + BitVec.ofNat 64 (12 * (r.D i).seg.fixups.size))
    (h46 : gOf σ (A.envAt k g st.data) 46 = BitVec.ofNat 64 (r.P0[i]'hi).1)
    (h47 : gOf σ (A.envAt k g st.data) 47 = BitVec.ofNat 64 (r.P0[i]'hi).2)
    {S : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + (bodyCut T).i)) (hok : edgeOk2 σ A (bodyCut T) 4 S [] = true)
    (hcov : (low A.dirty).all (covered σ [] A (bodyCut T)) = true)
    (hhi : highBorn A (A.dirty ++ []) = true) :
    r.At k (bodyCut T) (r.qBody ph i) (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨hg, -, -⟩ := hA.p
  set E := A.envAt k g st.data with hE
  obtain ⟨hSeg, hsame⟩ := RC.leaf_seg0 P hrs hrsp hA hS hm hok
  have H := hS.step.held
  set g' := gOf σ E with hg'
  have hg2 : r.Gh g' := RC.gh_of (k := k) (A := A) (d := st.data) hσ hg
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hσL
  obtain ⟨k25, k41, k42, k43, k44, k45⟩ := hσL
  have h25' : g' 25 = ph.ptr + BitVec.ofNat 64 (8 * i) := (Arith.Reads.RC.gOf_keep k25).trans h25
  have hpi : i < hc.x.pending.cap.toNat := by rw [hph]; exact lt_of_lt_of_le hi hPI.1
  have hfresh := fresh2_blockCell (B := bodyCut T) (more := [(25, 8)]) (j := 26) (len := 12) P
    hSeg (by decide) rfl ro2_mkCut (mem_born (by decide)) hg2
    (fun q hq ↦ by
      simp only [List.mem_singleton] at hq; subst hq
      rw [h26, h25', ← hph]; exact slot_apart H hpi hlt)
    (fix_block hlt) (o := 12 * (r.D i).seg.fixups.size) (by dsimp only; omega) h26
  have hL' : r.LoopG ph i g' :=
    ⟨(Arith.Reads.RC.gOf_keep k41).trans hL.1, (Arith.Reads.RC.gOf_keep k42).trans hL.2.1,
      (Arith.Reads.RC.gOf_keep k43).trans hL.2.2.1, (Arith.Reads.RC.gOf_keep k44).trans hL.2.2.2.1,
      (Arith.Reads.RC.gOf_keep k45).trans hL.2.2.2.2⟩
  refine RC.next hA hm hpc hok (by simpa using hcov) hhi hσ hfresh ?_ rfl
    ⟨hi, ⟨σc, hc, tbc, hSeg, hph, ⟨hPI.1, fun j hj ↦ ⟨(hPI.2 j hj).1.of_agree fun _ _ ↦ hsame _,
      (hPI.2 j hj).2.of_agree fun _ _ ↦ hsame _⟩⟩, hlt, h26⟩, hL', h46, h47⟩
  -- the aliases: R13 past pending count `i`, the fixup's tag byte
  have hreg := RC.regions_gh (k := k) (B := bodyCut T) (more := [(25, 8), (26, 12)]) rfl hg2
    (d := st'.data)
  intro q hq
  simp only [bodyCut, mkCut, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with hq | hq <;> subst hq
  · show g' 41 = ((bodyCut T).envAt k g' st'.data).base 3 + BitVec.ofInt 64 8
    rw [Env.base_eq (by rw [hreg]; rfl), h25', hL'.1]
    exact alias8 _ _
  · have L' := fix_loads (k := k) (B := bodyCut T) (more := [(25, 8), (26, 12)]) rfl hg2
      (d := st'.data) hSeg.step.held
    obtain ⟨e, -⟩ := slot_eval (E := (bodyCut T).envAt k g' st'.data)
      (len := (r.D i).seg.fixups.size) L'.2.2.1 hL'.2.2.1
    show fixSlotS.eval _ = ((bodyCut T).envAt k g' st'.data).base 4 + BitVec.ofInt 64 9
    rw [e, Env.base_eq (by rw [hreg]; rfl), h26, BitVec.add_assoc,
      show BitVec.ofInt 64 9 = BitVec.ofNat 64 9 from rfl, ← BitVec.ofNat_add]

/-- **The drain's head to a fixup's store**, the fixups with room. -/
theorem loop_body {T : DT} (P : r.Loc) (W : DWD T)
    {st' : MachineState} (hA : r.At k (loopCut T) (r.qLoop ph i) g st)
    (hm : Match ((loopCut T).envAt k g st.data) W.loop0 st'.data)
    (hc : CondsOk ((loopCut T).envAt k g st.data) [(roomC, true)])
    (hpc : st'.pc = Host.addrOf (k + (bodyCut T).i)) :
    r.At k (bodyCut T) (r.qBody ph i) (gOf (σPc ++ σSlot) ((loopCut T).envAt k g st.data)) st' := by
  obtain ⟨hg, -, hi, ⟨σc, hc', tbc, hS, hph, hPI, -⟩, hL⟩ := hA.p
  obtain ⟨h25, h46, h47⟩ := loop_cell hA
  have hrs : (loopCut T).rs = rs0 ++ [(25, 8)] := rfl
  have hchk := W.ok
  simp only [drainDChecks, List.all_cons, List.all_nil, id_eq, Bool.and_true,
    Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨-, -, ⟨hok, hcov⟩, -⟩ := hchk
  obtain ⟨-, f24, f32, fle⟩ := fix_loads (k := k) (d := st.data) hrs hg hS.step.held
  have hlt : (r.D i).seg.fixups.size < hc'.x.fixups.cap.toNat :=
    room_of hL.2.1 f24 fle (hc'.x.fixups.cap.isLt) hc.1
  exact to_body P hrs (rsp_mkCut) hA hS hph hPI
    hi hlt hL h25 (by decide) (by decide) ((gOf_of rfl).trans (slot_eval f32 hL.2.2.1).2)
    ((gOf_of rfl).trans h46) ((gOf_of rfl).trans h47) hm hpc hok hcov W.hb_loop

/-- **After `grow_one<Fixup>` to a fixup's store.** -/
theorem grown_body {T : DT} (P : r.Loc) (W : DWD T)
    {st' : MachineState} (hA : r.At k (grownCut T) (r.qGrown ph i) g st)
    (hm : Match ((grownCut T).envAt k g st.data) W.grown st'.data)
    (hpc : st'.pc = Host.addrOf (k + (bodyCut T).i)) :
    r.At k (bodyCut T) (r.qBody ph i) (gOf σSlot ((grownCut T).envAt k g st.data)) st' := by
  obtain ⟨hg, -, hi, ⟨σc, hc', tbc, hS, hph, hPI, hlt⟩, hL, h46, h47⟩ := hA.p
  have hrs : (grownCut T).rs = rs0 ++ [(25, 8)] := rfl
  set E := (grownCut T).envAt k g st.data
  have hreg := RC.regions_gh (k := k) (B := grownCut T) (more := [(25, 8)]) rfl hg (d := st.data)
  have h3 : E.regions[3]? = some (g 25, 8) := by rw [hreg]; rfl
  have hal := hA.m.aliases (.var 41) 3 8 rfl
  rw [Env.base_eq h3] at hal
  have h25 : g 25 = ph.ptr + BitVec.ofNat 64 (8 * i) := by
    have e : g 41 = g 25 + BitVec.ofInt 64 8 := hal
    rw [hL.1, alias8] at e
    exact (add_right_cancel e).symm
  have hchk := W.ok
  simp only [drainDChecks, List.all_cons, List.all_nil, id_eq, Bool.and_true,
    Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨-, -, -, -, ⟨hok, hcov⟩, -⟩ := hchk
  obtain ⟨-, -, f32, -⟩ := fix_loads (k := k) (d := st.data) hrs hg hS.step.held
  exact to_body P hrs (rsp_mkCut) hA hS hph hPI
    hi hlt hL h25 (by decide) (by decide) ((gOf_of rfl).trans (slot_eval f32 hL.2.2.1).2)
    ((Arith.Reads.RC.gOf_keep rfl).trans h46) ((Arith.Reads.RC.gOf_keep rfl).trans h47) hm hpc hok hcov
    W.hb_grown

omit [Host] in
/-- The pending counts' block among the blocks after the fixups'. -/
theorem pend_after {hc : SegHdrs} (hp : 0 < hc.x.pending.cap.toNat) :
    (hc.x.pending.ptr, 8 * hc.x.pending.cap.toNat) ∈
      SegVec.fixups.before hc ++ SegVec.fixups.after hc := by
  have hp0 : hc.x.pending.cap ≠ 0#64 := fun e ↦ by rw [e] at hp; simp at hp
  simp [SegVec.after, VecHdr.block, hp0]

/-- **The drain's head, the fixups full: `grow_one<Fixup>`**, to `grownCut` with room for the
fixup, the pending counts' bytes kept, or a stop entry in it. `hsD`: the drain starts at the piece's machine; `hc`: the leaf's test. -/
theorem loop_grow {T : DT} {E : RunCfg} (hF : E.Full) (hI : HIn E r.ctx) (hsD : r.sD = r.s) (P : r.Loc) (W : DWD T)
    (hG : GrowOneE E fixupGrowOneSym 12 4 r.c.rt r.c.S)
    {st1 : MachineState} (hA : r.At k (loopCut T) (r.qLoop ph i) g st)
    (hm : Match ((loopCut T).envAt k g st.data) W.loop1 st1.data)
    (hc : CondsOk ((loopCut T).envAt k g st.data) [(roomC, false)])
    (hpc : Stop.Ok ((loopCut T).envAt k g st.data) k st1 (.call fixupGrowOneSym T.grown)) :
    Eventually E.tr (fun st2 ↦
      r.At k (grownCut T) (r.qGrown ph i) (gC σPc [] [] ((loopCut T).envAt k g st.data) st2.data)
        st2 ∨ E.Stp st2) st1 := by
  obtain ⟨hg, hdf, hi, ⟨σc, hc', tbc, hS, hph, hPI, -⟩, hL⟩ := hA.p
  obtain ⟨h25, h46, h47⟩ := loop_cell hA
  set V := (loopCut T).envAt k g st.data with hV
  have hrs : (loopCut T).rs = rs0 ++ [(25, 8)] := rfl
  have hreg := RC.regions_gh (k := k) hrs hg (d := st.data)
  obtain ⟨h0, h1, -, -, -⟩ := RC.env_gh (k := k) hrs hg (d := st.data)
  have h3 : V.regions[3]? = some (g 25, 8) := by rw [hreg]; rfl
  have hchk := W.ok
  simp only [drainDChecks, List.all_cons, List.all_nil, id_eq, Bool.and_true,
    Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨-, -, -, ⟨⟨⟨⟨hcall, hwl⟩, hcov⟩, hrdi⟩, hrsp1⟩, -⟩ := hchk
  have H := hS.step.held
  have hfit : AnyStop E ∨ ProverX64V3Clmul.Runtime.GrowFits 12 hc'.x.fixups := by
    obtain ⟨-, f24, -, fle⟩ := fix_loads (k := k) (d := st.data) hrs hg H
    have hfull := full_of hL.2.1 f24 hc'.x.fixups.cap.isLt fle hc.1
    have e0 := r.D_fixups i hi.le
    have e1 : i < r.sD.seg.pending.size := hi
    rw [hsD] at e0 e1
    exact hI.room.imp_right fun h ↦ h.counts_growFits (by decide) (by dsimp only [RC.ctx, pctx]; omega)
  have hnwS : NoWrap r.c.sa 272 := H.disj.1 _ List.mem_cons_self
  have hnw3 : NoWrap (g 25) 8 := hA.wf.noWrap 3 _ _ h3
  have hk1 := hm.kept_ro hA.wf
  have hso1 := hm.sameOutside_within hA.wf hwl
  -- The walk to the call writes only the return slot, a frame byte.
  have hfr1 : ∀ p, InLim V [(0, 0, 8)] p → r.Fr p := fun p hp ↦ by
    obtain ⟨q, hq, hin⟩ := inLim_range hp
    rw [List.mem_singleton] at hq; subst hq
    rw [Env.base_eq h0] at hin
    exact inRange_of_off P.fr.noWrap (by decide) hin
  have H1 : SegHeld σc st1.data.dmem r.c.sa hc' (r.D i) r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc :=
    H.agree hk1 fun p hf ↦ hso1 p fun hin ↦
      foot_not_frame H (RC.Seg.frameOk P hS).1 hf (hfr1 p hin)
  have hrdi1 : reg st1.data .rdi = r.c.sa + BitVec.ofNat 64 SegVec.fixups.off := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show V.base 1 + BitVec.ofInt 64 24 = _
    rw [Env.base_eq h1]
    rfl
  have hpi : i < hc'.x.pending.cap.toNat := by rw [hph]; exact lt_of_lt_of_le hi hPI.1
  have hpb : (hc'.x.pending.ptr, 8 * hc'.x.pending.cap.toNat) ∈ hc'.blocks := pend_block hpi
  refine RC.callSeg hF hI (sc1 := r.D i) (sc' := r.D i) (ret := fun m h' m2 ↦
      GrownVec .fixups hc' (r.D i).seg h' ∧
        ∀ b ∈ SegVec.fixups.before hc' ++ SegVec.fixups.after hc', AgreeAt m.dmem m2.dmem b.1 b.2)
    P hrs (rsp_mkCut) hA hS hm hpc rfl hcall hrsp1
    (by decide) (fun a ⟨q, hq, _⟩ ↦ by simp at hq) rfl rfl H1 rfl (fun _ h ↦ h)
    (fun m hm' ↦ growVec_segK .fixups hG σc r.c.sa hc' (r.D i) r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh
      tbc m hm') (fun h hr ↦ ⟨⟨h, hrdi1⟩, hI.growIn hnwS hr .fixups hrdi1 h.toSegOn hS.step.g hfit⟩) rfl
    (fun a ha ↦ ⟨(1, 0, 272), by simp, r.c.sa, 272, h1,
      by have := (inRange_toNat hnwS).1 ha; dsimp only; omega,
      by have := (inRange_toNat hnwS).1 ha; dsimp only; omega⟩)
    (fun j hj b n hb i' hi' ↦ ?_) hcov W.hb_loopG (by decide) rfl ?_
  · rw [hreg] at hb
    have hj3 : j = 3 := by
      have := (List.getElem?_eq_some_iff.mp hb).1
      simp at this; omega
    subst hj3
    simp only [List.getElem?_cons_succ, List.map_cons, List.map_nil, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨(3, 0, 8), by simp, g 25, 8, h3, ?_, ?_⟩ <;>
      · have := (nw_sub (o := i') (len := 1) hnw3 (by omega) (by decide)).2
        dsimp only; omega
  · intro st2 σ' h' tb' hS2 ⟨hgrown, hag⟩ hdf2
    obtain ⟨y, rfl, -, hlt⟩ := hgrown
    have hreg2 := RC.regions_gh (k := k) (B := grownCut T) (more := [(25, 8)]) rfl
      (RC.gh_gC (k := k) (r := r.toRC) (A := loopCut T) (d := st.data) (d2 := st2.data) (σ := σPc) (res := [])
        (by decide) hg) (d := st2.data)
    have k25 : gC σPc [] [] V st2.data 25 = g 25 := RC.gC_keep (by decide) (by decide)
    have k41 : gC σPc [] [] V st2.data 41 = g 41 := RC.gC_keep (by decide) (by decide)
    refine ⟨fresh2_none (by simp [grownCut, mkCut, rs0]), fun q hq ↦ ?_, hi, ⟨σ', _, tb', hS2, hph, ⟨hPI.1, ?_⟩, ?_⟩,
      ⟨k41.trans hL.1, (RC.gC_keep (by decide) (by decide)).trans hL.2.1,
        (RC.gC_keep (by decide) (by decide)).trans hL.2.2.1,
        (RC.gC_keep (by decide) (by decide)).trans hL.2.2.2.1,
        (RC.gC_keep (by decide) (by decide)).trans hL.2.2.2.2⟩,
      (gOf_of rfl).trans h46, (gOf_of rfl).trans h47⟩
    · simp only [grownCut, mkCut, List.mem_singleton] at hq
      subst hq
      show gC σPc [] [] V st2.data 41 = ((grownCut T).envAt k _ st2.data).base 3 + BitVec.ofInt 64 8
      rw [Env.base_eq (by rw [hreg2]; rfl), k41, k25, hL.1, h25]
      exact alias8 _ _
    · -- the pending counts' bytes: not the return slot's, in a block `grow_one` keeps
      refine PendingAt.agree hPI.2 (AgreeAt.of_inRange fun p hp ↦ ?_)
      have hpos : 0 < r.P0.size := by omega
      have hin : InRange hc'.x.pending.ptr (8 * hc'.x.pending.cap.toNat) p := by
        rw [hph]; have := hPI.1; unfold InRange at hp ⊢; omega
      rw [(hag _ (pend_after (by omega))).get hin]
      exact hso1 p fun hl ↦ blk_not_fr P hS hpb hin (hfr1 p hl)
    · show (r.D i).seg.fixups.size < y.cap.toNat
      exact hlt

end DC

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
