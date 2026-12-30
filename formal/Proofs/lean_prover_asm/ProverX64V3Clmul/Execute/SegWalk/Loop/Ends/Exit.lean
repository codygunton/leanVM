module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Ends.Base
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Ends.RowsOut
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Ends.ExitWalks
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.Env

/-!
# `walk::<Segment>`'s write-back (x86-64): `Pieces.exit`

From `ExitSt` (`.LBB520_1592`, 9971; EAX the pc, ECX `fp`, BL `b`), the walk `wEx1` puts the run's
pc, `fp`, `next_free`, step count, taken streams, bytecode counts and profile back into the `Run`,
copies the frame's `RowSet` (the five tables from `1152`, `KECCAK`'s at `1424`) to `192(%rsp)`, and
calls `drop_glue::<RowSet>` on the `Run`'s placeholder (`ra + 48`), six empty tables that own no
block (`Held.places`, `Glue.rowSet_empty`); `wEx2` copies the `RowSet` into the `Run`, writes
`Ok(b)`, pops the frame and returns.

The exits' environment here is the frame, the result and the `Run` (`Ctx.exRegs`, `exSizes`).
The objects at the end are the loop's: the run in the `Run` (`RunAt`), the segment and its tables
untouched (`Dropping.segFull`), the rows moved into the `Run` (`RowTableAt.move`), the Keccak steps
kept; `HeapLaws.heap_close` closes the heap. `exit_piece`: `Pieces.exit`, given the heap's laws and
the drop's contract (`RowsDropE`), under a run.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (GPowHdr tableNew TableMem)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.KeccakGkr (Frame InBlocks not_inRange_of_apart')
open ProverX64V3Clmul.Execute.Ends (LimW limMisses Match.word_written)

@[expose] public section

/-- **The exits' regions**: the frame, the result, the `Run` (`exSizes`). -/
def Ctx.exRegs (c : Ctx) : List Region := [frameReg c.R, (c.res, walkResBytes), (c.ra, runBytes)]

/-- The write-back's write ranges before the drop and after it. -/
def exLim1 : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 200, 392), (2, 0, 48), (2, 240, 288)]

def exLim2 : List (Nat × Nat × Nat) := [(1, 0, 9), (2, 48, 240)]

/-- A walk's write ranges `lim` are an exit's (`Ctx.ExitW`): the frame below `R + 2744`, the
result, the `Run`. -/
def exLimOk (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q ↦ (q.1 == 0 && decide (q.2.2 ≤ 2752)) || (q.1 == 1 && decide (q.2.2 ≤ 104)) ||
    (q.1 == 2 && decide (q.2.2 ≤ 288))

end

/-! ## The exits' environment -/

public section
variable [Kraken.Labels] {c : Ctx} {s : LS} {me m : MachineData}

omit [Kraken.Labels] in
theorem Ctx.exRegs_sizes (c : Ctx) : c.exRegs.map (·.2) = exSizes := rfl

omit [Kraken.Labels] in
theorem Ctx.exRegs_frame (c : Ctx) : c.exRegs[0]? = some (c.R - 8#64, exFrameBytes) := rfl

omit [Kraken.Labels] in
theorem Ctx.exRegs_sublist (c : Ctx) (s : LS) : List.Sublist c.exRegs (s.regions c) :=
  ((List.take_sublist 3 c.fixedRegs).trans (List.sublist_append_left _ _)).trans
    (List.sublist_append_left _ _)

omit [Kraken.Labels] in
theorem Ctx.exRegs_fixed {r : Region} (hr : r ∈ c.exRegs) : r ∈ c.fixedRegs :=
  (List.take_sublist 3 c.fixedRegs).subset hr

/-- The exits' regions: data memory, not wrapping. -/
theorem On.ex_ok (h : On c s me) : ∀ r ∈ c.exRegs, Mapped me.dmem r.1 r.2 ∧ NoWrap r.1 r.2 :=
  fun r hr ↦ ⟨h.held.mapped r (Ctx.exRegs_fixed hr), h.held.disj.1 r ((c.exRegs_sublist s).subset hr)⟩

/-- Two of the exits' regions at distinct indices are apart. -/
theorem On.ex_apart (h : On c s me) (i j : Nat) (a b : Region) (hij : i ≠ j)
    (ha : c.exRegs[i]? = some a) (hb : c.exRegs[j]? = some b) : Apart a.1 a.2 b.1 b.2 := by
  have hp' := List.Pairwise.sublist (c.exRegs_sublist s) h.held.disj.2
  rw [List.pairwise_iff_getElem] at hp'
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact hp' i j hi hj hlt
  · exact ProverX64V3Clmul.KeccakGkr.apart_symm (hp' j i hj hi hlt)

/-- **The exits' environment** at `m`, mapped as at `me`, is well formed. -/
theorem On.ex_wf (h : On c s me) (hk : Kept me.dmem m.dmem) {ret : BitVec 64} :
    (LoopEnv.env m c.exRegs [] [] ret).WFRo :=
  LoopEnv.env_wf (fun r hr ↦ ⟨fun i hi ↦ hk _ ((h.ex_ok r hr).1 i hi), (h.ex_ok r hr).2⟩)
    h.ex_apart (by simp) (by simp) (by simp)

/-- **A walk that writes only an exit's ranges** writes what `Ctx.ExitW` allows. -/
theorem On.lim_exitW (h : On c s me) {ret : BitVec 64} {lim : List (Nat × Nat × Nat)}
    (hlim : exLimOk lim = true) {p : BitVec 64} (hp : LimW (LoopEnv.env m c.exRegs [] [] ret) lim p) :
    c.ExitW p := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hp
  have hf := Ends.env_regions hb
  have hq' := List.all_eq_true.mp hlim q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  have hin : ∀ {j : Nat} {r : Region}, c.exRegs[j]? = some r → q.1 = j → q.2.2 ≤ r.2 →
      InRange r.1 r.2 p := fun {j r} hj hqj hle ↦ by
    rw [hqj, hj, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    have hnw : NoWrap r.1 r.2 := (h.ex_ok r (List.mem_of_getElem? hj)).2
    unfold NoWrap at hnw
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]
    omega
  rcases hq' with (⟨h0, hle⟩ | ⟨h1', hle⟩) | ⟨h3, hle⟩
  · refine .inl ⟨hin (j := 0) c.exRegs_frame h0 (by show q.2.2 ≤ 2808; omega), ?_⟩
    rw [h0, c.exRegs_frame, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    obtain ⟨hR1, -⟩ := h.base.R_bounds
    have : (c.R - 8#64).toNat = c.R.toNat - 8 := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
    omega
  · exact .inr (.inl (hin (j := 1) (r := (c.res, walkResBytes)) rfl h1' hle))
  · exact .inr (.inr (hin (j := 2) (r := (c.ra, runBytes)) rfl h3 hle))

/-- A fixed region's bytes: data memory none of the runtime's, at no GOT slot. -/
theorem On.fixed_facts (h : On c s me) {p : BitVec 64} (hp : ∃ r ∈ c.fixedRegs, InRange r.1 r.2 p) :
    ¬ s.σ.own p ∧ (me.dmem.get? p).isSome ∧
      ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i := by
  obtain ⟨r, hr, hin⟩ := hp
  refine ⟨h.held.notOwned p ⟨r, List.mem_append_left _ hr, hin⟩, ?_, fun l hl i hi e ↦ ?_⟩
  · have := h.held.mapped r hr _ hin
    rwa [ProverX64V3Clmul.Execute.SegWalk.base_off] at this
  · subst e
    exact h.held.got r (List.mem_append_left _ hr) l hl i hi hin

/-- A frame slot's word, as the exits' load from region 0. -/
theorem ex_load_slot {ret : BitVec 64} {o n v : Nat} (h : WordAt m.dmem (c.slot o) n v) :
    (Sym.load 0 (o + 8) n).eval (LoopEnv.env m c.exRegs [] [] ret) = BitVec.ofNat 64 v :=
  LoopEnv.load_of_wordAt (LoopEnv.env_base c.exRegs_frame) (by rw [c.slot_eq]; exact h)

omit [Kraken.Labels] in
/-- An `ofNat` word, its low `n` bytes. -/
theorem ofNat_word {n v : Nat} (h : v < 256 ^ n) (hn : n ≤ 8) :
    (BitVec.ofNat 64 v).toNat % 256 ^ n = v := by
  have h2 : 256 ^ n ≤ 2 ^ 64 :=
    (Nat.pow_le_pow_right (by norm_num) hn).trans (by norm_num)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega), Nat.mod_eq_of_lt h]

omit [Kraken.Labels] in
theorem trunc_toNat (w : Width) (x : BitVec 64) : (UnOp.apply .trunc w x).toNat = x.toNat % 2 ^ w.bits := by
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
    (Nat.pow_le_pow_right (by norm_num) (bits_le w)))

end

/-! ## The rows moved -/

public section

/-- **A table of rows moves** with its 32 bytes, its chunks' `Vec`'s block kept. -/
theorem RowTableAt.move {d d' : DataMem} {a a' : BitVec 64} {x : RowTable} (H : RowTableAt d a x)
    (hc : ∀ i < 32, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hb : ∀ p, InRegions (x.outer.block 24) p → d'.get? p = d.get? p) : RowTableAt d' a' x where
  outer := Ends.vecHdrAt_move H.outer fun i hi ↦ hc i (by omega)
  chunks := fun i hi ↦ ProverX64V3Clmul.Hints.VecHdrAt.of_agree (H.chunks i hi) fun p hp ↦
    hb p (LoopEnv.VecHdr.inBlock_of (by have := H.outer.2.2.2; omega) hp)
  count := Ends.wordAt_moveOff (o := 24) H.count fun i hi ↦ hc _ (by omega)
  caps := H.caps
  lens := H.lens
  nChunks := H.nChunks
  cap := H.cap

end

/-! ## The write-back -/

public section
variable [Host] {k : Nat} {c : Ctx} {a : Start}

omit [Host] in
/-- `a + x + y = a + (x + y)`. -/
theorem add_ofNat (b : BitVec 64) (x y : Nat) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 y = b + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

omit [Host] in
/-- The heap's blocks are the segment's and the loop's. -/
theorem mem_heapBlocks {s : LS} {b : Region} :
    b ∈ heapBlocks s.hs s.hc s.h s.rs s.lb ↔ b ∈ s.h.blocks ∨ b ∈ s.blocks := by
  simp only [heapBlocks, LS.blocks, List.mem_append]
  tauto

/-- **The heap's blocks are pairwise apart**, positive, not wrapping. -/
theorem Held.heap_disjoint {s : LS} {d : DataMem} (H : Held c s d) (hpos : ∀ b ∈ s.h.blocks, 0 < b.2) :
    Disjoint (heapBlocks s.hs s.hc s.h s.rs s.lb) ∧ ∀ b ∈ heapBlocks s.hs s.hc s.h s.rs s.lb, 0 < b.2 := by
  have hsub : List.Sublist (s.h.blocks ++ s.blocks) (s.regions c) := by
    refine List.Sublist.append ?_ (List.Sublist.refl _)
    refine (List.Sublist.trans ?_ (List.sublist_append_right c.fixedRegs _))
    unfold segRegions
    exact ((((List.sublist_append_right _ _).trans (List.sublist_append_left _ _)).cons _).cons _).cons _
  have hP : List.Perm (heapBlocks s.hs s.hc s.h s.rs s.lb) (s.h.blocks ++ s.blocks) := by
    rw [List.perm_iff_count]
    intro x
    simp only [heapBlocks, LS.blocks, List.count_append]
    omega
  refine ⟨⟨fun r hr ↦ H.disj.1 r (hsub.subset (hP.subset hr)),
    (hP.pairwise_iff fun h ↦ ProverX64V3Clmul.KeccakGkr.apart_symm h).mpr (H.disj.2.sublist hsub)⟩,
    fun b hb ↦ ?_⟩
  rcases mem_heapBlocks.mp hb with hb | hb
  · exact hpos b hb
  · exact H.pos b hb

end

/-! ## Facts of the loop's state the exits read -/

public section
variable [Kraken.Labels] {c : Ctx} {s : LS} {me : MachineData}

/-- A byte of a fixed region but the frame is not the callees' stack. -/
theorem On.tail_not_cs (h : On c s me) {r : Region} (hr : r ∈ c.fixedRegs.tail) {p : BitVec 64}
    (hp : InRange r.1 r.2 p) : ¬ Ends.CS c.R c.hS p := fun hc ↦ by
  have hap := h.held.stack r (List.mem_append_right _ hr)
  have e : c.R - 8#64 - BitVec.ofNat 64 c.hS = c.R - BitVec.ofNat 64 (c.hS + 8) := by
    rw [BitVec.sub_sub, BitVec.add_comm, ← BitVec.ofNat_add]
  rw [e] at hap
  have hnw' : NoWrap (c.R - BitVec.ofNat 64 (c.hS + 8)) (c.hS + 16) := by
    have := h.base.R_bounds
    unfold NoWrap; rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le this.1]; omega
  exact not_inRange_of_apart' (h.held.noWrap (Ctx.mem_regions_fixed (List.mem_of_mem_tail hr)))
    hnw' hap hp (LoopEnv.inRange_mono (by omega) hc)

/-- A byte of the `Vec<Lanes>`'s header is none an exit writes. -/
theorem On.la_not_exitW (h : On c s me) {p : BitVec 64} (hp : InRange c.la 24 p) : ¬ c.ExitW p := by
  have hla : (c.la, 24) ∈ s.regions c := Ctx.mem_regions_fixed (by simp [Ctx.fixedRegs])
  have hpw4 : c.fixedRegs.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 :=
    List.Pairwise.sublist ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))
      h.held.disj.2
  rw [List.pairwise_iff_getElem] at hpw4
  rintro (⟨hf, -⟩ | hf | hf)
  · exact h.held.not_both hla (Ctx.mem_regions_fixed (r := frameReg c.R) (by simp [Ctx.fixedRegs]))
      (ProverX64V3Clmul.KeccakGkr.apart_symm (h.frame_apart (by simp [Ctx.fixedRegs]))) hp hf
  · exact h.held.not_both hla (Ctx.mem_regions_fixed (r := (c.res, walkResBytes))
      (by simp [Ctx.fixedRegs]))
      (ProverX64V3Clmul.KeccakGkr.apart_symm (hpw4 1 3 (by simp [Ctx.fixedRegs])
        (by simp [Ctx.fixedRegs]) (by omega))) hp hf
  · exact h.held.not_both hla (Ctx.mem_regions_fixed (r := (c.ra, runBytes)) (by simp [Ctx.fixedRegs]))
      (ProverX64V3Clmul.KeccakGkr.apart_symm (hpw4 2 3 (by simp [Ctx.fixedRegs])
        (by simp [Ctx.fixedRegs]) (by omega))) hp hf

end

/-! ## `Pieces.exit` -/

public section
variable [Host] {k : Nat} {c : Ctx} {a : Start} {E : RunCfg}

/-- **A walk in the exits' environment is a run of `E`**: its regions are the loop's. -/
theorem ExitIn.walkEx {s : LS} {me : MachineData} (h : ExitIn E c s me) {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} {ret : BitVec 64}
    {st : MachineState} (hp : NativeRustcX64.Placed code k) {i : Nat} {S : SState} {lv : List Leaf} (hw : run code jt cuts i S = some lv)
    (hwf : (LoopEnv.env st.data c.exRegs [] [] ret).WFRo) (hret : AllOf (fun lf ↦ lf.stop.RetOk (LoopEnv.env st.data c.exRegs [] [] ret) k) lv)
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match (LoopEnv.env st.data c.exRegs [] [] ret) S st.data) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (LoopEnv.env st.data c.exRegs [] [] ret) k st' → Eventually E.tr R st') lv) : Eventually E.tr R st := by
  have key : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (LoopEnv.env st.data c.exRegs [] [] ret).regions[r]? = some (b, n) → (b, n) ∈ c.loopRegs := fun r b n hr ↦
    List.mem_append_left _ (Ctx.exRegs_fixed (List.mem_of_getElem? (Ends.env_regions hr)))
  exact walkE h.ok hp hw hwf hret (fun r b n hr i hi ↦ (h.fixed _ (key r b n hr) _ _ (ProverX64V3Clmul.Hints.inRange_off0 hi)).1)
    (fun r b n hr _ i hi ↦ (h.fixed _ (key r b n hr) _ _ (ProverX64V3Clmul.Hints.inRange_off0 hi)).2) hpc hm cont

omit [Host] in
/-- A walk that returns where it starts has no rows. -/
theorem walkRows_self {plan : ProverAsm.Model.Execute.Plan} {stop : ProverAsm.Model.Segments.Stop}
    {x : ProverAsm.Model.Execute.WalkState ProverAsm.Model.Hints.GPow × ProverAsm.Model.Segments.SegOut} {b : Bool}
    {row : _ → ProverAsm.Model.Execute.PassRow}
    (h : ProverAsm.Model.Segments.Walk (ProverAsm.Model.Segments.segInterp plan) stop x (.ok (b, x))) :
    ProverAsm.Model.Segments.WalkRows (ProverAsm.Model.Segments.segInterp plan) row stop x [] := by
  generalize hr : (Except.ok (b, x) : Except ProverAsm.Model.Execute.ExecError _) = r at h
  cases h with
  | halt hh => exact .done (.inl (by rw [hh]; simp))
  | fault hh => exact .done (.inl (by rw [hh]; simp))
  | stopped _ hrc => exact .done (.inr (.inl hrc))
  | fail _ _ hs => exact .done (.inr (.inr ⟨_, hs⟩))
  | next _ _ hs hw =>
    subst hr
    obtain ⟨_, hw', -, -⟩ := ProverAsm.Model.Segments.segStep_eq hs
    have h1 := (ProverAsm.Model.Execute.walkStepM_steps hw').1
    have h2 := ProverAsm.Model.Segments.segWalk_steps hw
    omega

/-- **The write-back from 9971**: the run's state put back into the `Run`, its placeholder
`RowSet` dropped and replaced by the frame's, `Ok(b)`, returned in `SegWalkPost`. -/
theorem exit_main (hpl : NativeRustcX64.Placed SegmentsSegment.code k) (hlaws : HeapLaws c.K c.LK)
    (hdrop : RowsDropE E c.hS) (hE : E.Ok) (hb : E.rt.budget ≤ c.hS) (hCI : CallIn E c a) {st : MachineState} (h : ExitSt k c a st) :
    Eventually E.tr (fun st ↦ Ret c a st ∨ E.Stp st) st := by
  obtain ⟨hpc, s, b, hon, acc, rel, hown, hw, hpclt, hfplt, hrax, hrcx, hrbx⟩ := h
  obtain ⟨me, pc0⟩ := st
  simp only at hpc hon acc hrax hrcx hrbx
  subst hpc
  have hX := hCI.exitIn hE hb hon acc.toAcc
  have hnil : ∀ x ∈ ([] : List Region), x ∈ s.blocks := fun x hx ↦ by cases hx
  have hR0 := c.exRegs_frame
  have hR1 : c.exRegs[1]? = some (c.res, walkResBytes) := rfl
  have hR2 : c.exRegs[2]? = some (c.ra, runBytes) := rfl
  have hnwEx : ∀ r ∈ c.exRegs, NoWrap r.1 r.2 := fun r hr ↦ (hon.ex_ok r hr).2
  obtain ⟨hp0, hp8, hp16, hp24, hp32, hp40, hprows, hp240⟩ := hon.held.places
  have hT := hon.held.taken
  -- **The walk to the drop.**
  set env1 := LoopEnv.env me c.exRegs [] [] (Host.addrOf (k + 10032)).toBitVec with henv1
  have hwf1 : env1.WFRo := hon.ex_wf (fun _ h ↦ h)
  have hb0 : env1.base 0 = c.R - 8#64 := LoopEnv.env_base hR0
  have hslotK : ∀ {o v : Nat}, WordAt me.dmem (c.slot o) 8 v →
      ∀ {x : BitVec 64}, x.toNat = v → ∀ i < 8,
        me.dmem.get? (env1.base 0 + BitVec.ofNat 64 (o + 8 + i)) = some (Sym.byteOf x i) := by
    intro o v hw' x hx i hi
    rw [hb0]
    exact LoopEnv.known_of_wordAt (by rw [c.slot_eq]; exact hw') hx hi
  have hrunK : ∀ {o v : Nat}, WordAt me.dmem (c.ra + BitVec.ofNat 64 o) 8 v →
      ∀ {x : BitVec 64}, x.toNat = v → ∀ i < 8,
        me.dmem.get? (env1.base 2 + BitVec.ofNat 64 (o + i)) = some (Sym.byteOf x i) := by
    intro o v hw' x hx i hi
    rw [LoopEnv.env_base hR2]
    exact LoopEnv.known_of_wordAt hw' hx hi
  have hm1 : Match env1 ex1S me := by
    refine LoopEnv.env_match (ws0 := exFrameW ++ exRunW) (regs := []) (ws := []) (al := [])
      (labs := []) (bd := []) c.exRegs_sizes.symm hR0
      (by rw [hon.rsp]; exact (BitVec.sub_add_cancel _ _).symm) ?_ (by simp) (by simp) (by simp)
      (by simp) (by simp)
    intro w hw' i hi
    simp only [exFrameW, exRunW, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hi ⊢
    · exact hslotK (o := 16) (hon.slot (w := (16, 8, c.res.toNat)) (by simp [slotWords]))
        (by rw [show (Sym.ptr 1 0 : Sym) = Sym.ptr 1 ((0 : Nat) : Int) from rfl,
          LoopEnv.env_ptr hR1]; simp) i hi
    · exact hslotK (o := 1816) (hon.slot (w := (1816, 8, (c.ra + 48#64).toNat)) (by simp [slotWords]))
        (by rw [show (Sym.ptr 2 48 : Sym) = Sym.ptr 2 ((48 : Nat) : Int) from rfl,
          LoopEnv.env_ptr hR2]) i hi
    · exact hslotK (o := 1824) (hon.slot (w := (1824, 8, c.ra.toNat)) (by simp [slotWords]))
        (by rw [show (Sym.ptr 2 0 : Sym) = Sym.ptr 2 ((0 : Nat) : Int) from rfl,
          LoopEnv.env_ptr hR2]; simp) i hi
    · exact hrunK (o := 0) (by rw [BitVec.add_zero]; exact hp0) (by simp [Sym.eval]) i hi
    · exact hrunK (o := 24) hp24 (by simp [Sym.eval]) i hi
    · exact hrunK (o := 240) hp240 (by simp [Sym.eval]) i hi
  obtain ⟨hwithin1, -, -, hcopy1, hcopy1', hwords1, hrdi1, hr15_1, hr14_1, hrbx1, hrsp1⟩ := ex1_S0
  refine hX.walkEx hpl ex1_leaves hwf1 ⟨rfl, trivial⟩ rfl hm1 ⟨fun st1 ⟨hm1', _, hpc1⟩ ↦ ?_, trivial⟩
  replace hm1' : Match env1 wEx1.S0 st1.data := hm1'
  replace hpc1 : Stop.Ok env1 k st1 (.call rowsDropLabel 10032) := hpc1
  have hk1 : Kept me.dmem st1.data.dmem := hm1'.kept_ro hwf1
  have hs1 : SameOutside me.dmem st1.data.dmem (LimW env1 exLim1) :=
    hm1'.sameOutside_within hwf1 hwithin1
  have hY1 : ∀ p, LimW env1 exLim1 p → c.ExitW p := fun p hp ↦ hon.lim_exitW (by decide) hp
  have hreg1 : ∀ {r : Reg64} {v : Sym}, wEx1.S0.reg r = some v → reg st1.data r = v.eval env1 :=
    fun h ↦ hm1'.regs _ _ h
  have hrsp1' : rspOf st1.data = c.R - 8#64 := by
    rw [show rspOf st1.data = reg st1.data .rsp from rfl, hreg1 hrsp1,
      show (Sym.ptr 0 0 : Sym) = Sym.ptr 0 ((0 : Nat) : Int) from rfl, LoopEnv.env_ptr hR0,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hrdi : reg st1.data .rdi = c.ra + 48#64 := by
    rw [hreg1 hrdi1, show (Sym.ptr 2 48 : Sym) = Sym.ptr 2 ((48 : Nat) : Int) from rfl,
      LoopEnv.env_ptr hR2]
  have hdf1 : st1.data.df = false := hm1'.df.trans hon.df
  have F1 : Frame c.rt s.σ s.σ (fun p ↦ False ∨ LimW env1 exLim1 p) (InBlocks []) me st1.data :=
    Ends.frame_extend (ProverX64V3Clmul.KeccakGkr.Frame.refl hon.on.rt) hk1 hs1
      (fun p hp ↦ by
        obtain ⟨h1, h2, -⟩ := hon.fixed_facts (c.exitW_fixed (hY1 p hp))
        exact ⟨h1, h2, fun ⟨_, hb, _⟩ ↦ by cases hb⟩)
      (fun l hl i hi hp ↦ (hon.fixed_facts (c.exitW_fixed (hY1 _ hp))).2.2 l hl i hi rfl)
  have D1 : Dropping c s (LimW env1 exLim1) me [] s.σ { st1.data with regs := me.regs } :=
    ⟨hon.rsp, hdf1, (F1.congr rfl).mono (fun p hp ↦ hp.elim False.elim .inr) fun _ h ↦ h, rfl, hY1⟩
  have hpreR : RtPre c.rt (c.hS + 8) s.σ { st1.data with regs := me.regs } :=
    D1.rtPre hon.base hnil
  have hpre : RtPre c.rt c.hS s.σ st1.data :=
    ProverX64V3Clmul.Runtime.RtPre.of_push (j := 8) hpreR
      (by rw [hrsp1', show rspOf { st1.data with regs := me.regs } = c.R from hon.rsp])
      (fun _ h ↦ h) fun _ _ ↦ rfl
  have hfit1 : Ends.limFits (c.exRegs.map (·.2)) exLim1 = true := by
    rw [Ctx.exRegs_sizes]; decide
  have hfit2 : Ends.limFits (c.exRegs.map (·.2)) exLim2 = true := by
    rw [Ctx.exRegs_sizes]; decide
  -- The `Run`'s bytes `[48, 240)` the walk kept: the placeholder `RowSet`.
  have hkeepR1 : ∀ t, 48 ≤ t → t < 240 →
      st1.data.dmem.get? (c.ra + BitVec.ofNat 64 t) = me.dmem.get? (c.ra + BitVec.ofNat 64 t) :=
    fun t h1 h2 ↦ Ends.lim_keeps (fixed := c.exRegs) hnwEx hon.ex_apart hfit1 hs1 (j := 2)
      (r := (c.ra, runBytes)) hR2 (by decide) (show 240 ≤ runBytes by decide) h1 h2
  have hz : ∀ j < 6, WordAt st1.data.dmem (reg st1.data .rdi + BitVec.ofNat 64 (32 * j)) 8 0 ∧
      WordAt st1.data.dmem (reg st1.data .rdi + BitVec.ofNat 64 (32 * j + 16)) 8 0 := by
    intro j hj
    have hrt := hprows j hj
    have w0 : WordAt st1.data.dmem (c.ra + BitVec.ofNat 64 (48 + 32 * j)) 8 0 :=
      (show WordAt me.dmem _ 8 0 from hrt.outer.1).of_agree fun i hi ↦ by
        rw [add_ofNat]; exact hkeepR1 _ (by omega) (by omega)
    have w2 : WordAt st1.data.dmem (c.ra + BitVec.ofNat 64 (48 + 32 * j) + BitVec.ofNat 64 16) 8 0 :=
      (show WordAt me.dmem _ 8 0 from hrt.outer.2.2.1).of_agree fun i hi ↦ by
        rw [add_ofNat, add_ofNat]; exact hkeepR1 _ (by omega) (by omega)
    rw [add_ofNat] at w2
    rw [hrdi, add_ofNat, add_ofNat, ← Nat.add_assoc]
    exact ⟨w0, w2⟩
  -- The `Run`: none of the runtime's, off the drop's stack.
  have hraIn : ∀ {p : BitVec 64}, InRange c.ra runBytes p → ∃ r ∈ c.fixedRegs, InRange r.1 r.2 p :=
    fun hp ↦ ⟨(c.ra, runBytes), by simp [Ctx.fixedRegs], hp⟩
  have hraTail : (c.ra, runBytes) ∈ c.fixedRegs.tail := by simp [Ctx.fixedRegs]
  have hcsScr : ∀ {p : BitVec 64}, scratchRet st1.data c.hS p → Ends.CS c.R c.hS p := fun hp ↦ by
    unfold scratchRet at hp
    rw [hrsp1'] at hp
    obtain ⟨hR1', hR2'⟩ := hon.base.R_bounds
    have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [e8]; omega), e8]; omega),
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [e8]; omega), e8] at hp
    exact hon.base.cs_iff.mpr ⟨by omega, by omega⟩
  have hnwRun : NoWrap c.ra runBytes := hnwEx _ (List.mem_of_getElem? hR2)
  have hin184 : ∀ {q : BitVec 64}, InRange (reg st1.data .rdi) 184 q → InRange c.ra runBytes q := fun hq ↦ by
    rw [hrdi] at hq
    exact ProverX64V3Clmul.Hints.inRange_sub (o := 48) (by unfold runBytes; omega) hq
  -- **The drop.**
  refine NativeRustcX64.Sym.Cfg.call_leafR (env := env1) hpc1 hdrop.spec ⟨⟨hpre.1, hdf1, ?_, fun i hi ↦ ?_, hz, fun q hq ↦
      ⟨(hX.fixed (c.ra, runBytes) (by simp [Ctx.loopRegs, Ctx.fixedRegs]) _ q (hin184 hq)).1, fun hsc ↦ hon.tail_not_cs hraTail (hin184 hq) (hcsScr hsc)⟩⟩,
      fun q hq ↦ hX.stk q (hon.base.cs_scratch (hcsScr hq))⟩ fun st2 hpc2 hrsp2 ⟨hsv2, hk2, hs2, hdf2⟩ ↦ ?_
  · rw [hrdi]
    unfold NoWrap at hnwRun ⊢
    rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by unfold runBytes at hnwRun; omega)]
    unfold runBytes at hnwRun; omega
  · exact hk1 _ (hon.fixed_facts (hraIn (hin184 (ProverX64V3Clmul.Hints.inRange_off0 hi)))).2.1
  have hrsp2' : rspOf st2.data = c.R := by rw [hrsp2, hrsp1']; exact BitVec.sub_add_cancel _ _
  have hscr : ∀ {p : BitVec 64}, scratch st1.data c.hS p → scratchRet st1.data c.hS p := fun h' ↦
    ProverX64V3Clmul.Execute.LoopEnv.inRange_mono (by omega) h'
  have hhk2 : HoleKept st1.data st2.data := HoleKept.of_sameOutside hs2 fun q hq ↦ hpre.1.isSome_of_scratch (S' := c.hS) le_rfl hq
  have hdk : ∀ p, ¬ Ends.CS c.R c.hS p → st2.data.dmem.get? p = st1.data.dmem.get? p := fun p hc ↦ hs2 p fun h' ↦ hc (hcsScr (hscr h'))
  have D2 : Dropping c s (LimW env1 exLim1) me [] s.σ { st2.data with regs := me.regs } :=
    ⟨hon.rsp, hdf2, ((D1.frame.congr (m2 := st1.data) rfl).trans
      (ProverX64V3Clmul.KeccakGkr.Frame.of_writes hpre hk2 hs2 fun _ ↦ hscr)).congr rfl |>.mono
      (fun p hp ↦ by
        rcases hp with hp | hp
        · exact hp
        · exact .inl (hcsScr (hscr hp)))
      (fun p hp ↦ hp.elim id False.elim), rfl, hY1⟩
  -- **The walk after the drop.**
  set env2 := LoopEnv.env st2.data c.exRegs [] [] 0 with henv2
  have hwf2 : env2.WFRo := hon.ex_wf fun p hp ↦ hk2 p (hk1 p hp)
  have hm2 : Match env2 ex2S st2.data := by
    refine LoopEnv.env_match (ws0 := []) (regs := [(.r15, .ptr 2 48), (.r14, .ptr 1 0)]) (ws := [])
      (al := []) (labs := []) (bd := []) c.exRegs_sizes.symm hR0
      (by rw [hrsp2']; exact (BitVec.sub_add_cancel _ _).symm) (by simp) (by simp) (by simp) ?_
      (by simp) (by simp)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show reg st2.data .r15 = (Sym.ptr 2 48).eval env2
      rw [show reg st2.data .r15 = reg st1.data .r15 from hsv2 .r15 rfl, hreg1 hr15_1]
      rw [show (Sym.ptr 2 48 : Sym) = Sym.ptr 2 ((48 : Nat) : Int) from rfl, LoopEnv.env_ptr hR2,
        LoopEnv.env_ptr hR2]
    · show reg st2.data .r14 = (Sym.ptr 1 0).eval env2
      rw [show reg st2.data .r14 = reg st1.data .r14 from hsv2 .r14 rfl, hreg1 hr14_1]
      rw [show (Sym.ptr 1 0 : Sym) = Sym.ptr 1 ((0 : Nat) : Int) from rfl, LoopEnv.env_ptr hR1,
        LoopEnv.env_ptr hR1]
  obtain ⟨hwithin2, hcopy2, hwords2, hrbx2, hr12, hr13, hr14_2, hr15_2, hrbp2, hrsp3⟩ := ex2_S0
  refine hX.walkEx hpl ex2_leaves hwf2 ⟨trivial, trivial⟩ hpc2 hm2
    ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
  have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept_ro hwf2
  have hs3 : SameOutside st2.data.dmem st3.data.dmem (LimW env2 exLim2) :=
    hm3.sameOutside_within hwf2 hwithin2
  have hY2 : ∀ p, LimW env2 exLim2 p → c.ExitW p := fun p hp ↦ hon.lim_exitW (by decide) hp
  have hreg3 : ∀ {r : Reg64} {v : Sym}, wEx2.S0.reg r = some v → reg st3.data r = v.eval env2 :=
    fun h ↦ hm3.regs _ _ h
  have hdf3 : st3.data.df = false := hm3.df.trans hdf2
  -- The hole: the walks write data memory, the drop leaves it alone.
  have hhk3 : HoleKept c.m0 st3.data := acc.hole.trans
    ((ProverX64V3Clmul.Hints.holeKept_of_match hwf1 rfl hm1').trans
      (hhk2.trans (ProverX64V3Clmul.Hints.holeKept_of_match hwf2 rfl hm3)))
  have F3 := Ends.frame_extend (D2.frame.congr (m2 := st2.data) rfl) hk3 hs3
    (fun p hp ↦ by
      obtain ⟨h1, h2, -⟩ := hon.fixed_facts (c.exitW_fixed (hY2 p hp))
      exact ⟨h1, h2, fun ⟨_, hb, _⟩ ↦ by cases hb⟩)
    (fun l hl i hi hp ↦ (hon.fixed_facts (c.exitW_fixed (hY2 _ hp))).2.2 l hl i hi rfl)
  have D3 : Dropping c s (fun p ↦ LimW env1 exLim1 p ∨ LimW env2 exLim2 p) me [] s.σ
      { st3.data with regs := me.regs } :=
    ⟨hon.rsp, hdf3, (F3.congr rfl).mono
      (fun p hp ↦ by
        rcases hp with (hp | hp) | hp
        · exact .inl hp
        · exact .inr (.inl hp)
        · exact .inr (.inr hp)) fun _ h ↦ h, D2.live,
      fun p hp ↦ hp.elim (hY1 p) (hY2 p)⟩
  have hX3 : ∀ p, (LimW env1 exLim1 p ∨ LimW env2 exLim2 p) → c.ExitW p :=
    fun p hp ↦ hp.elim (hY1 p) (hY2 p)
  -- **The saved registers and the return address**, popped from the frame.
  have hslot2 : ∀ {o : Nat} {v : Nat}, 2744 ≤ o → o + 16 ≤ exFrameBytes →
      WordAt me.dmem (c.slot o) 8 v → WordAt st2.data.dmem (c.slot o) 8 v := by
    intro o v ho1 ho2 hw'
    have hE : exFrameBytes = 2808 := rfl
    have hF : frameRegBytes = 2808 := rfl
    refine D2.slot hon.base hnil (o := o) (by omega) hw' fun j hj hx ↦ ?_
    obtain ⟨ht, hf⟩ := hon.base.slot_byte (o := o) (i := j) (by omega)
    exact hon.high_not_exitW hf (by rw [ht]; omega) (hY1 _ hx)
  have hsaved : ∀ {o : Nat} {x : BitVec 64} {r : Reg64}, wEx2.S0.reg r = some (.load 0 (o + 8) 8) →
      2744 ≤ o → o + 16 ≤ exFrameBytes → WordAt me.dmem (c.slot o) 8 x.toNat →
      st3.data.regs.get64 r = x := by
    intro o x r hr ho1 ho2 hw'
    refine (hreg3 hr).trans ?_
    rw [ex_load_slot (hslot2 ho1 ho2 hw'), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hss := hon.slots.2.2
  have hsv : ∀ r, calleeSaved r = true → st3.data.regs.get64 r = c.m0.regs.get64 r := by
    have h1 := hsaved (o := 2744) hrbx2 (by omega) (by decide) hss.1
    have h2 := hsaved (o := 2752) hr12 (by omega) (by decide) hss.2.1
    have h3 := hsaved (o := 2760) hr13 (by omega) (by decide) hss.2.2.1
    have h4 := hsaved (o := 2768) hr14_2 (by omega) (by decide) hss.2.2.2.1
    have h5 := hsaved (o := 2776) hr15_2 (by omega) (by decide) hss.2.2.2.2.1
    have h6 := hsaved (o := 2784) hrbp2 (by omega) (by decide) hss.2.2.2.2.2.1
    intro r hr
    cases r <;> simp [calleeSaved] at hr
    · exact h1
    all_goals first | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
  -- **The walk's end.**
  obtain ⟨hRt, hown', hswap, hhand⟩ := hon.ends acc.toAcc D3 hnil (mf := st3.data) rfl hsv
    (fun b hb ↦ by cases hb) (bl' := heapBlocks s.hs s.hc s.h s.rs s.lb)
    (fun b ↦ by rw [mem_heapBlocks]; simp)
  -- Bytes the exit kept.
  have hblk3 : ∀ {p : BitVec 64}, InRegions s.blocks p → st3.data.dmem.get? p = me.dmem.get? p :=
    fun ⟨b, hb, hpb⟩ ↦ D3.block_eq hon.base hnil hb (by simp) hpb fun hx ↦
      hon.block_not_exitW hb hpb (hX3 _ hx)
  have hla3 : ∀ p, InRange c.la 24 p → st3.data.dmem.get? p = me.dmem.get? p := fun p hp ↦ by
    have hfx := hon.fixed_facts ⟨(c.la, 24), by simp [Ctx.fixedRegs], hp⟩
    exact D3.get_eq hfx.1 (hon.tail_not_cs (r := (c.la, 24)) (by simp [Ctx.fixedRegs]) hp)
      (fun hx ↦ hon.la_not_exitW hp (hX3 _ hx)) (fun ⟨_, hb, _⟩ ↦ by cases hb) hfx.2.1
  have hreads3 : ∀ p, c.K.reads p → st3.data.dmem.get? p = me.dmem.get? p := fun p hp ↦ by
    obtain ⟨hno, hmap, -, hcs⟩ := hon.held.readsOk p hp
    refine D3.get_eq hno (fun h ↦ hcs ?_) (fun hx ↦ ?_) (fun ⟨_, hb, _⟩ ↦ by cases hb) hmap
    · unfold Ends.CS at h
      exact LoopEnv.inRange_mono (by omega) h
    · obtain ⟨r, hr, hin⟩ := c.exitW_fixed (hX3 _ hx)
      exact hon.held.reads p ⟨r, by simp [LS.ownRegions, hr], hin⟩ hp
  -- The `Run`'s words: written before the drop, kept since.
  have hkeep13 : ∀ t, (t < 48 ∨ 240 ≤ t) → t < runBytes →
      st3.data.dmem.get? (c.ra + BitVec.ofNat 64 t) = st1.data.dmem.get? (c.ra + BitVec.ofNat 64 t) := by
    intro t ht1 ht2
    have hin : InRange c.ra runBytes (c.ra + BitVec.ofNat 64 t) :=
      ProverX64V3Clmul.Hints.inRange_off0 ht2
    have hfx := hon.fixed_facts (hraIn hin)
    rw [← hdk _ (hon.tail_not_cs hraTail hin)]
    rcases ht1 with ht1 | ht1
    · exact Ends.lim_keeps (fixed := c.exRegs) hnwEx hon.ex_apart hfit2
        hs3 (j := 2) (r := (c.ra, runBytes)) hR2 (lo := 0) (hi := 48) (by decide)
        (show 48 ≤ runBytes by decide) (by omega) ht1
    · exact Ends.lim_keeps (fixed := c.exRegs) hnwEx hon.ex_apart hfit2
        hs3 (j := 2) (r := (c.ra, runBytes)) hR2 (lo := 240) (hi := 288) (by decide)
        (show 288 ≤ runBytes by decide) ht1 ht2
  have hrun3 : ∀ {o n : Nat} {v : Sym}, (2, o, n, v) ∈ ex1Words → (o + n ≤ 48 ∨ 240 ≤ o) →
      o + n ≤ runBytes →
      WordAt st3.data.dmem (c.ra + BitVec.ofNat 64 o) n ((v.eval env1).toNat % 256 ^ n) := by
    intro o n v hq hout hle
    refine (Match.word_written hm1' hwords1 hq (LoopEnv.env_fixed hR2) hle).of_agree fun i hi ↦ ?_
    rw [add_ofNat]
    exact hkeep13 _ (by omega) (by omega)
  have hv1 : ∀ {o n v : Nat}, WordAt me.dmem (c.slot o) n v → n ≤ 8 →
      ((Sym.load 0 (o + 8) n).eval env1).toNat % 256 ^ n = v := fun hw' hn ↦ by
    rw [ex_load_slot hw']; exact ofNat_word (LoopEnv.lt_of_wordAt hw') hn
  have w0 := hrun3 (o := 0) (n := 8) (v := .load 0 1352 8) (by decide) (.inl (by decide)) (by decide)
  have w8 := hrun3 (o := 8) (n := 8) (v := .load 0 832 8) (by decide) (.inl (by decide)) (by decide)
  have w16 := hrun3 (o := 16) (n := 8) (v := .load 0 488 8) (by decide) (.inl (by decide)) (by decide)
  have w24 := hrun3 (o := 24) (n := 8) (v := .load 0 1344 8) (by decide) (.inl (by decide)) (by decide)
  have w32 := hrun3 (o := 32) (n := 8) (v := .load 0 1120 8) (by decide) (.inl (by decide)) (by decide)
  have w40 := hrun3 (o := 40) (n := 8) (v := .load 0 1368 8) (by decide) (.inl (by decide)) (by decide)
  have w240 := hrun3 (o := 240) (n := 8) (v := .load 0 1128 8) (by decide) (.inr (by decide))
    (by decide)
  have w264 := hrun3 (o := 264) (n := 8) (v := .load 0 1392 8) (by decide) (.inr (by decide))
    (by decide)
  have w280 := hrun3 (o := 280) (n := 4) (v := .load 0 532 4) (by decide) (.inr (by decide))
    (by decide)
  have w272 := hrun3 (o := 272) (n := 4) (v := .un .trunc .W32 (.reg .rax)) (by decide)
    (.inr (by decide)) (by decide)
  have w276 := hrun3 (o := 276) (n := 4) (v := .un .trunc .W32 (.reg .rcx)) (by decide)
    (.inr (by decide)) (by decide)
  rw [hv1 (hon.slot (w := (1344, 8, s.hs.cap.toNat)) (by simp [slotWords])) le_rfl] at w0
  rw [hv1 (hon.slot (w := (824, 8, s.hs.ptr.toNat)) (by simp [slotWords])) le_rfl] at w8
  rw [hv1 (hon.slot (w := (480, 8, s.r.streams.size)) (by simp [slotWords])) le_rfl] at w16
  rw [hv1 (hon.slot (w := (1336, 8, s.hc.cap.toNat)) (by simp [slotWords])) le_rfl] at w24
  rw [hv1 (hon.slot (w := (1112, 8, s.hc.ptr.toNat)) (by simp [slotWords])) le_rfl] at w32
  rw [hv1 (hon.slot (w := (1360, 8, s.pcs)) (by simp [slotWords])) le_rfl] at w40
  rw [hv1 (hon.slot (w := (1120, 8, 2 ^ 64 - 1)) (by simp [slotWords])) le_rfl] at w240
  rw [hv1 hon.held.steps le_rfl] at w264
  rw [hv1 hon.held.nextFree (by decide)] at w280
  have e272 : ((Sym.un .trunc .W32 (.reg .rax)).eval env1).toNat % 256 ^ 4 = s.r.pc := by
    show (UnOp.apply .trunc .W32 (reg me .rax)).toNat % 2 ^ 32 = _
    rw [trunc_toNat, Nat.mod_mod]; exact hrax
  have e276 : ((Sym.un .trunc .W32 (.reg .rcx)).eval env1).toNat % 256 ^ 4 = s.r.fp := by
    show (UnOp.apply .trunc .W32 (reg me .rcx)).toNat % 2 ^ 32 = _
    rw [trunc_toNat, Nat.mod_mod]; exact hrcx
  rw [e272] at w272
  rw [e276] at w276
  rw [BitVec.add_zero] at w0
  -- **The `Run`.**
  have hrunAt : RunAt st3.data.dmem c.ra s.hs s.ent s.hc s.pcs s.r := by
    obtain ⟨hsz, hst, hst', hpc', -, hcnt, -⟩ := hT
    refine ⟨w272, w276, w280, w264, ⟨w0, w8, w16, hsz⟩, fun i hi ↦ ?_, ⟨?_, ?_, ?_, hpc'⟩,
      fun i hi ↦ ?_⟩
    · exact LoopEnv.streamAt_of_agree (hst' i hi).1 fun p hp ↦ hblk3 (LoopEnv.inRegions_mono
        (fun b hb ↦ LS.hs_blocks hb) (LoopEnv.VecHdr.inBlock_of (by omega) hp))
    · exact w24
    · rw [add_ofNat]; exact w32
    · rw [add_ofNat]; exact w40
    · exact (hcnt i hi).of_agree fun j hj ↦ hblk3 (LoopEnv.inRegions_mono
        (fun b hb ↦ LS.hc_blocks hb) (LoopEnv.VecHdr.inBlock (by omega) hj))
  -- **The rows**, moved from the frame into the `Run`.
  have hfmap : ∀ {t : Nat}, t < exFrameBytes → (me.dmem.get? (c.R - 8#64 + BitVec.ofNat 64 t)).isSome :=
    fun ht ↦ hon.held.frame.mapped _ ht
  have hcp1 := WalkMem.Match.copy_bytes hm1' hcopy1 (LoopEnv.env_fixed hR0) (by decide)
    (fun j hj ↦ by rw [hb0]; exact hfmap (by show 1160 + j < 2808; omega))
  have hcp1' := WalkMem.Match.copy_bytes hm1' hcopy1' (LoopEnv.env_fixed hR0) (by decide)
    (fun j hj ↦ by rw [hb0]; exact hfmap (by show 1432 + j < 2808; omega))
  have hb0' : env2.base 0 = c.R - 8#64 := LoopEnv.env_base hR0
  have hcp2 := WalkMem.Match.copy_bytes hm3 hcopy2 (LoopEnv.env_fixed hR2) (by decide)
    (fun j hj ↦ by rw [hb0']; exact hk2 _ (hk1 _ (hfmap (by show 200 + j < 2808; omega))))
  have hframeK : ∀ {o : Nat}, o + 8 < exFrameBytes → 8 ≤ o →
      st2.data.dmem.get? (c.R - 8#64 + BitVec.ofNat 64 o) =
        st1.data.dmem.get? (c.R - 8#64 + BitVec.ofNat 64 o) := by
    intro o ho1 ho2
    have hE : exFrameBytes = 2808 := rfl
    have hF : frameRegBytes = 2808 := rfl
    obtain ⟨ht, hf⟩ := hon.base.slot_byte (o := o - 8) (i := 0) (by omega)
    have e : c.R + BitVec.ofNat 64 (o - 8) + BitVec.ofNat 64 0 = c.R - 8#64 + BitVec.ofNat 64 o := by
      have h8 := c.slot_eq (o - 8)
      rw [show o - 8 + 8 = o by omega] at h8
      rw [add_ofNat, Nat.add_zero, h8]
      rfl
    rw [e] at ht hf
    exact hdk _ (hon.base.frame_not_cs (by rw [ht]; omega))
  have hrowsMove : ∀ t < 6, ∀ i < 32,
      st3.data.dmem.get? (c.ra + BitVec.ofNat 64 (48 + 32 * t) + BitVec.ofNat 64 i) =
        me.dmem.get? (c.R + BitVec.ofNat 64 (rowsOff t) + BitVec.ofNat 64 i) := by
    intro t ht i hi
    rw [add_ofNat, add_ofNat, show 48 + 32 * t + i = 48 + (32 * t + i) by omega,
      hcp2 (32 * t + i) (by omega), hb0']
    change st2.data.dmem.get? _ = _
    rw [hframeK (by show 200 + (32 * t + i) + 8 < 2808; omega) (by omega)]
    have hadr : ∀ x, c.R - 8#64 + BitVec.ofNat 64 (x + 8) = c.R + BitVec.ofNat 64 x :=
      fun x ↦ c.slot_eq x
    by_cases h5 : t < 5
    · have hro : rowsOff t = 1152 + 32 * t := by
        have : ∀ t < 5, rowsOff t = 1152 + 32 * t := by decide
        exact this t h5
      rw [hcp1 (32 * t + i) (by omega), hb0, hro,
        show 1160 + (32 * t + i) = 1152 + 32 * t + i + 8 by omega, hadr]
      rfl
    · obtain rfl : t = 5 := by omega
      rw [show 200 + (32 * 5 + i) = 360 + i by omega, hcp1' i (by omega), hb0,
        show 1432 + i = 1424 + i + 8 by omega, hadr]
      rfl
  have hrows3 : ∀ t < 6, RowTableAt st3.data.dmem (c.ra + BitVec.ofNat 64 (48 + 32 * t)) (s.rs t) :=
    fun t ht ↦ RowTableAt.move (hon.held.rows.tables t ht).toRowTableAt (hrowsMove t ht) fun p hp ↦
      hblk3 (LoopEnv.inRegions_mono (fun b hb ↦ LS.rows_blocks (List.mem_flatMap.mpr
        ⟨t, List.mem_range.mpr ht, List.mem_append_left _ hb⟩)) hp)
  -- **The segment, the Keccak steps and the heap.**
  have hseg := D3.segFull hon hnil
  have hlanes3 : c.LK.Lanes st3.data.dmem c.la s.ks s.lb :=
    c.LK.lanes_frame _ _ _ _ _ hon.held.lanes fun p hp ↦ hp.elim (hla3 p) fun h' ↦
      hblk3 (LoopEnv.inRegions_mono (fun _ ↦ LS.lb_blocks) h')
  have hparts : HeapParts c.LK st3.data.dmem c.ra c.sa c.la s.mem.seg s.ks s.h.x s.h s.rs s.lb :=
    { hx := rfl
      seedsGen := hseg.seedsGen
      overGen := hseg.overGen
      linksGen := hseg.linksGen
      cache := hseg.cache
      pending := hseg.pending
      nbump := hseg.nbump
      linkVecs := hseg.linkVecs
      rows := hrows3
      counts := hon.held.rows.counts
      prof := w240
      lanes := hlanes3 }
  have hheap := hlaws.heap_close _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrunAt hseg.seg hparts acc.empty
  have hent3 : ∀ i (hi : i < s.r.streams.size), c.K.Entries st3.data.dmem (s.ent i) s.r.streams[i] :=
    fun i hi ↦ c.K.entries_frame _ _ _ _ (hT.2.2.1 i hi).2 hreads3
  -- **The result.**
  have wr0 := Match.word_written hm3 hwords2 (o := 0) (n := 8) (v := .lit (2 ^ 64 - 1)) (by decide)
    (LoopEnv.env_fixed hR1) (by decide)
  have wr8 := Match.word_written hm3 hwords2 (o := 8) (n := 1) (v := .un .trunc .W8 (.reg .rbx))
    (by decide) (LoopEnv.env_fixed hR1) (by decide)
  have er0 : ((Sym.lit (2 ^ 64 - 1)).eval env2).toNat % 256 ^ 8 = 2 ^ 64 - 1 := rfl
  rw [er0, BitVec.add_zero] at wr0
  have er8 : ((Sym.un .trunc .W8 (.reg .rbx)).eval env2).toNat % 256 ^ 1 = if b then 1 else 0 := by
    show (UnOp.apply .trunc .W8 (reg st2.data .rbx)).toNat % 2 ^ 8 = _
    rw [trunc_toNat, Nat.mod_mod, show reg st2.data .rbx = reg st1.data .rbx from hsv2 .rbx rfl,
      hreg1 hrbx1]
    exact hrbx
  rw [er8] at wr8
  have hdisj := hon.held.heap_disjoint hon.on.held.pos
  -- **The return.**
  have hret2 : WordAt st2.data.dmem (c.slot 2792) 8 (retOf c.m0).toBitVec.toNat :=
    hslot2 (by omega) (by decide) hss.2.2.2.2.2.2
  refine .done _ (.inl ⟨?_, ?_, s.σ, .ok (b, xOf a s), xOf a s, heapBlocks s.hs s.hc s.h s.rs s.lb, [],
    tableNew a.tb0 s.tb, s.tb, rel.2 _ hw, hRt, hdf3, hown',
    ⟨⟨s.hs, s.ent, s.hc, s.pcs, hrunAt, hT.2.1, hent3⟩, ⟨s.h.x, hseg.seg⟩,
      c.LK.lanes_hdr _ _ _ _ hlanes3, hheap, hseg.pages, hseg.g⟩,
    by simpa using hswap, ?_, hdisj.2, by simpa using hhand, fun tb htb ↦ ?_,
    ⟨rfl, rfl, wr0, wr8, fun prog hi ↦ ?_, fun n hn ↦ ?_⟩, fun kk hkk hown0 ↦ D3.cells hon hnil hkk ?_, hhk3⟩)
  · show st3.pc = retOf c.m0
    rw [hpc3]
    show Int64.ofBitVec ((Sym.load 0 (2792 + 8) 8).eval env2) = _
    rw [ex_load_slot hret2, BitVec.ofNat_toNat, BitVec.setWidth_eq, Int64.ofBitVec_toBitVec]
  · show reg st3.data .rsp = _
    rw [hreg3 hrsp3, show (Sym.ptr 0 2808 : Sym) = Sym.ptr 0 ((2808 : Nat) : Int) from rfl,
      LoopEnv.env_ptr hR0]
    show c.R - 8#64 + BitVec.ofNat 64 2808 = rspOf c.m0 + 8#64
    unfold Ctx.R
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    congr 1
  · -- the blocks after: live, without repeats
    refine Ends.disjoint_of_live hRt.apart (fun x hx ↦ (hswap x).mpr (.inr (by simpa using hx))) ?_
    rw [List.append_nil, List.nodup_append]
    refine ⟨Ends.nodup_of_apart hdisj.1.2 hdisj.2, hon.tableNew_nodup, fun x hx y hy e ↦ ?_⟩
    subst e
    rcases mem_heapBlocks.mp hx with hx | hx
    · exact hon.tableNew_not_seg hy hx
    · exact hon.tableNew_not_block hy hx
  · obtain rfl := Hints.dlog_unique acc.start.2.2.2.2 htb fun _ _ ↦ rfl
    have htab := D3.table hon hnil
    refine ⟨htab, acc.table, rfl, fun hb hbt b' hb' ↦ ?_⟩
    rw [hbt] at htab
    exact ProverX64V3Clmul.Hints.TableBuilt.blocks_pos htab.2.2.2.2.2 hb'
  · -- the walk's rows, in the run's `RowSet`
    obtain ⟨l, hl, hh⟩ := acc.rows prog hi
    refine ⟨l, Kit.rowHdrs s.rs, ?_, outRows_of hrows3 (hh.keep (.of_bytes hon.held.rows.tables
      fun p hp ↦ hblk3 (LoopEnv.inRegions_mono (fun _ ↦ LS.rows_blocks) hp)) fun _ _ ↦ rfl), ?_, rhAligned_rowHdrs fun t ht ↦ (hon.held.rows.tables t ht).align⟩
    · have := hl [] (walkRows_self hw)
      rwa [List.append_nil] at this
    · rw [rowHdrs_blocks]
      exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
  · -- the bytecode counts' number
    rw [← acc.pcs n hn]
    exact w40
  · unfold segOwn at hown0 ⊢
    rw [hown]
    exact hown0

end
