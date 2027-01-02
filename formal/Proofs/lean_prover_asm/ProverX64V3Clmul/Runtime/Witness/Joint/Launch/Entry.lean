import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.Puts
import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.Real
import ProverX64V3Clmul.Execute.SegRun.Top.Merge.RowsPart
import ProverAsm.Heavy

/-!
# The entry of `segments::run` for the loop

From the real call (`Real`), the library gives out a first block, then the blocks `newB` of the plan, of the run, of the interpreter's pages and of its g-power table. With the words of `St 0` in them and in the three
objects, the same code is called with the loop's program.

- `call2`: that call;
- **`entry_of`**: it starts as `segments::run` asks (`AgainOk`), and its memory has the bytes `newPuts`, `objPuts`; a fact on the pool that each step keeps (`Carried`) holds there;
- `EntryOf.warm`, `EntryOf.cold`: the pool, set up or not, at the new call.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Launch

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr)
open ProverAsm.Model.Execute (Plan PlanWF WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Execute.WalkMem ProverX64V3Clmul.Execute.SegRun.Top
open Cells1216 (wf)

/-! ## The blocks -/

/-- The table's slot counts. -/
noncomputable def s1 : Nat := T0.index.slots.size
noncomputable def s2 : Nat := T0.coarse.slots.size

/-- The heap's end after the table's strides, and after each of its next blocks. -/
abbrev h1 : Nat := 0x10802920
noncomputable def h2 : Nat := bumpNext h1 (16 * s1)
noncomputable def h3 : Nat := bumpNext h2 s1
noncomputable def h4 : Nat := bumpNext h3 (16 * s2)
noncomputable def h5 : Nat := bumpNext h4 s2

abbrev stA : BitVec 64 := 0x10400870#64
abbrev cnA : BitVec 64 := 0x104008B0#64
abbrev ptA : BitVec 64 := 0x104008D0#64
/-- The pages. -/
def pgA (i : Nat) : BitVec 64 := if i = 0 then 0x104008F0#64 else 0x10600900#64
/-- The table's blocks. -/
noncomputable def gH : GPowHdr := ⟨1026, 0x10800910#64, ⟨BitVec.ofNat 64 (h1 + 16), BitVec.ofNat 64 (h2 + 16)⟩, ⟨BitVec.ofNat 64 (h3 + 16), BitVec.ofNat 64 (h4 + 16)⟩⟩

/-- The blocks' sizes, in the order in which they are given out. -/
noncomputable def newSizes : List Nat := [2128, 40, 4, 16, 2097152, 2097152, 8208, 16 * s1, s1, 16 * s2, s2]

/-- The objects' blocks, in the order of `ObjsAt`. -/
noncomputable def objB : List Region := [(ptA, 16), (pgA 0, 2097152), (pgA 1, 2097152)] ++ gH.blocks T0 ++ [(stA, 40)] ++ [(cnA, 4)]

/-- **The blocks.** -/
noncomputable def newB : List Region := [(pl, 2128), (stA, 40), (cnA, 4), (ptA, 16), (pgA 0, 2097152), (pgA 1, 2097152)] ++ gH.blocks T0

theorem blocks_new : blocksAt 0x10400000 newSizes = newB := rfl

theorem s_bounds : 0 < s1 ∧ s1 ≤ 2 ^ 19 ∧ 0 < s2 ∧ s2 ≤ 2 ^ 19 := by
  have h := T0_slots
  obtain ⟨a, -, ha⟩ := T0_inv.1.index_wf.pow
  obtain ⟨b, -, hb⟩ := T0_inv.1.coarse_wf.pow
  have pa := Nat.two_pow_pos a
  have pb := Nat.two_pow_pos b
  unfold s1 s2
  exact ⟨by omega, h.1, by omega, h.2⟩

theorem next_new : nexts 0x10400000 newSizes = h5 ∧ h5 ≤ 0x11A00000 ∧ 0x10802920 ≤ h5 ∧ h5 % 16 = 0 := by
  obtain ⟨-, h1, -, h2⟩ := s_bounds
  refine ⟨rfl, ?_, ?_, ?_⟩
  all_goals
    unfold h5 h4 h3 Launch.h2 Launch.h1 bumpNext
    omega

theorem sizes_pos : ∀ n ∈ newSizes, 0 < n := by
  obtain ⟨h1, -, h2, -⟩ := s_bounds
  intro n hn
  simp only [newSizes, List.mem_cons, List.not_mem_nil, or_false] at hn
  omega

theorem newB_nodup : newB.Nodup := blocks_new ▸ blocksAt_nodup _ _ sizes_pos (by have := next_new; omega)

/-- The plan's block is none of the objects'. -/
theorem newB_perm : newB.Perm ((pl, 2128) :: objB) := by
  refine List.Perm.cons _ ?_
  show ([(stA, 40), (cnA, 4)] ++ ([(ptA, 16), (pgA 0, 2097152), (pgA 1, 2097152)] ++ gH.blocks T0)).Perm _
  refine List.perm_append_comm.trans (.of_eq ?_)
  simp only [objB, List.append_assoc]
  rfl

/-! ## The bytes -/

/-- The bytes of the blocks. -/
noncomputable def newPuts : List Put :=
  [(pl, 2128, wf pW), (stA, 40, wf (stW (pl + 288#64) 0)), (cnA, 4, wf fun _ ↦ BitVec.ofNat 64 0)] ++ (pPuts ptA pgA (cellsK 0) ++ gPuts gH T0)

theorem newPuts_reg : newPuts.map reg = newB := rfl

/-- The instruction. -/
def theProg : LeanVM.Semantics.LeanIsaProgram := ⟨0, Nat.zero_le _, fun _ ↦ .jump 1 1 LeanVM.Parameters.g⟩

theorem theIns : InsMatch thePlan theProg := fun i hi ↦ by
  obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
  exact trivial

/-- Its kit. -/
noncomputable abbrev theKit : MemWalkKit := fixedKit plR rowsHeld

/-- The `RowSet`'s six empty tables. -/
def rh0 : List RowsHdr := List.replicate 6 ⟨⟨0, 8⟩, []⟩

section
variable {d : DataMem} {a : BitVec 64}

/-- The empty `RowSet` of the `Run`. -/
theorem rows_of {st cn : BitVec 64} {k s : Nat} (h : Has d (a, 288, wf (raW st cn 8 0 0 0 k s))) : RowSetAt d (a + 48#64) rh0 ∧ ∀ j < 6, WordAt d (a + 48#64 + BitVec.ofNat 64 (32 * j) + 24#64) 8 0 := by
  have add : ∀ x y, a + 48#64 + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (48 + x + y) := fun x y ↦ by
    rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.add_assoc]
  have w : ∀ j < 6, raW st cn 8 0 0 0 k s (6 + 4 * j) = 0 ∧ raW st cn 8 0 0 0 k s (6 + 4 * j + 1) = 8 ∧ raW st cn 8 0 0 0 k s (6 + 4 * j + 2) = 0 ∧ raW st cn 8 0 0 0 k s (6 + 4 * j + 3) = 0 := by
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have len : ∀ j < 6, WordAt d (a + 48#64 + BitVec.ofNat 64 (32 * j) + 24#64) 8 0 := fun j hj ↦ by
    rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, add]
    exact has_word h _ 0 (by omega) (by omega) (by rw [show (48 + 32 * j + 24) / 8 = 6 + 4 * j + 3 by omega, (w j hj).2.2.2]; rfl)
  refine ⟨⟨rfl, fun j hj ↦ ⟨0, ?_⟩⟩, len⟩
  have hj : j < 6 := hj
  have hg : ∀ h : j < rh0.length, rh0[j] = ⟨⟨0, 8⟩, []⟩ := fun _ ↦ List.getElem_replicate ..
  rw [hg]
  refine ⟨?_, len j hj, rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  have := has_vec h (48 + 32 * j) ⟨0, 8⟩ 0 (by omega) (by omega) (by rw [show (48 + 32 * j) / 8 = 6 + 4 * j by omega, (w j hj).1]) (by rw [show (48 + 32 * j) / 8 = 6 + 4 * j by omega, (w j hj).2.1])
    (by rw [show (48 + 32 * j) / 8 = 6 + 4 * j by omega, (w j hj).2.2.1]; rfl) (Nat.le_refl _)
  have e := add (32 * j) 0
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at e
  rw [e]
  exact this

theorem rows_held {la : BitVec 64} (h : RowSetAt d a rh0) (hl : ∀ j < 6, WordAt d (a + BitVec.ofNat 64 (32 * j) + 24#64) 8 0) (hv : ProverAsm.Statement.TranscriptTier.VecHdrAt d la ⟨0, 8⟩ 0) :
    RowsHeld d a la [] #[] (rowSetBlocks rh0 ++ (⟨0, 8⟩ : VecHdr).block lanesBytes) := by
  refine ⟨rh0, ⟨0, 8⟩, rfl, ⟨rfl, fun j hj ↦ ?_⟩, hv, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
  obtain ⟨n, h1, h2, h3, h4⟩ := h.2 j hj
  have hg : rh0[j] = ⟨⟨0, 8⟩, []⟩ := List.getElem_replicate ..
  have ht : tableHdr rh0 j = ⟨⟨0, 8⟩, []⟩ := by
    unfold tableHdr
    rw [List.getD_eq_getElem _ _ hj, hg]
  rw [hg] at h1 h3 h4
  rw [ht, show stepRows j [] [] = [] from rfl]
  exact ⟨⟨h1, hl j hj, rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩, fun i fs h ↦ by cases h⟩

end

section
variable [Host]

/-- The bytes of the objects; `pr`: the program of the interpreter's memory. -/
noncomputable def objPuts (c : SegRun.Top.Ctx) (pr : BitVec 64 := pl + 80#64) : List Put :=
  [(c.ma, 768, wf (maW ptA (addrOf SegRun.Args.emptyGroupLabel) pr gH T0 N0 0)), (c.ra, 288, wf (raW stA cnA 8 0 0 0 0 0)), (c.la, 24, wf fun j ↦ if j = 1 then 8 else 0)]

/-- **The call for the loop**, in the memory `d`, the runtime at `σ`. -/
noncomputable abbrev call2 (c : SegRun.Top.Ctx) (σ : RtState) (d : DataMem) : SegRun.Top.Ctx := again c (EnvW c) theKit pl thePlan theProg (St 0) [] σ objB d

/-- **The objects of `St 0`.** -/
theorem objs_of {c : SegRun.Top.Ctx} {d : DataMem} {pr : BitVec 64} (hb : ∀ e ∈ newPuts ++ objPuts c pr, Has d e) (hg : BytesAt d (addrOf SegRun.Args.emptyGroupLabel) (List.replicate 16 HashTable.ctrlEmpty))
    (hal : (addrOf SegRun.Args.emptyGroupLabel).toNat % 16 = 0) : ObjsAt theKit d c.ma c.ra c.la (St 0) [] objB := by
  have hl : Has d (pl, 2128, wf pW) := hb _ (by simp [newPuts])
  have hs : Has d (stA, 40, wf (stW (pl + 288#64) 0)) := hb _ (by simp [newPuts])
  have hc : Has d (cnA, 4, wf fun _ ↦ BitVec.ofNat 64 0) := hb _ (by simp [newPuts])
  have hm : Has d (c.ma, 768, wf (maW ptA (addrOf SegRun.Args.emptyGroupLabel) pr gH T0 N0 0)) := hb _ (by simp [objPuts])
  have hr : Has d (c.ra, 288, wf (raW stA cnA 8 0 0 0 0 0)) := hb _ (by simp [objPuts])
  have hv : Has d (c.la, 24, wf fun j ↦ if j = 1 then 8 else 0) := hb _ (by simp [objPuts])
  have hcap : gH.cap.toNat = 1026 := rfl
  have hstr : T0.strides.size ≤ 1026 := by
    have := T0_inv.2.2.2
    unfold N0 at this
    omega
  have M := mem_of (pg := pgA) (cells := cellsK 0) hm (fun e he ↦ hb e (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ he))))
    (fun e he ↦ hb e (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ he)))) T0_inv.1 T0_short (by decide) (by rw [hcap]; exact hstr) (by rw [hcap]; decide)
    (fun i ↦ by unfold cellsK; split <;> (try split) <;> first | decide | (dsimp only; decide)) (fun i hi ↦ cellsK_at (by unfold F; omega)) (by decide) (by decide) ⟨by decide, by decide⟩ hg hal
  obtain ⟨R1, R2⟩ := rows_of hr
  have hla := has_vec hv 0 ⟨0, 8⟩ 0 rfl (by decide) rfl rfl rfl (Nat.le_refl _)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hla
  refine ⟨mHdr ptA (addrOf SegRun.Args.emptyGroupLabel) pgA gH, ⟨1, stA⟩, fun _ ↦ (pl + 288#64, 22), ⟨1, cnA⟩, 1, rh0, ⟨0, 8⟩, M, run_of hr hs hc (by decide) (by decide) (by decide) (by decide),
    fun i hi ↦ ?_, has_word hr 240 (2 ^ 64 - 1) rfl (by decide) rfl, R1, hla, rows_held R1 R2 hla, ?_, fun h hh ↦ ?_, ⟨by decide, by decide⟩, by decide, by decide⟩
  · obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    refine ⟨entries_of hl 0, ?_⟩
    rw [show BitVec.ofNat 64 (40 * 0) = 0#64 from rfl, BitVec.add_zero]
    exact name_of hs
  · show objB = (mHdr ptA (addrOf SegRun.Args.emptyGroupLabel) pgA gH).blocks ⟨cellsK 0, 2, N0, cntK 0, fun _ ↦ [], #[], T0⟩ ++ [(stA, 40)] ++ [(cnA, 4)] ++ [] ++ []
    rw [mHdr_blocks, List.append_nil, List.append_nil]
    rfl
  · obtain rfl := (List.mem_replicate.1 hh).2
    exact ⟨⟨by decide, by decide⟩, fun c hc ↦ by cases hc⟩

omit [Host] in
theorem counts0 : CountsOk (St 0).1 (St 0).2.1 ∧ (St 0).1.cnt = ProverAsm.Model.Trace.esCnt [] ∧ (St 0).2.1.bytecodeCount = ProverAsm.Model.Trace.esBc [] := by
  have hc : ∀ i, cellsK 0 i = .unwritten := fun i ↦ by
    unfold cellsK F
    exact ite_eq_right (by omega)
  refine ⟨⟨⟨fun i ↦ ?_, Nat.zero_le _, fun i ↦ ?_⟩, fun i _ ↦ hc i⟩, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · show (cellsK 0 i).count ≤ _
    rw [hc]
    exact Nat.zero_le _
  · show (if i = 0 then 0 else 0) ≤ 0
    split <;> exact Nat.le_refl _
  · show (cellsK 0 i).count = _
    rw [hc]
    rfl
  · show (if i = 0 then 0 else 0) = _
    split <;> rfl

variable {c : SegRun.Top.Ctx} {tls : BitVec 64} {off Sw : Nat}

/-- The layout of the real call. -/
theorem Real.layout (R : Real c tls off Sw) : Layout c := R.lib.join.lib.layout

/-- Its dispatches write no read-only data. -/
theorem Real.writes (R : Real c tls off Sw) {q : BitVec 64} (hq : InRegions segRunImageRegions q) : ¬ EnvW c q := fun h ↦ by
  obtain ⟨⟨h1, h2, -, h3⟩, -⟩ := (Leave.Sofar.entry R.start).image q (.inl hq)
  rcases h with h | h | h | h
  · exact (R.lib.finish.ro q (.inl hq)).2.1 h
  · exact h1 h
  · rw [Option.isNone_iff_eq_none.1 h] at h2
    cases h2
  · obtain ⟨b, hb, h⟩ := h
    exact h3 ⟨b, List.mem_append_right _ hb, h⟩

/-- **The entry for the loop.** `xb`: the blocks that the library gave out. -/
structure EntryOf (c : SegRun.Top.Ctx) (σ : RtState) (xb : List Region) (d : DataMem) : Prop where
  ok : AgainOk c (EnvW c) theKit pl thePlan theProg (St 0) [] σ xb [(pl, 2128)] objB d
  blocks : ∀ b ∈ newB, b ∈ xb
  heap : HeapInv σ d 0x12000000
  bytes : ∀ e ∈ newPuts ++ objPuts c, Has d e

/-- **A memory with the loop's blocks and objects** is one where the call starts again, for a plan `plan` of one op at `q0` in the block `pl`. -/
theorem again_at (R : Real c tls off Sw) {σ : RtState} {xb : List Region} {d : DataMem} {pr q0 : BitVec 64} {plan : Plan} {prog : LeanVM.Semantics.LeanIsaProgram} (so2 : Sofar c σ (xb ++ c.bl0) c.tb0 d)
    (hx : ∀ b ∈ newB, b ∈ xb) (hbt : ∀ e ∈ newPuts ++ objPuts c pr, Has d e) (hp : ∃ ph, theKit.Shared d q0 plan prog ph ∧ ph.program = pr) (hw : PlanWF plan) (hi : InsMatch plan prog)
    (hm : ∀ pc l st, plan.lists pc = some l → l.mark = some st → ProverAsm.Model.Segments.mayBeLoop (ProverAsm.Model.Segments.streamLen (St 0) st) = true) (h1 : plan.streams.size ≤ 1) (h2 : plan.prog.size = 1)
    (hq : ∀ q, InRange q0 8 q → InRange pl 2128 q) : AgainOk c (EnvW c) theKit q0 plan prog (St 0) [] σ xb [(pl, 2128)] objB d := by
  have hI : SegRunImage d := R.start.entry.image.of_agree fun q hq ↦ (so2.image q (.inl hq)).2.2
  obtain ⟨g1, g2⟩ := hI.segRo.2.2.1 _ List.mem_cons_self
  have hma : Has d (c.ma, 768, wf (maW ptA (addrOf SegRun.Args.emptyGroupLabel) pr gH T0 N0 0)) := hbt _ (by simp [objPuts])
  have hr : Has d (c.ra, 288, wf (raW stA cnA 8 0 0 0 0 0)) := hbt _ (by simp [objPuts])
  have nd := newB_perm.nodup_iff.1 newB_nodup
  obtain ⟨ph, hph, hpr⟩ := hp
  exact {
    so := so2
    topo := R.launch.env
    planAt := ⟨ph, hph, hpr ▸ has_word hma 728 _ rfl (by decide) rfl⟩
    planWF := hw
    ins := hi
    noPrint := hw.noPrint
    marks := hm
    streams := h1
    counts := counts0.1
    cnts := counts0.2
    fp := by show F 0 < _; decide
    reads := fun q h ↦ ⟨_, List.mem_cons_self, h⟩
    head := fun q h ↦ ⟨_, List.mem_cons_self, hq q h⟩
    planIn := fun b hb ↦ by
      rw [List.mem_singleton.1 hb]
      exact hx _ (List.mem_cons_self ..)
    objsIn := fun b hb ↦ ⟨hx _ (newB_perm.mem_iff.2 (List.mem_cons_of_mem _ hb)), fun h ↦ (List.nodup_cons.1 nd).1 (List.mem_singleton.1 h ▸ hb)⟩
    apart := (List.nodup_cons.1 nd).2
    objs := objs_of hbt g1 g2
    len := h2 ▸ has_word hr 40 1 rfl (by decide) rfl
    links := fun ctrl h1 _ ↦ BitVec.eq_of_toNat_eq (h1.2.symm.trans (has_word hma 696 (addrOf SegRun.Args.emptyGroupLabel).toNat rfl (by decide) rfl).2)
    rows := fun rh h ↦ by
      obtain rfl := ProverX64V3Clmul.Execute.SegRun.rowSetAt_unique h (rows_of hr).1
      intro r hr
      obtain rfl := (List.mem_replicate.1 hr).2
      exact ⟨⟨by decide, by decide⟩, fun v hv ↦ by cases hv⟩
    old := R.old
    writes := fun q hq ↦ R.writes hq }

/-- **A memory with the bytes of the loop**, in blocks that the library gave out, is one where the call starts again. -/
theorem again_ok (R : Real c tls off Sw) {σ : RtState} {xb : List Region} {d : DataMem} (so2 : Sofar c σ (xb ++ c.bl0) c.tb0 d) (hx : ∀ b ∈ newB, b ∈ xb) (hbt : ∀ e ∈ newPuts ++ objPuts c, Has d e) :
    AgainOk c (EnvW c) theKit pl thePlan theProg (St 0) [] σ xb [(pl, 2128)] objB d :=
  again_at R so2 hx hbt ⟨plH, plan_of (hbt _ (by simp [newPuts])) _, rfl⟩ planWF theIns (fun pc l st h h' ↦ by
    obtain ⟨-, rfl⟩ := plan_lists h
    cases h'
    show ProverAsm.Model.Segments.mayBeLoop ents.size = true
    unfold ents
    rw [Array.size_ofFn]
    decide) (Nat.le_refl _) rfl fun _ h ↦ Nat.lt_of_lt_of_le h (by decide)

theorem entry_of (R : Real c tls off Sw) {Q : RtState → List Region → DataMem → Prop} (K : Carried c Q) (h0 : Q c.σ0 c.bl0 c.m0.dmem) : ∃ σ xb d, EntryOf c σ xb d ∧ Q σ (xb ++ c.bl0) d ∧
    ∀ p, (d.get? p).isSome → (c.m0.dmem.get? p).isSome := by
  obtain ⟨hb, hle, hi⟩ := R.heap
  have hlo := hi.lo
  have so0 := Leave.Sofar.entry R.start
  have e1 : bumpNext hb (0x10400000 - hb - 16) = 0x10400000 := by unfold bumpNext; omega
  obtain ⟨e5, hn, -, h16⟩ := next_new
  have e6 : bumpNext h5 (0x12000000 - h5 - 16) = 0x12000000 := by unfold bumpNext; omega
  have en : nexts hb ((0x10400000 - hb - 16) :: (newSizes ++ [0x12000000 - h5 - 16])) = 0x12000000 := by
    rw [nexts_cons, e1, nexts_append, e5]
    exact e6
  have eb : blocksAt hb ((0x10400000 - hb - 16) :: (newSizes ++ [0x12000000 - h5 - 16])) = (BitVec.ofNat 64 (hb + 16), 0x10400000 - hb - 16) :: (newB ++ [(BitVec.ofNat 64 (h5 + 16), 0x12000000 - h5 - 16)]) := by
    rw [blocksAt_cons, e1, blocksAt_append, blocks_new, e5]
    rfl
  obtain ⟨σ, d1, G⟩ := granted ((0x10400000 - hb - 16) :: (newSizes ++ [0x12000000 - h5 - 16])) c.σ0 c.m0.dmem hb hi so0.apart so0.got (fun n hn ↦ by
    rcases List.mem_cons.1 hn with rfl | hn
    · omega
    rcases List.mem_append.1 hn with hn | hn
    · exact sizes_pos n hn
    · rw [List.mem_singleton.1 hn]
      omega) (by rw [en]; decide)
  rw [en, eb] at G
  have inv : ∀ {d}, HeapInv σ d 0x12000000 → c.rt.Inv σ d := fun h ↦ by
    obtain ⟨_, e⟩ := R.rt
    rw [e]
    exact ⟨_, h⟩
  obtain ⟨so1, st1, hlv⟩ := give so0 R.start.table.1 G (inv G.inv)
  let xb : List Region := (BitVec.ofNat 64 (hb + 16), 0x10400000 - hb - 16) :: (newB ++ [(BitVec.ofNat 64 (h5 + 16), 0x12000000 - h5 - 16)])
  have hL := R.layout
  obtain ⟨so2, hbt, hso, hk⟩ := puts (lb := newPuts) (lo := objPuts c) so1 hL (List.pairwise_append.1 R.start.disj.2).1
    (fun e he ↦ List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ (newPuts_reg ▸ List.mem_map_of_mem he)))) (newPuts_reg ▸ newB_nodup) rfl
  have S2 : Q σ (xb ++ c.bl0) (putAll d1 (newPuts ++ objPuts c)) := K.write (K h0 so0 st1 so1 hlv) so1 so2 (fun _ h ↦ .inr h) hso hk
  have hun : ∀ p, ((putAll d1 (newPuts ++ objPuts c)).get? p).isSome → (c.m0.dmem.get? p).isSome := fun p hp ↦ by
    have h1 : (d1.get? p).isSome := by
      by_cases hw : InRegions (objRegions c ++ (xb ++ c.bl0)) p
      · exact (so1.wOk p (.inr hw)).2.2.2.2
      · exact hso p hw ▸ hp
    cases h : c.m0.dmem.get? p with
    | some _ => rfl
    | none =>
      rw [G.unm p (by rw [h]; rfl), h] at h1
      cases h1
  generalize putAll d1 (newPuts ++ objPuts c) = d at so2 hbt hso hk S2 hun
  have ho : ∀ p, σ.own p → d.get? p = d1.get? p := fun p hp ↦ hso p fun hw ↦ (so1.wOk p (.inr hw)).1 hp
  have A := again_ok R so2 (fun b hb ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hb)) hbt
  exact ⟨σ, xb, d, ⟨A, fun b hb ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hb), G.inv.frame ho, hbt⟩, S2, hun⟩

/-- **The pool at the new call**; no dispatch reads or writes the plan but by its job. -/
theorem EntryOf.warm {σ : RtState} {xb : List Region} {d : DataMem} {P : PoolPlace} {l : Nat → BitVec 64 × Nat} (E : EntryOf c σ xb d) (S : Warm c P l (fun _ ↦ False) σ (xb ++ c.bl0) d) :
    Warm (call2 c σ d) P l (InRange pl 2128) σ objB d := by
  have e : itOf (call2 c σ d) = itOf c := by
    show σ.tls 0 + _ = c.σ0.tls 0 + _
    rw [E.ok.so.threads.1]
  refine ⟨E.ok.site S.site, e ▸ S.clear, fun q hq ↦ ?_⟩
  have hb : (pl, 2128) ∈ xb := E.blocks _ (List.mem_cons_self ..)
  have h := quiet_live S.site.1.ctx S.site.1.ready S.site.1.image E.ok.so (E.ok.live hb) (S.site.1.blks _ (List.mem_append_left _ hb)) hq
  exact ⟨⟨h.1.m, h.1.off, h.1.stk, h.1.it, h.1.pool⟩, h.2⟩

end

#guard_axioms entry_of

end ProverX64V3Clmul.Runtime.Witness.Joint.Launch
