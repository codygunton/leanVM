import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Frame
import ProverX64V3Clmul.Shim.ProveJoin.Rows.Tables
import ProverAsm.Contract.Prove.LeftCommit
import ProverAsm.Contract.Prove.BuildReady
import ProverAsm.Contract.Prove.ReadyState
import ProverAsm.Commit.X64.Keep.JReady
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# A cut in `prove_execution` as the start of a walk

`ExecKept` says what a cut keeps of the call entered at `mx`. Here a stretch starts at such a cut, at the state `m`: `atEntry mx m` is `m` with the registers of the entry, and the kit's facts are about it.

- `Cut.shared`: where a byte is that a dispatch or the pool's threads use.
- `Cut.home`: the cut gives what the kit asks at the start (`Home`), the held blocks as the blocks that the stretch may take.
- `Cut.free_ro`: bytes that no code from the cut on writes (`RoAt`). `Cut.image_ro`: what the program only reads; `Cut.pow_ro`: `gpow`'s tables.
- `Cut.start`: the cut itself is a state of the kit.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Commit.X64.Keep (eq_of_inRange_one)

set_option linter.unusedSectionVars false

/-- The state `m` with the registers of the entry `mx`. -/
abbrev atEntry (mx m : MachineData) : MachineData := {m with regs := mx.regs}

/-- **The premises of a stretch that starts at a cut**: the cut, the linked file at the entry, and room on the stack. -/
structure Cut [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (cold : Option Nat) (T : Nat) (pool wp tb cell : BitVec 64) (offS : Nat) (sc : Scratches) (ebl kbl : List HeapBlock) (mx : MachineData)
    (σ' : RtState) (T' : Nat) (pool' wp' : BitVec 64) (sc' : Scratches) (own : List (BitVec 64 × Nat)) (δ : Nat) (m : MachineData) : Prop where
  kept : ExecKept rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own δ m
  image : ∃ unit R buf cap, CallImage proveImageAll σ tb offS S unit R buf cap mx
  room : 3056 ≤ S

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {cold : Option Nat} {T : Nat} {pool wp tb cell : BitVec 64} {offS : Nat} {sc : Scratches} {ebl kbl : List HeapBlock} {mx : MachineData}
  {σ' : RtState} {T' : Nat} {pool' wp' : BitVec 64} {sc' : Scratches} {own : List (BitVec 64 × Nat)} {δ : Nat} {m : MachineData} {q : BitVec 64}

/-- **A byte that no code of the stretch writes.** -/
structure Free (S : Nat) (mx : MachineData) (σ' : RtState) (T' : Nat) (pool' wp' tb : BitVec 64) (sc' : Scratches) (own : List (BitVec 64 × Nat)) (d : DataMem) (q : BitVec 64) : Prop where
  map : (d.get? q).isSome
  stack : ¬ scratchRet mx S q
  rt : ¬ σ'.own q
  scr : ¬ InRegions (sc'.regions T') q
  blocks : ¬ InRegions own q
  pool : ¬ PoolMem pool' wp' T' d q
  late : 2 ≤ T' → ¬ LateMem σ' T' sc'.tbs q
  task : q ≠ tb + addrOf inTaskDtpoffLabel

omit [Host] in
theorem gotApart_byte [Kraken.Labels] {a : BitVec 64} {n : Nat} (h : GotApart a n) (hq : InRange a n q) : GotApart q 1 := fun l hl i hi hx ↦ h l hl i hi (by rwa [eq_of_inRange_one hx])

namespace Cut
variable (C : Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own δ m)
include C

theorem link : LinkOk proveImageAll := let ⟨_, _, _, _, h⟩ := C.image; h.link

theorem one : 0 < T' := by
  obtain ⟨_, _, -, -, -, -, h1⟩ := C.kept.ready.1.1
  exact h1

/-- A byte of the image is data memory off the runtime's memory and the heap. -/
theorem image_off (h : InRegions ((proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tb) q) : (m.dmem.get? q).isSome ∧ ¬ σ'.own q ∧ ∀ b ∈ σ'.live, ¬ InRange b.1 b.2 q :=
  C.kept.image.off q h

omit C in
theorem fixed_image (h : InRegions proveImageAll.fixed q) : InRegions ((proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tb) q :=
  let ⟨r, hr, hq⟩ := h; ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), hq⟩

omit C in
theorem static_image {l : Label × Nat} {n : Nat} (hl : l ∈ proveImageAll.statics) (hn : n ≤ l.2) (hq : InRange (addrOf l.1) n q) :
    InRegions proveImageAll.writable q := ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, Nat.lt_of_lt_of_le hq hn⟩

omit C in
theorem writable_image (h : InRegions proveImageAll.writable q) : InRegions ((proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tb) q :=
  let ⟨r, hr, hq⟩ := h; ⟨r, List.mem_append_left _ (List.mem_append_right _ hr), hq⟩

omit C in
theorem cell_image {l : Label × Nat} (hl : l ∈ proveImageAll.locals) (hq : InRange (tb + addrOf l.1) l.2 q) : InRegions (proveImageAll.cells tb) q := ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, hq⟩

omit C in
theorem task_cell : InRegions (proveImageAll.cells tb) (tb + addrOf inTaskDtpoffLabel) :=
  cell_image proveImageAll_statics.inTask (by simp [InRange])

theorem task_off : (m.dmem.get? (tb + addrOf inTaskDtpoffLabel)).isSome ∧ ¬ σ'.own (tb + addrOf inTaskDtpoffLabel) ∧ ∀ b ∈ σ'.live, ¬ InRange b.1 b.2 (tb + addrOf inTaskDtpoffLabel) :=
  C.image_off (let ⟨r, hr, hq⟩ := task_cell (tb := tb); ⟨r, List.mem_append_right _ hr, hq⟩)

omit C in
theorem pool_statics_mem : (topologyLabel, 24) ∈ proveImageAll.statics ∧ (poolLabel, 16) ∈ proveImageAll.statics ∧ (globalPanicCountLabel, 8) ∈ proveImageAll.statics := by decide +kernel

/-- **Where a byte is that a dispatch or the pool's threads use**: in the pool's memory or a worker's record, a word of a thread, or a static that `PoolProg` names. -/
theorem shared (h : DispatchReads pool' wp' T' cell m.dmem q ∨ WorkerMem σ' wp' T' sc'.tbs m.dmem q) :
    (PoolMem pool' wp' T' m.dmem q ∨ 2 ≤ T' ∧ ∃ i, 0 < i ∧ i < T' ∧ InRange (σ'.thr i) threadBytes q) ∨ (∃ i < T', ThreadWord sc'.tbs i q) ∨
      InRegions proveImageAll.writable q ∧ PoolProg (sc'.tbs 0) cell q := by
  obtain ⟨s1, s2, s3⟩ := pool_statics_mem
  have start : 2 ≤ T' → StartMem σ' T' sc'.tbs q → (PoolMem pool' wp' T' m.dmem q ∨ 2 ≤ T' ∧ ∃ i, 0 < i ∧ i < T' ∧ InRange (σ'.thr i) threadBytes q) ∨ (∃ i < T', ThreadWord sc'.tbs i q) ∨
      InRegions proveImageAll.writable q ∧ PoolProg (sc'.tbs 0) cell q := fun h2 hq ↦ by
    rcases hq with ⟨i, h0, hi, hq | hq⟩ | ⟨l, hl, hq⟩
    · exact .inl (.inr ⟨h2, i, h0, hi, hq⟩)
    · exact .inr (.inl ⟨i, hi, .inr ⟨h0, hq⟩⟩)
    · exact .inr (.inr ⟨static_image (proveImageAll_statics.starts l hl) le_rfl hq, .inr (.inr (.inr (.inr ⟨l, hl, hq⟩)))⟩)
  rcases h with (hq | hq | hq | hq | hq) | ⟨i, hi, ⟨h2, h0, hw, hq⟩ | hq⟩ | ⟨h2, hq⟩
  · exact .inl (.inl hq)
  · exact .inr (.inr ⟨static_image s1 (by decide) hq, .inl (.inl hq)⟩)
  · exact .inr (.inr ⟨static_image s2 (by decide) hq, .inl (.inr (.inl hq))⟩)
  · exact .inr (.inl ⟨0, C.one, .inl (C.kept.ready.1.2.2.2.2.1 ▸ hq)⟩)
  · exact .inr (.inr ⟨static_image s3 le_rfl hq, .inr (.inl hq)⟩)
  · rw [((C.kept.ready.1.2.2.2.2.2.2.1 h2).2.2.2 i h0 hi).2.2.1 hw] at hq
    exact .inl (.inr ⟨h2, i, h0, hi, hq⟩)
  · exact .inr (.inl ⟨i, hi, .inl hq⟩)
  · exact start h2 hq

/-- The pool's memory and the workers' records are live heap blocks. -/
theorem pool_heap (h : PoolMem pool' wp' T' m.dmem q ∨ 2 ≤ T' ∧ ∃ i, 0 < i ∧ i < T' ∧ InRange (σ'.thr i) threadBytes q) : ∃ b ∈ σ'.live, InRange b.1 b.2 q := by
  rcases h with h | ⟨h2, i, h0, hi, h⟩
  · exact poolMem_live (cold := none) C.kept.ready h
  · exact ⟨_, ((C.kept.ready.1.2.2.2.2.2.2.1 h2).2.2.2 i h0 hi).1, h⟩

/-- A scratch's byte: of its cell, or of its line, which is then a live block. -/
theorem scr_cases (h : InRegions (sc'.regions T') q) : ∃ i < T', InRange (scratchCell (sc'.tbs i) sc'.off) scratchCellBytes q ∨
    lineBlock (sc'.lines i) ∈ σ'.live ∧ InRange (lineBlock (sc'.lines i)).1 (lineBlock (sc'.lines i)).2 q := by
  obtain ⟨r, hr, hq⟩ := h
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
  have hi := List.mem_range.mp hi
  rcases List.mem_cons.mp hr with rfl | hr
  · exact ⟨i, hi, .inl hq⟩
  · rw [List.mem_singleton.mp hr] at hq
    exact ⟨i, hi, .inr ⟨line_live (cold := none) C.kept.ready hi hq, hq⟩⟩

theorem live_stack {b : BitVec 64 × Nat} (hb : b ∈ σ'.live) (hq : InRange b.1 b.2 q) : ¬ scratchRet mx S q := fun hx ↦ by
  have h1 := C.kept.frame.stack
  have hl := (C.kept.frame.live b hb)
  refine not_both_of_apart hl.2 hl.1 ?_ hq hx
  have h2 : S ≤ (rspOf mx).toNat := h1.1
  have h3 : (rspOf mx).toNat + 8 ≤ 2 ^ 64 := h1.2.1
  unfold NoWrap
  rw [Fragment.sub_toNat h2]
  omega

theorem own_live' (h : InRegions own q) : ∃ b ∈ own, b ∈ σ'.live ∧ InRange b.1 b.2 q := let ⟨b, hb, hq⟩ := h; ⟨b, hb, C.kept.own.live b hb, hq⟩

/-- The scratches are off the stack and off the held blocks. -/
theorem scr_mine (h : InRegions (sc'.regions T') q) : ¬ scratchRet mx S q ∧ ¬ InRegions own q := by
  obtain ⟨i, hi, hc | ⟨hl, hc⟩⟩ := C.scr_cases h
  · exact ⟨fun hx ↦ (C.kept.apart.mine q (.inl hx)).2.2.1 i hi (.inl hc), fun hx ↦ (C.kept.apart.mine q (.inr hx)).2.2.1 i hi (.inl hc)⟩
  · refine ⟨C.live_stack hl hc, fun hx ↦ ?_⟩
    obtain ⟨b, hb, hb', hq⟩ := C.own_live' hx
    obtain rfl := ProverAsm.Bus.X64.BodyKit.live_eq C.kept.rt.2.1 hb' hl hq hc
    exact C.kept.offLines _ hb (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

theorem tls_word {i : Nat} (hi : i < T') (h : TlsByte sc' i q) : (m.dmem.get? q).isSome ∧ ¬ σ'.own q ∧ ∀ b ∈ σ'.live, ¬ InRange b.1 b.2 q :=
  ⟨(PoolReady.tlsByte C.kept.ready hi h).1, (PoolReady.tlsByte C.kept.ready hi h).2, (C.kept.ready.1.2.2.2.1 i hi).2.2.2.2.2.2 q h⟩

theorem worker_cell (h : InRange cell 8 q) : TlsByte sc' 0 q := .inr (.inl (C.kept.ready.1.2.2.2.2.1 ▸ h))

/-- The dispatcher's `SCRATCH` is off the other objects of the image. -/
theorem cell_static (h : InRange (scratchCell (sc'.tbs 0) sc'.off) scratchCellBytes q) : InRange (tb + addrOf scratchDtpoffLabel) scratchCellBytes q := by
  obtain ⟨_, _, _, _, hI⟩ := C.image
  have h1 := hI.loader.scratch
  unfold ScratchDtpoff at h1
  unfold scratchCell at h
  rwa [C.kept.tbs.1, C.kept.tbs.2, h1] at h

theorem task_scr : ¬ InRegions (sc'.regions T') (tb + addrOf inTaskDtpoffLabel) := fun h ↦ by
  obtain ⟨i, hi, hc | ⟨hl, hc⟩⟩ := C.scr_cases h
  · by_cases h0 : i = 0
    · subst h0
      obtain ⟨_, _, _, _, hI⟩ := C.image
      refine hI.held.cellsApart _ proveImageAll_statics.scratch _ proveImageAll_statics.inTask (by decide +kernel) _ (C.cell_static hc) ?_
      simp [InRange]
    · exact (C.kept.image.places (by omega)).cells i (by omega) hi _ hc (.inr (.inr (.inl (by rw [C.kept.tbs.1]))))
  · exact C.task_off.2.2 _ hl hc

/-- **What the pool and its threads use is off all that the stretch writes.** -/
theorem shared_off (h : DispatchReads pool' wp' T' cell m.dmem q ∨ WorkerMem σ' wp' T' sc'.tbs m.dmem q) :
    ¬ scratchRet mx S q ∧ ¬ σ'.own q ∧ ¬ InRegions (sc'.regions T' ++ ([] ++ own)) q ∧ GotApart q 1 := by
  obtain ⟨_, _, _, _, hI⟩ := C.image
  have hmine : ¬ (scratchRet mx S q ∨ InRegions own q) := fun hx ↦ by
    obtain ⟨h1, h2, -⟩ := C.kept.apart.mine q hx
    exact h.elim h1 h2
  have hs := C.shared h
  have two : ∀ {i : Nat}, i < T' → i ≠ 0 → 2 ≤ T' := by omega
  refine ⟨fun hx ↦ hmine (.inl hx), ?_, ?_, ?_⟩
  · rcases hs with hp | ⟨i, hi, hp⟩ | ⟨hp, -⟩
    · obtain ⟨b, hb, hq⟩ := C.pool_heap hp
      exact (live_byte C.kept.rt.2.1 hb hq).2
    · exact (C.tls_word hi (.inr hp)).2.1
    · exact (C.image_off (writable_image hp)).2.1
  · rintro ⟨r, hr, hq⟩
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨j, hj, hc | ⟨hl, hc⟩⟩ := C.scr_cases ⟨r, hr, hq⟩
      · rcases hs with hp | ⟨i, hi, hp⟩ | ⟨hp, hpp⟩
        · obtain ⟨b, hb, hq⟩ := C.pool_heap hp
          exact (C.tls_word hj (.inl hc)).2.2 b hb hq
        · exact ((C.kept.ready.1.2.2.2.1 i hi).2.2.2.2.2.1 q hp).2.2 j hj hc
        · by_cases h0 : j = 0
          · subst h0
            obtain ⟨w, hw, hq⟩ := hp
            exact hI.held.cellsOff w (List.mem_append_right _ hw) _ (List.mem_map.mpr ⟨_, proveImageAll_statics.scratch, rfl⟩) q hq (C.cell_static hc)
          · exact (C.kept.image.places (two hj h0)).cells j (by omega) hj q hc hpp
      · rcases hs with hp | ⟨i, hi, hp⟩ | ⟨hp, -⟩
        · rcases hp with hp | ⟨h2, i, h0, hi, hp⟩
          · exact ((C.kept.image.places hp.1).lines j hj q hc).1 hp
          · exact ((C.kept.image.places h2).lines j hj q hc).2 i h0 hi hp
        · exact (C.tls_word hi (.inr hp)).2.2 _ hl hc
        · exact (C.image_off (writable_image hp)).2.2 _ hl hc
    · exact hmine (.inr ⟨r, hr, hq⟩)
  · rcases hs with hp | ⟨i, hi, hp⟩ | ⟨⟨w, hw, hq⟩, -⟩
    · obtain ⟨b, hb, hq⟩ := C.pool_heap hp
      exact gotApart_byte (C.kept.rt.2.2.2.1 b hb) hq
    · exact (C.kept.ready.2.1 i hi).2 q hp
    · exact gotApart_byte (C.link.got w (List.mem_append_right _ hw)) hq

/-- **What the program only reads is written by no code of the stretch.** -/
theorem free_fixed (h : InRegions proveImageAll.fixed q) : Free S mx σ' T' pool' wp' tb sc' own m.dmem q := by
  obtain ⟨_, _, _, _, hI⟩ := C.image
  obtain ⟨h1, h2, h3⟩ := C.image_off (fixed_image h)
  have htls : ∀ i < T', ¬ TlsByte sc' i q := fun i hi hx ↦ C.kept.image.threads i hi q hx h
  obtain ⟨r, hr, hq⟩ := id h
  refine ⟨h1, fun hx ↦ ((hI.held.held r (List.mem_append_left _ hr)).2 q hq).2.2 (.inr (.inr (.inr hx))), h2, fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_, fun h2 hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨i, hi, hc | ⟨hl, hc⟩⟩ := C.scr_cases hx
    · exact htls i hi (.inl hc)
    · exact h3 _ hl hc
  · obtain ⟨b, -, hb, hq⟩ := C.own_live' hx
    exact h3 b hb hq
  · obtain ⟨b, hb, hq⟩ := C.pool_heap (.inl hx)
    exact h3 b hb hq
  · rcases hx with (⟨i, h0, hi, hx | hx⟩ | ⟨l, hl, hx⟩) | ⟨i, h0, hi, hx⟩
    · exact h3 _ ((C.kept.ready.1.2.2.2.2.2.2.1 h2).2.2.2 i h0 hi).1 hx
    · exact htls i hi (.inr (.inr ⟨h0, hx⟩))
    · exact C.link.off r hr _ (List.mem_map.mpr ⟨l, proveImageAll_statics.starts l hl, rfl⟩) q hq hx
    · exact htls i hi (.inr (.inl hx))
  · subst hx
    obtain ⟨c, hc, hq'⟩ := task_cell (tb := tb)
    exact hI.held.cellsOff r (List.mem_append_left _ hr) c hc _ hq hq'

/-- **`gpow`'s tables are written by no code of the stretch.** -/
theorem free_pow (h : PowByte m.dmem q) : Free S mx σ' T' pool' wp' tb sc' own m.dmem q := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := C.kept.apart.powers q h
  exact ⟨h1, fun hx ↦ (C.kept.apart.mine q (.inl hx)).2.2.2.2.2 h, h2, h3, fun hx ↦ (C.kept.apart.mine q (.inr hx)).2.2.2.2.2 h, h4, h5, h6⟩

theorem stk_wrap : NoWrap (rspOf mx - BitVec.ofNat 64 S) (S + 8) := by
  have h1 := C.kept.frame.stack
  have h2 : S ≤ (rspOf mx).toNat := h1.1
  have h3 : (rspOf mx).toNat + 8 ≤ 2 ^ 64 := h1.2.1
  unfold NoWrap
  rw [Fragment.sub_toNat h2]
  omega

/-- **Read-only regions for the kit**, from their bytes. -/
theorem free_ro {ts : List (BitVec 64 × Nat)} (hw : ∀ r ∈ ts, 0 < r.2 ∧ NoWrap r.1 r.2) (hf : ∀ q, InRegions ts q → Free S mx σ' T' pool' wp' tb sc' own m.dmem q) :
    RoAt S σ' T' pool' wp' tb cell sc' own [] (atEntry mx m) ts where
  map r hr i hi := (hf _ ⟨r, hr, inRange_offset hi⟩).map
  off r hr := ⟨(hw r hr).2, Fragment.apart_of_disjoint (hw r hr).1 (by omega) (hw r hr).2 C.stk_wrap fun q hq hx ↦ (hf q ⟨r, hr, hq⟩).stack hx⟩
  free q hq := by
    have h := hf q hq
    refine ⟨h.rt, fun ⟨r, hr, hx⟩ ↦ ?_, ⟨h.pool, h.late⟩, h.task⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact h.scr ⟨r, hr, hx⟩
    · exact h.blocks ⟨r, hr, hx⟩

omit C in
theorem byte_wrap (q : BitVec 64) : ∀ r ∈ [(q, 1)], 0 < r.2 ∧ NoWrap r.1 r.2 := fun r hr ↦ by
  obtain rfl := List.mem_singleton.mp hr
  exact ⟨Nat.one_pos, by unfold NoWrap; have := q.isLt; simp only; omega⟩

/-- One such byte, as a region. -/
theorem free_byte (h : Free S mx σ' T' pool' wp' tb sc' own m.dmem q) : RoAt S σ' T' pool' wp' tb cell sc' own [] (atEntry mx m) [(q, 1)] :=
  C.free_ro (byte_wrap q) fun p ⟨r, hr, hp⟩ ↦ by
    obtain rfl := List.mem_singleton.mp hr
    rwa [eq_of_inRange_one hp]

theorem image_ro {ts : List (BitVec 64 × Nat)} (hm : ∀ r ∈ ts, r ∈ proveImageAll.fixed ∧ 0 < r.2) : RoAt S σ' T' pool' wp' tb cell sc' own [] (atEntry mx m) ts :=
  C.free_ro (fun r hr ↦ ⟨(hm r hr).2, C.link.noWrap r (List.mem_append_left _ (hm r hr).1)⟩) fun _ ⟨r, hr, hq⟩ ↦ C.free_fixed ⟨r, (hm r hr).1, hq⟩

omit C in
theorem threadRo_fixed (h : ThreadRo q) : InRegions proveImageAll.fixed q := by
  rcases h with (⟨l, hl, hx⟩ | hx | hx) | ⟨l, hl, hx⟩
  · exact ⟨_, got_fixed (threadSyms_mem l hl), hx⟩
  · exact ⟨_, EntryImage.read_fixed threadVtables_mem.1, hx⟩
  · exact ⟨_, EntryImage.read_fixed threadVtables_mem.2, hx⟩
  · exact ⟨_, EntryImage.tls_fixed (threadIndex_mem l hl), hx⟩

theorem threadImage : ThreadImage m.dmem := by
  obtain ⟨_, _, _, _, hI⟩ := C.image
  obtain ⟨h1, h2, h3, h4⟩ := threadImage_of hI
  have word : ∀ {a : BitVec 64} {o n v : Nat}, o + 8 ≤ n → n ≤ 64 → (∀ q, InRange a n q → ThreadRo q) → WordAt mx.dmem (a + BitVec.ofNat 64 o) 8 v → WordAt m.dmem (a + BitVec.ofNat 64 o) 8 v :=
    fun ho hn hr hw ↦ hw.of_agree fun i hi ↦ C.kept.image.same _ (threadRo_fixed (hr _ (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ProverX64V3Clmul.Runtime.inRange_add (by omega) (by omega))))
  refine ⟨fun l hl ↦ (h1 l hl).of_agree fun i hi ↦ C.kept.image.same _ (threadRo_fixed (.inl (.inl ⟨l, hl, inRange_offset hi⟩))),
    word (n := 32) (by decide) (by decide) (fun q hq ↦ .inl (.inr (.inl hq))) h2, word (n := 40) (by decide) (by decide) (fun q hq ↦ .inl (.inr (.inr hq))) h3,
    fun l hl ↦ word (n := 16) (by decide) (by decide) (fun q hq ↦ .inr ⟨l, hl, hq⟩) (h4 l hl)⟩

omit C in
theorem at_rsp : rspOf (atEntry mx m) = rspOf mx := rfl

omit C in
theorem at_ret : scratchRet (atEntry mx m) S = scratchRet mx S := by
  funext q
  unfold scratchRet
  rw [at_rsp]

/-- The runtime at the start. -/
theorem home_rt : RtPre rt S σ' (atEntry mx m) := by
  unfold RtPre
  refine ⟨C.kept.frame.stack, C.kept.rt.1, C.kept.rt.2.1, ?_, C.kept.rt.2.2, ?_⟩
  · rw [at_ret]
    exact C.kept.frame.own
  · unfold GotOffStack
    rw [at_ret]
    exact C.kept.frame.got

theorem static_wrap {l : Label × Nat} {n : Nat} (hl : l ∈ proveImageAll.statics) (hn : n ≤ l.2) : NoWrap (addrOf l.1) n := by
  have hm : (addrOf l.1, l.2) ∈ proveImageAll.writable := by
    unfold Image.writable
    exact List.mem_map.mpr ⟨l, hl, rfl⟩
  have h := C.link.noWrap _ (List.mem_append_right _ hm)
  unfold NoWrap at h ⊢
  exact Nat.le_trans (Nat.add_le_add_left hn _) h

theorem home_wraps : NoWrap (addrOf topologyLabel) topoBytes ∧ NoWrap (addrOf poolLabel) poolStaticBytes :=
  have h := pool_statics_mem
  ⟨C.static_wrap (l := (topologyLabel, 24)) h.1 (show 20 ≤ 24 by omega), C.static_wrap (l := (poolLabel, 16)) h.2.1 (show 12 ≤ 16 by omega)⟩

theorem home_threadRo (hq : ThreadRo q) : ¬ scratchRet mx S q ∧ ¬ σ'.own q ∧ GotApart q 1 ∧ ¬ InRegions (sc'.regions T' ++ ([] ++ own)) q := by
  have hf := threadRo_fixed hq
  have h := C.free_fixed hf
  obtain ⟨r, hr, hin⟩ := hf
  refine ⟨h.stack, h.rt, gotApart_byte (C.link.got r (List.mem_append_left _ hr)) hin, fun ⟨r, hr, hx⟩ ↦ ?_⟩
  rcases List.mem_append.mp hr with hr | hr
  · exact h.scr ⟨r, hr, hx⟩
  · exact h.blocks ⟨r, hr, hx⟩

theorem home_start : StartReady σ' T' sc'.tbs m.dmem := fun h2 ↦ by
  refine ⟨fun q hq ↦ hq.elim (fun hq ↦ ?_) fun hq ↦ (C.free_fixed (threadRo_fixed hq)).map, (C.kept.image.places h2).start, C.threadImage⟩
  rcases C.shared (q := q) (.inr (.inr ⟨h2, hq⟩)) with hp | ⟨i, hi, hp⟩ | ⟨hp, -⟩
  · obtain ⟨b, hb, hq⟩ := C.pool_heap hp
    exact (live_byte C.kept.rt.2.1 hb hq).1
  · exact (C.tls_word hi (.inr hp)).1
  · exact (C.image_off (writable_image hp)).1

theorem home_taskOff : ¬ scratchRet mx S (tb + addrOf inTaskDtpoffLabel) ∧ ¬ InRegions (sc'.regions T' ++ ([] ++ own)) (tb + addrOf inTaskDtpoffLabel) := by
  refine ⟨fun hx ↦ (C.kept.apart.mine _ (.inl hx)).2.2.2.1 rfl, fun ⟨r, hr, hx⟩ ↦ ?_⟩
  rcases List.mem_append.mp hr with hr | hr
  · exact C.task_scr ⟨r, hr, hx⟩
  · exact (C.kept.apart.mine _ (.inr ⟨r, hr, hx⟩)).2.2.2.1 rfl

theorem home_taskPool : ¬ PoolMem pool' wp' T' m.dmem (tb + addrOf inTaskDtpoffLabel) ∧ (2 ≤ T' → ¬ LateMem σ' T' sc'.tbs (tb + addrOf inTaskDtpoffLabel)) := by
  refine ⟨fun hx ↦ ?_, fun h2 ↦ ?_⟩
  · obtain ⟨b, hb, hq⟩ := C.pool_heap (.inl hx)
    exact C.task_off.2.2 b hb hq
  · have := (C.kept.ready.2.2.2.1 h2).1
    rwa [C.kept.tbs.1] at this

theorem home_regs : ∀ r ∈ [] ++ own, OffStack (atEntry mx m) S r.1 r.2 ∧ (∀ i < r.2, ¬ σ'.own (off r.1 i)) ∧ GotApart r.1 r.2 := fun b hb ↦
  have hb : b ∈ own := hb
  ⟨C.kept.own.stack b hb, C.kept.rt.2.1.1 b (C.kept.own.live b hb), C.kept.rt.2.2.2.1 b (C.kept.own.live b hb)⟩

/-- **The cut is a start of the kit.** -/
theorem home : Home rt S σ' T' pool' wp' tb cell sc' own [] own (atEntry mx m) :=
  { rt := C.home_rt
    room := C.room
    align := C.kept.frame.rule
    ready := C.kept.ready
    live := C.kept.own.live
    written := fun _ ↦ Iff.rfl
    rwMap := fun _ hr ↦ absurd hr List.not_mem_nil
    regs := C.home_regs
    apart := fun _ hr ↦ absurd hr List.not_mem_nil
    scr := fun _ hq ↦ (C.scr_mine hq).2
    scrStack := fun _ hq ↦ (C.scr_mine hq).1
    shared := fun _ hq ↦ have h := C.shared_off hq; ⟨h.1, h.2.1, h.2.2.1⟩
    got := fun _ hq ↦ (C.shared_off hq).2.2.2
    wraps := C.home_wraps
    threadRo := fun _ _ hq ↦ C.home_threadRo hq
    start := C.home_start
    task0 := C.kept.inTask
    taskMap := C.task_off.1
    taskOwn := C.task_off.2.1
    taskOff := C.home_taskOff
    taskPool := C.home_taskPool }

/-- **The cut itself is a state of the kit**, RSP `δ` below the body's. -/
theorem start : KeptAt rt S σ' T' pool' wp' tb cell sc' (2936 + δ) own own (atEntry mx m) σ' sc'.lines own m where
  rsp := by
    rw [C.kept.rsp, BitVec.ofNat_add, ← BitVec.sub_sub]
    unfold xf
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  df := C.kept.df
  saved := by
    have h := C.kept.saved
    have e : ∀ n o : Nat, n + o = 2936 → xf mx o = rspOf mx - BitVec.ofNat 64 n := fun n o hno ↦ by
      unfold xf
      rw [show (2936#64 : BitVec 64) = BitVec.ofNat 64 (n + o) by rw [hno], BitVec.ofNat_add, ← BitVec.sub_sub, BitVec.sub_add_cancel]
    intro r hr
    simp only [rbpSlots, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · have := h (.rbx, 2888) (by simp); rwa [e 48 2888 rfl] at this
    · have := h (.r12, 2896) (by simp); rwa [e 40 2896 rfl] at this
    · have := h (.r13, 2904) (by simp); rwa [e 32 2904 rfl] at this
    · have := h (.r14, 2912) (by simp); rwa [e 24 2912 rfl] at this
    · have := h (.r15, 2920) (by simp); rwa [e 16 2920 rfl] at this
    · have := h (.rbp, 2928) (by simp); rwa [e 8 2928 rfl] at this
  ret := rfl
  run := (DispatchRt.of_agree (m := atEntry mx m) (m' := m) C.kept.rt C.kept.ready ⟨rfl, rfl⟩ (fun _ _ h ↦ h) (fun _ _ _ ↦ rfl) rfl (fun _ h ↦ .inl h) fun _ _ ↦ rfl).freed_mono fun _ h ↦ absurd h List.not_mem_nil
  inTask := C.kept.inTask
  hole _ _ h := h
  mem _ _ := rfl
  kept _ _ h := h
  old _ hb _ := .inl hb
  offLines := C.kept.offLines
  own := ⟨C.kept.own.live, C.kept.own.apart, C.kept.own.stack⟩

end Cut

end

#guard_axioms Cut.home
#guard_axioms Cut.start

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
