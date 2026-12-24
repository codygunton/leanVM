module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Cell

/-!
# `walk::<Mem>`'s inlined `Machine::put`: the store (x86-64)

`Machine::put` (`execute.rs:688`), inlined, looks the cell `a` up (`E3.cellEx`: the page table's
entry, region `5`, read-only; the cell's 32 bytes, region `6`) and, unless it is written with
another word, stores the word's three lanes and the state `2`, its count untouched.

- `Step.of_mem`: writes in the fixed regions and the `Mem`'s blocks, the blocks unchanged, are a
  step to the state with the new `Mem`.
- `Held.setCell`: memory changed only in cell `a`'s bytes, which hold `y`, holds `setCell a y`.
- `On.store_leaf`: a walk's leaf that did the store holds the loop at the `Mem` with the cell
  stored.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun (CellAt cellAddr pageCells cellBytes)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Execute (Cell CellState)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E)

@[expose] public section

variable [Host] {c : Ctx} {s : LS} {L : Nat}

/-- **A store to the `Mem`'s blocks is a step**: memory changed only in the loop's regions, the
`Mem`'s blocks unchanged. -/
theorem Step.of_mem {m m' : MachineData} (h : On c s L m) (hk : Kept m.dmem m'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside m.dmem m'.dmem W)
    (hW : ∀ p, W p → InRegions (s.regions c) p) {x : ProverAsm.Model.Execute.Mem GPow}
    (hb : s.hm.blocks x = s.hm.blocks s.mem) : Step c s { s with mem := x } [] m m' := by
  have hbl : ({ s with mem := x } : LS).blocks = s.blocks := by
    rw [LS.blocks_eq, LS.blocks_eq]; exact congrArg (· ++ _) hb
  have hr := Step.refl h
  have ht : Hints.tableNew s.tb s.tb = [] := by cases s.tb <;> rfl
  refine ⟨(h.frame_of_same hk fun p hp ↦ hs p fun hw ↦ hp (hW p hw)).mono
    (fun p hp ↦ .inl hp) fun p hp ↦ hp, ?_, fun b hb' ↦ .inl ?_, hr.table, hr.g, hr.mask⟩
  · rw [hbl]; exact hr.live
  · rw [hbl] at hb'; simpa only [ht, List.append_nil] using hb'

/-- **A cell stored, in the `Mem`'s `MemFullAt`**: memory changed only in cell `a`'s 32 bytes,
which hold `y`. -/
theorem Held.setCell {d d' : DataMem} (H : Held c s d) {a : Nat} (ha : a < pageCells * s.mem.pages)
    (hag : ∀ p, ¬ InRange (cellAddr s.hm.pg a) 32 p → d'.get? p = d.get? p)
    {y : Cell} (hy : CellAt d' (cellAddr s.hm.pg a) y) (hyl : y.state = .linked → a < s.mem.used) :
    MemFullAt d' c.ma s.hm (s.mem.setCell a y) := by
  have hD := H.memHeld.disj
  have e : c.ma + 696#64 + 8#64 = c.ma + 704#64 := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine H.mem.setCell hD (fun hm0 ↦ ?_) (fun hm0 q hq ↦ ?_) ha hag hy hyl
  · have hmask := H.mem.mem.links.hdr.mask
    rw [e, hm0] at hmask
    obtain ⟨hnw, hbt, -⟩ := H.empty.1 s.hm.ctrl H.mem.mem.links.hdr.ptr hmask
    exact ⟨hnw, hbt⟩
  · have hmask := H.mem.mem.links.hdr.mask
    rw [e, hm0] at hmask
    obtain ⟨-, -, -, -, hapE⟩ := H.empty.1 s.hm.ctrl H.mem.mem.links.hdr.ptr hmask
    apply hapE
    rcases List.mem_cons.mp hq with rfl | hq
    · exact List.mem_append_left _ (by simp [Ctx.fixedRegs])
    · exact List.mem_append_right _ (LS.mem_blocks.1
        ((s.hm.blocks_perm s.mem).mem_iff.mpr (List.mem_append_left _ hq)))

/-- **The store's leaf**: from the loop at `s` at `m`, the cell `a` below `used`, a leaf of a walk
from `E3.cellEx`'s environment whose RSP is `R` and which wrote only the cell's lanes and its
state byte: the lanes from the frame slots `q0`, `q8`, `q16`, which hold `v`'s, and the state `2`,
its count untouched. The loop holds the `Mem` with cell `a` `v`, written; the locals and the whole
frame kept; a step. -/
theorem On.store_leaf {m m' : MachineData} (h : On c s L m) {a : Nat} (ha : a < s.mem.used)
    {ret : BitVec 64} {S : SState} (hm : Match (c.env m (E3.cellEx s.hm a) [5] ret) S m')
    (hrsp : S.reg .rsp = some (.ptr 0 8)) (hww : writesWithin S [(6, 0, 24), (6, 28, 29)] = true)
    {q0 q8 q16 : Nat}
    (h0 : ∀ i < 8, findWrite 6 (0 + i) S.mem = some (.load 0 (q0 + 8) 8, i))
    (h8 : ∀ i < 8, findWrite 6 (8 + i) S.mem = some (.load 0 (q8 + 8) 8, i))
    (h16 : ∀ i < 8, findWrite 6 (16 + i) S.mem = some (.load 0 (q16 + 8) 8, i))
    (hcnt : ∀ i < 4, findWrite 6 (24 + i) S.mem = none)
    (hst : findWrite 6 28 S.mem = some (.lit 2, 0)) {v : E}
    (hv0 : WordAt m.dmem (c.slot q0) 8 v.c0.lane.toNat)
    (hv8 : WordAt m.dmem (c.slot q8) 8 v.c1.lane.toNat)
    (hv16 : WordAt m.dmem (c.slot q16) 8 v.c2.lane.toNat) :
    On c { s with mem := s.mem.setCell a { s.mem.cells a with word := v, state := .written } } L m' ∧
      Step c s { s with mem := s.mem.setCell a { s.mem.cells a with word := v, state := .written } }
        [] m m' ∧ KeepsLocals c true m m' ∧
      ∀ p, InRange (c.R - 8#64) frameBytes p → m'.dmem.get? p = m.dmem.get? p := by
  have H := h.held
  have hpg : a < pageCells * s.mem.pages := Nat.lt_of_lt_of_le ha H.mem.mem.usedLe
  set env := c.env m (E3.cellEx s.hm a) [5] ret with henv
  have hwf : env.WFRo := E3.On.cell_wf h hpg ret
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb6 : env.regions[6]? = some (cellAddr s.hm.pg a, 32) := rfl
  obtain ⟨hok, -, -⟩ := E3.On.cellEx_ok h hpg
  have hnwC : NoWrap (cellAddr s.hm.pg a) 32 :=
    (hok (cellAddr s.hm.pg a, 32) (by
      unfold E3.cellEx; exact List.mem_cons_of_mem _ List.mem_cons_self)).1.2
  have hk : Kept m.dmem m'.dmem := hm.kept_ro hwf
  have hs := hm.sameOutside_within hwf hww
  -- The bytes written are the cell's.
  have hWc : ∀ p, (∃ q ∈ [(6, 0, 24), (6, 28, 29)], ∃ b sz, env.regions[q.1]? = some (b, sz) ∧
      b.toNat + q.2.1 ≤ p.toNat ∧ p.toNat < b.toNat + q.2.2) →
      InRange (cellAddr s.hm.pg a) 32 p := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    have hq6 : q.1 = 6 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                             rcases hq with rfl | rfl <;> rfl
    have hq2 : q.2.2 ≤ 32 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                                rcases hq with rfl | rfl <;> decide
    rw [hq6, hb6] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
    have hnwC' := hnwC
    unfold NoWrap at hnwC'
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnwC']
    omega
  have hag : ∀ p, ¬ InRange (cellAddr s.hm.pg a) 32 p → m'.dmem.get? p = m.dmem.get? p :=
    fun p hp ↦ hs p fun hw ↦ hp (hWc p hw)
  -- The cell holds the word, written.
  have hlane : ∀ {q w : Nat}, WordAt m.dmem (c.slot q) 8 w →
      WordAt env.mem0 (env.base 0 + BitVec.ofNat 64 (q + 8)) 8 w := by
    intro q w hw
    rw [Env.base_eq hb0, slot_eq c q]
    exact hw
  have hcell : CellAt m'.dmem (cellAddr s.hm.pg a)
      { s.mem.cells a with word := v, state := .written } :=
    Match.storeCell hm hb6 h0 h8 h16 hcnt hst (H.mem.mem.pages.cell a hpg) (hlane hv0)
      (hlane hv8) (hlane hv16)
  have hM := H.setCell hpg hag hcell fun h' ↦ by simp at h'
  -- The cell's bytes are its page's, a block of the `Mem`.
  have hpgB := E3.page_block (s := s) hpg
  have hnwP : NoWrap (s.hm.pg (a / pageCells)) pageBytes := (H.live _ hpgB).2.2
  have inPage : ∀ p, InRange (cellAddr s.hm.pg a) 32 p →
      InRange (s.hm.pg (a / pageCells)) pageBytes p := fun p hp ↦ cell_in_page hnwP hp
  have hpgM : (s.hm.pg (a / pageCells), pageBytes) ∈ s.hm.blocks s.mem :=
    mem_blocks_page (by rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hpg)
  have hW : ∀ p, InRange (cellAddr s.hm.pg a) 32 p →
      InRegions ((c.ma, memBytes) :: s.hm.blocks s.mem) p := fun p hp ↦
    ⟨_, List.mem_cons_of_mem _ hpgM, inPage p hp⟩
  have hnwF := h.frame_noWrap
  have hfr : c.frameReg ∈ s.regions c := List.mem_append_left _ List.mem_cons_self
  have hrsp' : rspOf m' = c.R := by
    show m'.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    exact (eval_ptr hb0 8).trans (BitVec.sub_add_cancel _ _)
  have hprog : ∀ p, InRange (c.ma + 728#64) 8 p → m'.dmem.get? p = m.dmem.get? p := by
    intro p hp
    refine hag p fun hc ↦ ?_
    have hnwM : NoWrap c.ma memBytes := h.fixed_noWrap (r := (c.ma, memBytes)) (by simp [Ctx.fixedRegs])
    have hpM : InRange c.ma memBytes p :=
      ProverX64V3Clmul.Hints.inRange_sub (o := 728) (N := 8) (M := memBytes) (by decide) hp
    have hap : Apart c.ma memBytes (s.hm.pg (a / pageCells)) pageBytes :=
      (List.pairwise_cons.mp H.memHeld.disj.2).1 _ hpgM
    exact not_inRange_of_apart' hnwM hnwP hap hpM (inPage p hc)
  have hblocks : s.hm.blocks (s.mem.setCell a { s.mem.cells a with word := v, state := .written }) =
      s.hm.blocks s.mem := rfl
  refine ⟨h.of_mem hrsp' (hm.df.trans h.df) hk hs (fun p hp ↦ .inr (hW p (hWc p hp))) hM hblocks
      hprog,
    Step.of_mem h hk hs (fun p hp ↦ ?_) hblocks, fun p hp ↦ hag p fun hc ↦ ?_,
    fun p hp ↦ hag p fun hc ↦ H.frame_not_block hp ⟨_, LS.mem_blocks.1 hpgM, inPage p hc⟩⟩
  · obtain ⟨r, hr, hpr⟩ := hW p (hWc p hp)
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨_, List.mem_append_left _ (by simp [Ctx.fixedRegs]), hpr⟩
    · exact ⟨r, List.mem_append_right _ (LS.mem_blocks.1 hr), hpr⟩
  · exact H.frame_not_block (local_inFrame hnwF hp)
      ⟨_, LS.mem_blocks.1 hpgM, inPage p hc⟩

end

end ProverX64V3Clmul.Execute.WalkMem
