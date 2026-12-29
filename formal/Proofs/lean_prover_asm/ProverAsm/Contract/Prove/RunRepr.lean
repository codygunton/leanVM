module

public import ProverAsm.Contract.Prove.Execution
public import ProverAsm.Contract.Layout.TraceFrame
public import ProverAsm.Model.End.Repr
import ProverAsm.Heavy

/-!
# `ExecRepr`'s instance: the pinned build's `Execution` and Keccak lanes in memory

`runRepr`: a run of 296 bytes as `cpu::Execution` lies in memory (`RunAt`, `Statement.ExecutionAt`'s offsets), its trace
a `cpu::trace::Trace` (`RunTrace`, `Contract.Layout.TraceAt`), and the lanes of the `KECCAK` steps, 200 bytes each. The
run's heap blocks are its pages, their `Vec`'s buffer, its unconstrained reads' buffer and its trace's blocks, in the
order of `BuildArgs.taken` and `traceBlocks` (`runBlocks`).

`ExecRepr.execAt_move` moves the 296 bytes to any address, so `RunAt` cannot say that they do not wrap around, which
`CellsAt` and `RowsAt` say of their own structs. `RunAt` is those layouts without that clause (`RowsBody`, `TraceBody`).

The proofs use the weaker `runRepr32`, `RunAt32` and `TraceBody32`: the counts' buffer has the alignment `4`, as in
`TraceAt32`. `TraceBody32.traceAt` gets the clause back from the 296 bytes' own `NoWrap`.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout LeanVM.Parameters
open NativeRustcX64.Sym (addr_add)
open ProverAsm.Model.Orch (Execution Blocks)
open ProverAsm.Model.Witness.Tables (Trace)

@[expose] public section

/-! ## Bytes moved to another address -/

/-- `d'` reads at the `n` bytes from `a'` what `d` reads at those from `a`. -/
def Moved (d d' : DataMem) (a a' : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)

section
variable {d d' : DataMem} {a a' : BitVec 64} {n : Nat}

theorem Moved.sub (h : Moved d d' a a' n) {o k : Nat} (hk : o + k ≤ n) : Moved d d' (off a o) (off a' o) k :=
  fun i hi ↦ by rw [addr_add, addr_add]; exact h (o + i) (by omega)

theorem Moved.take (h : Moved d d' a a' n) {k : Nat} (hk : k ≤ n) : Moved d d' a a' k := fun i hi ↦ h i (by omega)

theorem Moved.word (h : Moved d d' a a' n) : wordOf d' a' n = wordOf d a n := by
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [h i (List.mem_range.mp hi)]

theorem Moved.vecAt (h : Moved d d' a a' 24) {p : BitVec 64} {k : Nat} (hv : VecAt d a p k) : VecAt d' a' p k := by
  obtain ⟨cap, h0, h1, h2, h3⟩ := hv
  exact ⟨cap, usizeAt_congr h0 (h.take (by omega)), usizeAt_congr h1 (h.sub (by omega)),
    usizeAt_congr h2 (h.sub (by omega)), h3⟩

theorem Moved.ownedBlock (h : Moved d d' a a' 16) (elem : Nat) : ownedBlock d' a' elem = ownedBlock d a elem := by
  unfold Layout.ownedBlock
  rw [(h.take (k := 8) (by omega)).word, (h.sub (o := 8) (k := 8) (by omega)).word]

end

/-! ## A table's rows -/

section
variable {α : Type} {size : Nat} {rowAt : DataMem → BitVec 64 → α → Prop} {d d' : DataMem} {a a' : BitVec 64}
  {rows : Array α}

/-- `RowsAt` but that the struct's own 32 bytes do not wrap around. -/
def RowsBody (size : Nat) (rowAt : DataMem → BitVec 64 → α → Prop) (d : DataMem) (a : BitVec 64)
    (rows : Array α) : Prop :=
  UsizeAt d (off a 24) rows.size ∧ ∃ cp nc, VecAt d a cp nc ∧ ∀ i (h : i < rows.size), i / 2 ^ 14 < nc ∧
    NoWrap (off cp (24 * (i / 2 ^ 14))) 24 ∧
    ∃ p len, VecAt d (off cp (24 * (i / 2 ^ 14))) p len ∧ i % 2 ^ 14 < len ∧
      NoWrap (off p (size * (i % 2 ^ 14))) size ∧ rowAt d (off p (size * (i % 2 ^ 14))) rows[i]

theorem rowsAt_iff : RowsAt size rowAt d a rows ↔ NoWrap a 32 ∧ RowsBody size rowAt d a rows := Iff.rfl

/-- **A table's rows moved**: its 32 bytes at another address, its blocks as they were. -/
theorem RowsBody.move (hloc : RowLocal size rowAt) (h : RowsBody size rowAt d a rows) (he : Moved d d' a a' 32)
    (hag : ∀ q, InRegions (rowsBlocks d a size) q → d'.get? q = d.get? q) :
    RowsBody size rowAt d' a' rows ∧ rowsBlocks d' a' size = rowsBlocks d a size := by
  obtain ⟨hlen, cp, nc, hv, hrows⟩ := h
  obtain ⟨cap, h0, h1, h2, hrest⟩ := id hv
  have hnc := hrest.1
  have hcp : BitVec.ofNat 64 (wordOf d (off a 8) 8) = cp := by
    rw [wordOf_usizeAt h1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hhdr : ∀ c < nc, Agree d d' (off cp (24 * c)) 24 := fun c hc i hi ↦ by
    rw [addr_add]
    obtain ⟨b, hb, hq⟩ := mem_ownedBlock h0 h1 (elem := 24) (k := 24 * c + i) (by omega) (by omega)
    exact hag _ ⟨b, List.mem_append_left _ hb, hq⟩
  have hblocks : rowsBlocks d' a' size = rowsBlocks d a size := by
    unfold rowsBlocks
    dsimp only
    rw [(he.take (by omega)).ownedBlock 24, (he.sub (o := 8) (k := 8) (by omega)).word,
      (he.sub (o := 16) (k := 8) (by omega)).word]
    congr 1
    refine List.flatMap_congr fun c hc ↦ ?_
    rw [List.mem_range, wordOf_usizeAt h2] at hc
    rw [hcp]
    exact ownedBlock_agree (fun i hi ↦ hhdr c hc i (by omega)) size
  refine ⟨⟨usizeAt_congr hlen (he.sub (by omega)), cp, nc, (he.take (by omega)).vecAt hv, fun i hi ↦ ?_⟩, hblocks⟩
  obtain ⟨hc, hnwc, p, len, hvc, hr, hnwr, hrow⟩ := hrows i hi
  obtain ⟨capc, c0, c1, c2, hrc⟩ := id hvc
  have hlc := hrc.1
  refine ⟨hc, hnwc, p, len, vecAt_agree hvc (hhdr _ hc), hr, hnwr, hloc _ _ _ _ hrow fun j hj ↦ ?_⟩
  rw [addr_add]
  have hk : size * (i % 2 ^ 14) + size ≤ size * capc := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨b, hb, hq⟩ := mem_ownedBlock c0 c1 (elem := size) (k := size * (i % 2 ^ 14) + j) (by omega) (by omega)
  refine hag _ ⟨b, List.mem_append_right _ (List.mem_flatMap.mpr ⟨i / 2 ^ 14, ?_, ?_⟩), hq⟩
  · rw [List.mem_range, wordOf_usizeAt h2]
    exact hc
  · rw [hcp]
    exact hb

end

/-! ## The trace -/

/-- **A run's `cpu::trace::Trace`**: its tables' rows, each bytecode slot's execution count, and `counts`. -/
structure RunTrace where
  rows : Trace
  bytecodeCount : Array Nat
  counts : Nat

section
variable {d d' : DataMem} {a a' : BitVec 64} {t : RunTrace}

/-- `TraceAt` but that its tables' structs do not wrap around. -/
def TraceBody (d : DataMem) (a : BitVec 64) (t : RunTrace) : Prop :=
  RowsBody 24 XrowAt d (off a 0) t.rows.xor ∧ RowsBody 24 XrowAt d (off a 32) t.rows.mul ∧
    RowsBody 16 SrowAt d (off a 64) t.rows.set ∧ RowsBody 24 DrowAt d (off a 96) t.rows.deref ∧
    RowsBody 24 JrowAt d (off a 128) t.rows.jump ∧ RowsBody 176 KrowAt d (off a 160) t.rows.keccak ∧
    (∃ p, VecAt d (off a 192) p t.bytecodeCount.size ∧
      ∀ i (h : i < t.bytecodeCount.size), U32At d (off p (4 * i)) t.bytecodeCount[i]) ∧
    UsizeAt d (off a 216) t.counts

/-- `TraceBody` with a counts' buffer of alignment `4`: `TraceAt32` but that its tables' structs do not wrap around. -/
def TraceBody32 (d : DataMem) (a : BitVec 64) (t : RunTrace) : Prop :=
  RowsBody 24 XrowAt d (off a 0) t.rows.xor ∧ RowsBody 24 XrowAt d (off a 32) t.rows.mul ∧
    RowsBody 16 SrowAt d (off a 64) t.rows.set ∧ RowsBody 24 DrowAt d (off a 96) t.rows.deref ∧
    RowsBody 24 JrowAt d (off a 128) t.rows.jump ∧ RowsBody 176 KrowAt d (off a 160) t.rows.keccak ∧
    (∃ p, Vec32At d (off a 192) p t.bytecodeCount.size ∧
      ∀ i (h : i < t.bytecodeCount.size), U32At d (off p (4 * i)) t.bytecodeCount[i]) ∧
    UsizeAt d (off a 216) t.counts

theorem TraceBody32.traceAt (h : TraceBody32 d a t) (hn : NoWrap a 224) :
    TraceAt32 d a t.rows t.bytecodeCount t.counts := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  rw [off_zero] at h0
  have nw : ∀ o, o + 32 ≤ 224 → NoWrap (off a o) 32 := fun o ho ↦ by
    unfold NoWrap at hn ⊢
    rw [off, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  exact ⟨⟨by unfold NoWrap at hn ⊢; omega, h0⟩, ⟨nw _ (by decide), h1⟩, ⟨nw _ (by decide), h2⟩,
    ⟨nw _ (by decide), h3⟩, ⟨nw _ (by decide), h4⟩, ⟨nw _ (by decide), h5⟩, h6⟩

theorem TraceBody32.of_traceAt (h : TraceAt32 d a t.rows t.bytecodeCount t.counts) : TraceBody32 d a t := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨by rw [off_zero]; exact h0.2, h1.2, h2.2, h3.2, h4.2, h5.2, h6⟩

/-- **`TraceBody` gives `TraceBody32`.** -/
theorem TraceBody.to32 (h : TraceBody d a t) : TraceBody32 d a t := by
  obtain ⟨h0, h1, h2, h3, h4, h5, ⟨p, ⟨cap, c0, c1, c2, c3, c4, c5, c6⟩, hb⟩, hn⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5, ⟨p, ⟨cap, c0, c1, c2, c3, c4, c5, by omega⟩, hb⟩, hn⟩

/-- **`TraceBody` from `TraceBody32`**, where the counts' buffer is that of a `TraceBody`. -/
theorem TraceBody32.strong (h : TraceBody32 d' a' t) (h0 : TraceBody d a t)
    (hw : wordOf d' (off (off a' 192) 8) 8 = wordOf d (off (off a 192) 8) 8) : TraceBody d' a' t := by
  obtain ⟨-, -, -, -, -, -, ⟨p0, ⟨_, -, e1, -, -, -, -, e6⟩, -⟩, -⟩ := h0
  obtain ⟨h0, h1, h2, h3, h4, h5, ⟨p, ⟨cap, c0, c1, c2, c3, c4, c5, -⟩, hb⟩, hn⟩ := h
  rw [wordOf_usizeAt c1, wordOf_usizeAt e1] at hw
  exact ⟨h0, h1, h2, h3, h4, h5, ⟨p, ⟨cap, c0, c1, c2, c3, c4, c5, by omega⟩, hb⟩, hn⟩

/-- **The trace moved**: its 224 bytes at another address, its blocks as they were. -/
theorem TraceBody32.move (h : TraceBody32 d a t) (he : Moved d d' a a' 224)
    (hag : ∀ q, InRegions (traceBlocks d a) q → d'.get? q = d.get? q) :
    TraceBody32 d' a' t ∧ traceBlocks d' a' = traceBlocks d a := by
  obtain ⟨hx, hm, hs, hd, hj, hk, ⟨p, hv, hbc⟩, hn⟩ := h
  have e0 : traceBlocks d a = rowsBlocks d (off a 0) 24 ++ rowsBlocks d (off a 32) 24 ++ rowsBlocks d (off a 64) 16 ++
      rowsBlocks d (off a 96) 24 ++ rowsBlocks d (off a 128) 24 ++ rowsBlocks d (off a 160) 176 ++
      ownedBlock d (off a 192) 4 := by rw [off_zero]; rfl
  have sub : ∀ {bs : List (BitVec 64 × Nat)}, (∀ b ∈ bs, b ∈ traceBlocks d a) →
      ∀ q, InRegions bs q → d'.get? q = d.get? q := fun hs q ⟨b, hbm, hq⟩ ↦ hag q ⟨b, hs b hbm, hq⟩
  have rx := hx.move (d' := d') (a' := off a' 0) xrowLocal (he.sub (by omega))
    (sub fun b hb ↦ by rw [e0]; simp only [List.mem_append, hb, true_or])
  have rm := hm.move (d' := d') (a' := off a' 32) xrowLocal (he.sub (by omega))
    (sub fun b hb ↦ by rw [e0]; simp only [List.mem_append, hb, true_or, or_true])
  have rs := hs.move (d' := d') (a' := off a' 64) srowLocal (he.sub (by omega))
    (sub fun b hb ↦ by rw [e0]; simp only [List.mem_append, hb, true_or, or_true])
  have rd := hd.move (d' := d') (a' := off a' 96) drowLocal (he.sub (by omega))
    (sub fun b hb ↦ by rw [e0]; simp only [List.mem_append, hb, true_or, or_true])
  have rj := hj.move (d' := d') (a' := off a' 128) jrowLocal (he.sub (by omega))
    (sub fun b hb ↦ by rw [e0]; simp only [List.mem_append, hb, true_or, or_true])
  have rk := hk.move (d' := d') (a' := off a' 160) krowLocal (he.sub (by omega))
    (sub fun b hb ↦ by rw [e0]; simp only [List.mem_append, hb, true_or, or_true])
  have hbcb : ownedBlock d' (off a' 192) 4 = ownedBlock d (off a 192) 4 := (he.sub (by omega)).ownedBlock 4
  obtain ⟨cap, h0, h1, h2, hrest⟩ := hv
  have hle := hrest.1
  have h24 := he.sub (o := 192) (k := 24) (by omega)
  refine ⟨⟨rx.1, rm.1, rs.1, rd.1, rj.1, rk.1, ⟨p, ⟨cap, usizeAt_congr h0 (h24.take (by omega)),
      usizeAt_congr h1 (h24.sub (by omega)), usizeAt_congr h2 (h24.sub (by omega)), hrest⟩,
    fun i hi ↦ Agree.wordAt (hbc i hi) fun j hj ↦ ?_⟩, usizeAt_congr hn (he.sub (by omega))⟩, ?_⟩
  · rw [addr_add]
    exact sub (bs := ownedBlock d (off a 192) 4)
      (fun b hb ↦ by rw [e0]; simp only [List.mem_append, hb, or_true]) _
      (mem_ownedBlock h0 h1 (by omega) (by omega))
  · rw [e0]
    unfold traceBlocks
    rw [← rx.2, off_zero, rm.2, rs.2, rd.2, rj.2, rk.2, hbcb]

end

/-! ## The run -/

/-- The run's memory as the build's model reads it: `mem.pages` pages of `2^16` cells, each a word and a count. -/
def imageOf (m : ProverAsm.Model.Execute.Memory) : ProverAsm.Model.Witness.Columns.Memory :=
  ⟨Array.ofFn (n := m.pages) fun p ↦ Array.ofFn (n := 2 ^ 16) fun i ↦
    ⟨(m.cells (2 ^ 16 * p.val + i.val)).word, (m.cells (2 ^ 16 * p.val + i.val)).count⟩, m.len⟩

/-- Where a run's heap is, but for its trace's: its pages, their `Vec`'s buffer and capacity, its unconstrained reads'.
-/
structure RunPtrs where
  pages : Nat → BitVec 64
  pagesBuf : BitVec 64
  pagesCap : Nat
  urBuf : BitVec 64
  urCap : Nat

/-- A run's pages, `np` of them. -/
def RunPtrs.pageBlocks (g : RunPtrs) (np : Nat) : List HeapBlock :=
  (List.range np).map fun p ↦ (g.pages p, 32 * 2 ^ 16)

/-- A run's blocks but for its trace's, in `BuildArgs.taken`'s order. -/
def RunPtrs.blocks (g : RunPtrs) (np : Nat) : List HeapBlock :=
  g.pageBlocks np ++ (if g.pagesCap = 0 then [] else [(g.pagesBuf, 8 * g.pagesCap)]) ++
    (if g.urCap = 0 then [] else [(g.urBuf, 4 * g.urCap)])

variable {Block : Type}

/-- **The `cpu::Execution` at `a`**, 296 bytes, holds `e`, its heap at `g`: the memory at `0` (its pages' `Vec`, then
its
length), the unconstrained reads at `32` (a `Vec<u32>`), the trace at `56`, `cycles` at `280`, `mem_used` at `288`. No
page's pointer is null (a `Box`'s): `Mem::grow` stops where `calloc` fails, and the build reads a null page as an absent
one. -/
structure RunAt (d : DataMem) (a : BitVec 64) (e : Execution (EntryTypes RunTrace Block)) (g : RunPtrs) : Prop where
  pagesCap : UsizeAt d a g.pagesCap
  pagesBuf : UsizeAt d (off a 8) g.pagesBuf.toNat
  np : UsizeAt d (off a 16) e.mem.pages
  npLe : e.mem.pages ≤ g.pagesCap
  cap63 : g.pagesCap < 2 ^ 63
  bufOk : g.pagesBuf ≠ 0 ∧ g.pagesBuf.toNat % 8 = 0 ∧ NoWrap g.pagesBuf (8 * e.mem.pages)
  memLen : UsizeAt d (off a 24) e.mem.len
  page : ∀ p < e.mem.pages, UsizeAt d (off g.pagesBuf (8 * p)) (g.pages p).toNat ∧ g.pages p ≠ 0 ∧
    NoWrap (g.pages p) (32 * 2 ^ 16) ∧ ∀ i < 2 ^ 16, CellAt d (off (g.pages p) (32 * i))
      ⟨(e.mem.cells (2 ^ 16 * p + i)).word, (e.mem.cells (2 ^ 16 * p + i)).count⟩
  urCap : UsizeAt d (off a 32) g.urCap
  urBuf : UsizeAt d (off a 40) g.urBuf.toNat
  urLen : UsizeAt d (off a 48) e.unconstrainedReads.length
  urLe : e.unconstrainedReads.length ≤ g.urCap
  reads : ∀ i (h : i < e.unconstrainedReads.length), U32At d (off g.urBuf (4 * i)) e.unconstrainedReads[i]
  trace : TraceBody d (off a 56) e.trace
  cycles : UsizeAt d (off a 280) e.cycles
  memUsed : UsizeAt d (off a 288) e.memUsed

/-- `RunAt` with the trace as `TraceBody32`. -/
structure RunAt32 (d : DataMem) (a : BitVec 64) (e : Execution (EntryTypes RunTrace Block)) (g : RunPtrs) : Prop where
  pagesCap : UsizeAt d a g.pagesCap
  pagesBuf : UsizeAt d (off a 8) g.pagesBuf.toNat
  np : UsizeAt d (off a 16) e.mem.pages
  npLe : e.mem.pages ≤ g.pagesCap
  cap63 : g.pagesCap < 2 ^ 63
  bufOk : g.pagesBuf ≠ 0 ∧ g.pagesBuf.toNat % 8 = 0 ∧ NoWrap g.pagesBuf (8 * e.mem.pages)
  memLen : UsizeAt d (off a 24) e.mem.len
  page : ∀ p < e.mem.pages, UsizeAt d (off g.pagesBuf (8 * p)) (g.pages p).toNat ∧ g.pages p ≠ 0 ∧
    NoWrap (g.pages p) (32 * 2 ^ 16) ∧ ∀ i < 2 ^ 16, CellAt d (off (g.pages p) (32 * i))
      ⟨(e.mem.cells (2 ^ 16 * p + i)).word, (e.mem.cells (2 ^ 16 * p + i)).count⟩
  urCap : UsizeAt d (off a 32) g.urCap
  urBuf : UsizeAt d (off a 40) g.urBuf.toNat
  urLen : UsizeAt d (off a 48) e.unconstrainedReads.length
  urLe : e.unconstrainedReads.length ≤ g.urCap
  reads : ∀ i (h : i < e.unconstrainedReads.length), U32At d (off g.urBuf (4 * i)) e.unconstrainedReads[i]
  trace : TraceBody32 d (off a 56) e.trace
  cycles : UsizeAt d (off a 280) e.cycles
  memUsed : UsizeAt d (off a 288) e.memUsed

/-- **`RunAt` gives `RunAt32`.** -/
theorem RunAt.to32 {d : DataMem} {a : BitVec 64} {e : Execution (EntryTypes RunTrace Block)} {g : RunPtrs}
    (h : RunAt d a e g) : RunAt32 d a e g :=
  { h with trace := h.trace.to32 }

/-- **The heap blocks of the run at `a`**: `BuildArgs.taken`'s but for the steps' buffer, then `traceBlocks`. -/
def runBlocks (d : DataMem) (a : BitVec 64) (e : Execution (EntryTypes RunTrace Block))
    (g : RunPtrs) : List HeapBlock :=
  g.blocks e.mem.pages ++ traceBlocks d (off a 56)

theorem RunAt32.move {d d' : DataMem} {a a' : BitVec 64} {e : Execution (EntryTypes RunTrace Block)} {g : RunPtrs}
    (h : RunAt32 d a e g) (he : Moved d d' a a' 296)
    (hb : ∀ b ∈ runBlocks d a e g, ∀ i < b.2, d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i)) :
    RunAt32 d' a' e g ∧ runBlocks d' a' e g = runBlocks d a e g := by
  have hpg : ∀ p < e.mem.pages, (g.pages p, 32 * 2 ^ 16) ∈ runBlocks d a e g := fun p hp ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩)))
  have hbuf : g.pagesCap ≠ 0 → (g.pagesBuf, 8 * g.pagesCap) ∈ runBlocks d a e g := fun h0 ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp [h0])))
  have hur : g.urCap ≠ 0 → (g.urBuf, 4 * g.urCap) ∈ runBlocks d a e g := fun h0 ↦
    List.mem_append_left _ (List.mem_append_right _ (by simp [h0]))
  have ht := h.trace.move (d' := d') (a' := off a' 56) (he.sub (by omega)) fun q ⟨b, hbm, hq⟩ ↦ by
    have := hb b (List.mem_append_right _ hbm) _ hq
    rwa [ProverAsm.Model.End.Repr.addr_of_lt] at this
  have hle := h.npLe
  have hul := h.urLe
  refine ⟨{ pagesCap := usizeAt_congr h.pagesCap (he.take (by omega))
            pagesBuf := usizeAt_congr h.pagesBuf (he.sub (by omega))
            np := usizeAt_congr h.np (he.sub (by omega))
            npLe := h.npLe
            cap63 := h.cap63
            bufOk := h.bufOk
            memLen := usizeAt_congr h.memLen (he.sub (by omega))
            page := fun p hp ↦ ?_
            urCap := usizeAt_congr h.urCap (he.sub (by omega))
            urBuf := usizeAt_congr h.urBuf (he.sub (by omega))
            urLen := usizeAt_congr h.urLen (he.sub (by omega))
            urLe := h.urLe
            reads := fun i hi ↦ Agree.wordAt (h.reads i hi) fun j hj ↦ ?_
            trace := ht.1
            cycles := usizeAt_congr h.cycles (he.sub (by omega))
            memUsed := usizeAt_congr h.memUsed (he.sub (by omega)) }, ?_⟩
  · obtain ⟨h1, h0, h2, h3⟩ := h.page p hp
    refine ⟨usizeAt_congr h1 fun i hi ↦ ?_, h0, h2, fun i hi ↦ ?_⟩
    · rw [addr_add]
      exact hb _ (hbuf (by omega)) _ (by show _ < 8 * g.pagesCap; omega)
    · have hc : Agree d d' (off (g.pages p) (32 * i)) 32 := fun j hj ↦ by
        rw [addr_add]
        exact hb _ (hpg p hp) _ (by show _ < 32 * 2 ^ 16; omega)
      obtain ⟨c1, c2⟩ := h3 i hi
      refine ⟨bytesAt_congr c1 fun j hj ↦ hc j ?_, Agree.wordAt c2 (hc.sub (by omega))⟩
      rw [show ∀ x : E, x.toBytes.length = 24 from fun x ↦ by
        simp [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]] at hj
      omega
  · rw [addr_add]
    exact hb _ (hur (by omega)) _ (by show _ < 4 * g.urCap; omega)
  · unfold runBlocks
    rw [ht.2]

theorem RunAt.move {d d' : DataMem} {a a' : BitVec 64} {e : Execution (EntryTypes RunTrace Block)} {g : RunPtrs}
    (h : RunAt d a e g) (he : Moved d d' a a' 296)
    (hb : ∀ b ∈ runBlocks d a e g, ∀ i < b.2, d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i)) :
    RunAt d' a' e g ∧ runBlocks d' a' e g = runBlocks d a e g := by
  obtain ⟨h', hbl⟩ := h.to32.move he hb
  have hw := (((he.sub (o := 56) (k := 224) (by decide)).sub (o := 192) (k := 24) (by decide)).sub (o := 8) (k := 8)
    (by decide)).word
  exact ⟨{ h' with trace := h'.trace.strong h.trace hw }, hbl⟩

/-! ## The instance -/

/-- **The `n` lanes at `p`** are `ks`: `200` bytes a step, 25 words; `p` the buffer of a `Vec` of them, not null, 8-byte
aligned. -/
def LanesAt (d : DataMem) (p : BitVec 64) (n : Nat) (ks : Blocks) : Prop :=
  n = ks.lanes.length ∧ p ≠ 0 ∧ p.toNat % 8 = 0 ∧ ∀ x (h : x < ks.lanes.length), ∀ l (hl : l < 25),
    WordAt d (off p (200 * x + 8 * l)) 8 (ks.lanes[x][l]).toNat

/-- **`ExecRepr`'s instance: the pinned build's `Execution` and lanes** (`RunAt`, `LanesAt`). The run's blocks are
`runBlocks`, at distinct addresses. -/
def runRepr (Block : Type) : ExecRepr RunTrace Block where
  execAt d a e bl := ∃ g, RunAt d a e g ∧ bl = runBlocks d a e g ∧ bl.Pairwise fun b b' ↦ b.1 ≠ b'.1
  execAt_move := by
    rintro d d' a a' e bl ⟨g, h, rfl, hk⟩ he hb
    obtain ⟨h', e'⟩ := h.move he hb
    exact ⟨g, h', e'.symm, hk⟩
  lanesAt := LanesAt
  lanesAt_frame := by
    rintro d d' p n ks ⟨rfl, h0, h8, h⟩ he
    refine ⟨rfl, h0, h8, fun x hx l hl ↦ Agree.wordAt (h x hx l hl) fun i hi ↦ ?_⟩
    rw [addr_add]
    exact he _ (by omega)
  lanesAt_ptr h := ⟨h.2.1, h.2.2.1⟩

/-- `runRepr` with the run as `RunAt32`. -/
def runRepr32 (Block : Type) : ExecRepr RunTrace Block where
  execAt d a e bl := ∃ g, RunAt32 d a e g ∧ bl = runBlocks d a e g ∧ bl.Pairwise fun b b' ↦ b.1 ≠ b'.1
  execAt_move := by
    rintro d d' a a' e bl ⟨g, h, rfl, hk⟩ he hb
    obtain ⟨h', e'⟩ := h.move he hb
    exact ⟨g, h', e'.symm, hk⟩
  lanesAt := LanesAt
  lanesAt_frame := by
    rintro d d' p n ks ⟨rfl, h0, h8, h⟩ he
    refine ⟨rfl, h0, h8, fun x hx l hl ↦ Agree.wordAt (h x hx l hl) fun i hi ↦ ?_⟩
    rw [addr_add]
    exact he _ (by omega)
  lanesAt_ptr h := ⟨h.2.1, h.2.2.1⟩

/-- **A run in memory as `runRepr` says it is one as `runRepr32` says it.** -/
theorem execAt_to32 {Block : Type} {d : DataMem} {a : BitVec 64} {e : Execution (EntryTypes RunTrace Block)}
    {bl : List HeapBlock} (h : (runRepr Block).execAt d a e bl) : (runRepr32 Block).execAt d a e bl := by
  obtain ⟨g, h, hbl⟩ := h
  exact ⟨g, h.to32, hbl⟩

end

#guard_axioms RunAt32.move
#guard_axioms RunAt.move
#guard_axioms runRepr
#guard_axioms runRepr32

end ProverAsm.Contract.Prove
