module

public import ProverAsm.Contract.Prove.ExecArgs
public import ProverAsm.Contract.Prove.Execution
public import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# How a run and the Keccak lanes sit in memory (`ExecRepr`)

The instance `execRepr` of `ExecRepr` that `execute_with`'s contract names, on the trace type
`TraceR`, the trace as `build` reads it (the six tables' rows, `bytecode_count`, `counts`), so that
`traceData` is the identity:

* `ExecAtN d a e bl`: the 296 bytes of `cpu::Execution` at `a` hold `e` as `build` reads it, some
  `BuildArgs` `ba` (`ExecAtUr`: the memory image, the unconstrained reads, the trace, `cycles`,
  `mem_used`), every cell's access count and every bytecode count below `counts`, and the run's
  heap blocks (`execBlocks`) among `bl`, each once. The run's maker (`execute_once`'s proof) proves them.
  `ExecAtUr` asks that the 296 bytes do not wrap around, and a move (`ExecRepr.execAt_move`) does not say it of
  the place moved to. So `ExecAtR` is `ExecAtN` of a run at some place, whose bytes and blocks are those at `a`:
  every move keeps it, and `ExecAtR.at'` gives `ExecAtN` at each place that does not wrap.
* `lanesAtR d p n ks`: the `n` lanes `[u64; 25]` at `p` are `ks`'s, lane `i` of element `j` the
  word at `200 j + 8 i`.

`ExecAtN.agree` is the frame law: the 296 bytes moved to a range that does not wrap and the run's blocks kept
keep the run. `rowCountsOf_rowCountsR`: callees whose `Trace::row_counts` is
`rowCountsR` meet lane A's `RowCountsOf` (`OrchA/SerialRows.lean`) for `traceData = id`.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Contract.Layout
open ProverAsm.Model.Orch ProverAsm.Model.End
open ProverAsm.Bus.X64 (bytes_of_usizeAt usizeAt_of_bytes wordAt_of_usizeAt)

@[expose] public section

/-- **The trace as `build` reads it**: the six tables' rows, `bytecode_count`, `counts`. -/
abbrev TraceR : Type := ProverAsm.Model.Witness.Tables.Trace × Array Nat × Nat

/-- `Trace::row_counts` of a trace `build` reads: the six tables' sizes, in the ensemble's order. -/
def rowCountsR (tr : TraceR) : List Nat :=
  [tr.1.xor.size, tr.1.mul.size, tr.1.set.size, tr.1.deref.size, tr.1.jump.size, tr.1.keccak.size]

/-! ## Memory that agrees on a range -/

/-- The `n` bytes at `a'` in `d'` are those at `a` in `d`. -/
def Agree (d d' : DataMem) (a a' : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)

theorem Agree.off {d d' : DataMem} {a a' : BitVec 64} {n : Nat} (h : Agree d d' a a' n) {k m : Nat}
    (hk : k + m ≤ n) : Agree d d' (off a k) (off a' k) m := fun i hi ↦ by
  show d'.get? (a' + BitVec.ofNat 64 k + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 k + BitVec.ofNat 64 i)
  rw [NativeRustcX64.Sym.addr_add, NativeRustcX64.Sym.addr_add]
  exact h _ (by omega)

theorem Agree.mono {d d' : DataMem} {a a' : BitVec 64} {n : Nat} (h : Agree d d' a a' n) {m : Nat}
    (hm : m ≤ n) : Agree d d' a a' m := fun i hi ↦ h i (by omega)

/-- A range of a block whose bytes memory keeps. -/
theorem agree_blk {d d' : DataMem} {L : List (BitVec 64 × Nat)}
    (hb : ∀ b ∈ L, ∀ i < b.2, d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i))
    {p : BitVec 64} {n : Nat} (hm : (p, n) ∈ L) {k m : Nat} (hk : k + m ≤ n) :
    Agree d d' (off p k) (off p k) m := fun i hi ↦ by
  show d'.get? (p + BitVec.ofNat 64 k + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 k + BitVec.ofNat 64 i)
  rw [NativeRustcX64.Sym.addr_add]
  exact hb _ hm _ (by omega)

theorem wordOf_agree {d d' : DataMem} {a a' : BitVec 64} {n : Nat} (h : Agree d d' a a' n) :
    wordOf d' a' n = wordOf d a n := by
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [h i (List.mem_range.mp hi)]

theorem WordAt.agree {d d' : DataMem} {a a' : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (he : Agree d d' a a' n) : WordAt d' a' n v :=
  ⟨fun i hi ↦ by rw [he i hi]; exact h.1 i hi, by rw [wordOf_agree he]; exact h.2⟩

theorem bytes_agree {d d' : DataMem} {a a' : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    {n : Nat} (he : Agree d d' a a' n) (hn : bs.length ≤ n) : BytesAt d' a' bs :=
  fun i hi ↦ (he i (by omega)).trans (h i hi)

theorem usize_agree {d d' : DataMem} {a a' : BitVec 64} {n : Nat} (h : UsizeAt d a n)
    (he : Agree d d' a a' 8) : UsizeAt d' a' n := by
  have hb := bytes_of_usizeAt h
  have hl : n = (BitVec.ofNat 64 n).toNat := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1]
  rw [hl]
  exact usizeAt_of_bytes fun i hi ↦ (he i hi).trans (hb i hi)

/-- A `usize` is its word. -/
theorem usize_wordOf {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) :
    wordOf d a 8 = n :=
  (wordAt_of_usizeAt h).2

theorem vec_agree {d d' : DataMem} {a a' p : BitVec 64} {n : Nat} (h : VecAt d a p n)
    (he : Agree d d' a a' 24) : VecAt d' a' p n := by
  obtain ⟨cap, h0, h1, h2, rest⟩ := h
  exact ⟨cap, usize_agree h0 (he.mono (by omega)), usize_agree h1 (he.off (by omega)),
    usize_agree h2 (he.off (by omega)), rest⟩

theorem nw_off {a : BitVec 64} {n k m : Nat} (h : NoWrap a n) (hk : k + m ≤ n)
    (hm : 0 < m := by omega) : NoWrap (off a k) m := by
  unfold NoWrap at h ⊢
  show (a + BitVec.ofNat 64 k).toNat + m ≤ 2 ^ 64
  rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
  omega

/-- A `u32` at offset `k` of a range that agrees. -/
theorem u32_agree {d d' : DataMem} {a a' : BitVec 64} {N k v : Nat} (h : U32At d (off a k) v)
    (he : Agree d d' a a' N) (hk : k + 4 ≤ N) : U32At d' (off a' k) v :=
  WordAt.agree h (he.off hk)

theorem u32_agree0 {d d' : DataMem} {a a' : BitVec 64} {N v : Nat} (h : U32At d a v)
    (he : Agree d d' a a' N) (hk : 4 ≤ N) : U32At d' a' v :=
  WordAt.agree h (he.mono hk)

/-! ## The rows -/

theorem xrow_agree {d d' : DataMem} {a a' : BitVec 64} {r : ProverAsm.Model.Witness.Tables.Xrow}
    (h : XrowAt d a r) (he : Agree d d' a a' 24) : XrowAt d' a' r :=
  ⟨u32_agree0 h.1 he (by omega), u32_agree h.2.1 he (by omega), u32_agree h.2.2.1 he (by omega),
    u32_agree h.2.2.2.1 he (by omega), u32_agree h.2.2.2.2.1 he (by omega),
    u32_agree h.2.2.2.2.2 he (by omega)⟩

theorem srow_agree {d d' : DataMem} {a a' : BitVec 64} {r : ProverAsm.Model.Witness.Tables.Srow}
    (h : SrowAt d a r) (he : Agree d d' a a' 16) : SrowAt d' a' r :=
  ⟨u32_agree0 h.1 he (by omega), u32_agree h.2.1 he (by omega), u32_agree h.2.2.1 he (by omega),
    u32_agree h.2.2.2 he (by omega)⟩

theorem drow_agree {d d' : DataMem} {a a' : BitVec 64} {r : ProverAsm.Model.Witness.Tables.Drow}
    (h : DrowAt d a r) (he : Agree d d' a a' 24) : DrowAt d' a' r :=
  ⟨u32_agree0 h.1 he (by omega), u32_agree h.2.1 he (by omega), u32_agree h.2.2.1 he (by omega),
    u32_agree h.2.2.2.1 he (by omega), u32_agree h.2.2.2.2.1 he (by omega),
    u32_agree h.2.2.2.2.2 he (by omega)⟩

theorem jrow_agree {d d' : DataMem} {a a' : BitVec 64} {r : ProverAsm.Model.Witness.Tables.Jrow}
    (h : JrowAt d a r) (he : Agree d d' a a' 24) : JrowAt d' a' r :=
  ⟨u32_agree0 h.1 he (by omega), u32_agree h.2.1 he (by omega), u32_agree h.2.2.1 he (by omega),
    u32_agree h.2.2.2.1 he (by omega), u32_agree h.2.2.2.2.1 he (by omega),
    u32_agree h.2.2.2.2.2 he (by omega)⟩

theorem krow_agree {d d' : DataMem} {a a' : BitVec 64} {r : ProverAsm.Model.Witness.Tables.Krow}
    (h : KrowAt d a r) (he : Agree d d' a a' 176) : KrowAt d' a' r := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h0, fun j hj ↦ WordAt.agree (h1 j hj) (he.off (by omega)), h2,
    fun j hj ↦ u32_agree (h3 j hj) he (by omega), WordAt.agree h4 (he.off (by omega)),
    u32_agree h5 he (by omega), u32_agree h6 he (by omega), u32_agree h7 he (by omega)⟩

/-- `flatMap` of functions that agree on the list. -/
theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h x List.mem_cons_self,
      ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)]

/-- A `Vec` owns its buffer: `ownedBlock` of a `VecAt`. -/
theorem ownedBlock_of_vec {d : DataMem} {a p : BitVec 64} {n : Nat} (h : VecAt d a p n) (elem : Nat) :
    ∃ cap, n ≤ cap ∧ ownedBlock d a elem = if cap = 0 then [] else [(p, elem * cap)] := by
  obtain ⟨cap, h0, h1, -, hle, -⟩ := h
  refine ⟨cap, hle, ?_⟩
  simp only [ownedBlock]
  rw [usize_wordOf h0, usize_wordOf h1, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `ownedBlock` reads the `Vec`'s first 16 bytes. -/
theorem ownedBlock_agree {d d' : DataMem} {a a' : BitVec 64} (he : Agree d d' a a' 16) (elem : Nat) :
    ownedBlock d' a' elem = ownedBlock d a elem := by
  simp only [ownedBlock]
  rw [wordOf_agree (he.mono (by omega)), wordOf_agree (he.off (k := 8) (m := 8) (by omega))]

/-- **Rows moved**: the 32 bytes of the `Rows` moved to a range that does not wrap, and its
blocks kept. -/
theorem RowsAt.agree {α : Type} {size : Nat} {rowAt : DataMem → BitVec 64 → α → Prop}
    (hrow : ∀ (d d' : DataMem) (x x' : BitVec 64) (r : α), rowAt d x r → Agree d d' x x' size →
      rowAt d' x' r)
    {d d' : DataMem} {a a' : BitVec 64} {rows : Array α} (h : RowsAt size rowAt d a rows)
    (hnw : NoWrap a' 32) (he : Agree d d' a a' 32)
    (hb : ∀ b ∈ rowsBlocks d a size, ∀ i < b.2,
      d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i)) :
    RowsAt size rowAt d' a' rows ∧ rowsBlocks d' a' size = rowsBlocks d a size := by
  obtain ⟨-, hlen, cp, nc, hvec, hrows⟩ := h
  obtain ⟨cap, hle, hown⟩ := ownedBlock_of_vec hvec 24
  have hnc : wordOf d (off a 16) 8 = nc := usize_wordOf hvec.choose_spec.2.2.1
  have hcp : BitVec.ofNat 64 (wordOf d (off a 8) 8) = cp := by
    rw [usize_wordOf hvec.choose_spec.2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hrb : rowsBlocks d a size = ownedBlock d a 24 ++
      (List.range nc).flatMap fun j ↦ ownedBlock d (off cp (24 * j)) size := by
    simp only [rowsBlocks]
    rw [hnc, hcp]
  -- a chunk's header, in the chunks' buffer
  have hhdr : ∀ j < nc, Agree d d' (off cp (24 * j)) (off cp (24 * j)) 24 := fun j hj ↦ by
    have hc0 : cap ≠ 0 := by omega
    refine agree_blk hb (p := cp) (n := 24 * cap) ?_ (by omega)
    rw [hrb, hown]; simp only [hc0, ↓reduceIte]
    exact List.mem_append_left _ (List.mem_singleton_self _)
  refine ⟨⟨hnw, usize_agree hlen (he.off (by omega)), cp, nc, vec_agree hvec (he.mono (by omega)),
    fun i hi ↦ ?_⟩, ?_⟩
  · obtain ⟨hj, hnwc, p, len, hcv, hil, hnwr, hr⟩ := hrows i hi
    refine ⟨hj, hnwc, p, len, vec_agree hcv (hhdr _ hj), hil, hnwr, hrow _ _ _ _ _ hr ?_⟩
    obtain ⟨cap', hle', hown'⟩ := ownedBlock_of_vec hcv size
    have hc0 : cap' ≠ 0 := by omega
    refine agree_blk hb (p := p) (n := size * cap') ?_ ?_
    · rw [hrb]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_range.mpr hj, ?_⟩)
      rw [hown']; simp only [hc0, ↓reduceIte]
      exact List.mem_singleton_self _
    · rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (by omega)
  · have h1 : ownedBlock d' a' 24 = ownedBlock d a 24 := ownedBlock_agree (he.mono (by omega)) 24
    simp only [rowsBlocks]
    rw [h1, wordOf_agree (he.off (k := 16) (m := 8) (by omega)),
      wordOf_agree (he.off (k := 8) (m := 8) (by omega)), hnc, hcp]
    congr 1
    exact flatMap_congr' fun j hj ↦ ownedBlock_agree ((hhdr j (List.mem_range.mp hj)).mono (by omega)) _

/-! ## The run -/

/-- **The trace moved.** -/
theorem TraceAt.agree {d d' : DataMem} {a a' : BitVec 64} {tr : ProverAsm.Model.Witness.Tables.Trace}
    {bc : Array Nat} {counts : Nat} (h : TraceAt d a tr bc counts) (hnw : NoWrap a' 224)
    (he : Agree d d' a a' 224)
    (hb : ∀ b ∈ traceBlocks d a, ∀ i < b.2,
      d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i)) :
    TraceAt d' a' tr bc counts ∧ traceBlocks d' a' = traceBlocks d a := by
  obtain ⟨hx, hm, hs, hd, hj, hk, ⟨p, hv, hbc⟩, hc⟩ := h
  have hmem : ∀ {L : List (BitVec 64 × Nat)}, (∀ b ∈ L, b ∈ traceBlocks d a) → ∀ b ∈ L, ∀ i < b.2,
      d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i) :=
    fun hL b hbL ↦ hb b (hL b hbL)
  have hnw32 : ∀ k, k + 32 ≤ 224 → NoWrap (off a' k) 32 := fun k hk ↦ nw_off hnw hk
  have r0 := RowsAt.agree (rowAt := XrowAt) (fun _ _ _ _ _ h he ↦ xrow_agree h he) hx (by unfold NoWrap at hnw ⊢; omega) (he.mono (by omega))
    (hmem fun b h ↦ by unfold traceBlocks; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))))))
  have r1 := RowsAt.agree (rowAt := XrowAt) (fun _ _ _ _ _ h he ↦ xrow_agree h he) hm (hnw32 32 (by omega)) (he.off (by omega))
    (hmem fun b h ↦ by unfold traceBlocks; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))))
  have r2 := RowsAt.agree (rowAt := SrowAt) (fun _ _ _ _ _ h he ↦ srow_agree h he) hs (hnw32 64 (by omega)) (he.off (by omega))
    (hmem fun b h ↦ by unfold traceBlocks; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))))
  have r3 := RowsAt.agree (rowAt := DrowAt) (fun _ _ _ _ _ h he ↦ drow_agree h he) hd (hnw32 96 (by omega)) (he.off (by omega))
    (hmem fun b h ↦ by unfold traceBlocks; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))))
  have r4 := RowsAt.agree (rowAt := JrowAt) (fun _ _ _ _ _ h he ↦ jrow_agree h he) hj (hnw32 128 (by omega)) (he.off (by omega))
    (hmem fun b h ↦ by unfold traceBlocks; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
  have r5 := RowsAt.agree (rowAt := KrowAt) (fun _ _ _ _ _ h he ↦ krow_agree h he) hk (hnw32 160 (by omega)) (he.off (by omega))
    (hmem fun b h ↦ by unfold traceBlocks; exact List.mem_append_left _ (List.mem_append_right _ h))
  obtain ⟨cap, hle, hown⟩ := ownedBlock_of_vec hv 4
  have hbcv : ∀ i (hi : i < bc.size), U32At d' (off p (4 * i)) bc[i] := fun i hi ↦ by
    have hc0 : cap ≠ 0 := by omega
    refine WordAt.agree (hbc i hi) (agree_blk hb (p := p) (n := 4 * cap) ?_ (by omega))
    unfold traceBlocks
    rw [hown]; simp only [hc0, ↓reduceIte]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  refine ⟨⟨r0.1, r1.1, r2.1, r3.1, r4.1, r5.1, ⟨p, vec_agree hv (he.off (by omega)), hbcv⟩,
    usize_agree hc (he.off (by omega))⟩, ?_⟩
  unfold traceBlocks
  rw [r0.2, r1.2, r2.2, r3.2, r4.2, r5.2, ownedBlock_agree (he.off (k := 192) (m := 16) (by omega)) 4]

/-- **The run's bytes moved**: its 296 bytes to a range that does not wrap, its blocks kept. -/
theorem ExecAtUr.agree {d d' : DataMem} {a a' : BitVec 64} {ba : BuildArgs} {ur : List Nat}
    (h : ExecAtUr d a ba ur) (hur : ur.length ≤ ba.urCap) (hnw : NoWrap a' 296)
    (he : Agree d d' a a' 296)
    (hb : ∀ b ∈ execBlocks d a ba, ∀ i < b.2,
      d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i)) :
    ExecAtUr d' a' ba ur ∧ execBlocks d' a' ba = execBlocks d a ba := by
  obtain ⟨⟨-, hlen, hv, hnwb, hpages⟩, hpc, hucap, hubuf, hulen, hurs, htr, hcyc, hmu⟩ := h
  have ht := TraceAt.agree htr (nw_off (k := 56) (m := 224) hnw (by omega)) (he.off (by omega))
    fun b hb' i hi ↦ hb b (by unfold execBlocks; exact List.mem_append_right _ hb') i hi
  obtain ⟨cap, hcap, -, -, hsz, -⟩ := id hv
  have hcapE : cap = ba.pagesCap := (usize_wordOf hcap).symm.trans (usize_wordOf hpc)
  have hcells : ∀ (p : Nat) (hp : p < ba.mem.pages.size), ba.mem.pages[p].size = 2 ^ 16 ∧
      UsizeAt d' (off ba.pagesBuf (8 * p)) (ba.pages p).toNat ∧ (ba.pages p).toNat ≠ 0 ∧ NoWrap (ba.pages p) (32 * 2 ^ 16) ∧
      ∀ i < 2 ^ 16, CellAt d' (off (ba.pages p) (32 * i))
        (ba.mem.pages[p].getD i ProverAsm.Model.Witness.Columns.Cell.unwritten) := by
    intro p hp
    obtain ⟨hps, hu, hnzp, hnwp, hc⟩ := hpages p hp
    have hc0 : ba.pagesCap ≠ 0 := by omega
    have hbuf : Agree d d' (off ba.pagesBuf (8 * p)) (off ba.pagesBuf (8 * p)) 8 := by
      refine agree_blk hb (p := ba.pagesBuf) (n := 8 * ba.pagesCap) ?_ (by omega)
      unfold execBlocks
      simp only [hc0, ↓reduceIte]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_singleton_self _)))
    refine ⟨hps, usize_agree hu hbuf, hnzp, hnwp, fun i hi ↦ ?_⟩
    have hpg : Agree d d' (off (ba.pages p) (32 * i)) (off (ba.pages p) (32 * i)) 32 := by
      refine agree_blk hb (p := ba.pages p) (n := 32 * 2 ^ 16) ?_ (by omega)
      unfold execBlocks
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩)))
    obtain ⟨hw, hcnt⟩ := hc i hi
    exact ⟨bytes_agree hw hpg (by simp [LeanVM.Parameters.E.toBytes, LeanVM.Parameters.K.toBytes,
      LeanVM.Protocol.KeccakHash.wordBytes]), u32_agree hcnt hpg (by omega)⟩
  have hurs' : ∀ i (hi : i < ur.length), U32At d' (off ba.urBuf (4 * i)) ur[i] := fun i hi ↦ by
    have hc0 : ba.urCap ≠ 0 := by omega
    refine WordAt.agree (hurs i hi) (agree_blk hb (p := ba.urBuf) (n := 4 * ba.urCap) ?_ (by omega))
    unfold execBlocks
    simp only [hc0, ↓reduceIte]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  refine ⟨⟨⟨by unfold NoWrap at hnw ⊢; omega, usize_agree hlen (he.off (by omega)), vec_agree hv (he.mono (by omega)),
    hnwb, hcells⟩, usize_agree hpc (he.mono (by omega)), usize_agree hucap (he.off (by omega)),
    usize_agree hubuf (he.off (by omega)), usize_agree hulen (he.off (by omega)), hurs', ht.1,
    usize_agree hcyc (he.off (by omega)), usize_agree hmu (he.off (by omega))⟩, ?_⟩
  unfold execBlocks
  rw [ht.2]

/-- **A run as `build` reads it**, `e`'s at `a`, its heap the blocks `bl`: `ExecAtUr` with
`e`'s memory (words and access counts), reads, trace, `cycles` and `mem_used`; the reads within their buffer's capacity;
every cell's access count and every bytecode count below `counts`; the run's blocks among `bl`,
each once. -/
def ExecAtN {Block : Type} (d : DataMem) (a : BitVec 64) (e : Execution (EntryTypes TraceR Block))
    (bl : List HeapBlock) : Prop :=
  ∃ ba : BuildArgs, ExecAtUr d a ba e.unconstrainedReads ∧ e.unconstrainedReads.length ≤ ba.urCap ∧
    ba.mem.len = e.mem.len ∧ (∀ i, (ba.mem.cell i).word = e.mem.word i) ∧
    (∀ i, (ba.mem.cell i).count =
      if i / ProverAsm.Model.Execute.page < e.mem.pages then (e.mem.cells i).count else 0) ∧
    (ba.trace, ba.bytecodeCount, ba.counts) = e.trace ∧ ba.cycles = e.cycles ∧
    ba.memUsed = e.memUsed ∧ (∀ i < ba.mem.len, (ba.mem.cell i).count < ba.counts) ∧
    (∀ i (h : i < ba.bytecodeCount.size), ba.bytecodeCount[i] < ba.counts) ∧
    (∀ b ∈ execBlocks d a ba, b ∈ bl) ∧ (execBlocks d a ba).Nodup

/-- **The run moved** to a range that does not wrap. -/
theorem ExecAtN.agree {Block : Type} {d d' : DataMem} {a a' : BitVec 64} {e : Execution (EntryTypes TraceR Block)}
    {bl : List HeapBlock} (h : ExecAtN d a e bl) (hnw : NoWrap a' 296) (hs : Agree d d' a a' 296)
    (hb : ∀ b ∈ bl, ∀ i < b.2, d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i)) :
    ExecAtN d' a' e bl := by
  obtain ⟨ba, hu, hur, hlen, hw, hcn, htr, hcyc, hmu, hcnt, hbc, hbl, hnd⟩ := h
  obtain ⟨hu', heq⟩ := ExecAtUr.agree hu hur hnw hs fun b hb' ↦ hb b (hbl b hb')
  exact ⟨ba, hu', hur, hlen, hw, hcn, htr, hcyc, hmu, hcnt, hbc, by rw [heq]; exact hbl,
    by rw [heq]; exact hnd⟩

/-- **A run at `a`**: its bytes and blocks are those of a run as `build` reads it, at some place. -/
def ExecAtR {Block : Type} (d : DataMem) (a : BitVec 64) (e : Execution (EntryTypes TraceR Block))
    (bl : List HeapBlock) : Prop :=
  ∃ (d0 : DataMem) (a0 : BitVec 64), ExecAtN d0 a0 e bl ∧ Agree d0 d a0 a 296 ∧
    ∀ b ∈ bl, ∀ i < b.2, d.get? (b.1 + BitVec.ofNat 64 i) = d0.get? (b.1 + BitVec.ofNat 64 i)

/-- Where the 296 bytes do not wrap, the run is as `build` reads it. -/
theorem ExecAtR.at' {Block : Type} {d : DataMem} {a : BitVec 64} {e : Execution (EntryTypes TraceR Block)}
    {bl : List HeapBlock} (h : ExecAtR d a e bl) (hnw : NoWrap a 296) : ExecAtN d a e bl := by
  obtain ⟨d0, a0, h0, hs, hb⟩ := h
  exact h0.agree hnw hs hb

/-- A run as `build` reads it is one. -/
theorem ExecAtN.toR {Block : Type} {d : DataMem} {a : BitVec 64} {e : Execution (EntryTypes TraceR Block)}
    {bl : List HeapBlock} (h : ExecAtN d a e bl) : ExecAtR d a e bl :=
  ⟨d, a, h, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

/-- **The `n` Keccak lanes at `p` are `ks`'s**: element `j`'s lane `l` the word at
`200 j + 8 l`. -/
def LanesAtR (d : DataMem) (p : BitVec 64) (n : Nat) (ks : Blocks) : Prop :=
  ks.lanes.length = n ∧ ∀ j (hj : j < ks.lanes.length) l (hl : l < 25),
    WordAt d (p + BitVec.ofNat 64 (200 * j + 8 * l)) 8 (ks.lanes[j][l]).toNat

/-- **How a run and the lanes sit in memory**, the trace as `build` reads it. -/
def execRepr (Block : Type) : ExecRepr TraceR Block where
  execAt := ExecAtR
  execAt_move := fun ⟨d0, a0, h0, hs0, hb0⟩ hs hb ↦
    ⟨d0, a0, h0, fun i hi ↦ (hs i hi).trans (hs0 i hi), fun b hb' i hi ↦ (hb b hb' i hi).trans (hb0 b hb' i hi)⟩
  lanesAt := LanesAtR
  lanesAt_frame := by
    rintro d d' p n ks ⟨hl, hw⟩ hag
    refine ⟨hl, fun j hj l hll ↦ WordAt.agree (hw j hj l hll) fun t ht ↦ ?_⟩
    rw [NativeRustcX64.Sym.addr_add]
    exact hag _ (by omega)
  traceData := id
  execArgs := fun hnw h ↦
    let ⟨ba, hu, _, hr⟩ := h.at' hnw
    ⟨ba, hu, hr⟩
  lanesArgs := fun ⟨hl, hw⟩ ↦ ⟨by simpa using hl, fun x hx l hll ↦ by
    simpa using hw x (by simpa using hx) l hll⟩

/-- **`Trace::row_counts` counts the rows `traceData` reads** (lane A's `RowCountsOf`, for
`execRepr`'s `traceData`): callees whose `row_counts` is `rowCountsR`. -/
theorem rowCountsOf_rowCountsR {Block : Type} {C : Callees (EntryTypes TraceR Block)}
    (hC : C.rowCounts = rowCountsR) (tr : TraceR) :
    C.rowCounts tr = [((execRepr Block).traceData tr).1.xor.size,
      ((execRepr Block).traceData tr).1.mul.size, ((execRepr Block).traceData tr).1.set.size,
      ((execRepr Block).traceData tr).1.deref.size, ((execRepr Block).traceData tr).1.jump.size,
      ((execRepr Block).traceData tr).1.keccak.size] := by
  rw [hC]
  rfl

#guard_axioms execRepr

end

end ProverAsm.Contract.Prove
