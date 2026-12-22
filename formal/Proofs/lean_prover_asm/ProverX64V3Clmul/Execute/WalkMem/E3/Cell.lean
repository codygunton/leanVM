module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Common
public import ProverX64V3Clmul.Execute.WalkMem.E5.Read
public import ProverX64V3Clmul.Execute.WalkMem.MemOps

/-!
# B-E3's handlers: a cell's walk regions (x86-64)

`Mem::store` and `Machine::bump`, inlined, read the page table's entry of cell `a`'s page (8
bytes, read-only) and the cell (32 bytes): the walk's extra regions `5` and `6` (`cellEx`).

- `On.cellEx_ok`: they are mapped, apart from the fixed regions and from each other, the cell's
  address not `0`; `On.cell_wf`, `On.cell_wf_ro`: the environment with them is well formed.
- `cellEx_base5`, `cellEx_base6`: their bases.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun (cellAddr pageCells cellBytes)
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)

@[expose] public section

/-- Page `a / pageCells`'s entry in the page table, and cell `a`: a cell access's regions `5`, `6`. -/
def cellEx (hm : MemHdrs) (a : Nat) : List Region :=
  [(hm.pt.ptr + BitVec.ofNat 64 (8 * (a / pageCells)), 8), (cellAddr hm.pg a, 32)]

/-! ## Sub-ranges of a block -/

section
variable {b : BitVec 64} {N o n : Nat}

/-- A sub-range's base, in numbers. -/
theorem sub_toNat (hnw : NoWrap b N) (hle : o + n ≤ N) (hn : 0 < n) :
    (b + BitVec.ofNat 64 o).toNat = b.toNat + o := by
  unfold NoWrap at hnw; exact toNat_add_of_lt (by omega)

theorem sub_noWrap (hnw : NoWrap b N) (hle : o + n ≤ N) (hn : 0 < n) :
    NoWrap (b + BitVec.ofNat 64 o) n := by
  have := sub_toNat hnw hle hn
  unfold NoWrap at hnw ⊢; omega

theorem sub_apart (hnw : NoWrap b N) (hle : o + n ≤ N) (hn : 0 < n) {a : BitVec 64} {k : Nat}
    (hap : Apart b N a k) : Apart (b + BitVec.ofNat 64 o) n a k := by
  have := sub_toNat hnw hle hn
  unfold Apart at hap ⊢; omega

theorem sub_mapped {d : DataMem} (hm : Mapped d b N) (hle : o + n ≤ N) :
    Mapped d (b + BitVec.ofNat 64 o) n := fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm (o + i) (by omega)

end

/-! ## The environment -/

variable [Host] {c : Ctx} {s : LS} {L : Nat} {m : MachineData}

omit [Host] in
/-- A `Vec` of capacity not `0` owns one block. -/
theorem pt_block_eq {h : VecHdr} (hc : h.cap ≠ 0) : h.block 8 = [(h.ptr, 8 * h.cap.toNat)] := by
  unfold VecHdr.block
  split
  · contradiction
  · rfl

/-- The page table's block, its entries' `8 · cap` bytes. -/
theorem pt_block {a : Nat} (H : Held c s m.dmem) (ha : a < pageCells * s.mem.pages) :
    (s.hm.pt.ptr, 8 * s.hm.pt.cap.toNat) ∈ s.blocks ∧ a / pageCells < s.hm.pt.cap.toNat := by
  have hle := H.mem.mem.pages.le
  have hpg : a / pageCells < s.mem.pages := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact ha
  have hcap : s.hm.pt.cap ≠ 0 := fun h0 ↦ by
    rw [h0] at hle
    have h0' : s.mem.pages = 0 := by simpa using hle
    rw [h0'] at ha
    simp at ha
  refine ⟨LS.mem_blocks.1 (mem_blocks_pt (x := s.mem) ?_), by omega⟩
  rw [pt_block_eq hcap]
  exact List.mem_singleton_self _

omit [Host] in
/-- Cell `a`'s page's block. -/
theorem page_block {a : Nat} (ha : a < pageCells * s.mem.pages) :
    (s.hm.pg (a / pageCells), pageBytes) ∈ s.blocks :=
  LS.mem_blocks.1 (mem_blocks_page (by rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact ha))

omit [Host] in
/-- The cell's bytes in its page. -/
theorem cell_off (a : Nat) : cellAddr s.hm.pg a =
    s.hm.pg (a / pageCells) + BitVec.ofNat 64 (cellBytes * (a % pageCells)) := rfl

omit [Host] in
theorem cell_le (a : Nat) : cellBytes * (a % pageCells) + 32 ≤ pageBytes := by
  have := Nat.mod_lt a (show 0 < pageCells by decide)
  simp only [pageBytes, cellBytes, pageCells] at this ⊢; omega

/-- **A cell access's regions**: the page table's entry and the cell, of a cell of the pages, are
mapped, do not wrap, and are apart from the loop's fixed regions; the cell's address is not `0`. -/
theorem On.cellEx_ok (h : On c s L m) {a : Nat} (ha : a < pageCells * s.mem.pages) :
    (∀ e ∈ cellEx s.hm a, (Mapped m.dmem e.1 e.2 ∧ NoWrap e.1 e.2) ∧
      ∀ r ∈ c.fixedRegs, Apart e.1 e.2 r.1 r.2) ∧
    Apart (s.hm.pt.ptr + BitVec.ofNat 64 (8 * (a / pageCells))) 8 (cellAddr s.hm.pg a) 32 ∧
    cellAddr s.hm.pg a ≠ 0 := by
  have H := h.held
  obtain ⟨hpt, hcap⟩ := pt_block H ha
  have hpg := page_block (s := s) ha
  have hlivePt := H.live _ hpt
  have hlivePg := H.live _ hpg
  have hle8 : 8 * (a / pageCells) + 8 ≤ 8 * s.hm.pt.cap.toNat := by omega
  have hleC := cell_le a
  -- Each region is in a block apart from the fixed regions.
  have hfixB : ∀ {bl : Region}, bl ∈ s.blocks → ∀ r ∈ c.fixedRegs, Apart bl.1 bl.2 r.1 r.2 := by
    intro bl hbl r hr
    have hp := H.disj.2
    unfold LS.regions at hp
    exact ((List.pairwise_append.mp hp).2.2 r hr bl hbl).symm
  refine ⟨fun e he ↦ ?_, ?_, ?_⟩
  · simp only [cellEx, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨⟨sub_mapped hlivePt.2.1 hle8, sub_noWrap hlivePt.2.2 hle8 (Nat.succ_pos _)⟩,
        fun r hr ↦ sub_apart hlivePt.2.2 hle8 (Nat.succ_pos _) (hfixB hpt r hr)⟩
    · rw [cell_off]
      exact ⟨⟨sub_mapped hlivePg.2.1 hleC, sub_noWrap hlivePg.2.2 hleC (Nat.succ_pos _)⟩,
        fun r hr ↦ sub_apart hlivePg.2.2 hleC (Nat.succ_pos _) (hfixB hpg r hr)⟩
  · -- The entry and the cell: in the page table's and the page's blocks.
    have hD := H.memHeld.disj
    have hc : s.hm.pt.cap ≠ 0 := fun h0 ↦ by rw [h0] at hcap; simp at hcap
    have hap : Apart s.hm.pt.ptr (8 * s.hm.pt.cap.toNat) (s.hm.pg (a / pageCells)) pageBytes := by
      have hP := (s.hm.blocks_perm s.mem).pairwise (List.pairwise_cons.mp hD.2).2
        fun hab ↦ KeccakGkr.apart_symm hab
      have hpgR : (s.hm.pg (a / pageCells), pageBytes) ∈ pageRegs s.hm.pg s.mem.pages :=
        List.mem_map.mpr ⟨_, List.mem_range.mpr (by
          rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact ha), rfl⟩
      have hptR : (s.hm.pt.ptr, 8 * s.hm.pt.cap.toNat) ∈ s.hm.rest s.mem := by
        simp only [MemHdrs.rest, pt_block_eq hc, List.mem_append, List.mem_singleton, true_or]
      exact ((List.pairwise_append.mp hP).2.2 _ hpgR _ hptR).symm
    rw [cell_off]
    exact (sub_apart hlivePg.2.2 hleC (by decide)
      (sub_apart hlivePt.2.2 hle8 (by decide) hap).symm).symm
  · -- The page is a live block, at a nonzero address, and the cell is past it without wrapping.
    have hnz := (h.rt.2.2.1.2.2 _ hlivePg.1).2.2.1
    have hnw := hlivePg.2.2
    rw [cell_off]
    intro h0
    have ht := sub_toNat hnw hleC (by decide)
    rw [h0] at ht
    have : (s.hm.pg (a / pageCells)).toNat = 0 := by simp at ht; omega
    exact hnz (BitVec.eq_of_toNat_eq (by simpa using this))

/-- **A cell access's environment is well formed**: the page table's entry and the cell, of a
cell of the pages, are mapped, apart from the loop's fixed regions and from each other. -/
theorem On.cell_wf (h : On c s L m) {a : Nat} (ha : a < pageCells * s.mem.pages)
    (ret : BitVec 64) : (c.env m (cellEx s.hm a) [5] ret).WFRo := by
  obtain ⟨hok, hap, -⟩ := h.cellEx_ok ha
  refine h.env_wf (fun e he ↦ (hok e he).1) (fun e he ↦ (hok e he).2)
    (fun j j' e e' hj hro he he' ↦ ?_)
  simp only [cellEx] at he he'
  rcases j with _ | _ | j <;> rcases j' with _ | _ | j' <;> simp at he he' hj
  · subst he; subst he'; exact hap
  · subst he; subst he'; exact hap.symm

/-- **A cell access's environment, all its extra regions read-only, is well formed**: the cell's
regions `cellEx` and the regions `ex`, each mapped, not wrapping and apart from the fixed ones. -/
theorem On.cell_wf_ro (h : On c s L m) {a : Nat} (ha : a < pageCells * s.mem.pages)
    {ex : List Region} (hex : ∀ e ∈ ex, (Mapped m.dmem e.1 e.2 ∧ NoWrap e.1 e.2) ∧
      ∀ r ∈ c.fixedRegs, Apart e.1 e.2 r.1 r.2) {ro : List Nat}
    (hro : ∀ j < 2 + ex.length, 5 + j ∈ ro) (ret : BitVec 64) :
    (c.env m (cellEx s.hm a ++ ex) ro ret).WFRo := by
  obtain ⟨hok, -, -⟩ := h.cellEx_ok ha
  have hall : ∀ e ∈ cellEx s.hm a ++ ex, (Mapped m.dmem e.1 e.2 ∧ NoWrap e.1 e.2) ∧
      ∀ r ∈ c.fixedRegs, Apart e.1 e.2 r.1 r.2 := fun e he ↦
    (List.mem_append.mp he).elim (hok e) (hex e)
  refine h.env_wf (fun e he ↦ (hall e he).1) (fun e he ↦ (hall e he).2)
    (fun j j' e e' _ hnro he he' ↦ ?_)
  have h1 := (List.getElem?_eq_some_iff.mp he).1
  have h2 := (List.getElem?_eq_some_iff.mp he').1
  have hl : (cellEx s.hm a ++ ex).length = 2 + ex.length := by simp [cellEx]
  rw [hl] at h1 h2
  exact absurd (hro _ h1) (hnro.resolve_right (not_not.mpr (hro _ h2)))

theorem cellEx_base5 (m : MachineData) (a : Nat) (ro : List Nat) (ret : BitVec 64) :
    (c.env m (cellEx s.hm a) ro ret).base 5 = s.hm.pt.ptr + BitVec.ofNat 64 (8 * (a / pageCells)) :=
  Env.base_eq (show (c.fixedRegs ++ cellEx s.hm a)[5]? = some _ from rfl)

theorem cellEx_base6 (m : MachineData) (a : Nat) (ro : List Nat) (ret : BitVec 64) :
    (c.env m (cellEx s.hm a) ro ret).base 6 = cellAddr s.hm.pg a :=
  Env.base_eq (show (c.fixedRegs ++ cellEx s.hm a)[6]? = some _ from rfl)

/-! ## The addresses the code forms -/

section
variable [Kraken.Labels] {env : Env} {a : Nat}

omit [Host] in
/-- `a >> 16` in 32 bits, of a register `a`. -/
theorem pageS_eval {r : Reg64} (h : env.regs r = BitVec.ofNat 64 a) (ha : a < 2 ^ 32) :
    (Sym.bin .shr .W32 (.un .trunc .W32 (.reg r)) (.lit 16)).eval env =
      BitVec.ofNat 64 (a / pageCells) := by
  apply BitVec.eq_of_toNat_eq
  simp [Sym.eval, BinOp.apply, UnOp.apply, low, ext, Width.bits, shiftCount, shiftMask, h,
    Nat.shiftRight_eq_div_pow, pageCells]
  omega

omit [Host] in
/-- `a & 0xffff` in 32 bits (`movzwl`), of a register `a`. -/
theorem low16_eval {r : Reg64} (h : env.regs r = BitVec.ofNat 64 a) :
    (Sym.un (.zext .W16) .W32 (.reg r)).eval env = BitVec.ofNat 64 (a % pageCells) := by
  apply BitVec.eq_of_toNat_eq
  simp [Sym.eval, UnOp.apply, low, ext, Width.bits, h, pageCells]

omit [Host] in
/-- **The page table's entry**: the table's pointer plus `8 · page`. -/
theorem entry_eval {ptr : BitVec 64} {i : Nat} {e : Sym} (hp : env.load 2 8 8 = ptr)
    (he : e.eval env = BitVec.ofNat 64 i) :
    (Sym.bin .add .W64 (.load 2 8 8) (.bin .mul .W64 e (.lit 8))).eval env =
      ptr + BitVec.ofNat 64 (8 * i) := by
  show BinOp.apply .add .W64 (env.load 2 8 8)
    (BinOp.apply .mul .W64 (e.eval env) (BitVec.ofNat 64 8)) = _
  rw [hp, he]
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

omit [Host] in
/-- **The cell**: the page's pointer plus `32 · (a & 0xffff)`. -/
theorem cell_eval {pgp : BitVec 64} {j : Nat} {e : Sym} (hp : env.load 5 0 8 = pgp)
    (he : e.eval env = BitVec.ofNat 64 j) (hj : j < pageCells) :
    (Sym.bin .add .W64 (.load 5 0 8) (.bin .shl .W32 e (.lit 5))).eval env =
      pgp + BitVec.ofNat 64 (cellBytes * j) := by
  show BinOp.apply .add .W64 (env.load 5 0 8)
    (BinOp.apply .shl .W32 (e.eval env) (BitVec.ofNat 64 5)) = _
  rw [hp, he]
  apply BitVec.eq_of_toNat_eq
  simp [BinOp.apply, low, ext, Width.bits, shiftCount, shiftMask, Nat.shiftLeft_eq, cellBytes]
  simp only [pageCells] at hj
  omega

end

end

end ProverX64V3Clmul.Execute.WalkMem.E3
