module

public import ProverX64V3Clmul.Execute.ExecOnce.MemGrow
import ProverX64V3Clmul.Execute.ExecOnce.MarkRun
import ProverX64V3Clmul.Execute.ExecOnce.Steps2
import ProverX64V3Clmul.Execute.ExecOnce.Steps3
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the public input into cells 0 and 1 (1074 to 1137)

`m.put(0, pi[0])` and `m.put(1, pi[1])`, inlined. The pages are new, so both cells are unwritten and not linked: the
conflicts' and the spreads' blocks are dead, and so are the two other calls of `Mem::grow` (`used` is at least 2).

- `putC`, `PubAt`: a cell written; three words of the public input;
- `MemS.same`, `PMem.same`, `putCell_mem`: the `Mem` across a leaf that leaves it, and across a leaf that writes a cell;
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.Execute (Cell)
open ProverX64V3Clmul.Execute.SegRun (Fr PagesAt CellAt cellAddr)
open ProverX64V3Clmul.Execute.WalkMem (pageRegs)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Hints (GPowHdr GPowAt)
open LeanVM.Parameters (E)

@[expose] public section

/-- The cells with cell `i` written with `v`. -/
def putC (cells : Nat → Cell) (i : Nat) (v : E) : Nat → Cell := fun j ↦ if j = i then ⟨v, 0, .written⟩ else cells j

/-- The three words of the public input at offset `o`, at the entry. -/
structure PubAt (c : Call) (v : E) (o : Nat) : Prop where
  c0 : WordAt c.m0.dmem (c.pub + BitVec.ofNat 64 o) 8 v.c0.lane.toNat
  c1 : WordAt c.m0.dmem (c.pub + BitVec.ofNat 64 (o + 8)) 8 v.c1.lane.toNat
  c2 : WordAt c.m0.dmem (c.pub + BitVec.ofNat 64 (o + 16)) 8 v.c2.lane.toNat

/-- The state byte is not `WRITTEN`. -/
def nwS (o : Nat) : SBool := (SBool.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 12 o 1)) (.lit 2)).not

/-- The state byte is `LINKED`, as `sete` leaves it in the low byte of ghost `w`. -/
def lkS (w o : Nat) : SBool :=
  .cmp .eq .W8 (.bin .merge .W8 (.var w) (.ite (.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 12 o 1)) (.lit 1))
    (.lit 1) (.lit 0))) (.lit 1)

end

public section

section
variable [Kraken.Labels] {Ev : Env} {w o : Nat}

theorem nwS_eval (h : (Sym.load 12 o 1).eval Ev = 0#64) : (nwS o).eval Ev = true := by
  show (!(low .W8 (UnOp.apply (.zext .W8) .W32 ((Sym.load 12 o 1).eval Ev)) == low .W8 (BitVec.ofNat 64 2))) = true
  rw [h]
  decide

theorem lkS_eval (h : (Sym.load 12 o 1).eval Ev = 0#64) : (lkS w o).eval Ev = false := by
  have h1 : (SBool.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 12 o 1)) (.lit 1)).eval Ev = false := by
    show (low .W8 (UnOp.apply (.zext .W8) .W32 ((Sym.load 12 o 1).eval Ev)) == low .W8 (BitVec.ofNat 64 1)) = false
    rw [h]
    decide
  have h2 : (Sym.ite (.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 12 o 1)) (.lit 1)) (.lit 1) (.lit 0)).eval Ev =
      BitVec.ofNat 64 0 := by
    show (if (SBool.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 12 o 1)) (.lit 1)).eval Ev = true then _ else _) = _
    rw [h1]
    rfl
  show (low .W8 (BinOp.apply .merge .W8 (Ev.vars w) ((Sym.ite _ (.lit 1) (.lit 0)).eval Ev)) ==
    low .W8 (BitVec.ofNat 64 1)) = false
  rw [h2, beq_eq_false_iff_ne]
  intro e
  have e1 := congrArg BitVec.toNat e
  have e2 := merge8_low (Ev.vars w) (BitVec.ofNat 64 0)
  unfold low at e1
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth] at e1
  rw [show Width.W8.bits = 8 from rfl] at e1
  rw [e1] at e2
  exact absurd e2 (by decide)

end

theorem CellAt.same {d d' : DataMem} {a : BitVec 64} {x : Cell} (h : CellAt d a x)
    (hs : ∀ i < 32, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : CellAt d' a x := by
  have key : ∀ o n v, o + n ≤ 32 → WordAt d (a + BitVec.ofNat 64 o) n v → WordAt d' (a + BitVec.ofNat 64 o) n v :=
    fun o n v ho hw ↦ word_same hw fun i hi ↦ by
      rw [addr_add]
      exact hs _ (by omega)
  exact ⟨word_same h.c0 fun i hi ↦ hs i (by omega), key 8 8 _ (by decide) h.c1, key 16 8 _ (by decide) h.c2,
    key 24 4 _ (by decide) h.count, key 28 1 _ (by decide) h.state⟩

section
variable {d d' : DataMem} {a : BitVec 64} {pt : VecHdr} {pg : Nat → BitVec 64} {n : Nat} {cells : Nat → Cell}

theorem mem_page {i : Nat} (hi : i < n) : (pg i, 2097152) ∈ pageRegs pg n :=
  List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

/-- **The pages across a change of one cell of page 0, or of none** (`P` false everywhere off the change). -/
theorem pages_move {cells' : Nat → Cell} (h : PagesAt d a pt pg n cells)
    (h1 : ProverAsm.Statement.RawVec.RawVecAt d' a pt) (h2 : WordAt d' (a + 16#64) 8 n)
    (hb : ∀ X ∈ pt.block 8, ∀ q, InRange X.1 X.2 q → d'.get? q = d.get? q)
    (hc : ∀ i < 65536 * n, CellAt d' (cellAddr pg i) (cells' i)) : PagesAt d' a pt pg n cells' where
  hdr := h1
  len := h2
  le := h.le
  ptr := fun i hi ↦ word_same (h.ptr i hi) fun j hj ↦ hb (pt.ptr, 8 * pt.cap.toNat) (by
    rw [vec_block (n := n) (by omega) h.le]
    exact List.mem_singleton_self _) _ (by
      have := h.le
      rw [addr_add]
      exact ProverX64V3Clmul.Hints.inRange_off0 (by omega))
  cell := hc

/-- Byte `j` of cell `i` is one of its page. -/
theorem cell_byte {i j : Nat} (hj : j < 32) :
    cellAddr pg i + BitVec.ofNat 64 j = pg (i / 65536) + BitVec.ofNat 64 (32 * (i % 65536) + j) ∧
      32 * (i % 65536) + j < 2097152 := by
  have : i % 65536 < 65536 := Nat.mod_lt _ (by decide)
  exact ⟨addr_add _ _ _, by omega⟩

end

section
variable [Kraken.Labels] {c : Call} {g0 g g' : Nat → BitVec 64} {bl : List Region} {M : DataMem → Prop} {u : Nat}
  {h : GPowHdr} {pt : VecHdr} {pg : Nat → BitVec 64} {n used : Nat} {cells : Nat → Cell} {d d' : MachineData}

/-- **The `Mem` where its bytes and its blocks stay.** -/
theorem MemS.same {d d' : DataMem} (h0 : MemS c u h pt pg n used cells d) (hs : FrSame c d d')
    (hb : ∀ X ∈ memBlk pt pg n h u, ∀ a, InRange X.1 X.2 a → d'.get? a = d.get? a) :
    MemS c u h pt pg n used cells d' := by
  obtain ⟨h1, h2⟩ := pagesHdr_same hs h0.pages.hdr h0.pages.len
  have m1 : ∀ X ∈ pt.block 8, X ∈ memBlk pt pg n h u := fun X hX ↦ List.mem_append_left _ (List.mem_append_left _ hX)
  have m2 : ∀ X ∈ pageRegs pg n, X ∈ memBlk pt pg n h u := fun X hX ↦
    List.mem_append_left _ (List.mem_append_right _ hX)
  exact
    { w := h0.w.same hs
      gp := gpow_same h0.gp hs fun X hX ↦ hb X (List.mem_append_right _ hX)
      pages := pages_move h0.pages h1 h2 (fun X hX ↦ hb X (m1 X hX)) fun i hi ↦
        CellAt.same (h0.pages.cell i hi) fun j hj ↦ by
          obtain ⟨e, hlt⟩ := cell_byte (pg := pg) (i := i) hj
          rw [e]
          exact hb _ (m2 _ (mem_page (i := i / 65536) (Nat.div_lt_of_lt_mul hi))) _
            (ProverX64V3Clmul.Hints.inRange_off0 hlt)
      used := hs.word (by decide) (by decide) h0.used }

/-- **The `Mem` across a leaf that leaves it.** -/
theorem PMem.same (hP : PMem c g0 bl M u h pt pg n used cells g d) (hP' : PAft c g0 (memBlk pt pg n h u ++ bl) M g' d')
    (hs : FrSame c d.dmem d'.dmem)
    (hb : ∀ X ∈ memBlk pt pg n h u, ∀ a, InRange X.1 X.2 a → d'.dmem.get? a = d.dmem.get? a) :
    PMem c g0 bl M u h pt pg n used cells g' d' :=
  { toPAft := hP'
    s := hP.s.same hs hb
    nd := hP.nd
    ptCap := hP.ptCap
    ptForm := hP.ptForm }

/-- **The `Mem` across a leaf that writes cell `i0`** (0 or 1), unwritten before. -/
theorem putCell_mem (hP : PMem c g0 bl M u h pt pg n used cells g d)
    (hP' : PAft c g0 (memBlk pt pg n h u ++ bl) M g' d') (hs : FrSame c d.dmem d'.dmem) {i0 : Nat} (hi0 : i0 < 2)
    (hn : 0 < n) (hu : cells i0 = Cell.unwritten) {v : E}
    (hag : ∀ a, Held c (memBlk pt pg n h u ++ bl) a → ¬ InRange (pg 0 + BitVec.ofNat 64 (32 * i0)) 24 a →
      ¬ InRange (pg 0 + BitVec.ofNat 64 (32 * i0 + 28)) 1 a → d'.dmem.get? a = d.dmem.get? a)
    (w0 : WordAt d'.dmem (pg 0 + BitVec.ofNat 64 (32 * i0)) 8 v.c0.lane.toNat)
    (w8 : WordAt d'.dmem (pg 0 + BitVec.ofNat 64 (32 * i0 + 8)) 8 v.c1.lane.toNat)
    (w16 : WordAt d'.dmem (pg 0 + BitVec.ofNat 64 (32 * i0 + 16)) 8 v.c2.lane.toNat)
    (w28 : WordAt d'.dmem (pg 0 + BitVec.ofNat 64 (32 * i0 + 28)) 1 2) :
    PMem c g0 bl M u h pt pg n used (putC cells i0 v) g' d' := by
  obtain ⟨h1, h2⟩ := pagesHdr_same hs hP.s.pages.hdr hP.s.pages.len
  obtain ⟨σ', hrt⟩ := hP.rt
  obtain ⟨n1, -, -⟩ := List.nodup_append.mp hP.nd
  obtain ⟨n2, -, d2⟩ := List.nodup_append.mp n1
  obtain ⟨-, n3, d3⟩ := List.nodup_append.mp n2
  have hP0 : (pg 0, 2097152) ∈ pageRegs pg n := mem_page hn
  have hmem0 : (pg 0, 2097152) ∈ memBlk pt pg n h u := List.mem_append_left _ (List.mem_append_right _ hP0)
  -- the bytes written are of page 0
  have hw1 : ∀ a, InRange (pg 0 + BitVec.ofNat 64 (32 * i0)) 24 a → InRange (pg 0) 2097152 a := fun a ha ↦
    ProverX64V3Clmul.Hints.inRange_sub (by omega) ha
  have hw2 : ∀ a, InRange (pg 0 + BitVec.ofNat 64 (32 * i0 + 28)) 1 a → InRange (pg 0) 2097152 a := fun a ha ↦
    ProverX64V3Clmul.Hints.inRange_sub (by omega) ha
  have hoff : ∀ X ∈ memBlk pt pg n h u, X ≠ (pg 0, 2097152) → ∀ a, InRange X.1 X.2 a → d'.dmem.get? a = d.dmem.get? a :=
    fun X hX hne a ha ↦ by
      have hX' := List.mem_append_left bl hX
      have hno : ¬ InRange (pg 0) 2097152 a := fun hin ↦ by
        obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hin
        exact Apart.not_inRange (rtNow_apart hrt (List.mem_append_left bl hmem0) hX' (Ne.symm hne))
          (hrt.handed _ (List.mem_append_left bl hmem0)).2.1 (hrt.handed _ hX').2.1 hi ha
      exact hag a (.inl ⟨X, hX', ha⟩) (fun h ↦ hno (hw1 a h)) fun h ↦ hno (hw2 a h)
  have hnw : (pg 0).toNat + 2097152 ≤ 2 ^ 64 := (hrt.handed _ (List.mem_append_left bl hmem0)).2.1
  -- a byte of page 0 off the cell's bytes written
  have hpg0 : ∀ j < 2097152, (j < 32 * i0 ∨ 32 * i0 + 24 ≤ j) → j ≠ 32 * i0 + 28 →
      d'.dmem.get? (pg 0 + BitVec.ofNat 64 j) = d.dmem.get? (pg 0 + BitVec.ofNat 64 j) := fun j hj h3 h4 ↦ by
    refine hag _ (.inl ⟨_, List.mem_append_left bl hmem0, ProverX64V3Clmul.Hints.inRange_off0 hj⟩) (fun hin ↦ ?_)
      fun hin ↦ ?_
    all_goals
      obtain ⟨i, hi, e⟩ := SegRun.inRange_addr hin
      rw [addr_add, BitVec.add_right_inj] at e
      have e' := ofNat_eq (by omega) (by omega) e
      clear e
      omega
  exact
    { toPAft := hP'
      s :=
        { w := hP.s.w.same hs
          gp := gpow_same hP.s.gp hs fun X hX ↦ hoff X (List.mem_append_right _ hX) fun e ↦
            d2 _ (List.mem_append_right _ hP0) X hX e.symm
          pages := pages_move hP.s.pages h1 h2 (fun X hX ↦ hoff X (List.mem_append_left _ (List.mem_append_left _ hX))
              fun e ↦ d3 X hX _ hP0 e) fun i hi ↦ by
            by_cases e : i = i0
            · subst e
              have e1 : i / 65536 = 0 := by omega
              have e2 : i % 65536 = i := by omega
              have ha : cellAddr pg i = pg 0 + BitVec.ofNat 64 (32 * i) := by
                show pg (i / 65536) + BitVec.ofNat 64 (32 * (i % 65536)) = _
                rw [e1, e2]
              have hcnt : WordAt d.dmem (pg 0 + BitVec.ofNat 64 (32 * i + 24)) 4 0 := by
                have := (hP.s.pages.cell i hi).count
                rw [hu, ha, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, addr_add] at this
                exact this
              rw [ha]
              simp only [putC, ite_true]
              refine ⟨w0, ?_, ?_, ?_, ?_⟩
              · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]; exact w8
              · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]; exact w16
              · rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, addr_add]
                exact word_same hcnt fun j hj ↦ by
                  rw [addr_add]
                  exact hpg0 _ (by omega) (by omega) (by omega)
              · rw [show (28#64 : BitVec 64) = BitVec.ofNat 64 28 from rfl, addr_add]; exact w28
            · have hq : i / 65536 < n := Nat.div_lt_of_lt_mul hi
              have hcell : putC cells i0 v i = cells i := by simp only [putC, e, ite_false]
              rw [hcell]
              refine CellAt.same (hP.s.pages.cell i hi) fun j hj ↦ ?_
              obtain ⟨e1, hlt⟩ := cell_byte (pg := pg) (i := i) hj
              rw [e1]
              by_cases h0 : i / 65536 = 0
              · rw [h0]
                exact hpg0 _ hlt (by omega) (by omega)
              · refine hoff _ (List.mem_append_left _ (List.mem_append_right _ (mem_page hq))) (fun e2 ↦ h0 ?_) _
                  (ProverX64V3Clmul.Hints.inRange_off0 hlt)
                exact List.inj_on_of_nodup_map n3 (List.mem_range.mpr hq) (List.mem_range.mpr hn) e2
          used := hs.word (by decide) (by decide) hP.s.used }
      nd := hP.nd
      ptCap := hP.ptCap
      ptForm := hP.ptForm }

end

end

end ProverX64V3Clmul.Execute.ExecOnce
