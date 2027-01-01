module

public import ProverAsm.Layout.X64.Build.Jobs.MemoryImage.Cells
public import ProverAsm.Witness.X64.Tramp.Stream

/-!
# The memory image's closure: a line's copies, their kit

After its eight cells, line `L` of block `t` copies the line buffer's 64 bytes of each column `c`
to the column's bytes `[lo, lo + 64)`, `lo = lineOff t L`, from `dst t L c = col c + lo`: `memcpy`
of the `h = hd t L c` bytes up to the next 64-byte boundary, then, when `h = 0`, a non-temporal copy
of the whole line, then `memcpy` of the rest (`(64 - h) % 64` bytes). This file holds what the steps
share:

- `hiC t L c p`: the columns' progress, columns below `c` done, `p` bytes of column `c`;
- `Ok.memAt_copy`: bytes of the image written in column `c` advance the progress;
- `buf_at`: the line buffer's bytes at a cut that knows its words (`bufWords 8`) are the image's;
- `Ok.memcpyPre`, `Ok.memcpyCall`: a call of `memcpy` from the line buffer to the column, its
  scratch below the frame (`x.S' + 480 ≤ x.S`).
-/

namespace ProverAsm.Layout.X64.Build.Jobs.MemoryImage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Witness.Closure5Closure2
open ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (unwrittenCellLabel)
open ProverAsm.Witness.X64.Tramp (Copied)

@[expose] public section

namespace Ctx

variable (x : Ctx)

/-- Line `L` of block `t` in column `c`: its first byte. -/
def dst (t L c : Nat) : BitVec 64 := x.col c + BitVec.ofNat 64 (lineOff t L)

/-- Its distance to the next 64-byte boundary. -/
def hd (t L c : Nat) : Nat := (64 - (x.dst t L c).toNat % 64) % 64

end Ctx

/-- **The columns' progress** in line `L` of block `t`: the columns below `c` done, `p` bytes of
column `c`, none of the others. -/
def hiC (t L c p : Nat) (k : Nat) : Nat := lineOff t L + if k < c then 64 else if k = c then p else 0

/-- What a column's first copies leave done: its `h` bytes, or the whole line when it is aligned. -/
def pT (h : Nat) : Nat := if h = 0 then 64 else h

/-! ## Numbers -/

theorem dst_add (x : Ctx) (t L c q j : Nat) :
    x.dst t L c + BitVec.ofNat 64 q + BitVec.ofNat 64 j = x.col c + BitVec.ofNat 64 (lineOff t L + q + j) := by
  rw [Ctx.dst, addr_add, addr_add, Nat.add_assoc]

theorem dst_add1 (x : Ctx) (t L c q : Nat) :
    x.dst t L c + BitVec.ofNat 64 q = x.col c + BitVec.ofNat 64 (lineOff t L + q) := by
  rw [Ctx.dst, addr_add]

theorem buf_add (x : Ctx) (c q : Nat) : x.buf c + BitVec.ofNat 64 q = x.fr + BitVec.ofNat 64 (168 + 64 * c + q) := by
  rw [Ctx.buf, addr_add]

theorem hd_lt (x : Ctx) (t L c : Nat) : x.hd t L c < 64 := by unfold Ctx.hd; omega


section
variable [Kraken.Labels] {x : Ctx}

/-- A line of the claim lies in the columns' words. -/
theorem LineG.line_le {t L : Nat} {g : Nat → BitVec 64} (hl : LineG x t L g)
    (hcs : x.cl.stop * 1024 ≤ x.cells) : lineOff t L + 64 ≤ 8 * x.cells := by
  have h1 := hl.hi
  have h2 := hl.hL
  have : (t + 1) * 1024 ≤ x.cl.stop * 1024 := Nat.mul_le_mul_right _ h1
  simp only [lineOff]
  omega

theorem Ok.col_toNat (hx : Ok x) {c : Nat} (hc : c < 4) : (x.col c).toNat + 8 * x.cells ≤ 2 ^ 64 := by
  have := (hx.colsOut.1 _ (hx.col_mem hc)).2
  unfold NoWrap at this
  exact this

/-- Byte `o` of column `c`'s words, by its place. -/
theorem Ok.col_add (hx : Ok x) {c : Nat} (hc : c < 4) {o : Nat} (ho : o < 8 * x.cells) :
    (x.col c + BitVec.ofNat 64 o).toNat = (x.col c).toNat + o :=
  (hx.colByte_in hc ho).2

theorem Ok.dst_toNat (hx : Ok x) (hcs : x.cl.stop * 1024 ≤ x.cells) {t L c : Nat} {g : Nat → BitVec 64}
    (hl : LineG x t L g) (hc : c < 4) :
    (x.dst t L c).toNat = (x.col c).toNat + lineOff t L ∧ (x.dst t L c).toNat + 64 ≤ 2 ^ 64 := by
  have hle := hl.line_le hcs
  have := hx.col_toNat hc
  have e := hx.col_add hc (o := lineOff t L) (by omega)
  exact ⟨e, by unfold Ctx.dst; omega⟩

/-- The columns' words are fewer than the addresses: the frame is apart from them. -/
theorem Ok.cells_lt (hx : Ok x) : 8 * x.cells < 2 ^ 64 := by
  by_contra h
  refine (hx.frame (i := 0) (by decide)).2.2.1 (.inl ⟨x.col 0, hx.col_mem (by decide), ?_⟩)
  unfold InRange
  have := (x.fr + BitVec.ofNat 64 0 - x.col 0).isLt
  omega

/-- A byte of the claim's stack is data memory at the entry. -/
theorem Ok.stack_byte (hx : Ok x) {a : BitVec 64} (h1 : x.rsp0.toNat - x.S ≤ a.toNat)
    (h2 : a.toNat < x.rsp0.toNat + 8) : (x.m0.dmem.get? a).isSome := by
  have := hx.rsp
  have hl := hx.lo_toNat
  have e : a = x.rsp0 - BitVec.ofNat 64 x.S + BitVec.ofNat 64 (a.toNat - (x.rsp0.toNat - x.S)) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [hl]; omega), hl]
    omega
  rw [e]
  exact hx.stack.2.2 _ (by omega)

/-- A byte of the frame's region, by its place. -/
theorem Ok.fr_add (hx : Ok x) {i : Nat} (hi : i < 488) : (x.fr + BitVec.ofNat 64 i).toNat = x.fr.toNat + i :=
  (hx.frame hi).1

/-- `memcpy`'s scratch at a call from the frame (RSP the frame's base) lies below the frame. -/
theorem Ok.callee_below (hx : Ok x) (hS' : x.S' + 480 ≤ x.S) {m1 : MachineData} (hr : rspOf m1 = x.fr)
    {a : BitVec 64} (h : scratch m1 x.S' a) : x.Below a := by
  have hf := hx.fr_toNat
  have := hx.rsp
  have e : (x.fr - BitVec.ofNat 64 x.S').toNat = x.fr.toNat - x.S' := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := x.fr.isLt
    rw [Nat.mod_eq_of_lt (by omega : x.S' < 2 ^ 64)]
    omega
  unfold scratch at h
  rw [hr, ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at h
  rw [hx.below_iff]
  omega

theorem Ok.below_scratchRet (hx : Ok x) {a : BitVec 64} (h : x.Below a) : scratchRet x.m0 x.S a := by
  rw [hx.below_iff] at h
  exact hx.scratchRet_iff.mpr (by omega)

theorem Ok.below_scratch (hx : Ok x) {a : BitVec 64} (h : x.Below a) : scratch x.m0 x.S a := by
  rw [hx.below_iff] at h
  exact hx.scratch_iff.mpr (by have := hx.big; omega)

/-- A byte of the columns is not on the claim's stack. -/
theorem Ok.cols_not_below (hx : Ok x) {a : BitVec 64} (h : InColumns x.y.cols x.cells a) : ¬ x.Below a :=
  fun hb ↦ hx.offJ _ (hx.below_scratchRet hb) (Ok.j_of_cols h)

end

/-! ## The columns' progress -/

section
variable [Kraken.Labels] {x : Ctx}

/-- **Bytes of the image written in column `c`** advance its progress from `p` to `p + n`, when
memory changes only there and on the claim's stack. -/
theorem Ok.memAt_copy (hx : Ok x) (hcs : x.cl.stop * 1024 ≤ x.cells) {t L c p n : Nat} {g : Nat → BitVec 64}
    (hl : LineG x t L g) (hc : c < 4) (hpn : p + n ≤ 64) {d1 d2 : DataMem} (h1 : x.MemAt (hiC t L c p) d1)
    (hw : ∀ i < n, d2.get? (x.col c + BitVec.ofNat 64 (lineOff t L + p + i)) =
      some (x.colByte c (lineOff t L + p + i)))
    (hs : SameOutside d1 d2 (fun a ↦ InRange (x.dst t L c + BitVec.ofNat 64 p) n a ∨ scratch x.m0 x.S a)) :
    x.MemAt (hiC t L c (p + n)) d2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · refine hx.memAt_scratch h1 (hs.mono fun a h ↦ h.resolve_left fun h' ↦ ?_)
    unfold InRange at h'
    omega
  have hle := hl.line_le hcs
  have hlo := hl.lo
  obtain ⟨-, hap, -, -⟩ := hx.colsOut
  have hnw : ∀ c' ∈ x.y.cols, NoWrap c' (8 * x.cells) := fun c' hc' ↦ (hx.colsOut.1 c' hc').2
  have hlen := hx.ncols
  have hcN := hx.col_toNat hc
  have hD : (x.dst t L c + BitVec.ofNat 64 p).toNat = (x.col c).toNat + (lineOff t L + p) := by
    rw [dst_add1]; exact hx.col_add hc (by omega)
  -- A byte of the copy's range is a byte of column `c`'s line.
  have hin : ∀ a, InRange (x.dst t L c + BitVec.ofNat 64 p) n a →
      ∃ i < n, a = x.col c + BitVec.ofNat 64 (lineOff t L + p + i) := fun a ha ↦ by
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hD]; omega), hD] at ha
    refine ⟨a.toNat - ((x.col c).toNat + (lineOff t L + p)), by omega, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [hx.col_add hc (by omega)]
    omega
  have hmod : ∀ a, InRange (x.dst t L c + BitVec.ofNat 64 p) n a ∨ scratch x.m0 x.S a → x.Mod a := by
    rintro a (ha | ha)
    · obtain ⟨i, hi, rfl⟩ := hin a ha
      exact .inr (hx.colByte_in hc (by omega)).1
    · exact .inl ha
  refine ⟨fun a ha ↦ (hs a fun h ↦ ha (hmod a h)).trans (h1.1 a ha), fun k hk o ho ↦ ?_⟩
  by_cases hko : k = c ∧ lineOff t L + p ≤ o ∧ o < lineOff t L + p + n
  · obtain ⟨rfl, h2, h3⟩ := hko
    have hwo := hw (o - (lineOff t L + p)) (by omega)
    rw [show lineOff t L + p + (o - (lineOff t L + p)) = o by omega] at hwo
    have := Nat.mul_le_mul_left 8192 hlo
    rw [hwo, ite_eq_left ⟨by simp only [lineOff] at h2; omega, by
        rw [hiC, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]; omega⟩]
  · have hkN := hx.col_toNat hk
    have hout : ¬ InRange (x.dst t L c + BitVec.ofNat 64 p) n (x.col k + BitVec.ofNat 64 o) := fun ha ↦ by
      obtain ⟨i, hi, he⟩ := hin _ ha
      have hk' : k < x.y.cols.length := by omega
      have hc' : c < x.y.cols.length := by omega
      have e1 : colOff x.y.cols k (x.col k + BitVec.ofNat 64 o) = o := by
        unfold colOff Ctx.col
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
      have e2 : colOff x.y.cols c (x.col k + BitVec.ofNat 64 o) = lineOff t L + p + i := by
        unfold colOff
        rw [he]
        show (x.col c + _ - x.col c).toNat = _
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
      have hkc := col_unique hnw hap hk' hc' (by rw [e1]; exact ho) (by rw [e2]; omega)
      subst hkc
      have := congrArg BitVec.toNat he
      rw [hx.col_add hk ho, hx.col_add hk (by omega)] at this
      exact hko ⟨rfl, by omega, by omega⟩
    have hsc : ¬ scratch x.m0 x.S (x.col k + BitVec.ofNat 64 o) := fun h ↦ hx.col_not_stack hk ho (by
      rw [hx.scratch_iff] at h; exact hx.scratchRet_iff.mpr (by omega))
    rw [hs _ fun h ↦ h.elim hout hsc, h1.2 k hk o ho]
    by_cases hkc : k = c
    · subst hkc
      rw [hiC, hiC, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
      by_cases hh : 8192 * x.cl.start ≤ o ∧ o < lineOff t L + p
      · rw [ite_eq_left hh, ite_eq_left (by omega)]
      · rw [ite_eq_right hh, ite_eq_right (fun h' ↦ by omega)]
    · simp only [hiC, hkc, ite_false]

end

/-! ## The line buffer -/

/-- The line buffer's words are among a cut's words. -/
def HasBuf (A : Cut2) : Prop := ∀ c < 4, ∀ j < 8, bufWord c j ∈ A.words

theorem copyWords_buf {c j : Nat} (hc : c < 4) (hj : j < 8) : bufWord c j ∈ copyWords :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩))

theorem base_buf {i : Nat} {rs : List (Nat × Nat)} {regs : List (Reg64 × Sym)} {al : List (Sym × Nat × Int)}
    {ret : Nat} {dirty : List (Nat × Nat × Nat)} {born ro : List Nat} {bounds : List (Sym × Nat)} :
    HasBuf (base i rs regs copyWords al ret dirty born ro bounds) := fun _ hc _ hj ↦
  List.mem_append_right _ (copyWords_buf hc hj)

theorem hiC_zero (t L : Nat) (k : Nat) : lineOff t L = hiC t L 0 0 k := by
  unfold hiC; split_ifs <;> omega

theorem hiC_next (t L c : Nat) (k : Nat) : hiC t L c 64 k = hiC t L (c + 1) 0 k := by
  unfold hiC; split_ifs <;> omega

theorem hiC_end (t L : Nat) (k : Nat) (hk : k < 4) : hiC t L 3 64 k = lineOff t (L + 1) := by
  unfold hiC lineOff; split_ifs <;> omega


section
variable [Host] {k : Nat} {x : Ctx} {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}

/-- **The line buffer's bytes** at a cut that knows its words: byte `i` of column `c`'s buffer is the
image's byte `lo + i` of the column. -/
theorem buf_at {A : Cut2} (h0 : A.rs[0]? = some (17, 488)) (hw : HasBuf A) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 480 x.Out NoH A P g st) {t L : Nat}
    (hb : BufG x t L 8 g) {c : Nat} (hc : c < 4) {i : Nat} (hi : i < 64) :
    st.data.dmem.get? (x.buf c + BitVec.ofNat 64 i) = some (x.colByte c (lineOff t L + i)) := by
  have h := hA.m.known (bufWord c (i / 8)) (hw c hc (i / 8) (by omega)) (i % 8) (by show i % 8 < 8; omega)
  have hb0 : (A.envAt k g st.data).base 0 = x.fr := by rw [base_of h0]; exact hA.fixed.base_eq
  have e : (A.envAt k g st.data).base (bufWord c (i / 8)).r + BitVec.ofNat 64 ((bufWord c (i / 8)).off + i % 8) =
      x.buf c + BitVec.ofNat 64 i := by
    show (A.envAt k g st.data).base 0 + BitVec.ofNat 64 (160 + 64 * c + 8 * (i / 8) + 8 + i % 8) = _
    rw [hb0, buf_add]
    congr 2
    omega
  rw [e] at h
  refine h.trans ?_
  show some (Sym.byteOf (g (50 + 8 * c + i / 8)) (i % 8)) = _
  rw [hb c hc (i / 8) (by omega), byteOf_sym, Ctx.colByte]
  congr 2
  · congr 1; simp only [cellNo, lineOff]; omega
  · simp only [lineOff]; omega

end

/-! ## The calls of `memcpy` -/

section
variable [Host] {k : Nat} {x : Ctx} {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}

/-- **`memcpy`'s precondition** at a call from the frame (RSP its base): `n` bytes from column `c`'s
line at `q` to its buffer at `q`. -/
theorem Ok.memcpyPre (hx : Ok x) (hcs : x.cl.stop * 1024 ≤ x.cells) {t L c q n : Nat} {g : Nat → BitVec 64}
    (hl : LineG x t L g) (hc : c < 4) (hqn : q + n ≤ 64) {d : MachineData} (hk : Kept x.m0.dmem d.dmem)
    (hr : rspOf d = x.fr) (hd : reg d .rdi = x.dst t L c + BitVec.ofNat 64 q)
    (hs : reg d .rsi = x.buf c + BitVec.ofNat 64 q) (hn : (reg d .rdx).toNat = n) : MemcpyPre d := by
  have hle := hl.line_le hcs
  have hcN := hx.col_toNat hc
  have hf := hx.fr_toNat
  have := hx.rsp
  have := hx.big
  have hfrm : ∀ j < 488, (d.dmem.get? (x.fr + BitVec.ofNat 64 j)).isSome := fun j hj ↦
    hk _ (hx.stack_byte (by rw [hx.fr_add hj]; omega) (by rw [hx.fr_add hj]; omega))
  have hst0 : StackOk d 0 := ⟨Nat.zero_le _, by rw [hr]; omega, fun i hi ↦ by
    rw [hr, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]; exact hfrm i (by omega)⟩
  -- The column's bytes lie on one side of the frame.
  have hca : Apart (x.col c) (8 * x.cells) x.fr 488 :=
    hx.apart_fr (by unfold NoWrap; omega) (by omega) fun i hi ↦ hx.col_not_stack hc hi
  show StackOk d 0 ∧ Mapped d.dmem (reg d .rdi) (reg d .rdx).toNat ∧ Mapped d.dmem (reg d .rsi) (reg d .rdx).toNat ∧
    NoWrap (reg d .rdi) (reg d .rdx).toNat ∧ NoWrap (reg d .rsi) (reg d .rdx).toNat ∧
    Apart (reg d .rdi) (reg d .rdx).toNat (reg d .rsi) (reg d .rdx).toNat ∧
    Apart (reg d .rdi) (reg d .rdx).toNat (rspOf d) 8
  rw [hd, hs, hn, hr]
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · have hD : (x.dst t L c + BitVec.ofNat 64 q).toNat = ((x.col c).toNat + (lineOff t L + q) % 2 ^ 64) % 2 ^ 64 := by
      rw [dst_add1, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := (x.dst t L c + BitVec.ofNat 64 q).isLt
    have := (x.buf c + BitVec.ofNat 64 q).isLt
    unfold Apart at hca
    refine ⟨hst0, fun i hi ↦ absurd hi (by omega), fun i hi ↦ absurd hi (by omega), by unfold NoWrap; omega,
      by unfold NoWrap; omega, by unfold Apart; omega, ?_⟩
    unfold Apart
    rw [hD]
    omega
  have hD : (x.dst t L c + BitVec.ofNat 64 q).toNat = (x.col c).toNat + (lineOff t L + q) := by
    rw [dst_add1]; exact hx.col_add hc (by omega)
  have hB : (x.buf c + BitVec.ofNat 64 q).toNat = x.fr.toNat + (168 + 64 * c + q) := by
    rw [buf_add]; exact hx.fr_add (by omega)
  unfold Apart at hca
  refine ⟨hst0, fun i hi ↦ ?_, fun i hi ↦ ?_, by unfold NoWrap; omega, by unfold NoWrap; omega,
    by unfold Apart; omega, by unfold Apart; omega⟩
  · rw [dst_add]
    exact hk _ ((hx.colsOut.1 _ (hx.col_mem hc)).1 (lineOff t L + q + i) (by omega))
  · rw [buf_add, addr_add]; exact hfrm _ (by omega)

/-- What a copy by `memcpy` of `n` bytes of column `c`'s buffer at `q` leaves: from a memory `d1` with the
progress `q`, the bytes copied, memory changed only there and below the frame. -/
def CopyDone (x : Ctx) (t L c q n : Nat) (d : DataMem) : Prop :=
  ∃ d1, x.MemAt (hiC t L c q) d1 ∧ Copied d1 d (x.dst t L c + BitVec.ofNat 64 q) (x.buf c + BitVec.ofNat 64 q) n ∧
    SameOutside d1 d (fun a ↦ InRange (x.dst t L c + BitVec.ofNat 64 q) n a ∨ x.Below a)

/-- The memory changed only where the claim may, after a copy. -/
theorem CopyDone.same (hx : Ok x) {t L c q n : Nat} {d : DataMem} (h : CopyDone x t L c q n d)
    (hcol : ∀ a, InRange (x.dst t L c + BitVec.ofNat 64 q) n a → InColumns x.y.cols x.cells a) :
    SameOutside x.m0.dmem d x.Mod := by
  obtain ⟨d1, h1, -, hs⟩ := h
  exact (h1.1.trans hs).mono fun a h ↦ h.elim id fun h ↦ h.elim (fun h ↦ .inr (hcol a h))
    fun h ↦ .inl (hx.below_scratch h)

/-- **A call of `memcpy`** from cut `A` to cut `B`, both with the frame's dirty range only and no new
region, RSP the frame's base, its destination in the columns, memory before it changed only where the
claim may: the facts at `B` from the copy. -/
theorem Ok.memcpyCall (hx : Ok x) (hW : Runs x tr Rd Wr) (hS' : x.S' + 480 ≤ x.S) {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {S : SState}
    (hA : At2 k x.m0 480 x.Out NoH A P g st) (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" i)) (hi : B.i = i) {σ : List (Nat × Sym)}
    {p : Nat} {lim : List (Nat × Nat × Nat)} (hok : callOk2 σ [] [] A B p S lim [] [] = true)
    (hlim : lim.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 480)) = true) (hp : B.rs.length ≤ p)
    (hA0 : A.rs[0]? = some (17, 488)) (hAd : A.dirty = [(0, 0, 480)]) (hAborn : A.born = [])
    (hBd : B.dirty = [(0, 0, 480)]) (hB0 : B.rs[0]? = some (17, 488)) (h17 : σ.lookup 17 = none)
    (hbd : B.bounds = []) (hrsp : rspOf st1.data = x.fr) (hdf : st1.data.df = false) (hpre : MemcpyPre st1.data)
    (h1 : SameOutside x.m0.dmem st1.data.dmem x.Mod)
    (hcol : ∀ j < (reg st1.data .rdx).toNat, InColumns x.y.cols x.cells (reg st1.data .rdi + BitVec.ofNat 64 j) ∧
      Wr (reg st1.data .rdi + BitVec.ofNat 64 j) ∧ Rd (reg st1.data .rsi + BitVec.ofNat 64 j))
    (hal : ∀ st2 : MachineState, SameOutside x.m0.dmem st2.data.dmem x.Mod →
      ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st2.data) =
        (B.envAt k (gOf σ (A.envAt k g st.data)) st2.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : ∀ st2 : MachineState,
      Copied st1.data.dmem st2.data.dmem (reg st1.data .rdi) (reg st1.data .rsi) (reg st1.data .rdx).toNat →
      SameOutside st1.data.dmem st2.data.dmem
        (fun a ↦ InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat a ∨ x.Below a) →
      st2.data.df = false → P' (gOf σ (A.envAt k g st.data)) st2.data) :
    Eventually tr
      (fun st2 ↦ At2 k x.m0 480 x.Out NoH B P' (gOf σ (A.envAt k g st.data)) st2) st1 := by
  have hk1 : Kept x.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have h0A : (A.envAt k g st.data).regions[0]? = some (x.fr, 488) := frame_region hA0 hA
  have hf := hx.fr_toNat
  have := hx.rsp
  have := hx.big
  have hlow : ∀ a, scratch st1.data x.S' a → x.Below a := fun a h ↦ hx.callee_below hS' hrsp h
  have hstk : StackOk st1.data x.S' := by
    refine ⟨by rw [hrsp]; omega, by rw [hrsp]; omega, fun j hj ↦ hk1 _ (hx.stack_byte ?_ ?_)⟩ <;>
    · rw [hrsp, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : x.S' < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
      have := x.fr.isLt
      omega
  have hsc : ∀ j < (reg st1.data .rdx).toNat, ¬ scratch st1.data x.S' (reg st1.data .rdi + BitVec.ofNat 64 j) :=
    fun j hj h ↦ hx.cols_not_below (hcol j hj).1 (hlow _ h)
  have at_ : ∀ (b a : BitVec 64), a = b + BitVec.ofNat 64 (a - b).toNat := fun b a ↦ by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have hdW : ∀ a, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat a →
      InColumns x.y.cols x.cells a := fun a ha ↦ by
    rw [at_ (reg st1.data .rdi) a]; exact (hcol _ ha).1
  have hdWr : ∀ a, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat a → Wr a := fun a ha ↦ by
    rw [at_ (reg st1.data .rdi) a]; exact (hcol _ ha).2.1
  have hsRd : ∀ a, InRange (reg st1.data .rsi) (reg st1.data .rdx).toNat a → Rd a := fun a ha ↦ by
    rw [at_ (reg st1.data .rsi) a]; exact (hcol _ ha).2.2
  have hscR : ∀ a, scratchRet st1.data x.S' a → scratchRet x.m0 x.S a := fun a h ↦ by
    have e : (x.fr - BitVec.ofNat 64 x.S').toNat = x.fr.toNat - x.S' := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := x.fr.isLt
      rw [Nat.mod_eq_of_lt (by omega : x.S' < 2 ^ 64)]
      omega
    unfold scratchRet at h
    rw [hrsp, ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at h
    exact hx.scratchRet_iff.mpr (by omega)
  have hlimq : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 480 := fun q hq ↦ by
    have := List.all_eq_true.mp hlim q hq
    simpa only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using this
  have hcr : CallRule st1.data := .of (by rw [hrsp, hf]; have := hx.align; omega) hdf
  refine At2.callR hA hm hpc hW.memcpy ⟨hpre, hstk,
      ⟨hcr, h1, fun q hq ↦ Or.elim hq (fun h ↦ .inl (hdW q h)) fun h ↦ .inr (hscR q h)⟩, fun q hq ↦ hq.elim (hsRd q) fun hq ↦
      (hW.stack q (hscR q hq)).1,
    fun q hq ↦ hq.elim (hdWr q) fun hq ↦ (hW.stack q (hx.below_scratchRet (hlow q hq))).2⟩ hi (σ := σ) (res := [])
        (resM := []) (p := p) (lim := lim)
    (clim := []) (cp := [])
    (Rc := fun a ↦ scratch st1.data x.S' a ∨
      (InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat a ∧ x.Out a)) hok fun st2 ⟨hup, hdf2⟩ ↦ ?_
  obtain ⟨hc, hso, hk, hsv⟩ := Copied.of_memcpy hup hpre.2.2.1 hsc
  have hso' : SameOutside st1.data.dmem st2.data.dmem
      (fun a ↦ InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat a ∨ x.Below a) :=
    hso.mono fun a h ↦ h.imp_right (hlow a)
  have hm2 : SameOutside x.m0.dmem st2.data.dmem x.Mod := (h1.trans hso').mono fun a h ↦
    h.elim id fun h ↦ h.elim (fun h ↦ .inr (hdW a h)) fun h ↦ .inl (hx.below_scratch h)
  have rc : ∀ a, (scratch st1.data x.S' a ∨
      (InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat a ∧ x.Out a)) → x.Out a := fun a h ↦
    h.elim (fun h ↦ .inr (hlow a h)) (·.2)
  have h0B : ∀ d, (B.envAt k (gC σ [] [] (A.envAt k g st.data) d) d).regions[0]? = some (x.fr, 488) := fun _ ↦ by
    show (B.regions (gOf σ (A.envAt k g st.data)))[0]? = _
    exact regions0 hB0 (by rw [gOf_keep h17]; exact hA.fixed.base_eq)
  refine ⟨⟨hso.mono fun a h ↦ ?_, fun a h ↦ .inl (rc a h), fun r b n hb j hj hrc ↦ ?_, hk, hsv⟩,
    (fun c hc ↦ by cases hc), fresh2_none hp, hal st2 hm2, (fun q hq ↦ by rw [hbd] at hq; cases hq),
    fun a ha ↦ ?_, hP st2 hc hso' hdf2⟩
  · rcases h with h | h
    · exact .inr (.inl (.inr ⟨h, .inl (hdW a h)⟩))
    · exact .inr (.inl (.inl h))
  · exact hA.outer r b n hb (by rw [hAborn]; exact List.not_mem_nil) j hj (rc _ hrc)
  · rcases ha with ha | ha
    · refine .inl ?_
      obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
      have hq0 : q.1 = 0 ∧ q.2.2 ≤ 480 := by
        rcases List.mem_append.mp hq with h | h
        · rcases List.mem_append.mp h with h | h
          · rw [hAd, List.mem_singleton] at h; subst h; exact ⟨rfl, le_refl _⟩
          · exact hlimq q h
        · cases h
      rw [hq0.1, h0A, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [hBd]
      exact ⟨_, List.mem_singleton_self _, _, _, h0B st2.data, by simp only; omega, by simp only; omega⟩
    · exact ha.elim

/-- **A byte of a line of the claim in column `c`** is one of the claim's words. -/
theorem Ok.line_word (hx : Ok x) (hcs : x.cl.stop * 1024 ≤ x.cells) {t L c : Nat} {g : Nat → BitVec 64}
    (hl : LineG x t L g) (hc : c < 4)
    {o : Nat} (ho : o < 64) : wordsW x.y.cols 1024 x.cells x.cl (x.col c + BitVec.ofNat 64 (lineOff t L + o)) := by
  have hle := hl.line_le hcs
  have hc64 := hx.cells_lt
  have h1 := Nat.mul_le_mul_right 1024 hl.lo
  have h2 : (t + 1) * 1024 ≤ x.cl.stop * 1024 := Nat.mul_le_mul_right 1024 hl.hi
  have hL := hl.hL
  have e : colOff x.y.cols c (x.col c + BitVec.ofNat 64 (lineOff t L + o)) = lineOff t L + o := by
    unfold colOff Ctx.col
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨c, by rw [hx.ncols]; exact hc, ?_, ?_⟩ <;> rw [e] <;> simp only [lineOff] at hle ⊢ <;> omega

/-- **What a copy of `n` bytes at `q` of column `c`'s line accesses** is within `Rd` and `Wr`. -/
theorem Runs.copyIn (hx : Ok x) (hW : Runs x tr Rd Wr) (hcs : x.cl.stop * 1024 ≤ x.cells) {t L c q n : Nat}
    {g : Nat → BitVec 64}
    (hl : LineG x t L g) (hc : c < 4) (hqn : q + n ≤ 64) {d : MachineData} (hd : reg d .rdi = x.dst t L c +
    BitVec.ofNat 64 q)
    (hs : reg d .rsi = x.buf c + BitVec.ofNat 64 q) (hn : (reg d .rdx).toNat = n) : ∀ j < (reg d .rdx).toNat,
      InColumns x.y.cols x.cells (reg d .rdi + BitVec.ofNat 64 j) ∧ Wr (reg d .rdi + BitVec.ofNat 64 j) ∧
          Rd (reg d .rsi + BitVec.ofNat 64 j) :=
  fun j hj ↦ by
    have hw := hx.line_word hcs hl hc (o := q + j) (by omega)
    rw [← Nat.add_assoc] at hw
    refine ⟨by rw [hd, dst_add]; exact wordsW_col hw, by rw [hd, dst_add]; exact (hW.words _ hw).2, ?_⟩
    rw [hs, buf_add, addr_add]
    exact (hW.stack _ (hx.frame (by omega)).2.1).1

/-- **The progress after a copy by `memcpy`**, at a cut that knows the line buffer's words. -/
theorem Ok.memAt_done (hx : Ok x) (hcs : x.cl.stop * 1024 ≤ x.cells) {t L c q n : Nat}
    (hc : c < 4) (hqn : q + n ≤ 64) {B : Cut2} (hB0 : B.rs[0]? = some (17, 488)) (hw : HasBuf B)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st2 : MachineState}
    (hB : At2 k x.m0 480 x.Out NoH B P g st2) (hl : LineG x t L g) (hb : BufG x t L 8 g)
    (hdone : CopyDone x t L c q n st2.data.dmem) : x.MemAt (hiC t L c (q + n)) st2.data.dmem := by
  obtain ⟨d1, h1, hc2, hs2⟩ := hdone
  have hle := hl.line_le hcs
  have hf := hx.fr_toNat
  have := hx.rsp
  have := hx.big
  refine hx.memAt_copy hcs hl hc hqn h1 (fun i hi ↦ ?_) (hs2.mono fun a h ↦ h.imp_right fun h ↦
    hx.below_scratch h)
  have e := hc2 i hi
  rw [dst_add] at e
  have hb2 := buf_at (k := k) hB0 hw hB hb hc (i := q + i) (by omega)
  rw [e, show lineOff t L + q + i = lineOff t L + (q + i) by omega, ← hb2, ← addr_add]
  have hB' : (x.buf c + BitVec.ofNat 64 q + BitVec.ofNat 64 i).toNat = x.fr.toNat + (168 + 64 * c + (q + i)) := by
    rw [addr_add, buf_add]; exact hx.fr_add (by omega)
  refine (hs2 _ fun h ↦ ?_).symm
  rcases h with h | h
  · have hD : (x.dst t L c + BitVec.ofNat 64 q).toNat = (x.col c).toNat + (lineOff t L + q) := by
      rw [dst_add1]; exact hx.col_add hc (by omega)
    have hcN := hx.col_toNat hc
    have hap := hx.apart_fr (a := x.dst t L c + BitVec.ofNat 64 q) (n := n) (by unfold NoWrap; omega) (by omega)
      fun j hj ↦ by rw [dst_add]; exact hx.col_not_stack hc (by omega)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hD, hB'] at h
    unfold Apart at hap
    rw [hD] at hap
    omega
  · rw [hx.below_iff, hB'] at h
    omega

/-- A cut's facts replaced by others that hold. -/
theorem at2_withP {B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (h : At2 k x.m0 480 x.Out NoH B P g st) (hP : P' g st.data) :
    At2 k x.m0 480 x.Out NoH B P' g st :=
  { h with p := hP }

end

end

end ProverAsm.Layout.X64.Build.Jobs.MemoryImage
