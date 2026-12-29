module

public import ProverX64V3Clmul.Shim.StartK.WitnessDrop
public import ProverX64V3Clmul.Shim.Start.Callees.WitnessVecExec
public import ProverX64V3Clmul.Shim.Start.Callees.RHintDrop
public import ProverX64V3Clmul.DropGlue.RowSet.Spec
public import ProverAsm.Heavy

/-!
# `drop_glue::<Vec<(String, Vec<Vec<F192>>)>>` meets `WitnessVecDropSpec`

The drop frees, in order, the addresses `witnessVecFree` lists: for each element, its name's
buffer, its columns' buffers (the inner loop, `Loop.runK`, 24 bytes apart), its columns' `Vec`'s
buffer; then the outer buffer. The caller names the blocks `bl` at those addresses, so the blocks
given back are always `bl.take m`, `m` the number of addresses freed so far; the block at the next
address is the next of `bl` (`seg_map`, `take_seg`).

What the drop reads lies in blocks it frees later: an element in the outer buffer (`WC.obuf`), a
column's `Vec` in its element's columns' buffer (`WC.cbuf`), each found from `witnessVecReads` and
kept until then (`held`).

`WC.ostep` is element `j` (`b4` to `b16`, the inner loop), `WC.outer` the outer loop, `WC.s_end`
the outer buffer (`b17` to `b19`), `witness_run` the drop, `witnessVecDrop_spec` the contract.
-/

namespace ProverX64V3Clmul.Shim.Start.WitnessVecDrop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Shim.Drop ProverAsm.Model.End
open ProverX64V3Clmul.DropGlue (arrayFree vecFree ptrOf vecVecFree vecVecReads GluePre)
open ProverX64V3Clmul.Shim.Drop.Hints (ups ups_succ ups_zero)
open ProverX64V3Clmul.Shim.Drop.Prog (pF nS gS bS E LW got cz tz dz m_n m_b m_g cmp_eq_nat inc_eval
  pF_cover)
open ProverX64V3Clmul.DropGlue.RowSet (take_next)
open ProverX64V3Clmul.Field.Gf264x3F192Vec4

/-! ## Lists of blocks -/

public section

theorem arrayFree_succ (s : Nat) (p : BitVec 64) (i : Nat) (f : BitVec 64 → List (BitVec 64)) :
    arrayFree s p (i + 1) f = arrayFree s p i f ++ f (p + BitVec.ofNat 64 (s * i)) := by
  simp [arrayFree, List.range_succ]

theorem arrayFree_prefix (s : Nat) (p : BitVec 64) (f : BitVec 64 → List (BitVec 64)) {i j : Nat}
    (h : i ≤ j) : arrayFree s p i f <+: arrayFree s p j f := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j _ ih => rw [arrayFree_succ]; exact ih.trans (List.prefix_append _ _)

/-- The blocks at the addresses `X`, after those at `P`. -/
theorem seg_map {bl : List Blk} {A P X : List (BitVec 64)} (hA : bl.map (·.1) = A) (h : P ++ X <+: A) :
    ((bl.drop P.length).take X.length).map (·.1) = X := by
  obtain ⟨t, rfl⟩ := h
  rw [List.map_take, List.map_drop, hA]
  simp

theorem take_seg (bl : List Blk) (P X : List (BitVec 64)) :
    bl.take P.length ++ (bl.drop P.length).take X.length = bl.take (P ++ X).length := by
  rw [List.length_append, List.take_add]

/-- The block at the address `x`, after those at `P`. -/
theorem seg_one {bl : List Blk} {A P : List (BitVec 64)} {x : BitVec 64} (hA : bl.map (·.1) = A)
    (h : P ++ [x] <+: A) : ∃ s, (bl.drop P.length).take 1 = [(x, s)] := by
  have := seg_map hA h
  obtain ⟨b, hb, hb1⟩ := List.map_eq_singleton_iff.mp this
  exact ⟨b.2, by rw [show [x].length = 1 from rfl] at hb; rw [hb, ← hb1]⟩

/-- A block after the first `n` is in none of the first `m ≤ n`. -/
theorem notin_take {bl : List Blk} (hn : bl.Nodup) {m n k : Nat} (hm : m ≤ n) {b : Blk}
    (hb : b ∈ (bl.drop n).take k) : b ∉ bl.take m := by
  intro h
  have h1 : b ∈ bl.take n := by
    rw [show m = min m n by omega, ← List.take_take] at h
    exact List.mem_of_mem_take h
  have h2 : b ∈ bl.drop n := List.mem_of_mem_take hb
  rw [← List.take_append_drop n bl, List.nodup_append] at hn
  exact hn.2.2 b h1 b h2 rfl

theorem notin_take_mono {bl : List Blk} {m n : Nat} (hm : m ≤ n) {b : Blk} (hb : b ∉ bl.take n) :
    b ∉ bl.take m := fun h ↦ hb (by
  rw [show m = min m n by omega, ← List.take_take] at h
  exact List.mem_of_mem_take h)

theorem mem_seg {bl : List Blk} {n k : Nat} {b : Blk} (hb : b ∈ (bl.drop n).take k) : b ∈ bl :=
  List.mem_of_mem_drop (List.mem_of_mem_take hb)

end

/-! ## The value's layout -/

@[expose] public section

/-- The buffer and the length of the `Vec` at `a`. -/
abbrev bp (m0 : MachineData) (a : BitVec 64) : BitVec 64 := ptrOf m0.dmem a 1
abbrev bn (m0 : MachineData) (a : BitVec 64) : Nat := fieldOf m0.dmem a 2

/-- Element `j`, 48 bytes. -/
abbrev el (m0 : MachineData) (a : BitVec 64) (j : Nat) : BitVec 64 := bp m0 a + BitVec.ofNat 64 (48 * j)

/-- Element `j`'s columns' `Vec`, at `24`. -/
abbrev ec (m0 : MachineData) (a : BitVec 64) (j : Nat) : BitVec 64 := el m0 a j + 24#64

/-- Its buffer, its length. -/
abbrev cp (m0 : MachineData) (a : BitVec 64) (j : Nat) : BitVec 64 := ptrOf m0.dmem (ec m0 a j) 1
abbrev cn (m0 : MachineData) (a : BitVec 64) (j : Nat) : Nat := fieldOf m0.dmem (ec m0 a j) 2

/-- The addresses the first `j` elements free. -/
abbrev pre (m0 : MachineData) (a : BitVec 64) (j : Nat) : List (BitVec 64) :=
  arrayFree 48 (bp m0 a) j (elemFree m0.dmem)

/-- The addresses element `j`'s first `i` columns free. -/
abbrev colsL (m0 : MachineData) (a : BitVec 64) (j i : Nat) : List (BitVec 64) :=
  arrayFree 24 (cp m0 a j) i (vecFree m0.dmem)

/-- The addresses freed before element `j`'s column `i`. -/
abbrev cpos (m0 : MachineData) (a : BitVec 64) (j i : Nat) : List (BitVec 64) :=
  pre m0 a j ++ vecFree m0.dmem (el m0 a j) ++ colsL m0 a j i

/-- Element `j`'s column `i`'s blocks. -/
abbrev bk (m0 : MachineData) (a : BitVec 64) (bl : List Blk) (j i : Nat) : List Blk :=
  (bl.drop (cpos m0 a j i).length).take (vecFree m0.dmem (cp m0 a j + BitVec.ofNat 64 (24 * i))).length

/-- **The run's context after the pushes.** -/
structure WC [Host] (k : Nat) (rt : Runtime) (S Sf : Nat) (σ : RtState) (a : BitVec 64) (bl : List Blk)
    (m0 mp : MachineData) : Prop where
  V : Pre pF rt S σ [(a, 24)] bl m0
  P : Pushed pF rt S σ m0 mp
  hp : Placed ProverX64V3Clmul.Field.Gf264x3F192Vec4.code k
  hdk : DfKept
  hfree : FreeSpec rt Sf
  hSf : Sf ≤ S
  addrs : bl.map (·.1) = witnessVecFree m0.dmem a
  ok : WitnessVecOk m0.dmem a
  pos : ∀ b ∈ bl, 0 < b.2
  reads : ∀ r ∈ witnessVecReads m0.dmem a, ∃ b ∈ bl, Within r.1 r.2 b.1 b.2

/-- **At element `j`** (`b4`): the first `j` elements' blocks given back, R13 the index, RBP
`free`, the buffer, the `Vec`'s address and its length in the frame. -/
structure OAt [Host] (rt : Runtime) (S : Nat) (σ : RtState) (a : BitVec 64) (bl : List Blk)
    (m0 mp : MachineData) (j : Nat) (st : MachineState) : Prop where
  tail : Tail pF rt S σ bl m0 mp (bl.take (pre m0 a j).length) st
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 j
  rbp : st.data.regs.get64 .rbp = (Kraken.label! "free").toBitVec
  l8 : LW m0 st.data.dmem 8 (fieldOf m0.dmem a 1)
  l16 : LW m0 st.data.dmem 16 a.toNat
  l24 : LW m0 st.data.dmem 24 (bn m0 a)
  lt : j < bn m0 a

/-- **At the end** (`b17`): every element's blocks given back, the buffer and the `Vec`'s address
in the frame. -/
structure EAt [Host] (rt : Runtime) (S : Nat) (σ : RtState) (a : BitVec 64) (bl : List Blk)
    (m0 mp : MachineData) (st : MachineState) : Prop where
  tail : Tail pF rt S σ bl m0 mp (bl.take (pre m0 a (bn m0 a)).length) st
  l8 : LW m0 st.data.dmem 8 (fieldOf m0.dmem a 1)
  l16 : LW m0 st.data.dmem 16 a.toNat

/-- The inner loop: RBX the cursor, R12 the count, RBP `free`; R13, R14, R15 and RBP kept. -/
def wL (k : Nat) : Loop where
  cur := .rbx
  cnt := .r12
  fr := .rbp
  ks := [.r13, .r14, .r15, .rbp]
  bA := b10
  bB := b11
  bC := b12
  bD := b9
  kA := k + b10Offset
  kD := k + b9Offset
  kE := k + b14Offset
  lD := label_8
  lE := label_9

end

/-! ## Addresses and words -/

public section

theorem witnessVecFree_eq (m0 : MachineData) (a : BitVec 64) :
    witnessVecFree m0.dmem a = pre m0 a (bn m0 a) ++ vecFree m0.dmem a := rfl

theorem elemFree_eq (m0 : MachineData) (a : BitVec 64) (j : Nat) :
    elemFree m0.dmem (el m0 a j) =
      vecFree m0.dmem (el m0 a j) ++ (colsL m0 a j (cn m0 a j) ++ vecFree m0.dmem (ec m0 a j)) := rfl

theorem pre_succ (m0 : MachineData) (a : BitVec 64) (j : Nat) :
    pre m0 a (j + 1) = pre m0 a j ++ elemFree m0.dmem (el m0 a j) :=
  arrayFree_succ _ _ _ _

/-- Element `j`'s addresses, in the value's. -/
theorem elem_pfx (m0 : MachineData) (a : BitVec 64) {j : Nat} (hj : j < bn m0 a) :
    pre m0 a j ++ elemFree m0.dmem (el m0 a j) <+: witnessVecFree m0.dmem a := by
  rw [← pre_succ, witnessVecFree_eq]
  exact (arrayFree_prefix _ _ _ hj).trans (List.prefix_append _ _)

/-- Element `j`'s column `i`'s address, in the value's. -/
theorem col_pfx (m0 : MachineData) (a : BitVec 64) {j i : Nat} (hj : j < bn m0 a) (hi : i < cn m0 a j) :
    cpos m0 a j i ++ vecFree m0.dmem (cp m0 a j + BitVec.ofNat 64 (24 * i)) <+:
      witnessVecFree m0.dmem a := by
  refine List.IsPrefix.trans ?_ (elem_pfx m0 a hj)
  simp only [elemFree_eq, cpos, List.append_assoc]
  refine (List.prefix_append_right_inj _).mpr ((List.prefix_append_right_inj _).mpr ?_)
  show arrayFree 24 (cp m0 a j) i (vecFree m0.dmem) ++ vecFree m0.dmem (cp m0 a j + BitVec.ofNat 64 (24 * i)) <+: _
  rw [← arrayFree_succ]
  exact (arrayFree_prefix _ _ _ hi).trans (List.prefix_append _ _)

/-- Element `j`'s columns' buffer's address, in the value's. -/
theorem cbuf_pfx (m0 : MachineData) (a : BitVec 64) {j : Nat} (hj : j < bn m0 a) :
    cpos m0 a j (cn m0 a j) ++ vecFree m0.dmem (ec m0 a j) <+: witnessVecFree m0.dmem a := by
  simpa only [elemFree_eq, cpos, List.append_assoc] using elem_pfx m0 a hj

/-- The addresses before element `j + 1`. -/
theorem cpos_zero (m0 : MachineData) (a : BitVec 64) (j : Nat) :
    cpos m0 a j 0 = pre m0 a j ++ vecFree m0.dmem (el m0 a j) := List.append_nil _

theorem cpos_end (m0 : MachineData) (a : BitVec 64) (j : Nat) :
    cpos m0 a j (cn m0 a j) ++ vecFree m0.dmem (ec m0 a j) = pre m0 a (j + 1) := by
  simp only [pre_succ, elemFree_eq, cpos, List.append_assoc]

/-- The inner loop's blocks, given back so far. -/
theorem bk_ups (m0 : MachineData) (a : BitVec 64) (bl : List Blk) (j : Nat) :
    ∀ i, bl.take (cpos m0 a j 0).length ++ ups (bk m0 a bl j) i = bl.take (cpos m0 a j i).length
  | 0 => by rw [ups_zero, List.append_nil]
  | i + 1 => by
    rw [ups_succ, ← List.append_assoc, bk_ups m0 a bl j i, bk, take_seg]
    simp only [cpos, colsL, arrayFree_succ, List.append_assoc]

theorem vecFree_nil {d : DataMem} {x : BitVec 64} (h : fieldOf d x 0 = 0) : vecFree d x = [] := by
  simp [vecFree, h]

theorem vecFree_one {d : DataMem} {x : BitVec 64} (h : fieldOf d x 0 ≠ 0) : vecFree d x = [ptrOf d x 1] := by
  simp [vecFree, h]

/-- Element `j`'s address from the index and the buffer. -/
theorem wAddr_eval [Kraken.Labels] {env : Env} {p : BitVec 64} {j : Nat} (h0 : env.load 0 8 8 = p)
    (h13 : env.regs .r13 = BitVec.ofNat 64 j) : wAddr.eval env = p + BitVec.ofNat 64 (48 * j) := by
  show BinOp.apply .add .W64 (env.load 0 8 8) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (env.regs .r13)
    (BinOp.apply .mul .W64 (env.regs .r13) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4)) = _
  have hc : shiftCount .W64 (BitVec.ofNat 64 4) = 4 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, h0, h13, hc]
  rw [BitVec.ofNat_mul_ofNat, BitVec.ofNat_add_ofNat]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod,
    show (j + j * 2) * 2 ^ 4 = 48 * j by omega]

/-- The cursor at the first column. -/
theorem add8 (x : BitVec 64) :
    BinOp.apply .add .W64 x (BitVec.ofNat 64 8) = Loop.wk 24 x 0 + BitVec.ofInt 64 8 := by
  simp only [BinOp.apply, low_W64, ext_W64, Loop.wk, Nat.mul_zero]
  rw [show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 by decide, show BitVec.ofNat 64 0 = 0#64 from rfl,
    BitVec.add_zero]

/-- A field of the columns' `Vec`, a word of the element. -/
theorem ec_field (d : DataMem) (x : BitVec 64) (i : Nat) :
    fieldOf d (x + 24#64) i = wordOf d (x + BitVec.ofNat 64 (24 + 8 * i)) 8 := by
  unfold fieldOf
  rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, add_add_ofNat]

/-- A field of the element, its word. -/
theorem el_field (d : DataMem) (x : BitVec 64) (i : Nat) :
    fieldOf d x i = wordOf d (x + BitVec.ofNat 64 (8 * i)) 8 := rfl

end

/-! ## The blocks the drop reads -/

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {a : BitVec 64} {bl : List Blk}
  {m0 mp : MachineData} {st : MachineState}

/-- A block holding a read of a block `c` not yet given back is not given back. -/
theorem held {objs : List Blk} (V : Pre pF rt S σ objs bl m0) {D : List Blk} (hD : D <+: bl) {c : Blk}
    (hc : c ∈ bl) (hcD : c ∉ D) (hpos : 0 < c.2) {b : Blk} (hb : b ∈ bl) {x : BitVec 64} {n : Nat}
    (hn : 0 < n) (hw : Within x n b.1 b.2) (hx : c.1 = x) : b ∉ D := fun hbd ↦
  V.blk_not_blocks hD hc hcD (a := x) (by rw [← hx]; unfold InRange; rw [BitVec.sub_self]; exact hpos)
    ⟨b, hbd, by have := hw.inRange (V.blk hb).2.2 (i := 0) hn; rwa [BitVec.add_zero] at this⟩

section
variable (C : WC k rt S Sf σ a bl m0 mp)
include C

theorem WC.lbl {l : Label} {j : Nat} (hl : ProverX64V3Clmul.Field.Gf264x3F192Vec4.code[j]? = some (.label l)) : Kraken.label! l = Host.addrOf (k + j) :=
  C.hp.label hl

theorem WC.inc {bt : List Directive} {o : Nat} (h : bt.IsInfixAt ProverX64V3Clmul.Field.Gf264x3F192Vec4.code o) (hne : bt ≠ []) :
    bt.IsInfixAt Host.prog (k + o) :=
  h.trans C.hp.1 hne

/-- **The outer buffer**, with elements: a block of `bl` not given back before the end, holding
them. -/
theorem WC.obuf (hn : 0 < bn m0 a) : ∃ b ∈ bl, (∀ m ≤ (pre m0 a (bn m0 a)).length, b ∉ bl.take m) ∧
    Within (bp m0 a) (48 * bn m0 a) b.1 b.2 := by
  have hn' : ¬ fieldOf m0.dmem a 2 = 0 := Nat.pos_iff_ne_zero.mp hn
  obtain ⟨b, hb, hw⟩ := C.reads (bp m0 a, 48 * bn m0 a) (List.mem_append_left _ (by simp [hn']))
  have hcap : fieldOf m0.dmem a 0 ≠ 0 := by have := C.ok.1; unfold DropGlue.VecOk at this; omega
  have hpf : pre m0 a (bn m0 a) ++ [bp m0 a] <+: witnessVecFree m0.dmem a :=
    ⟨[], by rw [List.append_nil, witnessVecFree_eq, vecFree_one hcap]⟩
  obtain ⟨s, hs⟩ := seg_one C.addrs hpf
  have hcm : (bp m0 a, s) ∈ bl := mem_seg (n := (pre m0 a (bn m0 a)).length) (k := 1) (by rw [hs]; simp)
  have hcd : (bp m0 a, s) ∉ bl.take (pre m0 a (bn m0 a)).length :=
    notin_take C.V.nodup (Nat.le_refl _) (by rw [hs]; simp)
  have hbd := held C.V (List.take_prefix _ _) hcm hcd (C.pos _ hcm) hb (by omega) hw rfl
  exact ⟨b, hb, fun m hm ↦ notin_take_mono hm hbd, hw⟩

/-- **Element `j`'s columns' buffer**, with columns: a block of `bl` not given back before it,
holding them. -/
theorem WC.cbuf {j : Nat} (hj : j < bn m0 a) (hc : 0 < cn m0 a j) :
    ∃ b ∈ bl, (∀ m ≤ (cpos m0 a j (cn m0 a j)).length, b ∉ bl.take m) ∧
      Within (cp m0 a j) (24 * cn m0 a j) b.1 b.2 := by
  have hc' : ¬ fieldOf m0.dmem (ptrOf m0.dmem a 1 + BitVec.ofNat 64 (48 * j) + 24#64) 2 = 0 :=
    Nat.pos_iff_ne_zero.mp hc
  obtain ⟨b, hb, hw⟩ := C.reads (cp m0 a j, 24 * cn m0 a j) (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, by simp [vecVecReads, hc']⟩))
  have hcap : fieldOf m0.dmem (ptrOf m0.dmem a 1 + BitVec.ofNat 64 (48 * j) + 24#64) 0 ≠ 0 := by
    have := C.ok.2 j hj; unfold DropGlue.VecOk at this; omega
  have hpf := cbuf_pfx m0 a hj
  rw [vecFree_one hcap] at hpf
  obtain ⟨s, hs⟩ := seg_one C.addrs hpf
  have hcm : (cp m0 a j, s) ∈ bl := mem_seg (n := (cpos m0 a j (cn m0 a j)).length) (k := 1) (by rw [hs]; simp)
  have hcd : (cp m0 a j, s) ∉ bl.take (cpos m0 a j (cn m0 a j)).length :=
    notin_take C.V.nodup (Nat.le_refl _) (by rw [hs]; simp)
  have hbd := held C.V (List.take_prefix _ _) hcm hcd (C.pos _ hcm) hb (by omega) hw rfl
  exact ⟨b, hb, fun m hm ↦ notin_take_mono hm hbd, hw⟩

/-- Element `j`'s word at `o`, before the outer buffer is given back. -/
theorem WC.eword {m : Nat} (T : Tail pF rt S σ bl m0 mp (bl.take m) st) (hm : m ≤ (pre m0 a (bn m0 a)).length)
    {j : Nat} (hj : j < bn m0 a) {o : Nat} (ho : o + 8 ≤ 48) :
    wordOf st.data.dmem (el m0 a j + BitVec.ofNat 64 o) 8 = wordOf m0.dmem (el m0 a j + BitVec.ofNat 64 o) 8 := by
  obtain ⟨b, hb, hbn, hw⟩ := C.obuf (by omega)
  refine T.wordOf_blk C.V C.P hb (hbn m hm) ?_
  rw [add_add_ofNat]
  exact (within_add (hw.noWrap (C.V.blk hb).2.2) (by omega) (by decide)).trans hw

/-- A word of element `j`'s columns' `Vec`, loaded from the element, before the outer buffer is given
back. -/
theorem WC.ecload {m : Nat} (T : Tail pF rt S σ bl m0 mp (bl.take m) st)
    (hm : m ≤ (pre m0 a (bn m0 a)).length) {j : Nat} (hj : j < bn m0 a) {o i : Nat} (ho : o = 24 + 8 * i)
    (hi : i < 3) :
    (E m0 st.data [(el m0 a j, 48)] 0).load 1 o 8 = BitVec.ofNat 64 (fieldOf m0.dmem (ec m0 a j) i) := by
  subst ho
  rw [load_rest (r := 0) rfl, C.eword T hm hj (by omega), ec_field]

/-- Element `j`'s 48 bytes, the frame apart, before the outer buffer is given back. -/
theorem WC.eArea {m : Nat} (T : Tail pF rt S σ bl m0 mp (bl.take m) st)
    (hm : m ≤ (pre m0 a (bn m0 a)).length) {j : Nat} (hj : j < bn m0 a) :
    (Mapped st.data.dmem (el m0 a j) 48 ∧ NoWrap (el m0 a j) 48) ∧
      Apart (frm pF m0).1 (frm pF m0).2 (el m0 a j) 48 := by
  obtain ⟨b, hb, hbn, hw⟩ := C.obuf (by omega)
  exact C.V.area_blk (T.kept C.P) hb (hbn m hm) ((within_add (hw.noWrap (C.V.blk hb).2.2) (by omega) (by decide)).trans hw)
    (by decide)

theorem WC.frmOk {d : List Blk} (T : Tail pF rt S σ bl m0 mp d st) :
    Mapped st.data.dmem (frm pF m0).1 (frm pF m0).2 ∧ NoWrap (frm pF m0).1 (frm pF m0).2 :=
  ⟨C.V.frm_mapped (T.kept C.P), C.V.frm_noWrap⟩

theorem WC.gotArea {d : List Blk} (T : Tail pF rt S σ bl m0 mp d st) :
    (Mapped st.data.dmem got.1 got.2 ∧ NoWrap got.1 got.2) ∧ Apart (frm pF m0).1 (frm pF m0).2 got.1 got.2 :=
  C.V.area_got (T.kept C.P)

theorem WC.got_byte {d : List Blk} (T : Tail pF rt S σ bl m0 mp d st) {j : Nat} (hj : j < 8) :
    st.data.dmem.get? (gotAddr "free" + BitVec.ofNat 64 j) = some (byteOf (Kraken.label! "free").toBitVec j) :=
  RHintDrop.got_byteT C.V C.P T hj

end

/-! ## The start states' matches -/

section
variable [Kraken.Labels] {m : MachineData} (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 pF.P) (ret : BitVec 64)
include hr

omit [Host] in
theorem m_w {e : BitVec 64} (he : wAddr.eval (E m0 m [(e, 48)] ret) = e) : Match (E m0 m [(e, 48)] ret) wS m :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hr.trans frm8.symm, trivial⟩ trivial trivial
    ⟨he.trans (BitVec.add_zero _).symm, trivial⟩

omit [Host] in
theorem m_x {e : BitVec 64} (h14 : m.regs.get64 .r14 = e)
    (hbp : m.regs.get64 .rbp = (Kraken.label! "free").toBitVec) : Match (E m0 m [(e, 48)] ret) xS m :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hr.trans frm8.symm, h14.trans (BitVec.add_zero _).symm, hbp, trivial⟩
    trivial trivial trivial

omit [Host] in
theorem m_t (h16 : LW m0 m.dmem 16 a.toNat)
    (hg : ∀ j < 8, m.dmem.get? (gotAddr "free" + BitVec.ofNat 64 j) =
      some (byteOf (Kraken.label! "free").toBitVec j)) :
    Match (E m0 m [(a, 24), got] ret) tS m :=
  m_got ret (r := 1) (match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hr.trans frm8.symm, trivial⟩ trivial
    trivial ⟨(load_frame h16).trans (BitVec.add_zero _).symm, (BitVec.add_zero _).symm, trivial⟩) rfl hg

end

end

/-! ## Element `j` -/

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {a : BitVec 64} {bl : List Blk}
  {m0 mp : MachineData} {st : MachineState}

section
variable (C : WC k rt S Sf σ a bl m0 mp)
include C

theorem WC.wL_ok : (wL k).OkK pF 24 where
  hA := C.inc b10_in_code (List.cons_ne_nil _ _)
  hB := by
    have e : (wL k).kA + (wL k).bA.length = k + b11Offset := by
      simp only [wL]; have := b10_next; omega
    rw [e]; exact C.inc b11_in_code (List.cons_ne_nil _ _)
  hC := by
    have e : (wL k).kA + (wL k).bA.length + (wL k).bB.length = k + b12Offset := by
      simp only [wL]; have := b10_next; have := b11_next; omega
    rw [e]; exact C.inc b12_in_code (List.cons_ne_nil _ _)
  hD := C.inc b9_in_code (List.cons_ne_nil _ _)
  next := by show k + b9Offset + b9.length = k + b10Offset; rw [Nat.add_assoc, b9_next]
  lD := by show Kraken.label! label_8 = _; rw [C.lbl label_8_at, w_label_8_eq]; rfl
  lE := by show Kraken.label! label_9 = _; rw [C.lbl label_9_at, w_label_9_eq]; rfl
  xA := ⟨_, wq10_exit ▸ wq10.run, wq10_mem, wq10_keep⟩
  xB := ⟨_, wq11_exit ▸ wq11.run, wq11_mem, wq11_regs.1, wq11_keeps, wq11_regs.2⟩
  xC := ⟨_, wq12_exit ▸ wq12.run, wq12_mem, wq12_keep⟩
  xD := ⟨_, wq9_exit ▸ wq9.run, wq9_mem, wq9_regs.1, wq9_regs.2, wq9_keep⟩
  saved := by simp only [wL]; decide

/-- **`b3`**: the index moved on; the next element, or the end after the last. -/
theorem WC.o3 {j : Nat} (T : Tail pF rt S σ bl m0 mp (bl.take (pre m0 a (j + 1)).length) st)
    (h13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 j)
    (hbp : st.data.regs.get64 .rbp = (Kraken.label! "free").toBitVec)
    (l8 : LW m0 st.data.dmem 8 (fieldOf m0.dmem a 1)) (l16 : LW m0 st.data.dmem 16 a.toNat)
    (l24 : LW m0 st.data.dmem 24 (bn m0 a)) (hj : j < bn m0 a)
    (hpc : st.pc = Host.addrOf (k + b3Offset)) {R : MachineState → Prop}
    (next : ∀ st', OAt rt S σ a bl m0 mp (j + 1) st' → st'.pc = Host.addrOf (k + b4Offset) →
      Eventually (step1 Host.exe) R st')
    (done : ∀ st', EAt rt S σ a bl m0 mp st' → st'.pc = Host.addrOf (k + b17Offset) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hrsp, hr13, hkbp⟩ := wq3_regs
  refine T.test C.hdk (C.inc b3_in_code (List.cons_ne_nil _ _)) (wq3_exit ▸ wq3.run) (wf0 (ret := 0) (C.frmOk T))
    (m_n T.rsp 0) rfl wq3_mem ⟨hrsp.trans (by decide), by decide⟩ hpc fun st1 T1 hm1 hd1 hpc1 ↦ ?_
  have hlt2 : bn m0 a < 2 ^ 64 := fieldOf_lt _ _ _
  have hc : (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .r13) (.lit 1)) (.load 0 24 8)).eval
      (E m0 st.data [] 0) = decide (j + 1 = bn m0 a) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 1))
      ((E m0 st.data [] 0).load 0 24 8) = _
    rw [h13, inc_eval, load_frameN l24, cmp_eq_nat (by omega) hlt2]
  have h13' : st1.data.regs.get64 .r13 = BitVec.ofNat 64 (j + 1) := by
    rw [hm1.regs _ _ hr13]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 1) = _
    rw [h13, inc_eval]
  have hbp' : st1.data.regs.get64 .rbp = _ := (hm1.regs .rbp _ hkbp).trans hbp
  have hl : ∀ {o v}, LW m0 st.data.dmem o v → LW m0 st1.data.dmem o v := fun h ↦ by unfold LW; rw [hd1]; exact h
  rw [hc] at hpc1
  by_cases he : j + 1 = bn m0 a
  · simp only [he, decide_true, ↓reduceIte, C.lbl label_12_at, w_label_12_eq] at hpc1
    exact done st1 ⟨by rw [← he]; exact T1, hl l8, hl l16⟩ hpc1
  · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b3_next] at hpc1
    exact next st1 ⟨T1, h13', hbp', hl l8, hl l16, hl l24, by omega⟩ hpc1

/-- **`b14` to `b16`**: element `j`'s columns' buffer freed if its capacity is not zero; then `b3`. -/
theorem WC.o14 {j : Nat}
    (T : Tail pF rt S σ bl m0 mp (bl.take (cpos m0 a j (cn m0 a j)).length) st)
    (h13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 j) (h14 : st.data.regs.get64 .r14 = el m0 a j)
    (h15 : st.data.regs.get64 .r15 = cp m0 a j)
    (hbp : st.data.regs.get64 .rbp = (Kraken.label! "free").toBitVec)
    (l8 : LW m0 st.data.dmem 8 (fieldOf m0.dmem a 1)) (l16 : LW m0 st.data.dmem 16 a.toNat)
    (l24 : LW m0 st.data.dmem 24 (bn m0 a)) (hj : j < bn m0 a)
    (hpc : st.pc = Host.addrOf (k + b14Offset)) {R : MachineState → Prop}
    (next : ∀ st', OAt rt S σ a bl m0 mp (j + 1) st' → st'.pc = Host.addrOf (k + b4Offset) →
      Eventually (step1 Host.exe) R st')
    (done : ∀ st', EAt rt S σ a bl m0 mp st' → st'.pc = Host.addrOf (k + b17Offset) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hle : (cpos m0 a j (cn m0 a j)).length ≤ (pre m0 a (bn m0 a)).length := by
    have h1 : cpos m0 a j (cn m0 a j) <+: pre m0 a (j + 1) := by
      rw [← cpos_end]; exact List.prefix_append _ _
    exact (h1.trans (arrayFree_prefix _ _ _ hj)).length_le
  have hwf := wf1 (ret := 0) (a := (el m0 a j, 48)) (C.frmOk T) (C.eArea T hle hj)
  have hm := m_x T.rsp 0 h14 hbp
  obtain ⟨hrsp, hrbp, hkp⟩ := wq14_regs
  refine T.test C.hdk (C.inc b14_in_code (List.cons_ne_nil _ _)) (wq14_exit ▸ wq14.run) hwf hm rfl wq14_mem
    ⟨hrsp.trans (by decide), by decide⟩ hpc fun st1 T1 hm1 hd1 hpc1 ↦ ?_
  have hc : (cz 1 24).eval (E m0 st.data [(el m0 a j, 48)] 0) = decide (fieldOf m0.dmem (ec m0 a j) 0 = 0) := by
    show CmpOp.apply .eq .W64 ((E m0 st.data [(el m0 a j, 48)] 0).load 1 24 8) (BitVec.ofNat 64 0) = _
    rw [C.ecload T hle hj (o := 24) (i := 0) rfl (by decide), eq0, toNat_field]
  have hk1 : ∀ r ∈ [Reg64.r13, .r15], st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ hm1.regs r _ (hkp r hr)
  have hbp1 : st1.data.regs.get64 .rbp = (Kraken.label! "free").toBitVec := hm1.regs _ _ hrbp
  have h131 := (hk1 .r13 (by simp)).trans h13
  have hl : ∀ {o v}, LW m0 st.data.dmem o v → LW m0 st1.data.dmem o v := fun h ↦ by unfold LW; rw [hd1]; exact h
  rw [hc] at hpc1
  by_cases h0 : fieldOf m0.dmem (ec m0 a j) 0 = 0
  · simp only [h0, decide_true, ↓reduceIte, C.lbl label_11_at, w_label_11_eq] at hpc1
    refine C.o3 (j := j) ?_ h131 hbp1 (hl l8) (hl l16) (hl l24) hj hpc1 next done
    rw [← cpos_end, vecFree_nil h0, List.append_nil]
    exact T1
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b14_next] at hpc1
  -- `b15`: the buffer freed; `b16`: on to `b3`.
  have hpf := cbuf_pfx m0 a hj
  rw [vecFree_one h0] at hpf
  obtain ⟨b, r, hsplit, hb1, htk⟩ := take_next C.addrs hpf
  have hwf2 := wf0 (ret := (Host.addrOf (k + b15Offset + b15.length)).toBitVec) (C.frmOk T1)
  refine T1.call C.V C.P C.hdk C.hSf C.hfree (b := b) (C.inc b15_in_code (List.cons_ne_nil _ _))
    (wq15_exit ▸ wq15.run) hwf2 rfl (m_b T1.rsp _ hbp1) rfl rfl wq15_mem wq15_regs.1 wq15_keeps wq15_regs.2
    (((hk1 .r15 (by simp)).trans h15).trans hb1.symm) hpc1 (r := r)
    ⟨[], by rw [List.append_nil]; exact hsplit⟩ fun st3 T3 hpc3 hsv hloc ↦ ?_
  rw [← htk, ← vecFree_one h0, cpos_end] at T3
  rw [Nat.add_assoc, b15_next] at hpc3
  have hl3 : ∀ {o v}, 8 ≤ o → o + 8 ≤ 32 → LW m0 st1.data.dmem o v → LW m0 st3.data.dmem o v :=
    fun h8 hle h ↦ (C.V.loc_word hloc h8 hle).trans h
  refine T3.jump C.hdk (C.inc b16_in_code (List.cons_ne_nil _ _)) (wq16_exit ▸ wq16.run)
    (wf0 (ret := 0) (C.frmOk T3)) (m_n T3.rsp 0) rfl wq16_mem ⟨wq16_regs .rsp (by simp), by decide⟩ hpc3
    fun st4 T4 hm4 hd4 hpc4 ↦ ?_
  rw [C.lbl label_11_at, w_label_11_eq] at hpc4
  have hs : ∀ r ∈ oRegs, (nS.reg r).isSome = true := by decide
  have hk4 : ∀ r, r ∈ oRegs → calleeSaved r = true → st4.data.regs.get64 r = st1.data.regs.get64 r :=
    fun r hr hc ↦ (reg_kept (m_n T3.rsp 0) hm4 (wq16_regs r hr) (hs r hr)).trans (hsv r hc)
  have hl4 : ∀ {o v}, 8 ≤ o → o + 8 ≤ 32 → LW m0 st.data.dmem o v → LW m0 st4.data.dmem o v :=
    fun h8 hle h ↦ by unfold LW; rw [hd4]; exact hl3 h8 hle (hl h)
  exact C.o3 (j := j) T4 ((hk4 .r13 (by simp) rfl).trans h131) ((hk4 .rbp (by simp) rfl).trans hbp1)
    (hl4 (by decide) (by decide) l8) (hl4 (by decide) (by decide) l16) (hl4 (by decide) (by decide) l24)
    hj hpc4 next done

/-- **`b6`, `b7` and the inner loop**: element `j`'s columns' buffers freed; then `b14`. -/
theorem WC.o6 {j : Nat}
    (T : Tail pF rt S σ bl m0 mp (bl.take (cpos m0 a j 0).length) st)
    (h13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 j) (h14 : st.data.regs.get64 .r14 = el m0 a j)
    (hbp : st.data.regs.get64 .rbp = (Kraken.label! "free").toBitVec)
    (l8 : LW m0 st.data.dmem 8 (fieldOf m0.dmem a 1)) (l16 : LW m0 st.data.dmem 16 a.toNat)
    (l24 : LW m0 st.data.dmem 24 (bn m0 a)) (hj : j < bn m0 a)
    (hpc : st.pc = Host.addrOf (k + b6Offset)) {R : MachineState → Prop}
    (next : ∀ st', OAt rt S σ a bl m0 mp (j + 1) st' → st'.pc = Host.addrOf (k + b4Offset) →
      Eventually (step1 Host.exe) R st')
    (done : ∀ st', EAt rt S σ a bl m0 mp st' → st'.pc = Host.addrOf (k + b17Offset) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hle0 : (cpos m0 a j 0).length ≤ (pre m0 a (bn m0 a)).length := by
    have h1 : cpos m0 a j 0 <+: pre m0 a (j + 1) := by
      rw [← cpos_end]
      refine List.IsPrefix.trans ?_ (List.prefix_append _ _)
      exact (List.prefix_append_right_inj _).mpr (arrayFree_prefix _ _ _ (Nat.zero_le _))
    exact (h1.trans (arrayFree_prefix _ _ _ hj)).length_le
  have hwf := wf1 (ret := 0) (a := (el m0 a j, 48)) (C.frmOk T) (C.eArea T hle0 hj)
  have hm := m_x T.rsp 0 h14 hbp
  obtain ⟨hrsp, hr15, hr12, hrbp, hr13, hr14⟩ := wq6_regs
  refine T.test C.hdk (C.inc b6_in_code (List.cons_ne_nil _ _)) (wq6_exit ▸ wq6.run) hwf hm rfl wq6_mem
    ⟨hrsp.trans (by decide), by decide⟩ hpc fun st1 T1 hm1 hd1 hpc1 ↦ ?_
  have hc : (tz 1 40).eval (E m0 st.data [(el m0 a j, 48)] 0) = decide (cn m0 a j = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((E m0 st.data [(el m0 a j, 48)] 0).load 1 40 8)
      ((E m0 st.data [(el m0 a j, 48)] 0).load 1 40 8)) (BitVec.ofNat 64 0) = _
    rw [C.ecload T hle0 hj (o := 40) (i := 2) rfl (by decide), and_self_eq0, toNat_field]
  have h15 : st1.data.regs.get64 .r15 = cp m0 a j :=
    (hm1.regs _ _ hr15).trans (C.ecload T hle0 hj (o := 32) (i := 1) rfl (by decide))
  have h12 : st1.data.regs.get64 .r12 = BitVec.ofNat 64 (cn m0 a j) :=
    (hm1.regs _ _ hr12).trans (C.ecload T hle0 hj (o := 40) (i := 2) rfl (by decide))
  have hbp1 : st1.data.regs.get64 .rbp = (Kraken.label! "free").toBitVec := hm1.regs _ _ hrbp
  have h131 : st1.data.regs.get64 .r13 = BitVec.ofNat 64 j := (hm1.regs _ _ hr13).trans h13
  have h141 : st1.data.regs.get64 .r14 = el m0 a j := by
    rw [hm1.regs _ _ hr14]
    show el m0 a j + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hl : ∀ {o v}, LW m0 st.data.dmem o v → LW m0 st1.data.dmem o v := fun h ↦ by unfold LW; rw [hd1]; exact h
  rw [hc] at hpc1
  by_cases h0 : cn m0 a j = 0
  · simp only [h0, decide_true, ↓reduceIte, C.lbl label_9_at, w_label_9_eq] at hpc1
    exact C.o14 (j := j) (by rw [h0]; exact T1) h131 h141 h15 hbp1 (hl l8) (hl l16) (hl l24) hj hpc1 next done
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b6_next] at hpc1
  -- `b7`: the cursor at the first column.
  obtain ⟨hrsp7, hbx7, hk7⟩ := wq7_regs
  refine T1.jump C.hdk (C.inc b7_in_code (List.cons_ne_nil _ _)) (wq7_exit ▸ wq7.run)
    (wf0 (ret := 0) (C.frmOk T1)) (m_n T1.rsp 0) rfl wq7_mem ⟨hrsp7.trans (by decide), by decide⟩ hpc1
    fun st2 T2 hm2 hd2 hpc2 ↦ ?_
  rw [C.lbl label_6_at, w_label_6_eq] at hpc2
  have hk2 : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], st2.data.regs.get64 r = st1.data.regs.get64 r :=
    fun r hr ↦ hm2.regs r _ (hk7 r hr)
  -- The inner loop.
  have hn : cn m0 a j < 2 ^ 64 := fieldOf_lt _ _ _
  obtain ⟨bc, hbc, hbcn, hwc⟩ := C.cbuf hj (Nat.pos_of_ne_zero h0)
  refine Loop.runK C.V C.P C.hdk C.hSf C.hfree C.wL_ok (kv := fun r ↦ st2.data.regs.get64 r)
    (L0 := fun x ↦ st2.data.dmem.get? x) (bk := bk m0 a bl j) (w0 := cp m0 a j) (n := cn m0 a j)
    (d0 := bl.take (cpos m0 a j 0).length) (by rw [bk_ups]; exact List.take_prefix _ _)
    (fun i hi ↦ ⟨bc, hbc, by rw [bk_ups]; exact hbcn _ (Nat.le_refl _),
      (within_add (hwc.noWrap (C.V.blk hbc).2.2) (by omega) (by decide)).trans hwc⟩)
    (fun i hi ↦ ⟨fun hz ↦ by
      have hz' : fieldOf m0.dmem (cp m0 a j + BitVec.ofNat 64 (24 * i)) 0 = 0 := hz
      show (_ : List Blk).take (vecFree m0.dmem (cp m0 a j + BitVec.ofNat 64 (24 * i))).length = []
      rw [vecFree_nil hz']; rfl, fun hz ↦ by
      have hz' : fieldOf m0.dmem (cp m0 a j + BitVec.ofNat 64 (24 * i)) 0 ≠ 0 := hz
      have hpf := col_pfx m0 a hj hi
      rw [vecFree_one hz'] at hpf
      obtain ⟨s, hs⟩ := seg_one C.addrs hpf
      refine ⟨s, ?_⟩
      show (_ : List Blk).take (vecFree m0.dmem (cp m0 a j + BitVec.ofNat 64 (24 * i))).length = _
      rw [vecFree_one hz']
      exact hs⟩)
    hn _ 0 st2 rfl ⟨by rw [ups_zero, List.append_nil]; exact T2, ?_, ?_, ?_, ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
      Nat.pos_of_ne_zero h0⟩ hpc2 fun st3 T3 K3 hpc3 ↦ ?_
  · show st2.data.regs.get64 .rbx = _
    rw [hm2.regs _ _ hbx7]
    show BinOp.apply .add .W64 (st1.data.regs.get64 .r15) (BitVec.ofNat 64 8) = _
    rw [h15, add8]
  · show st2.data.regs.get64 .r12 = _
    rw [hk2 .r12 (by simp), h12, Nat.sub_zero]
  · show st2.data.regs.get64 .rbp = _
    rw [hk2 .rbp (by simp), hbp1]
  · rw [bk_ups] at T3
    have hkv : ∀ r ∈ [Reg64.r13, .r14, .r15, .rbp], st3.data.regs.get64 r = st1.data.regs.get64 r :=
      fun r hr ↦ (K3.1 r (by simpa [wL] using hr)).trans (hk2 r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl | rfl | rfl | rfl <;> simp))
    have hl3 : ∀ {o v}, 8 ≤ o → o + 8 ≤ 32 → LW m0 st.data.dmem o v → LW m0 st3.data.dmem o v :=
      fun h8 hle h ↦ by
        unfold LW
        rw [C.V.loc_word (d := st2.data.dmem) K3.2 h8 hle, hd2]
        exact hl h
    exact C.o14 (j := j) T3 ((hkv .r13 (by simp)).trans h131) ((hkv .r14 (by simp)).trans h141)
      ((hkv .r15 (by simp)).trans h15) ((hkv .rbp (by simp)).trans hbp1) (hl3 (by decide) (by decide) l8)
      (hl3 (by decide) (by decide) l16)
      (hl3 (by decide) (by decide) l24) hj hpc3 next done

/-- **Element `j`** (`b4`, `b5`, then `b6` on): its blocks given back; the next, or the end after
the last. -/
theorem WC.ostep {j : Nat} (O : OAt rt S σ a bl m0 mp j st) (hpc : st.pc = Host.addrOf (k + b4Offset))
    {R : MachineState → Prop}
    (next : ∀ st', OAt rt S σ a bl m0 mp (j + 1) st' → st'.pc = Host.addrOf (k + b4Offset) →
      Eventually (step1 Host.exe) R st')
    (done : ∀ st', EAt rt S σ a bl m0 mp st' → st'.pc = Host.addrOf (k + b17Offset) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hj := O.lt
  have T := O.tail
  have hle : (pre m0 a j).length ≤ (pre m0 a (bn m0 a)).length :=
    (arrayFree_prefix 48 (bp m0 a) (elemFree m0.dmem) hj.le).length_le
  have hwf := wf1 (ret := 0) (a := (el m0 a j, 48)) (C.frmOk T) (C.eArea T hle hj)
  have he : wAddr.eval (E m0 st.data [(el m0 a j, 48)] 0) = el m0 a j :=
    wAddr_eval (load_frameN O.l8) O.r13
  obtain ⟨hrsp, hr14, hkp⟩ := wq4_regs
  refine T.test C.hdk (C.inc b4_in_code (List.cons_ne_nil _ _)) (wq4_exit ▸ wq4.run) hwf (m_w T.rsp 0 he) rfl
    wq4_mem ⟨hrsp.trans (by decide), by decide⟩ hpc fun st1 T1 hm1 hd1 hpc1 ↦ ?_
  have hc : (cz 1 0).eval (E m0 st.data [(el m0 a j, 48)] 0) = decide (fieldOf m0.dmem (el m0 a j) 0 = 0) := by
    show CmpOp.apply .eq .W64 ((E m0 st.data [(el m0 a j, 48)] 0).load 1 0 8) (BitVec.ofNat 64 0) = _
    rw [load_rest (r := 0) rfl, eq0, toNat_ofNat_word, C.eword T hle hj (o := 0) (by decide)]
    rfl
  have h14 : st1.data.regs.get64 .r14 = el m0 a j := (hm1.regs _ _ hr14).trans he
  have hk1 : ∀ r ∈ [Reg64.rbp, .r13], st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ hm1.regs r _ (hkp r hr)
  have hbp1 := (hk1 .rbp (by simp)).trans O.rbp
  have h131 := (hk1 .r13 (by simp)).trans O.r13
  have hl : ∀ {o v}, LW m0 st.data.dmem o v → LW m0 st1.data.dmem o v := fun h ↦ by unfold LW; rw [hd1]; exact h
  rw [hc] at hpc1
  by_cases h0 : fieldOf m0.dmem (el m0 a j) 0 = 0
  · simp only [h0, decide_true, ↓reduceIte, C.lbl label_4_at, w_label_4_eq] at hpc1
    refine C.o6 (j := j) ?_ h131 h14 hbp1 (hl O.l8) (hl O.l16) (hl O.l24) hj hpc1 next done
    rw [cpos_zero, vecFree_nil h0, List.append_nil]
    exact T1
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b4_next] at hpc1
  -- `b5`: the name's buffer freed.
  have hpf : pre m0 a j ++ [ptrOf m0.dmem (el m0 a j) 1] <+: witnessVecFree m0.dmem a := by
    refine List.IsPrefix.trans ?_ (elem_pfx m0 a hj)
    rw [elemFree_eq, vecFree_one h0]
    exact (List.prefix_append_right_inj _).mpr (List.prefix_append _ _)
  obtain ⟨b, r, hsplit, hb1, htk⟩ := take_next C.addrs hpf
  have hwf2 := wf1 (ret := (Host.addrOf (k + b5Offset + b5.length)).toBitVec) (a := (el m0 a j, 48))
    (C.frmOk T1) (C.eArea T1 hle hj)
  refine T1.call C.V C.P C.hdk C.hSf C.hfree (b := b) (C.inc b5_in_code (List.cons_ne_nil _ _))
    (wq5_exit ▸ wq5.run) hwf2 rfl (m_x T1.rsp _ h14 hbp1) rfl rfl wq5_mem wq5_regs.1 wq5_keeps wq5_regs.2
    ?_ hpc1 (r := r) ⟨[], by rw [List.append_nil]; exact hsplit⟩ fun st3 T3 hpc3 hsv hloc ↦ ?_
  · show (E m0 st1.data [(el m0 a j, 48)] _).load 1 8 8 = _
    rw [load_rest (r := 0) rfl, C.eword T1 hle hj (o := 8) (by decide), hb1]
    rfl
  rw [← htk, ← vecFree_one h0] at T3
  rw [Nat.add_assoc, b5_next] at hpc3
  have hl3 : ∀ {o v}, 8 ≤ o → o + 8 ≤ 32 → LW m0 st.data.dmem o v → LW m0 st3.data.dmem o v :=
    fun h8 hle h ↦ (C.V.loc_word hloc h8 hle).trans (hl h)
  exact C.o6 (j := j) (by rw [cpos_zero]; exact T3) ((hsv .r13 rfl).trans h131)
    ((hsv .r14 rfl).trans h14) ((hsv .rbp rfl).trans hbp1) (hl3 (by decide) (by decide) O.l8)
    (hl3 (by decide) (by decide) O.l16) (hl3 (by decide) (by decide) O.l24) hj hpc3 next done

/-- **The outer loop**, from element `j` on: at the end, `b17`. -/
theorem WC.outer : ∀ N j st, bn m0 a - j = N → OAt rt S σ a bl m0 mp j st →
    st.pc = Host.addrOf (k + b4Offset) → ∀ {R : MachineState → Prop},
    (∀ st', EAt rt S σ a bl m0 mp st' → st'.pc = Host.addrOf (k + b17Offset) → Eventually (step1 Host.exe) R st') →
    Eventually (step1 Host.exe) R st := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro j st hN O hpc R done
  exact C.ostep O hpc (fun st' O' hpc' ↦ ih (bn m0 a - (j + 1)) (by have := O.lt; omega) (j + 1) st' rfl O' hpc'
    done) done

/-- **The end** (`b17` to `b19`): the outer buffer freed by a tail call of `free`, or the return. -/
theorem WC.s_end (E' : EAt rt S σ a bl m0 mp st) (hpc : st.pc = Host.addrOf (k + b17Offset)) :
    Eventually (step1 Host.exe) (Done pF rt S σ bl m0) st := by
  have T := E'.tail
  have hao : (a, 24) ∈ [(a, 24)] := List.mem_singleton_self _
  have hwf := wf2 (ret := 0) (a := (a, 24)) (b := got) (C.frmOk T)
    (C.V.area_obj (T.kept C.P) hao within_self (Nat.succ_pos 23)) (C.gotArea T)
    (C.V.apart_og hao within_self (Nat.succ_pos 23))
  have hm := m_t T.rsp 0 E'.l16 fun _ hj ↦ C.got_byte T hj
  refine T.test C.hdk (C.inc b17_in_code (List.cons_ne_nil _ _)) (wq17_exit ▸ wq17.run) hwf hm rfl wq17_mem
    ⟨wq17_rsp.trans (by decide), by decide⟩ hpc fun st1 T1 hm1 hd1 hpc1 ↦ ?_
  have hc : (cz 1 0).eval (E m0 st.data [(a, 24), got] 0) = decide (fieldOf m0.dmem a 0 = 0) := by
    show CmpOp.apply .eq .W64 ((E m0 st.data [(a, 24), got] 0).load 1 0 8) (BitVec.ofNat 64 0) = _
    have hw0 : wordOf st.data.dmem (a + BitVec.ofNat 64 0) 8 = wordOf m0.dmem (a + BitVec.ofNat 64 0) 8 :=
      T.wordOf_obj C.V C.P hao (within_add (C.V.obj _ hao).2.1 (by omega) (by decide))
    rw [load_rest (r := 0) rfl, eq0, toNat_ofNat_word, hw0]
    rfl
  rw [hc] at hpc1
  have hsplit : bl = bl.take (pre m0 a (bn m0 a)).length ++ bl.drop (pre m0 a (bn m0 a)).length :=
    (List.take_append_drop _ _).symm
  have hlast : (bl.drop (pre m0 a (bn m0 a)).length).map (·.1) = vecFree m0.dmem a := by
    rw [List.map_drop, C.addrs, witnessVecFree_eq]
    simp
  by_cases h0 : fieldOf m0.dmem a 0 = 0
  · simp only [h0, decide_true, ↓reduceIte, C.lbl label_13_at, w_label_13_eq] at hpc1
    rw [vecFree_nil h0] at hlast
    rw [List.map_eq_nil_iff.mp hlast, List.append_nil] at hsplit
    rw [← hsplit] at T1
    exact ret_done C.V C.P C.hdk T1 (rest := []) (C.inc b19_in_code (List.cons_ne_nil _ _))
      (wq19_exit ▸ wq19.run) (wf0 (C.frmOk T1)) (m_n T1.rsp 0) wq19_mem wq19_regs.1 wq19_regs.2 pF_cover hpc1
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b17_next] at hpc1
  rw [vecFree_one h0] at hlast
  obtain ⟨b, hb, hb1⟩ := List.map_eq_singleton_iff.mp hlast
  rw [hb] at hsplit
  obtain ⟨hrsp, hrdi, hsv⟩ := wq18_regs
  exact free_done_mem C.V C.P C.hdk C.hSf C.hfree hsplit.symm T1 (stx := st) hd1.symm (rest := [(a, 24), got])
    (C.inc b18_in_code (List.cons_ne_nil _ _)) (wq18_exit ▸ wq18.run) hwf hm1 wq18_mem hrsp hsv pF_cover
    hrdi (by rw [hb1]; exact load_frameN E'.l8) hpc1

end

/-! ## The drop -/

/-- **The witness's drop**, in `Run`'s form: the value at RDI, its blocks `bl` at its addresses, given
back. -/
theorem witness_run (hp : Placed ProverX64V3Clmul.Field.Gf264x3F192Vec4.code k) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S)
    (V : Pre pF rt S σ [(a, 24)] bl m0) (hdi : reg m0 .rdi = a)
    (haddrs : bl.map (·.1) = witnessVecFree m0.dmem a) (hok : WitnessVecOk m0.dmem a)
    (hpos : ∀ b ∈ bl, 0 < b.2) (hreads : ∀ r ∈ witnessVecReads m0.dmem a, ∃ b ∈ bl, Within r.1 r.2 b.1 b.2) :
    Eventually (step1 Host.exe) (Done pF rt S σ bl m0) ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have hk0 : Left σ bl [] m0 (⟨m0, 0⟩ : MachineState).data.dmem := Left.of_kept fun _ h ↦ h
  have hao : (a, 24) ∈ [(a, 24)] := List.mem_singleton_self _
  have hwf : (E m0 m0 [(a, 24)] 0).WF :=
    wf1 ⟨V.frm_mapped hk0, V.frm_noWrap⟩ (V.area_obj hk0 hao within_self (Nat.succ_pos 23))
  have hm : Match (E m0 m0 [(a, 24)] 0) eS m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨((frame_rsp (m0 := m0) (m := m0) (rest := [(a, 24)]) (pF.P + 8) 0).trans (BitVec.add_zero _)).symm,
        hdi.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  have hld : ∀ {f : Nat}, f < 3 → (E m0 m0 [(a, 24)] 0).load 1 (8 * f) 8 = BitVec.ofNat 64 (fieldOf m0.dmem a f) :=
    fun _ ↦ by rw [load_rest (r := 0) rfl]; rfl
  -- `b0`: the pushes, the locals, the length tested.
  refine df_then hdk (exec_at (R := fun st ↦ Match (E m0 m0 [(a, 24)] 0) wq0.out st.data ∧
      PcOk (E m0 m0 [(a, 24)] 0) wq0.exit (Host.addrOf (k + b0Offset + b0.length)) st)
    (b0_in_code.trans hp.1 (List.cons_ne_nil _ _)) wq0.run hwf (fun _ h ↦ by rw [wq0_exit] at h; cases h) rfl hm
    fun st h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  have P := V.pushed hwf hm1 wq0_find wq0_written wq0_rsp
  have C : WC k rt S Sf σ a bl m0 st1.data := ⟨V, P, hp, hdk, hfree, hSf, haddrs, hok, hpos, hreads⟩
  have T : Tail pF rt S σ bl m0 st1.data [] st1 :=
    ⟨P.rsp, hdf1.trans V.df, ⟨σ, Frame.refl P.pre, rfl⟩, List.nil_prefix, HoleKept.refl _⟩
  have l8 : LW m0 st1.data.dmem 8 (fieldOf m0.dmem a 1) := by
    unfold LW
    rw [loc_written hm1 rfl (by decide) wq0_find8]
    show ((E m0 m0 [(a, 24)] 0).load 1 (8 * 1) 8).toNat = _
    rw [hld (by decide), toNat_field]
  have l16 : LW m0 st1.data.dmem 16 a.toNat := by
    unfold LW
    rw [loc_written hm1 rfl (by decide) wq0_find16]
    show (a + BitVec.ofInt 64 0).toNat = a.toNat
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have l24 : LW m0 st1.data.dmem 24 (bn m0 a) := by
    unfold LW
    rw [loc_written hm1 rfl (by decide) wq0_find24]
    show ((E m0 m0 [(a, 24)] 0).load 1 (8 * 2) 8).toNat = _
    rw [hld (by decide), toNat_field]
  have hc0 : (tz 1 16).eval (E m0 m0 [(a, 24)] 0) = decide (bn m0 a = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((E m0 m0 [(a, 24)] 0).load 1 (8 * 2) 8)
      ((E m0 m0 [(a, 24)] 0).load 1 (8 * 2) 8)) (BitVec.ofNat 64 0) = _
    rw [hld (by decide), and_self_eq0, toNat_field]
  have T0 : Tail pF rt S σ bl m0 st1.data (bl.take (pre m0 a 0).length) st1 := by
    rw [show (pre m0 a 0).length = 0 from rfl, List.take_zero]; exact T
  rw [wq0_exit] at hpc1
  simp only [PcOk, hc0] at hpc1
  by_cases hn0 : bn m0 a = 0
  · simp only [hn0, decide_true, ↓reduceIte, hp.label label_12_at, w_label_12_eq] at hpc1
    exact C.s_end ⟨by rw [hn0]; exact T0, l8, l16⟩ hpc1
  simp only [hn0, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b0_next] at hpc1
  -- `b1`: the index and `free`; on to element `0`.
  obtain ⟨hrsp1, hr13, hrbp⟩ := wq1_regs
  refine T0.jump hdk (C.inc b1_in_code (List.cons_ne_nil _ _)) (wq1_exit ▸ wq1.run)
    (wf1 (ret := 0) (C.frmOk T0) (C.gotArea T0)) (m_g T0.rsp 0 fun _ hj ↦ C.got_byte T0 hj) rfl wq1_mem
    ⟨hrsp1.trans (by decide), by decide⟩ hpc1 fun st2 T2 hm2 hd2 hpc2 ↦ ?_
  rw [C.lbl label_2_at, w_label_2_eq] at hpc2
  have hl : ∀ {o v}, LW m0 st1.data.dmem o v → LW m0 st2.data.dmem o v := fun h ↦ by unfold LW; rw [hd2]; exact h
  exact C.outer _ 0 st2 rfl ⟨T2, by rw [hm2.regs _ _ hr13]; rfl, by rw [hm2.regs _ _ hrbp]; rfl, hl l8, hl l16,
    hl l24, Nat.pos_of_ne_zero hn0⟩ hpc2 fun _ E' h ↦ C.s_end E' h

/-- A drop glue's precondition with the value its only object: `Run`'s, its stack `S` less the frame. -/
theorem pre_of {size : Nat} {bl : List Blk} {m0 : MachineData} (hS : pF.P + 8 ≤ S) {fr : List (BitVec 64)}
    {rd : List HeapBlock} (h : GluePre rt S σ [(reg m0 .rdi, size)] fr rd bl m0) :
    Pre pF rt (S - (pF.P + 8)) σ [(reg m0 .rdi, size)] bl m0 := by
  obtain ⟨hrt, hdf, hobj, hga, -, hnd, hlive, hbl, -⟩ := h
  have eS : S - (pF.P + 8) + pF.P + 8 = S := by omega
  refine
    { ok := ⟨by decide, by decide⟩
      pre := by rw [eS]; exact hrt
      df := hdf
      obj := fun o ho ↦ ?_
      objsApart := List.pairwise_singleton _ _
      live := fun b hb ↦ (hlive b hb).1
      nodup := hnd
      blocks := fun b hb i hi ↦ ⟨by rw [eS]; exact (hbl b hb i hi).2, (hbl b hb i hi).1⟩ }
  obtain ⟨hmap, hnw, hown⟩ := hobj o ho
  exact ⟨hmap, hnw, fun i hi ↦ by rw [eS]; exact hown i hi, hga o ho⟩

/-- **`drop_glue::<Vec<(String, Vec<Vec<F192>>)>>` meets `StartK.WitnessVecDropSpecH`**, placed at `k`, using
`free`'s contract with `Sf ≤ S - 80` bytes of stack. -/
theorem witnessVecDrop_specH (hp : Placed ProverX64V3Clmul.Field.Gf264x3F192Vec4.code k)
    (hdk : DfKept) (hfree : FreeSpec rt Sf) (hS : Sf + 80 ≤ S) : StartK.WitnessVecDropSpecH rt S := by
  intro σ bl m0 ⟨hok, hpre⟩
  have eS : S - (pF.P + 8) + pF.P + 8 = S := by show S - (72 + 8) + 72 + 8 = S; omega
  have V := pre_of (show pF.P + 8 ≤ S by show 72 + 8 ≤ S; omega) hpre
  rw [hp.label entry_at, w_entry_eq]
  refine Eventually.bind (witness_run hp hdk hfree (by show Sf ≤ S - (72 + 8); omega) V rfl hpre.2.2.2.2.1 hok
    (fun b hb ↦ (hpre.2.2.2.2.2.2.1 b hb).2) hpre.2.2.2.2.2.2.2.2) fun st hd ↦ .done _ ?_
  obtain ⟨hpc, hrsp, hpost⟩ := hd.spec
  exact ⟨hpc, hrsp, by rw [← eS]; exact hpost, hd.hole⟩

/-- **The contract of `Shim/Start/Callees.lean`**, the field `witnessVecDrop` of its `StartCallees`. -/
theorem witnessVecDrop_spec (hp : Placed ProverX64V3Clmul.Field.Gf264x3F192Vec4.code k)
    (hdk : DfKept) (hfree : FreeSpec rt Sf) (hS : Sf + 80 ≤ S) : WitnessVecDropSpec rt S :=
  (witnessVecDrop_specH hp hdk hfree hS).glue

end

#guard_axioms witnessVecDrop_specH
#guard_axioms witnessVecDrop_spec

end ProverX64V3Clmul.Shim.Start.WitnessVecDrop
