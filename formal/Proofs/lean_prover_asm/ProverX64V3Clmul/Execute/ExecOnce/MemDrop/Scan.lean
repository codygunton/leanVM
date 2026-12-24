module

public import ProverX64V3Clmul.Execute.ExecOnce.MemDrop.Links

/-!
# `drop_glue::<Mem>` (x86-64): the links' scan

From `b6` (the pages and the page table's buffer given back) to `b17` (the links' `Vec<u32>`s and
their table given back): `Cx.links`. The scan's state at the group's head (`b10`) or at a bucket
(`b12`) is `Sc`: the full-bucket iterator (`It`) in group `G` from bit `j0` after `v` full
buckets, its registers (R12 the group's buckets' end, R13 the next group's control bytes, R14 the
group's mask from `j0`, R15 the full buckets left, RBP `free`), the frame's local the mask.

- `Cx.bucket`: at a full bucket (`b12`): its `Vec`'s buffer freed if its capacity is not `0`
  (`b13`, `b14`), its bit cleared (`b9`): the head, or `b15` after the last;
- `Cx.groups`: past groups without a full bucket (`b11`), to the next bucket;
- `Cx.scan`: from the head to `b15`, by induction on the full buckets left;
- `Cx.links`: `b6` to `b8`, the scan, `b15` and `b16`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.MemDrop

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.Shim.Drop (Fr Pre Post Tail Pushed Blk frm Loc within_add Within wf_of_list)
open ProverX64V3Clmul.Execute.ExecuteMemMem
open ProverX64V3Clmul.Execute.WalkMem (MemHdrs MemFullAt memBytes pageRegs)
open ProverX64V3Clmul.Execute.SegRun (linkBucket)
open ProverX64V3Clmul.Execute.SegRun.Worker (fullBits fullBits_lt CtrlAt notGrpS mergeGrpS notGrp_low16
  mergeGrp_low16 iter_ctz ctz32_apply)
open ProverAsm.Model.Execute (Mem Cell)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Runtime.HashTable (RawTable)

public section

/-! ## Arithmetic -/

/-- A register of a start state without known registers is its atom. -/
theorem init_reg' (rs : List Nat) (l : List (Label × Nat)) (b : List (Sym × Nat))
    (al : List (Sym × Nat × Int)) (r : Reg64) : (init rs [] l b al).reg r = some (.reg r) := by
  cases r <;> rfl

/-- A register a block leaves as it is keeps its value. -/
theorem kept_of [Kraken.Labels] {env : Env} {S0 S' : SState} {m m' : MachineData} {r : Reg64}
    (hm : Match env S0 m) (hm' : Match env S' m') (h0 : S0.reg r = some (.reg r))
    (h1 : S'.reg r = some (.reg r)) : m'.regs.get64 r = m.regs.get64 r :=
  reg_kept hm hm' (h1.trans h0.symm) (by rw [h0]; rfl)

theorem replaceLow_lo (y : BitVec 64) (v : BitVec 16) : (y.replaceLow v).toNat % 2 ^ 16 = v.toNat := by
  simp only [BitVec.replaceLow, BitVec.drop, BitVec.toNat_setWidth]
  change ((BitVec.extractLsb' 16 (64 - 16) y) ++ v).toNat % 2 ^ 64 % 2 ^ 16 = v.toNat
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt v.isLt, Nat.shiftLeft_eq]
  have := v.isLt
  omega

/-- **`b11`'s test**: the xor of the mask with `-1` is zero exactly when the merged mask's low 16
bits are. -/
theorem xor_cond (x : BitVec 64) :
    CmpOp.apply .eq .W16 (BinOp.apply .xor .W16 x (BitVec.ofNat 64 18446744073709551615))
        (BitVec.ofNat 64 0) =
      decide ((BinOp.apply .merge .W16 x
        (BinOp.apply .xor .W16 x (BitVec.ofNat 64 18446744073709551615))).toNat % 2 ^ 16 = 0) := by
  show (low .W16 _ == low .W16 (BitVec.ofNat 64 0)) = decide ((x.replaceLow (low .W16 _)).toNat % 2 ^ 16 = 0)
  rw [replaceLow_lo]
  generalize low .W16 (BinOp.apply .xor .W16 x (BitVec.ofNat 64 18446744073709551615)) = z
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  rfl

/-- **`b10`'s test**: the low 16 bits of R14 not zero. -/
theorem and16_cond (x : BitVec 64) :
    (!CmpOp.apply .eq .W16 (BinOp.apply .and .W16 x x) (BitVec.ofNat 64 0)) =
      !decide (x.toNat % 2 ^ 16 = 0) := by
  congr 1
  simp only [CmpOp.apply, BinOp.apply, BitVec.and_self]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, toNat_low, toNat_low,
    toNat_ext, toNat_low]
  simp [Width.bits]

/-- The index of the lowest bit times 32 (`shl $5` on 32 bits), the index below 16. -/
theorem ctzShl (b : Nat) (hb : b < 16) :
    (BinOp.apply .shl .W32 (BitVec.ofNat 64 b) (BitVec.ofNat 64 5)) = BitVec.ofNat 64 (32 * b) := by
  have hs : shiftCount .W32 (BitVec.ofNat 64 5) = 5 := by decide
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, hs]
  rw [toNat_ext, BitVec.toNat_shiftLeft, toNat_low, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  simp only [Width.bits]
  rw [Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b * 2 ^ 5 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : 32 * b < 2 ^ 64)]
  omega

/-- `shl $5` on 64 bits. -/
theorem shl5 (x : Nat) (hx : 32 * x < 2 ^ 64) :
    (BinOp.apply .shl .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 5)) = BitVec.ofNat 64 (32 * x) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 5) = 5 := by decide
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, hs]
  rw [toNat_ext, BitVec.toNat_shiftLeft, toNat_low, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  simp only [Width.bits]
  rw [Nat.mod_eq_of_lt (by omega : x < 2 ^ 64), Nat.mod_eq_of_lt (by omega : x < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 32 * x < 2 ^ 64), show 2 ^ 5 = 32 from rfl, Nat.mul_comm x 32,
    Nat.mod_eq_of_lt hx]

/-- `a - ofNat x - ofNat y = a - ofNat (x + y)`. -/
theorem sub_sub_ofNat (a : BitVec 64) (x y : Nat) :
    a - BitVec.ofNat 64 x - BitVec.ofNat 64 y = a - BitVec.ofNat 64 (x + y) := by
  rw [BitVec.sub_sub, BitVec.ofNat_add]

/-- A 16-aligned base satisfies `alignFact`. -/
theorem align16 [Kraken.Labels] {env : Env} {r : Nat} (h : (env.base r).toNat % 16 = 0) :
    ((alignFact r 16).1.eval env).toNat < (alignFact r 16).2 := by
  simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero,
    show (16 - 1) % 2 ^ 64 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, h]
  decide

/-! ## The links' table's block -/

variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {hm : MemHdrs} {y : Mem GPow}
  {m0 mp : MachineData} {d : List Blk} {st : MachineState} {lvh : Nat → VecHdr}

/-- The blocks of the drop from the links' on. -/
theorem memFree_links (hm : MemHdrs) (y : Mem GPow) :
    memFree hm y = preL hm y ++ hm.lv ++ (HashTable.block 32 hm.ctrl hm.t.mask ++
      (hm.rd.block 4 ++ hm.gh.blocks y.g)) := by
  simp [memFree, preL, List.append_assoc]

section
variable (C : Cx k rt S Sf σ hm y m0 mp) (L : LF hm C.a m0.dmem lvh)
include C L

/-- **The links' table's block**, the table not the empty one: one of the drop's, positive, its
control bytes `32 (mask + 1)` in. -/
theorem Cx.tb (h0 : hm.t.mask ≠ 0) :
    tblk hm.ctrl hm.t.mask ∈ memFree hm y ∧
      (tblk hm.ctrl hm.t.mask).1.toNat + 32 * (hm.t.mask + 1) = hm.ctrl.toNat ∧
      NoWrap (tblk hm.ctrl hm.t.mask).1 (tblk hm.ctrl hm.t.mask).2 := by
  have hmem : tblk hm.ctrl hm.t.mask ∈ memFree hm y := by
    rw [memFree_links, block_eq h0]; simp
  have hb := C.blk hmem
  have hnw := hb.2.2.1
  refine ⟨hmem, ?_, hnw⟩
  unfold NoWrap at hnw
  simp only [tblk] at hnw ⊢
  have hc := hm.ctrl.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at hnw ⊢
  omega

/-- The links' table's block is none of the blocks given back before the links' table. -/
theorem Cx.tb_notin (h0 : hm.t.mask ≠ 0) (v : Nat) :
    tblk hm.ctrl hm.t.mask ∉ preL hm y ++ lvDone hm lvh v := by
  intro hin
  have hnd := C.V.nodup
  rw [memFree_links, block_eq h0] at hnd
  have hpre : preL hm y ++ lvDone hm lvh v <+: preL hm y ++ hm.lv := by
    rw [L.lv]
    exact List.prefix_append_right_inj _ |>.mpr (take_flatMap_prefix _ _ _)
  rw [List.nodup_append] at hnd
  exact hnd.2.2 _ (hpre.subset hin) _ (by simp) rfl

/-- An area of the links' table's block. -/
theorem Cx.tb_within (h0 : hm.t.mask ≠ 0) {a : BitVec 64} {o n : Nat}
    (ha : a.toNat = hm.ctrl.toNat - 32 * (hm.t.mask + 1) + o) (hon : o + n ≤ 33 * (hm.t.mask + 1) + 16) :
    Within a n (tblk hm.ctrl hm.t.mask).1 (tblk hm.ctrl hm.t.mask).2 := by
  obtain ⟨-, he, -⟩ := C.tb L h0
  unfold Within
  simp only [tblk] at he ⊢
  omega

/-- The bytes of the links' table's block keep their entry values until it is given back. -/
theorem Cx.tb_get (h0 : hm.t.mask ≠ 0) {v : Nat}
    (T : Tail mF rt S σ (memFree hm y) m0 mp (preL hm y ++ lvDone hm lvh v) st) {a : BitVec 64}
    (ha : InRange (tblk hm.ctrl hm.t.mask).1 (tblk hm.ctrl hm.t.mask).2 a) :
    st.data.dmem.get? a = m0.dmem.get? a :=
  T.get_blk C.V C.P (C.tb L h0).1 (C.tb_notin L h0 v) ha

/-- Group `G'`'s control bytes: 16 bytes, `16 G'` from the control bytes, in the table's block. -/
theorem Cx.grp_within (h0 : hm.t.mask ≠ 0) {G' : Nat} (hG : 16 * G' ≤ hm.t.mask + 1) :
    (hm.ctrl + BitVec.ofNat 64 (16 * G')).toNat = hm.ctrl.toNat + 16 * G' ∧
      Within (hm.ctrl + BitVec.ofNat 64 (16 * G')) 16 (tblk hm.ctrl hm.t.mask).1
        (tblk hm.ctrl hm.t.mask).2 := by
  obtain ⟨-, he, hnw⟩ := C.tb L h0
  unfold NoWrap at hnw
  simp only [tblk] at he hnw
  have ht : (hm.ctrl + BitVec.ofNat 64 (16 * G')).toNat = hm.ctrl.toNat + 16 * G' :=
    toNat_add_of_lt (by omega)
  exact ⟨ht, C.tb_within L h0 (o := 32 * (hm.t.mask + 1) + 16 * G') (by rw [ht]; omega) (by omega)⟩

/-- **Group `G'`'s control bytes in memory**, at a state of the scan. -/
theorem Cx.grp_bytes (h0 : hm.t.mask ≠ 0) {G' v : Nat} (hG : 16 * G' ≤ hm.t.mask)
    (T : Tail mF rt S σ (memFree hm y) m0 mp (preL hm y ++ lvDone hm lvh v) st) {j : Nat} (hj : j < 16) :
    st.data.dmem.get? (hm.ctrl + BitVec.ofNat 64 (16 * G') + BitVec.ofNat 64 j) =
      some ((lview hm.t).ctrl (16 * G' + j)) := by
  obtain ⟨ht, hw⟩ := C.grp_within L h0 (G' := G') (by omega)
  have hnw := (C.tb L h0).2.2
  rw [C.tb_get L h0 T (hw.inRange hnw hj), Shim.Drop.add_add_ofNat]
  exact L.bytes _ (by omega)

/-- Bucket `i`'s `Vec`'s capacity and buffer: 16 bytes at `linkBucket ctrl i + 8`, in the table's
block. -/
theorem Cx.bkt_within (h0 : hm.t.mask ≠ 0) {i : Nat} (hi : i ≤ hm.t.mask) :
    (linkBucket hm.ctrl i + 8#64).toNat = hm.ctrl.toNat - 32 * (i + 1) + 8 ∧
      Within (linkBucket hm.ctrl i + 8#64) 16 (tblk hm.ctrl hm.t.mask).1 (tblk hm.ctrl hm.t.mask).2 := by
  obtain ⟨-, he, hnw⟩ := C.tb L h0
  unfold NoWrap at hnw
  simp only [tblk] at he hnw
  have h1 : (linkBucket hm.ctrl i).toNat = hm.ctrl.toNat - 32 * (i + 1) := by
    unfold linkBucket
    exact toNat_sub_of_le (by omega)
  have ht : (linkBucket hm.ctrl i + 8#64).toNat = hm.ctrl.toNat - 32 * (i + 1) + 8 := by
    rw [toNat_add_of_lt (i := 8) (by omega), h1]
  exact ⟨ht, C.tb_within L h0 (o := 32 * (hm.t.mask + 1) - 32 * (i + 1) + 8) (by rw [ht]; omega)
    (by omega)⟩

end


/-! ## The scan's states -/

/-- `cmp` of two words. -/
theorem cmp_eq_nat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x = y) := by
  rw [CmpOp.apply, low_W64, low_W64, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

/-- A value whose `toNat` is `n`. -/
theorem eq_ofNat {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The scan at the head (`b10`), a bucket (`b12`) or a group (`b11`)**, at code offset `o`: the
iterator in group `G` from bit `j0` after `v` full buckets, their `Vec`s given back; R12 the group's
buckets' end (`ctrl - 512 G`), R13 the next group's control bytes, R14's low 16 bits the group's
full buckets from `j0`, R15 the full buckets left, RBP `free`, RBX the `Mem`, the frame's local the
mask. -/
structure Sc [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {hm : MemHdrs} {y : Mem GPow}
    {m0 mp : MachineData} (C : Cx k rt S Sf σ hm y m0 mp) (lvh : Nat → VecHdr) (G j0 v o : Nat)
    (st : MachineState) : Prop where
  T : Tail mF rt S σ (memFree hm y) m0 mp (preL hm y ++ lvDone hm lvh v) st
  it : It (lview hm.t) G j0 v
  r12 : st.data.regs.get64 .r12 = hm.ctrl - BitVec.ofNat 64 (512 * G)
  r13 : st.data.regs.get64 .r13 = hm.ctrl + BitVec.ofNat 64 (16 * (G + 1))
  r14 : (st.data.regs.get64 .r14).toNat % 2 ^ 16 = fullBits (lview hm.t) G >>> j0 <<< j0
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 ((lview hm.t).fullList.length - v)
  rbp : st.data.regs.get64 .rbp = (Kraken.label! "free").toBitVec
  rbx : st.data.regs.get64 .rbx = C.a
  loc : wordOf st.data.dmem (stackBelow m0 (mF.P + 8) + BitVec.ofNat 64 8) 8 = hm.t.mask
  pc : st.pc = Host.addrOf (k + o)

/-- **The links' `Vec`s given back** (`b15`), the table not the empty one. -/
structure Dn [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {hm : MemHdrs} {y : Mem GPow}
    {m0 mp : MachineData} (C : Cx k rt S Sf σ hm y m0 mp) (st : MachineState) : Prop where
  T : Tail mF rt S σ (memFree hm y) m0 mp (preL hm y ++ hm.lv) st
  rbx : st.data.regs.get64 .rbx = C.a
  loc : wordOf st.data.dmem (stackBelow m0 (mF.P + 8) + BitVec.ofNat 64 8) 8 = hm.t.mask
  pc : st.pc = Host.addrOf (k + b15Offset)

section
variable (C : Cx k rt S Sf σ hm y m0 mp) (L : LF hm C.a m0.dmem lvh)
include C L

/-- The full buckets' count is below `2 ^ 64`. -/
theorem Cx.len_lt : (lview hm.t).fullList.length < 2 ^ 64 := by
  rw [← L.items, ← L.itemsW.2]
  exact ProverAsm.Runtime.LibcWitness.wordOf_lt _ _

/-- The mask is below `2 ^ 64`. -/
theorem Cx.mask_lt : hm.t.mask < 2 ^ 64 := by
  rw [← L.maskW.2]
  exact ProverAsm.Runtime.LibcWitness.wordOf_lt _ _

/-- **The bucket's address**: `R12 - 32 tzcnt(R14)` is `ctrl - 32 i`, bucket `i = 16 G + b`, the
`Vec`'s header 24 below it. -/
theorem Cx.bucketKey_eval (h0 : hm.t.mask ≠ 0) {env : Env} {G b : Nat} (hb : b < 16)
    (hi : 16 * G + b ≤ hm.t.mask)
    (h12 : env.regs .r12 = hm.ctrl - BitVec.ofNat 64 (512 * G))
    (h14 : ((env.regs .r14).setWidth 32).ctz.toNat = b) :
    bucketKey.eval env = linkBucket hm.ctrl (16 * G + b) + 8#64 + BitVec.ofInt 64 24 := by
  rw [bucketKey_eq]
  show BinOp.apply .sub .W64 (env.regs .r12)
    (BinOp.apply .shl .W32 (UnOp.apply .ctz .W32 (env.regs .r14)) (BitVec.ofNat 64 5)) = _
  rw [ctz32_apply, h14, ctzShl b hb, h12]
  simp only [BinOp.apply, low_W64, ext_W64]
  obtain ⟨-, he, -⟩ := C.tb L h0
  simp only [tblk] at he
  obtain ⟨ht, -⟩ := C.bkt_within L h0 hi
  have hc := hm.ctrl.isLt
  apply BitVec.eq_of_toNat_eq
  rw [show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 from rfl, sub_sub_ofNat,
    toNat_add_of_lt (by rw [ht]; omega), ht, KeccakGkr.toNat_sub_of_le (by omega)]
  omega

/-- The bucket's `Vec`'s header in memory, at a state of the scan. -/
theorem Cx.vec_words (h0 : hm.t.mask ≠ 0) {v i : Nat} (hi : i ≤ hm.t.mask)
    (hf : (hm.t.ctrl i).toNat < 0x80)
    (T : Tail mF rt S σ (memFree hm y) m0 mp (preL hm y ++ lvDone hm lvh v) st) :
    wordOf st.data.dmem (linkBucket hm.ctrl i + 8#64) 8 = (lvh i).cap.toNat ∧
      wordOf st.data.dmem (linkBucket hm.ctrl i + 8#64 + 8#64) 8 = (lvh i).ptr.toNat := by
  obtain ⟨ht, hw⟩ := C.bkt_within L h0 hi
  obtain ⟨hcap, hptr, -⟩ := L.vec i hi hf
  have hmem := (C.tb L h0).1
  have hn := C.tb_notin L h0 (lvh := lvh) v
  refine ⟨(T.wordOf_blk C.V C.P hmem hn (Within.shrink hw 8 (by omega))).trans hcap.2,
    (T.wordOf_blk C.V C.P hmem hn (Within.trans' hw (C.tb L h0).2.2 8 8 (by omega) (by omega))).trans hptr.2⟩
where
  Within.shrink {a b : BitVec 64} {n m : Nat} (h : Within a n b m) (l : Nat) (hl : l ≤ n) :
      Within a l b m := by
    unfold Within at h ⊢
    omega
  Within.trans' {a b : BitVec 64} {n m : Nat} (h : Within a n b m) (hnw : NoWrap b m) (o l : Nat)
      (hol : o + l ≤ n) (hl : 0 < l) : Within (a + BitVec.ofNat 64 o) l b m := by
    unfold Within at h ⊢
    unfold NoWrap at hnw
    rw [toNat_add_of_lt (by omega)]
    omega

end

end

end ProverX64V3Clmul.Execute.ExecOnce.MemDrop
