module

public import ProverX64V3Clmul.DropGlue.SegExec
public import ProverX64V3Clmul.Shim.Drop.Hints.Bucket

/-!
# `drop_glue::<Segment>` (x86-64): the links' full buckets

The scan of the links' table, `HashMap<u32, Vec<u32>>` at `152`: its full buckets in order (`Hints.fi`,
the scan's group mask `Hints.GrpInv`), each one's `Vec`'s buffer given back.

- `Lk`: the table's block `bt`, one the drop frees after the scan;
- `Sc`: the scan at a group after `t` full buckets; `Dn`: its end, at the table's own free (`76`);
- `scan_head`, `scan_groups`: to the next full bucket; `scan_bucket`: its `Vec`'s buffer and the move
  on; `scan_all`: the scan.
-/

namespace ProverX64V3Clmul.DropGlue.Seg

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Shim.Drop ProverAsm.Model.End ProverX64V3Clmul.DropGlue.Obj
open ProverX64V3Clmul.DropGlue.RowSet (Runs Same cz tz cz_eval wordOf_lt8 take_next not_mem_take vecFree_zero
  vecFree_ne kept_of_same)
open ProverX64V3Clmul.Shim.Drop.Hints (fi GrpInv grpInv_start fi_getElem_mem nlo nlo_lt nlo_grp not32_lo
  mergeXor_lo xorZero andZero ctz32_lo ctzShl lowest_unique bk_end r13_next)
open ProverX64V3Clmul.Execute.SegmentsSegmentSegment (label_9 label_10 label_11 label_13 label_14)

@[expose] public section

/-- The links' map, in the segment at RDI. -/
abbrev lh (m0 : MachineData) : BitVec 64 := reg m0 .rdi + 152#64

/-- The links' control bytes. -/
abbrev ctl (m0 : MachineData) : BitVec 64 := ptrOf m0.dmem (lh m0) 0

/-- The links' mask. -/
abbrev msk (m0 : MachineData) : Nat := fieldOf m0.dmem (lh m0) 1

/-- The links' items. -/
abbrev itm (m0 : MachineData) : Nat := fieldOf m0.dmem (lh m0) 3

/-- The links' full buckets, in order. -/
abbrev fl (m0 : MachineData) : List Nat := fi m0.dmem (ctl m0) (msk m0)

/-- Bucket `i`'s `Vec`. -/
abbrev bv (m0 : MachineData) (i : Nat) : BitVec 64 := ctl m0 - BitVec.ofNat 64 (32 * (i + 1)) + 8#64

/-- The buffers of the first `t` full buckets' `Vec`s. -/
def lv (m0 : MachineData) (t : Nat) : List (BitVec 64) :=
  ((fl m0).take t).flatMap fun i ↦ vecFree m0.dmem (bv m0 i)

/-- The address of the links' table's block. -/
abbrev tb (m0 : MachineData) : BitVec 64 := ctl m0 - BitVec.ofNat 64 (32 * (msk m0 + 1))

/-- **The links' table**, not the empty one: the control bytes 16-aligned, its items its full buckets,
its block `bt` one of the drop's, given back after the buckets' `Vec`s. -/
structure Lk (A : List (BitVec 64)) (bl : List Blk) (m0 : MachineData) (pre : List (BitVec 64)) (bt : Blk) :
    Prop where
  al : (ctl m0).toNat % 16 = 0
  len : (fl m0).length = itm m0
  mem : bt ∈ bl
  within : Within (tb m0) (33 * (msk m0 + 1) + 16) bt.1 bt.2
  nat : (tb m0).toNat + 32 * (msk m0 + 1) = (ctl m0).toNat
  notin : ∀ t, bt ∉ bl.take (pre ++ lv m0 t).length
  pfx : ∀ t, pre ++ lv m0 t <+: A

/-- **The scan** in group `g` with the mask `B`, `t` full buckets' `Vec`s given back: R12 the group's
buckets' end, R13 the next group's control bytes, R14 the mask, R15 the full buckets left, RBP `free`,
the frame's local the links' mask. -/
structure Sc [Host] (rt : Runtime) (S : Nat) (σ : RtState) (bl : List Blk) (m0 mp : MachineData)
    (pre : List (BitVec 64)) (t g B : Nat) (st : MachineState) : Prop extends
    Inv sF rt S σ bl m0 mp (pre ++ lv m0 t).length st where
  grp : GrpInv m0.dmem (ctl m0) (msk m0) t g B
  hg : 16 * g ≤ msk m0
  r12 : st.data.regs.get64 .r12 = ctl m0 - BitVec.ofNat 64 (512 * g)
  r13 : st.data.regs.get64 .r13 = ctl m0 + BitVec.ofNat 64 (16 * (g + 1))
  r14 : (st.data.regs.get64 .r14).toNat % 2 ^ 16 = B
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (itm m0 - t)
  rbp : st.data.regs.get64 .rbp = (Kraken.label! "free").toBitVec
  loc : FW sF m0 st.data.dmem 8 (msk m0)

/-- **The scan's end**, at `76`: the buckets' `Vec`s given back. -/
structure Dn [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (bl : List Blk) (m0 mp : MachineData)
    (pre : List (BitVec 64)) (st : MachineState) : Prop extends
    Inv sF rt S σ bl m0 mp (pre ++ lv m0 (itm m0)).length st where
  loc : FW sF m0 st.data.dmem 8 (msk m0)
  pc : st.pc = Host.addrOf (k + 76)

end

public section

/-- **The lowest set bit cleared** (`blsrl`), in the low 16 bits. -/
theorem blsr_lo (x : BitVec 64) (h0 : x.toNat % 2 ^ 16 ≠ 0) :
    (BinOp.apply .and .W32 x (BinOp.apply .sub .W32 x (BitVec.ofNat 64 1))).toNat % 2 ^ 16 =
      (x.toNat % 2 ^ 16) &&& (x.toNat % 2 ^ 16 - 1) := by
  have hx1 : (BinOp.apply .sub .W32 x (BitVec.ofNat 64 1)).toNat = x.toNat % 2 ^ 32 - 1 := by
    simp only [BinOp.apply]
    rw [toNat_ext, BitVec.toNat_sub, toNat_low, toNat_low]
    simp only [Width.bits, BitVec.toNat_ofNat]
    omega
  generalize BinOp.apply .sub .W32 x (BitVec.ofNat 64 1) = y at hx1 ⊢
  simp only [BinOp.apply]
  rw [toNat_ext, BitVec.toNat_and, toNat_low, toNat_low, hx1]
  simp only [Width.bits]
  generalize x.toNat = n at h0 ⊢
  have hm1 : (n % 2 ^ 32 - 1) % 2 ^ 16 = n % 2 ^ 16 - 1 := by omega
  rw [← hm1]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_and]
  by_cases hj : j < 16
  · simp [hj, show j < 32 by omega]
  · simp [hj]

variable {m0 : MachineData}

theorem lv_zero : lv m0 0 = [] := by rw [lv, List.take_zero, List.flatMap_nil]

theorem lv_succ {t : Nat} (h : t < (fl m0).length) :
    lv m0 (t + 1) = lv m0 t ++ vecFree m0.dmem (bv m0 (fl m0)[t]) := by
  rw [lv, lv, List.take_succ_eq_append_getElem h, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]

theorem lv_all {t : Nat} (h : (fl m0).length ≤ t) :
    lv m0 t = (fl m0).flatMap fun i ↦ vecFree m0.dmem (bv m0 i) := by
  rw [lv, List.take_of_length_le h]

theorem lv_pfx (t : Nat) : lv m0 t <+: (fl m0).flatMap fun i ↦ vecFree m0.dmem (bv m0 i) := by
  obtain ⟨r, hr⟩ := List.take_prefix t (fl m0)
  refine ⟨r.flatMap fun i ↦ vecFree m0.dmem (bv m0 i), ?_⟩
  rw [lv, ← List.flatMap_append, hr]

/-- The links' blocks, the table not the empty one. -/
theorem linksFree_eq (h0 : msk m0 ≠ 0) : linksFree m0.dmem (lh m0) =
    ((fl m0).flatMap fun i ↦ vecFree m0.dmem (bv m0 i)) ++ [tb m0] := by
  have e : (32 * (msk m0 + 1) + 15) / 16 * 16 = 32 * (msk m0 + 1) := by omega
  unfold linksFree
  simp only [h0, ↓reduceIte, tableFree, e]
  rfl

variable [Host] {ρ : RunCfg} {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {A : List (BitVec 64)} {bl : List Blk}
  {mp : MachineData} {st : MachineState} {R : MachineState → Prop} {pre : List (BitVec 64)} {bt : Blk}

omit [Host] in
theorem noK {P : Reg64 → Prop} : ∀ r ∈ kRegs sF, P r := fun r hr ↦
  absurd hr (by rw [show kRegs sF = [] from by decide]; exact List.not_mem_nil)

section
variable (C : Cx ρ sCode sF 208 k rt S Sf σ A bl m0 mp)
include C

/-- **The links' table's block** is the block that holds what the drop reads of it. -/
theorem lk_of (h0 : msk m0 ≠ 0) (hok : LinksOk m0.dmem (lh m0)) (hpos : ∀ b ∈ bl, 0 < b.2)
    (hreads : ∀ r ∈ linksReads m0.dmem (lh m0), ∃ b ∈ bl, Within r.1 r.2 b.1 b.2)
    (hpre : pre ++ linksFree m0.dmem (lh m0) <+: A) : ∃ bt, Lk A bl m0 pre bt := by
  obtain ⟨-, hal, hlen, -⟩ := hok h0
  rw [linksFree_eq h0, ← List.append_assoc] at hpre
  obtain ⟨bo, r, he, h1, -⟩ := take_next C.hA hpre
  obtain ⟨b, hb, hW⟩ := hreads (tb m0, 33 * (msk m0 + 1) + 16) (by
    simp only [linksReads, h0, ↓reduceIte, List.mem_singleton])
  have hbo : bo ∈ bl := by rw [← he]; exact List.mem_append_right _ List.mem_cons_self
  have hbb : b = bo := by
    by_contra hne
    have hap := apart_of_pairwise C.V.pre.2.2.1.2.1 (C.V.live b hb) (C.V.live bo hbo) hne
    have := hpos bo hbo
    unfold Within at hW
    unfold Apart at hap
    dsimp only at hW
    rw [h1] at hap
    omega
  subst hbb
  have hnw := (C.V.blk hb).2.2
  refine ⟨b, ?_, hlen, hb, hW, ?_, fun t ↦ not_mem_take C.V.nodup ?_ he, fun t ↦ ?_⟩
  · rw [show ctl m0 = BitVec.ofNat 64 (fieldOf m0.dmem (lh m0) 0) from rfl, toNat_field]
    exact hal
  · have e : tb m0 + BitVec.ofNat 64 (32 * (msk m0 + 1)) = ctl m0 := BitVec.sub_add_cancel _ _
    unfold NoWrap at hnw
    unfold Within at hW
    dsimp only at hW
    rw [← toNat_add_of_lt (by omega), e]
  · rw [List.length_append, List.length_append]
    exact Nat.add_le_add_left (lv_pfx t).length_le _
  · exact ((List.prefix_append_right_inj _).mpr (lv_pfx t)).trans ((List.prefix_append _ _).trans hpre)

variable (L : Lk A bl m0 pre bt)
include L

/-- Group `g`'s control bytes: their address, in the table's block. -/
theorem grp_in {g : Nat} (hg : 16 * g ≤ msk m0) :
    (ctl m0 + BitVec.ofNat 64 (16 * g)).toNat = (ctl m0).toNat + 16 * g ∧
      Within (ctl m0 + BitVec.ofNat 64 (16 * g)) 16 bt.1 bt.2 := by
  have hnw := (C.V.blk L.mem).2.2
  have hW := L.within
  have hn := L.nat
  unfold NoWrap at hnw
  unfold Within at hW ⊢
  have e : (ctl m0 + BitVec.ofNat 64 (16 * g)).toNat = (ctl m0).toNat + 16 * g := toNat_add_of_lt (by omega)
  rw [e]
  exact ⟨rfl, by omega, by omega⟩

/-- Bucket `i`'s `Vec`'s capacity and buffer lie in the table's block. -/
theorem bv_in {i : Nat} (hi : i ≤ msk m0) : Within (bv m0 i) 16 bt.1 bt.2 := by
  have hnw := (C.V.blk L.mem).2.2
  have hW := L.within
  have hn := L.nat
  unfold NoWrap at hnw
  unfold Within at hW ⊢
  have e : (ctl m0 - BitVec.ofNat 64 (32 * (i + 1))).toNat = (ctl m0).toNat - 32 * (i + 1) :=
    toNat_sub_of_le (by omega)
  have e' : (bv m0 i).toNat = (ctl m0).toNat - 32 * (i + 1) + 8 := by
    rw [bv, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_add_of_lt (by omega), e]
  rw [e']
  omega

omit L in
/-- The frame's area. -/
theorem frmOk {d : List Blk} (T : Tail sF rt S σ bl m0 mp d st) :
    Mapped st.data.dmem (frm sF m0).1 (frm sF m0).2 ∧ NoWrap (frm sF m0).1 (frm sF m0).2 :=
  ⟨C.V.frm_mapped (T.kept C.P), C.V.frm_noWrap⟩

/-- An area of the table's block, at a state of the scan. -/
theorem blkArea {t : Nat} (T : Tail sF rt S σ bl m0 mp (bl.take (pre ++ lv m0 t).length) st) {a : BitVec 64}
    {n : Nat} (ha : Within a n bt.1 bt.2) (hn : 0 < n) :
    (Mapped st.data.dmem a n ∧ NoWrap a n) ∧ Apart (frm sF m0).1 (frm sF m0).2 a n :=
  C.V.area_blk (T.kept C.P) L.mem (L.notin t) ha hn

/-- The bytes of the environment of an area of the table's block are the run's. -/
theorem blkIn {t : Nat} (T : Tail sF rt S σ bl m0 mp (bl.take (pre ++ lv m0 t).length) st) {a : BitVec 64} {n : Nat}
    (ha : Within a n bt.1 bt.2) (ret : BitVec 64) : EnvIn (ρ.Rd st.data.dmem) (ρ.Wr st.data.dmem) (FE sF m0 st.data [(a, n)] ret) :=
  C.G.toPerm.env_in C.V C.G.acc (ro := []) ⟨fun i hi ↦ have h := C.G.blk_in C.V C.P T L.mem (L.notin t) ha i hi; ⟨h.1, fun _ ↦ h.2⟩, trivial⟩

omit L in
/-- The bytes of the frame's environment are the run's. -/
theorem frmIn (dm : DataMem) (m : MachineData) : EnvIn (ρ.Rd dm) (ρ.Wr dm) (FE sF m0 m []) := C.G.toPerm.env_in C.V C.G.acc (ro := []) trivial

/-- A byte of group `g`'s control bytes: `bucketFull` of its bucket. -/
theorem grp_byte {t : Nat} (T : Tail sF rt S σ bl m0 mp (bl.take (pre ++ lv m0 t).length) st) {g j : Nat}
    (hg : 16 * g ≤ msk m0) (hj : j < 16) :
    decide (((st.data.dmem.get? (ctl m0 + BitVec.ofNat 64 (16 * g) + BitVec.ofNat 64 j)).getD 0).toNat < 0x80) =
      bucketFull m0.dmem (ctl m0) (16 * g + j) := by
  rw [T.get_blk C.V C.P L.mem (L.notin t) ((grp_in C L hg).2.inRange (C.V.blk L.mem).2.2 hj), add_add_ofNat]
  rfl

/-! ## The next full bucket -/

/-- **The next groups** (`59`), to the first with a full bucket (`66`), by induction on the groups left. -/
theorem scan_groups {t : Nat}
    (bk : ∀ g B st', Sc rt S σ bl m0 mp pre t g B st' → B ≠ 0 → st'.pc = Host.addrOf (k + 66) →
      Eventually ρ.tr R st') :
    ∀ n g st, msk m0 - 16 * g = n → Sc rt S σ bl m0 mp pre t g 0 st → st.pc = Host.addrOf (k + 59) →
      Eventually ρ.tr R st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g st hn I hpc
  obtain ⟨hl, -, -, -, -, -, l59, -⟩ := labels
  obtain ⟨-, -, -, -, hb, -⟩ := scan
  obtain ⟨S', x, hx, rfl, hmem, h12, h13, h14, hsame⟩ := hb
  have hmiss := I.grp.miss rfl
  have hfm := (fi_getElem_mem I.grp.tlt).1
  have hg1 : 16 * (g + 1) ≤ msk m0 := by omega
  obtain ⟨he, hW⟩ := grp_in C L hg1
  have hal : (ctl m0 + BitVec.ofNat 64 (16 * (g + 1))).toNat % 16 = 0 := by rw [he]; have := L.al; omega
  have hwf := wf1 (F := sF) (ret := 0) (a := (ctl m0 + BitVec.ofNat 64 (16 * (g + 1)), 16)) (frmOk C I.tail)
    (blkArea C L I.tail hW (Nat.succ_pos 15))
  have hm : Match (FE sF m0 st.data [(ctl m0 + BitVec.ofNat 64 (16 * (g + 1)), 16)]) gS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨I.tail.rsp.trans frm8.symm, I.r13.trans (BitVec.add_zero _).symm, trivial⟩ trivial
      ⟨align16 hal, trivial⟩ trivial
  refine I.tail.testR C.G.acc (blkIn C L I.tail hW 0) (sl_in C.hp (by omega) (by decide)) hx hwf hm rfl hmem (hsame .rsp (by simp)) hpc
    fun st1 T1 hm1 hd1 hpc1 ↦ ?_
  have kp : ∀ r ∈ [Reg64.rsp, .rbx, .r15, .rbp], st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ kept_of_same hm hm1 hsame hr
  generalize hy : (grpMsk 1).eval (FE sF m0 st.data [(ctl m0 + BitVec.ofNat 64 (16 * (g + 1)), 16)]) = y
  have hbits : ∀ j < 16, (nlo y).testBit j = bucketFull m0.dmem (ctl m0) (16 * (g + 1) + j) :=
    fun j hj ↦ by rw [← hy]; exact (nlo_grp 1 hj).trans (grp_byte C L I.tail hg1 hj)
  have I1 : Sc rt S σ bl m0 mp pre t (g + 1) (nlo y) st1 :=
    { tail := T1
      rbx := (kp .rbx (by simp)).trans I.rbx
      kept := noK
      grp := I.grp.next rfl (nlo_lt y) hbits
      hg := hg1
      r12 := by
        rw [hm1.regs _ _ h12]
        show BinOp.apply .add .W64 (BitVec.ofNat 64 _) (st.data.regs.get64 .r12) = _
        rw [I.r12]
        simp only [BinOp.apply, low_W64, ext_W64]
        exact r13_next _ _
      r13 := by
        rw [hm1.regs _ _ h13]
        show ctl m0 + BitVec.ofNat 64 (16 * (g + 1)) + BitVec.ofInt 64 16 = _
        rw [show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, add_add_ofNat,
          show 16 * (g + 1) + 16 = 16 * (g + 1 + 1) by omega]
      r14 := by rw [hm1.regs _ _ h14, ← hy]; exact mergeXor_lo _ _
      r15 := (kp .r15 (by simp)).trans I.r15
      rbp := (kp .rbp (by simp)).trans I.rbp
      loc := by unfold FW; rw [hd1]; exact I.loc }
  have hc : (SBool.cmp .eq .W16 (.bin .xor .W16 (grpMsk 1) (.lit 18446744073709551615)) (.lit 0)).eval
      (FE sF m0 st.data [(ctl m0 + BitVec.ofNat 64 (16 * (g + 1)), 16)]) = decide (nlo y = 0) := by
    rw [← hy]
    exact xorZero _
  rw [hc, sl_len (by omega), Nat.add_assoc] at hpc1
  by_cases hB : nlo y = 0
  · simp only [hB, decide_true, ↓reduceIte] at hpc1
    exact ih (msk m0 - 16 * (g + 1)) (by omega) (g + 1) st1 rfl (hB ▸ I1) (hpc1.trans (C.lbl l59))
  · simp only [hB, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    exact bk (g + 1) _ st1 I1 hB hpc1

/-- **The head** (`56`): a full bucket left in the group, or the next groups. -/
theorem scan_head {t g B : Nat} (I : Sc rt S σ bl m0 mp pre t g B st) (hpc : st.pc = Host.addrOf (k + 56))
    (bk : ∀ g B st', Sc rt S σ bl m0 mp pre t g B st' → B ≠ 0 → st'.pc = Host.addrOf (k + 66) →
      Eventually ρ.tr R st') : Eventually ρ.tr R st := by
  obtain ⟨hl, -, -, -, -, -, -, l66, -⟩ := labels
  obtain ⟨-, -, -, hb, -⟩ := scan
  obtain ⟨S', x, hx, rfl, hmem, hsame⟩ := hb
  have hm : Match (FE sF m0 st.data []) (frS 72) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨I.tail.rsp.trans frm8.symm, trivial⟩ trivial trivial trivial
  refine I.tail.testR C.G.acc (frmIn C _ _) (sl_in C.hp (by omega) (by decide)) hx (wf0 (frmOk C I.tail)) hm rfl hmem
    (hsame .rsp (by simp)) hpc fun st1 T1 hm1 hd1 hpc1 ↦ ?_
  have kp : ∀ r ∈ scRegs, st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦ kept_of_same hm hm1 hsame hr
  have I1 : Sc rt S σ bl m0 mp pre t g B st1 :=
    { tail := T1
      rbx := (kp .rbx (by simp)).trans I.rbx
      kept := noK
      grp := I.grp
      hg := I.hg
      r12 := (kp .r12 (by simp)).trans I.r12
      r13 := (kp .r13 (by simp)).trans I.r13
      r14 := by rw [kp .r14 (by simp)]; exact I.r14
      r15 := (kp .r15 (by simp)).trans I.r15
      rbp := (kp .rbp (by simp)).trans I.rbp
      loc := by unfold FW; rw [hd1]; exact I.loc }
  have hc : (SBool.not (.cmp .eq .W16 (.bin .and .W16 (.reg .r14) (.reg .r14)) (.lit 0))).eval
      (FE sF m0 st.data []) = !decide (B = 0) := by
    simp only [SBool.eval, Sym.eval, Env.ofMachine_regs]
    rw [andZero, I.r14]
  rw [hc, sl_len (by omega), Nat.add_assoc] at hpc1
  by_cases hB : B = 0
  · subst hB
    simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc1
    exact scan_groups C L bk _ g st1 rfl I1 hpc1
  · simp only [hB, decide_false, Bool.not_false, ↓reduceIte] at hpc1
    exact bk g B st1 I1 hB (hpc1.trans (C.lbl l66))

/-! ## A full bucket -/

/-- **The bucket done** (`52`): its bit cleared and one item fewer: the next, or the end. -/
theorem scan_next {t g B : Nat} (hB : B ≠ 0) (ht : t < itm m0)
    (T : Tail sF rt S σ bl m0 mp (bl.take (pre ++ lv m0 (t + 1)).length) st)
    (grp : GrpInv m0.dmem (ctl m0) (msk m0) t g B) (hg : 16 * g ≤ msk m0)
    (rbx : st.data.regs.get64 .rbx = reg m0 .rdi)
    (r12 : st.data.regs.get64 .r12 = ctl m0 - BitVec.ofNat 64 (512 * g))
    (r13 : st.data.regs.get64 .r13 = ctl m0 + BitVec.ofNat 64 (16 * (g + 1)))
    (r14 : (st.data.regs.get64 .r14).toNat % 2 ^ 16 = B)
    (r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (itm m0 - t))
    (rbp : st.data.regs.get64 .rbp = (Kraken.label! "free").toBitVec)
    (loc : FW sF m0 st.data.dmem 8 (msk m0)) (hpc : st.pc = Host.addrOf (k + 52))
    (next : ∀ g B st', Sc rt S σ bl m0 mp pre (t + 1) g B st' → st'.pc = Host.addrOf (k + 56) →
      Eventually ρ.tr R st')
    (done : ∀ st', Dn k rt S σ bl m0 mp pre st' → Eventually ρ.tr R st') :
    Eventually ρ.tr R st := by
  obtain ⟨hl, -, -, -, -, -, -, -, l76, -⟩ := labels
  obtain ⟨-, -, hb, -⟩ := scan
  obtain ⟨S', x, hx, rfl, hmem, h14, h15, hsame⟩ := hb
  have hitm : itm m0 < 2 ^ 64 := fieldOf_lt _ _ _
  have hm : Match (FE sF m0 st.data []) (frS 72) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨T.rsp.trans frm8.symm, trivial⟩ trivial trivial trivial
  refine T.testR C.G.acc (frmIn C _ _) (sl_in C.hp (by omega) (by decide)) hx (wf0 (frmOk C T)) hm rfl hmem
    (hsame .rsp (by simp)) hpc fun st1 T1 hm1 hd1 hpc1 ↦ ?_
  have kp : ∀ r ∈ [Reg64.rsp, .rbx, .r12, .r13, .rbp], st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ kept_of_same hm hm1 hsame hr
  have hloc : FW sF m0 st1.data.dmem 8 (msk m0) := by unfold FW; rw [hd1]; exact loc
  have hc : (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r15) (.lit 1)) (.lit 0)).eval (FE sF m0 st.data []) =
      decide (itm m0 - t = 1) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0) = _
    rw [r15, sub1_eq0 (by omega) (by omega)]
  rw [hc, sl_len (by omega), Nat.add_assoc] at hpc1
  by_cases hlast : itm m0 - t = 1
  · simp only [hlast, decide_true, ↓reduceIte] at hpc1
    have e : t + 1 = itm m0 := by omega
    rw [e] at T1
    exact done st1 { tail := T1, rbx := (kp .rbx (by simp)).trans rbx, kept := noK, loc := hloc, pc := hpc1.trans (C.lbl l76) }
  · simp only [hlast, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    refine next g (B &&& (B - 1)) st1
      { tail := T1
        rbx := (kp .rbx (by simp)).trans rbx
        kept := noK
        grp := grp.clear hB (by have := L.len; unfold fl at this; omega)
        hg := hg
        r12 := (kp .r12 (by simp)).trans r12
        r13 := (kp .r13 (by simp)).trans r13
        r14 := by
          rw [hm1.regs _ _ h14]
          exact (blsr_lo (st.data.regs.get64 .r14) (by omega)).trans (by rw [r14])
        r15 := by
          rw [hm1.regs _ _ h15]
          show BinOp.apply .sub .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1) = _
          rw [r15]
          apply BitVec.eq_of_toNat_eq
          rw [sub1_toNat (by omega) (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          omega
        rbp := (kp .rbp (by simp)).trans rbp
        loc := hloc } hpc1

omit C L in
/-- The bucket's end, from the mask's lowest bit: 24 above the capacity. -/
theorem bucketKey_eval {t g B : Nat} (I : Sc rt S σ bl m0 mp pre t g B st) (hB : B ≠ 0) (env : Env)
    (he : env.regs = st.data.regs.get64) :
    bucketKey.eval env = bv m0 ((fl m0)[t]'I.grp.tlt) + BitVec.ofInt 64 24 := by
  obtain ⟨hge, hlt, hb, hlow⟩ := I.grp.hit hB
  have hx : (st.data.regs.get64 .r14).toNat % 2 ^ 16 ≠ 0 := by rw [I.r14]; exact hB
  obtain ⟨hcb, hcl, hc16⟩ := ctz32_lo _ hx
  rw [I.r14] at hcb hcl
  have e := lowest_unique hcb hcl hb hlow
  have hsh := ctzShl _ hc16
  rw [e] at hsh
  show BinOp.apply .sub .W64 (env.regs .r12)
    (BinOp.apply .shl .W32 (UnOp.apply .ctz .W32 (env.regs .r14)) (BitVec.ofNat 64 5)) = _
  rw [he, show BinOp.apply .shl .W32 _ _ = BitVec.ofNat 64 (32 * ((fi m0.dmem (ctl m0) (msk m0))[t]'I.grp.tlt - 16 * g))
    from BitVec.eq_of_toNat_eq (by rw [hsh, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [I.r12, bk_end _ _ _ hge, bv, BitVec.add_assoc]
  rfl

/-- Word `f` of a bucket's `Vec`, at `a` in the table's block, at a state of the scan: its entry value. -/
theorem bv_word {t : Nat} {a : BitVec 64} (hW : Within a 16 bt.1 bt.2)
    (T : Tail sF rt S σ bl m0 mp (bl.take (pre ++ lv m0 t).length) st) {f : Nat} (hf : 8 * f + 8 ≤ 16)
    (ret : BitVec 64) : (FE sF m0 st.data [(a, 16)] ret).load 1 (8 * f) 8 =
      BitVec.ofNat 64 (fieldOf m0.dmem (a) f) := by
  have hW8 : Within (a + BitVec.ofNat 64 (8 * f)) 8 bt.1 bt.2 :=
    (within_add (hW.noWrap (C.V.blk L.mem).2.2) hf (Nat.succ_pos 7)).trans hW
  exact (load_rest (F := sF) (rest := [(a, 16)]) (r := 0) (b := a) (sz := 16) rfl).trans
    (congrArg (BitVec.ofNat 64) (T.wordOf_blk C.V C.P L.mem (L.notin t) hW8))

/-- **A bucket's `Vec`'s buffer** (`73`, `75`), its capacity not zero: given back, on to `52`. -/
theorem bv_free {t : Nat} {a : BitVec 64} (hW : Within a 16 bt.1 bt.2)
    (hsucc : lv m0 (t + 1) = lv m0 t ++ [ptrOf m0.dmem (a) 1])
    (T : Tail sF rt S σ bl m0 mp (bl.take (pre ++ lv m0 t).length) st)
    (rax : st.data.regs.get64 .rax = a + BitVec.ofInt 64 24)
    (rbp : st.data.regs.get64 .rbp = (Kraken.label! "free").toBitVec)
    (loc : FW sF m0 st.data.dmem 8 (msk m0)) (hpc : st.pc = Host.addrOf (k + 73))
    (cont : ∀ st', Tail sF rt S σ bl m0 mp (bl.take (pre ++ lv m0 (t + 1)).length) st' →
      (∀ r ∈ [Reg64.rbx, .r12, .r13, .r14, .r15, .rbp], st'.data.regs.get64 r = st.data.regs.get64 r) →
      FW sF m0 st'.data.dmem 8 (msk m0) → st'.pc = Host.addrOf (k + 52) → Eventually ρ.tr R st') :
    Eventually ρ.tr R st := by
  obtain ⟨hl, -, -, -, l52, -⟩ := labels
  obtain ⟨-, -, -, -, -, -, hcall, hjmp⟩ := scan
  have hpfx := L.pfx (t + 1)
  rw [hsucc, ← List.append_assoc] at hpfx
  obtain ⟨b, rr, hbe, hb1, hbt⟩ := take_next C.hA hpfx
  obtain ⟨S2, x2, hx2, rfl, hmem2, hrsp2, hkeep2, hrdi2⟩ := hcall
  have hm2 : ∀ ret, Match (FE sF m0 st.data [(a, 16)] ret) bcS st.data := fun ret ↦
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨T.rsp.trans frm8.symm, rbp, trivial⟩ trivial trivial ⟨rax, trivial⟩
  refine T.callR C.V C.P C.G C.hSf (blkIn C L T hW _) (sl_in C.hp (by omega) (by decide)) hx2
    (wf1 (frmOk C T) (blkArea C L T hW (Nat.succ_pos 15))) rfl (hm2 _) rfl rfl hmem2 hrsp2 hkeep2 hrdi2
    ((bv_word C L hW T (f := 1) (by decide) _).trans hb1.symm) hpc (r := rr) ⟨[], by rw [List.append_nil, hbe]⟩
    fun st3 T3 hpc3 hsv3 hl3 ↦ ?_
  have hloc3 : FW sF m0 st3.data.dmem 8 (msk m0) := by
    unfold FW; rw [C.V.loc_word hl3 (le_refl 8) (by decide)]; exact loc
  rw [← hbt, List.append_assoc, ← hsucc] at T3
  rw [sl_len (by omega), Nat.add_assoc] at hpc3
  -- The jump to `52`.
  obtain ⟨S4, x4, hx4, rfl, hmem4, hsame4⟩ := hjmp
  have hm4 : Match (FE sF m0 st3.data []) (frS 72) st3.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨T3.rsp.trans frm8.symm, trivial⟩ trivial trivial trivial
  refine T3.jumpR C.G.acc (frmIn C _ _) (sl_in C.hp (by omega) (by decide)) hx4 (wf0 (frmOk C T3)) hm4 rfl hmem4
    (hsame4 .rsp (by simp)) hpc3 fun st5 T5 hm5 hd5 hpc5 ↦ ?_
  refine cont st5 T5 (fun r hr ↦ (kept_of_same hm4 hm5 hsame4 (List.mem_cons_of_mem _ hr)).trans (hsv3 r ?_))
    (by unfold FW; rw [hd5]; exact hloc3) (hpc5.trans (C.lbl l52))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **A bucket's test** (`66`): its `Vec`'s capacity, RAX the bucket's end. -/
theorem bv_test {t g B : Nat} {a : BitVec 64} (I : Sc rt S σ bl m0 mp pre t g B st)
    (hW : Within a 16 bt.1 bt.2) (key : bucketKey.eval (FE sF m0 st.data [(a, 16)]) = a + BitVec.ofInt 64 24)
    (hpc : st.pc = Host.addrOf (k + 66))
    (cont : ∀ st', Tail sF rt S σ bl m0 mp (bl.take (pre ++ lv m0 t).length) st' →
      (∀ r ∈ scRegs, st'.data.regs.get64 r = st.data.regs.get64 r) →
      st'.data.regs.get64 .rax = a + BitVec.ofInt 64 24 → FW sF m0 st'.data.dmem 8 (msk m0) →
      st'.pc = (if fieldOf m0.dmem (a) 0 = 0 then Host.addrOf (k + 52) else Host.addrOf (k + 73)) →
      Eventually ρ.tr R st') : Eventually ρ.tr R st := by
  obtain ⟨hl, -, -, -, l52, -⟩ := labels
  obtain ⟨-, -, -, -, -, hb, -⟩ := scan
  obtain ⟨S', x, hx, rfl, hmem, hrax, hsame⟩ := hb
  have hm : Match (FE sF m0 st.data [(a, 16)]) bkS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨I.tail.rsp.trans frm8.symm, trivial⟩ trivial trivial ⟨key, trivial⟩
  refine I.tail.testR C.G.acc (blkIn C L I.tail hW 0) (sl_in C.hp (by omega) (by decide)) hx
    (wf1 (frmOk C I.tail) (blkArea C L I.tail hW (Nat.succ_pos 15))) hm rfl hmem (hsame .rsp (by simp)) hpc
    fun st1 T1 hm1 hd1 hpc1 ↦ ?_
  refine cont st1 T1 (fun r hr ↦ kept_of_same hm hm1 hsame hr) ((hm1.regs _ _ hrax).trans key)
    (by unfold FW; rw [hd1]; exact I.loc) ?_
  have hc : (FE sF m0 st.data [(a, 16)]).load 1 0 8 = BitVec.ofNat 64 (fieldOf m0.dmem (a) 0) :=
    bv_word C L hW I.tail (f := 0) (by decide) 0
  rw [cz_eval hc (fieldOf_lt _ _ _), sl_len (by omega), Nat.add_assoc, C.lbl l52] at hpc1
  simpa only [decide_eq_true_eq] using hpc1

/-- **A full bucket** (`66`): its `Vec`'s buffer given back if its capacity is not zero, then `52`. -/
theorem scan_bucket {t g B : Nat} (I : Sc rt S σ bl m0 mp pre t g B st) (hB : B ≠ 0)
    (hpc : st.pc = Host.addrOf (k + 66))
    (next : ∀ g B st', Sc rt S σ bl m0 mp pre (t + 1) g B st' → st'.pc = Host.addrOf (k + 56) →
      Eventually ρ.tr R st')
    (done : ∀ st', Dn k rt S σ bl m0 mp pre st' → Eventually ρ.tr R st') :
    Eventually ρ.tr R st := by
  have ht := I.grp.tlt
  have hti : t < itm m0 := by have := L.len; unfold fl at this; omega
  obtain ⟨i, hit⟩ : ∃ i, (fl m0)[t]'ht = i := ⟨_, rfl⟩
  have hi : i ≤ msk m0 := hit ▸ (fi_getElem_mem ht).1
  have hsucc := lv_succ (m0 := m0) ht
  rw [hit] at hsucc
  -- From `52` on.
  have go : ∀ st', Tail sF rt S σ bl m0 mp (bl.take (pre ++ lv m0 (t + 1)).length) st' →
      (∀ r ∈ [Reg64.rbx, .r12, .r13, .r14, .r15, .rbp], st'.data.regs.get64 r = st.data.regs.get64 r) →
      FW sF m0 st'.data.dmem 8 (msk m0) → st'.pc = Host.addrOf (k + 52) → Eventually ρ.tr R st' :=
    fun st' T' hr hloc hp ↦ scan_next C L hB hti T' I.grp I.hg ((hr .rbx (by simp)).trans I.rbx)
      ((hr .r12 (by simp)).trans I.r12) ((hr .r13 (by simp)).trans I.r13)
      (by rw [hr .r14 (by simp)]; exact I.r14) ((hr .r15 (by simp)).trans I.r15)
      ((hr .rbp (by simp)).trans I.rbp) hloc hp next done
  have hW := bv_in C L hi
  have key := bucketKey_eval I hB (FE sF m0 st.data [(bv m0 i, 16)]) rfl
  rw [hit] at key
  refine bv_test C L I hW key hpc fun st1 T1 kp hrax hloc hpc1 ↦ ?_
  by_cases hz : fieldOf m0.dmem (bv m0 i) 0 = 0
  · simp only [hz, ↓reduceIte] at hpc1
    refine go st1 ?_ (fun r hr ↦ kp r (List.mem_cons_of_mem _ hr)) hloc hpc1
    rw [hsucc, vecFree_zero hz, List.append_nil]
    exact T1
  · simp only [hz, ↓reduceIte] at hpc1
    rw [vecFree_ne hz] at hsucc
    exact bv_free C L hW hsucc T1 hrax ((kp .rbp (by simp)).trans I.rbp) hloc hpc1 fun st2 T2 kp2 hloc2 hpc2 ↦
      go st2 T2 (fun r hr ↦ (kp2 r hr).trans (kp r (List.mem_cons_of_mem _ hr))) hloc2 hpc2

/-- **The scan**, from the head (`56`) to its end, by induction on the full buckets left. -/
theorem scan_all (done : ∀ st', Dn k rt S σ bl m0 mp pre st' → Eventually ρ.tr R st') :
    ∀ n t g B st, itm m0 - t = n → Sc rt S σ bl m0 mp pre t g B st → st.pc = Host.addrOf (k + 56) →
      Eventually ρ.tr R st := by
  intro n
  induction n with
  | zero =>
    intro t g B st hn I _
    have := I.grp.tlt
    have := L.len
    unfold fl at this
    omega
  | succ n ih =>
    intro t g B st hn I hpc
    exact scan_head C L I hpc fun g' B' st' I' hB hpc' ↦ scan_bucket C L I' hB hpc'
      (fun g2 B2 st2 I2 hpc2 ↦ ih (t + 1) g2 B2 st2 (by omega) I2 hpc2) done

end

end

end ProverX64V3Clmul.DropGlue.Seg
