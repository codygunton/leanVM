module

public import ProverX64V3Clmul.DropGlue.OutLay
public import ProverX64V3Clmul.DropGlue.SegLinks
public import ProverAsm.Heavy

/-!
# `drop_glue::<Segment>` meets its contract (x86-64)

The drop frees, in order, the addresses `segFree` lists: the seeds' and the overlay's tables (`Cx.tbl`),
the links' `Vec`s (`SegLinks`) and table (`links_spec`), the three `Vec`s, the cache's table by a tail
call (`segDropE_spec`, for a run `ρ`; `segDropH_spec`, the program's own). What it reads of the links' table lies in that table's block, which it frees
after them (`Lk`).
-/

namespace ProverX64V3Clmul.DropGlue.Seg

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Shim.Drop ProverAsm.Model.End ProverX64V3Clmul.DropGlue.Obj
open ProverX64V3Clmul.DropGlue.RowSet (Runs Same cz tz cz_eval tz_eval wordOf_lt8)
open ProverX64V3Clmul.Shim.Drop.Hints (fi grpInv_start nlo nlo_lt nlo_grp not32_lo)

/-! ## Sizes -/

public section

/-- Rounding down to 16, by the mask `2 ^ 64 - 16`. -/
theorem and16_nat {x : Nat} (hx : x < 2 ^ 64) : x &&& 18446744073709551600 = x / 16 * 16 := by
  rw [show (18446744073709551600 : Nat) = (2 ^ 60 - 1) <<< 4 by decide,
    show x / 16 * 16 = x >>> 4 <<< 4 by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftRight]
  by_cases h4 : 4 ≤ i
  · rw [Nat.add_sub_cancel' h4]
    by_cases h64 : i < 64
    · simp [h4, show i - 4 < 60 by omega]
    · have : x.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  · simp [h4]

theorem and16_apply {x : Nat} (hx : x < 2 ^ 64) :
    BinOp.apply .and .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 18446744073709551600) =
      BitVec.ofNat 64 (x / 16 * 16) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (show 18446744073709551600 < 2 ^ 64 by decide), and16_nat hx,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self x 16) hx)]

theorem add_apply (x y : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x + y) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.ofNat_add]

theorem mul_apply (x y : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x * y) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.ofNat_mul]

/-- `shl` by `s` on 64 bits. -/
theorem shl_apply {s : Nat} (hs : shiftCount .W64 (BitVec.ofNat 64 s) = s) (x : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 s) = BitVec.ofNat 64 (2 ^ s * x) := by
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm,
    Nat.mul_mod_mod]

section
variable [Kraken.Labels] {env : Env} {m : Nat}

theorem seedZ_eval (h : env.regs .rcx = BitVec.ofNat 64 m) (hm : 40 * m < 2 ^ 64) :
    seedZ.eval env = BitVec.ofNat 64 (40 * m / 16 * 16) := by
  show BinOp.apply .and .W64 (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (env.regs .rcx) (BitVec.ofNat 64 8))
    (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (env.regs .rcx) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 4)))
    (BitVec.ofNat 64 18446744073709551600) = _
  rw [h, mul_apply, mul_apply, add_apply, show m * 8 + m * 8 * 4 = 40 * m by omega, and16_apply hm]

theorem overZ_eval (h : env.regs .rax = BitVec.ofNat 64 m) : overZ.eval env = BitVec.ofNat 64 (48 * m) := by
  show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (env.regs .rax) (BitVec.ofNat 64 4))
    (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (env.regs .rax) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 2)) = _
  rw [h, shl_apply (by decide), mul_apply, add_apply, show 2 ^ 4 * m + 2 ^ 4 * m * 2 = 48 * m by omega]

theorem linkZ_eval (h : env.load 0 8 8 = BitVec.ofNat 64 m) : linkZ.eval env = BitVec.ofNat 64 (32 * m) := by
  show BinOp.apply .shl .W64 (env.load 0 8 8) (BitVec.ofNat 64 5) = _
  rw [h, shl_apply (by decide), show 2 ^ 5 = 32 from rfl]

theorem cacheZ_eval (h : env.regs .rcx = BitVec.ofNat 64 m) : cacheZ.eval env = BitVec.ofNat 64 (16 * m) := by
  show BinOp.apply .shl .W64 (env.regs .rcx) (BitVec.ofNat 64 4) = _
  rw [h, shl_apply (by decide), show 2 ^ 4 = 16 from rfl]

/-- A size's test is not the overflow's value. -/
theorem size_test {Z M : Sym} {z v : Nat} (hZ : Z.eval env = BitVec.ofNat 64 z)
    (hM : M.eval env = BitVec.ofNat 64 m) (h : z + m < v) (hv : v < 2 ^ 64) : (sizeT Z M v).eval env = false := by
  show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (Z.eval env) (M.eval env)) (BitVec.ofNat 64 v) = false
  rw [hZ, hM, add_apply, CmpOp.apply, low_W64, low_W64, beq_eq_false_iff_ne]
  intro he
  have := congrArg BitVec.toNat he
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans h hv), Nat.mod_eq_of_lt hv] at this
  omega

/-- A table's block, `u` below the control bytes less the size `z`. -/
theorem blkS_eval {L o u z : Nat} {r : Reg64} {c : BitVec 64} (hL : BitVec.ofNat 64 L = -BitVec.ofNat 64 u)
    (hc : env.load 1 o 8 = c) (hr : env.regs r = BitVec.ofNat 64 z) :
    (blkS L o r).eval env = c - BitVec.ofNat 64 (z + u) := by
  show BinOp.apply .add .W64 (BitVec.ofNat 64 L) (BinOp.apply .sub .W64 (env.load 1 o 8) (env.regs r)) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [hL, hc, hr, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 u = y
  generalize BitVec.ofNat 64 z = w
  show (-y + (c - w) : BitVec 64) = c - (w + y)
  bv_omega

end

/-! ## A table's block -/

section
variable [Host] {ρ : RunCfg} {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {A : List (BitVec 64)} {bl : List Blk}
  {m0 mp : MachineData} {st : MachineState} {R : MachineState → Prop} {pre : List (BitVec 64)}

/-- **A mask's test** (the mask at `o`): `0`, on to `l`, else past it, the mask in `r`. -/
theorem mask_test (C : Cx ρ sCode sF 208 k rt S Sf σ A bl m0 mp) {n : Nat} (I : Inv sF rt S σ bl m0 mp n st)
    {a w o i : Nat} {l : Label} {r : Reg64} (hT : Test sCode sF 208 a w (tz o) l [(r, .load 1 o 8)])
    (hl : sCode[i]? = some (.label l)) (hlen : a + w ≤ sCode.length) (hw : 0 < w) (ho : o + 8 ≤ 208)
    (hpc : st.pc = Host.addrOf (k + a))
    (cont : ∀ st', Inv sF rt S σ bl m0 mp n st' →
      st'.data.regs.get64 r = BitVec.ofNat 64 (wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8) →
      st'.pc = (if wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 = 0 then Host.addrOf (k + i)
        else Host.addrOf (k + (a + w))) → Eventually ρ.tr R st') :
    Eventually ρ.tr R st := by
  refine C.test I hT hlen hw hpc fun st1 I1 _ hxs hpc1 ↦ cont st1 I1 ?_ ?_
  · exact (hxs _ List.mem_cons_self).trans (C.load I ho 0)
  · rw [tz_eval (C.load I ho 0) (wordOf_lt8 _ _), C.lbl hl] at hpc1
    simpa only [decide_eq_true_eq] using hpc1

/-- What a table's size's test and free need of its size: `z` the buckets' bytes as the code computes them,
`u` below the control bytes. -/
structure Sz (e m z u v : Nat) : Prop where
  fits : TableFits e m
  size : z + u = (e * (m + 1) + 15) / 16 * 16
  big : 2 ^ 63 ≤ v
  lt : v < 2 ^ 64

omit [Host] in
/-- The size's test's sum is below the overflow's value. -/
theorem Sz.sum {e m z u v : Nat} (h : Sz e m z u v) : z + m < v := by
  have h1 := h.fits
  have h2 := h.size
  have h3 := h.big
  unfold TableFits at h1
  omega

/-- **A table's block** (`a`, the size's test; `a'`, the call of `free`): given back unless its mask is
`0`. -/
theorem tbl (C : Cx ρ sCode sF 208 k rt S Sf σ A bl m0 mp) (I : Inv sF rt S σ bl m0 mp pre.length st)
    {a w a' w' e m z u v o L : Nat} {Z M : Sym} {r : Reg64} {l : Label} {c : BitVec 64}
    (hT : Test sCode sF 208 a w (sizeT Z M v) l [(r, Z)]) (hT' : Call sCode sF 208 a' w' "free" (blkS L o r))
    (ha : a + w = a') (hw : 0 < w) (hlen : a' + w' ≤ sCode.length) (hw' : 0 < w') (ho : o + 8 ≤ 208)
    (hs : m ≠ 0 → Sz e m z u v) (hL : BitVec.ofNat 64 L = -BitVec.ofNat 64 u)
    (hc : BitVec.ofNat 64 (wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8) = c)
    (hM : M.eval (tEnv sF 208 m0 st.data 0) = BitVec.ofNat 64 m)
    (hZ : Z.eval (tEnv sF 208 m0 st.data 0) = BitVec.ofNat 64 z)
    (hpre : pre ++ tableFree e c m <+: A)
    (hpc : st.pc = if m = 0 then Host.addrOf (k + (a' + w')) else Host.addrOf (k + a))
    (cont : ∀ st', Inv sF rt S σ bl m0 mp (pre ++ tableFree e c m).length st' →
      st'.pc = Host.addrOf (k + (a' + w')) → Eventually ρ.tr R st') :
    Eventually ρ.tr R st := by
  by_cases h0 : m = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)] at hpc
    refine cont st ?_ hpc
    rw [tableFree, ite_eq_left_of_eq_true _ _ (eq_true h0), List.append_nil]
    exact I
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0)] at hpc
  have hs := hs h0
  refine C.test I hT (by omega) hw hpc fun st1 I1 _ hxs hpc1 ↦ ?_
  rw [size_test hZ hM hs.sum hs.lt, ha] at hpc1
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc1
  rw [tableFree, ite_eq_right_of_eq_false _ _ (eq_false h0), ← hs.size] at hpre cont
  exact C.free I1 hT' hlen hw' hpre (fun ret ↦ blkS_eval hL ((C.load I1 ho ret).trans hc)
    ((hxs _ List.mem_cons_self).trans hZ)) hpc1 cont

/-! ## The links -/

/-- **The links' end** (`76`): the table's block. -/
theorem links_end (C : Cx ρ sCode sF 208 k rt S Sf σ A bl m0 mp) {bt : Blk} (L : Lk A bl m0 pre bt) (h0 : msk m0 ≠ 0) (hok : LinksOk m0.dmem (lh m0))
    (hpre : pre ++ linksFree m0.dmem (lh m0) <+: A) (D : Dn k rt S σ bl m0 mp pre st)
    (cont : ∀ st', Inv sF rt S σ bl m0 mp (pre ++ linksFree m0.dmem (lh m0)).length st' →
      st'.pc = Host.addrOf (k + 87) → Eventually ρ.tr R st') : Eventually ρ.tr R st := by
  obtain ⟨hl, -⟩ := labels
  obtain ⟨-, -, -, -, -, -, -, t76, t83, -⟩ := tables
  have ew : ∀ j, wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 (152 + 8 * j)) 8 = fieldOf m0.dmem (lh m0) j :=
    fun j ↦ (fieldOf_off _ _ 152 j).symm
  have hM : (tEnv sF 208 m0 st.data 0).load 0 8 8 = BitVec.ofNat 64 (msk m0) :=
    load_frameN (F := sF) (rest := [(reg m0 .rdi, 208), (gotAddr "free", 8)]) (ret := 0) D.loc
  have hE : pre ++ lv m0 (itm m0) ++ tableFree 32 (ctl m0) (msk m0) = pre ++ linksFree m0.dmem (lh m0) := by
    rw [linksFree_eq h0, lv_all (Nat.le_of_eq L.len), List.append_assoc, tableFree,
      ite_eq_right_of_eq_false _ _ (eq_false h0),
      show (32 * (msk m0 + 1) + 15) / 16 * 16 = 32 * (msk m0 + 1) by omega]
  refine tbl C D.toInv (e := 32) (m := msk m0) (c := ctl m0) (z := 32 * msk m0) (u := 32) t76 t83 rfl (by decide) (by omega) (by decide)
    (by decide) (fun _ ↦ ⟨(hok h0).2.2.2, by omega, by decide, by decide⟩) (by decide)
    (congrArg (BitVec.ofNat 64) (ew 0)) hM (linkZ_eval hM) (by rw [hE]; exact hpre)
    (by rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]; exact D.pc) (by rw [hE]; exact cont)

/-- **The first group's environment**: the frame, the segment, `free`'s GOT slot, only read, and the links' first 16 control bytes. -/
abbrev gEnv (m0 m : MachineData) : Env :=
  { FE sF m0 m [(reg m0 .rdi, 208), (gotAddr "free", 8), (ctl m0, 16)] with roRegions := [2] }

/-- That environment is well formed, its bytes are the run's, and `g0S` matches it. -/
theorem group0 (C : Cx ρ sCode sF 208 k rt S Sf σ A bl m0 mp) {bt : Blk} (L : Lk A bl m0 pre bt) {st2 : MachineState}
    (T0 : Tail sF rt S σ bl m0 mp (bl.take (pre ++ lv m0 0).length) st2) (rbx2 : st2.data.regs.get64 .rbx = reg m0 .rdi) :
    (gEnv m0 st2.data).WF ∧ EnvIn (ρ.Rd st2.data.dmem) (ρ.Wr st2.data.dmem) (gEnv m0 st2.data) ∧ Match (gEnv m0 st2.data) g0S st2.data ∧
      (gEnv m0 st2.data).load 1 152 8 = ctl m0 := by
  have ew : ∀ j, wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 (152 + 8 * j)) 8 = fieldOf m0.dmem (lh m0) j :=
    fun j ↦ (fieldOf_off _ _ 152 j).symm
  have hW : Within (ctl m0) 16 bt.1 bt.2 := by
    have := (grp_in C L (g := 0) (Nat.zero_le _)).2
    rwa [Nat.mul_zero, BitVec.add_zero] at this
  have aO := C.V.area_obj (T0.kept C.P) vObj_mem within_self C.hN
  have aG := C.V.area_got (T0.kept C.P)
  have aB := blkArea C L T0 hW (Nat.succ_pos 15)
  have hwf : (gEnv m0 st2.data).WF :=
    wf_ro (env := FE sF m0 st2.data [(reg m0 .rdi, 208), (gotAddr "free", 8), (ctl m0, 16)]) (wf3 (frmOk C T0) aO aG aB (C.V.apart_og vObj_mem within_self C.hN)
      (C.V.apart_ob vObj_mem L.mem within_self hW C.hN (Nat.succ_pos 15))
      (apart_symm (C.V.apart_bg L.mem hW (Nat.succ_pos 15))))
  have e152 : (gEnv m0 st2.data).load 1 152 8 = ctl m0 := by
    show (FE sF m0 st2.data [(reg m0 .rdi, 208), (gotAddr "free", 8), (ctl m0, 16)]).load 1 152 8 = _
    rw [load_rest (r := 0) rfl, T0.wordOf_obj C.V C.P vObj_mem (C.within (o := 152) (by decide) (by decide))]
    exact congrArg (BitVec.ofNat 64) (ew 0)
  have hin3 : EnvIn (ρ.Rd st2.data.dmem) (ρ.Wr st2.data.dmem) (gEnv m0 st2.data) :=
    C.G.toPerm.env_in C.V C.G.acc
      ⟨fun i hi ↦ have h := C.G.toPerm.obj_in C.V vObj_mem within_self st2.data.dmem i hi; ⟨h.1, fun _ ↦ h.2⟩,
        fun i hi ↦ ⟨C.G.got_in _ i hi, fun h ↦ absurd (List.mem_singleton_self 2) h⟩,
        fun i hi ↦ have h := C.G.blk_in C.V C.P T0 L.mem (L.notin 0) hW i hi; ⟨h.1, fun _ ↦ h.2⟩, trivial⟩
  have hm := match_ofMachine_ro (m := st2.data) (ro := [2]) (regions := [frm sF m0, (reg m0 .rdi, 208), (gotAddr "free", 8), (ctl m0, 16)])
    (vars := fun _ ↦ 0) (ret := 0) (sregions := [72, 208, 8, 16]) (known := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]) (labels := [])
    (bounds := [alignFact 3 16]) (aliases := [(.label "free@GOTPCREL", 2, 0), (.load 1 152 8, 3, 0)]) ⟨rfl, rfl, rfl, rfl, trivial⟩
    ⟨T0.rsp.trans frm8.symm, rbx2.trans (BitVec.add_zero _).symm, trivial⟩ trivial ⟨align16 L.al, trivial⟩
    ⟨(BitVec.add_zero _).symm, e152.trans (BitVec.add_zero _).symm, trivial⟩
  have hm3 : Match (gEnv m0 st2.data) g0S st2.data := by
    apply hm.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "free")
    intro i hi
    rw [Nat.zero_add]
    exact C.got T0 i hi
  exact ⟨hwf, hin3, hm3, e152⟩

/-- **The links' first group** (`44`), then the scan. -/
theorem links_first (C : Cx ρ sCode sF 208 k rt S Sf σ A bl m0 mp) {bt : Blk} (L : Lk A bl m0 pre bt) (hi0 : itm m0 ≠ 0) {st2 : MachineState}
    (T0 : Tail sF rt S σ bl m0 mp (bl.take (pre ++ lv m0 0).length) st2) (rbx2 : st2.data.regs.get64 .rbx = reg m0 .rdi)
    (r152 : st2.data.regs.get64 .r15 = BitVec.ofNat 64 (itm m0)) (hloc2 : FW sF m0 st2.data.dmem 8 (msk m0)) (hpc2 : st2.pc = Host.addrOf (k + 44))
    (fin : ∀ st', Dn k rt S σ bl m0 mp pre st' → Eventually ρ.tr R st') : Eventually ρ.tr R st2 := by
  obtain ⟨hl, -, -, -, -, l56, -⟩ := labels
  obtain ⟨-, b44, -⟩ := scan
  -- `44`: the first group.
  obtain ⟨S3, x3, hx3, rfl, hmem3, hrsp3, hrbx3, h12, h13, h14, h15, hbp⟩ := b44
  obtain ⟨hwf, hin3, hm3, e152⟩ := group0 C L T0 rbx2
  refine T0.jumpR C.G.acc hin3 (sl_in C.hp (by omega) (by decide)) hx3 hwf hm3 rfl hmem3
    ⟨hrsp3.trans (by decide), by decide⟩ hpc2 fun st4 T4 hm4 hd4 hpc4 ↦ ?_
  generalize hy : (grpMsk 3).eval (gEnv m0 st2.data) = y
  have hbits : ∀ j < 16, (nlo y).testBit j = bucketFull m0.dmem (ctl m0) j := fun j hj ↦ by
    have h := grp_byte C L T0 (g := 0) (Nat.zero_le _) hj
    rw [Nat.mul_zero, BitVec.add_zero, Nat.zero_add] at h
    rw [← hy]
    exact (nlo_grp 3 hj).trans h
  refine scan_all C L fin _ 0 0 (nlo y) st4 rfl
    { tail := T4
      rbx := (hm4.regs _ _ hrbx3).trans (BitVec.add_zero _)
      kept := noK
      grp := grpInv_start (by have := L.len; unfold fl at this; omega) (nlo_lt y) hbits
      hg := Nat.zero_le _
      r12 := by rw [hm4.regs _ _ h12]; exact e152.trans (by rw [Nat.mul_zero, BitVec.sub_zero])
      r13 := by
        rw [hm4.regs _ _ h13]
        show BinOp.apply .add .W64 (Env.load _ 1 152 8) (BitVec.ofNat 64 16) = _
        rw [e152]
        simp only [BinOp.apply, low_W64, ext_W64]
      r14 := by rw [hm4.regs _ _ h14, ← hy]; exact not32_lo _
      r15 := by rw [hm4.regs _ _ h15]; exact r152
      rbp := hm4.regs _ _ hbp
      loc := by unfold FW; rw [hd4]; exact hloc2 } (hpc4.trans (C.lbl l56))

/-- **The links** (`36` to `87`): their `Vec`s' buffers, then the table's block. -/
theorem links_spec (C : Cx ρ sCode sF 208 k rt S Sf σ A bl m0 mp) (I : Inv sF rt S σ bl m0 mp pre.length st)
    (hok : LinksOk m0.dmem (lh m0)) (hpos : ∀ b ∈ bl, 0 < b.2)
    (hreads : ∀ r ∈ linksReads m0.dmem (lh m0), ∃ b ∈ bl, Within r.1 r.2 b.1 b.2)
    (hpre : pre ++ linksFree m0.dmem (lh m0) <+: A) (hpc : st.pc = Host.addrOf (k + 36))
    (cont : ∀ st', Inv sF rt S σ bl m0 mp (pre ++ linksFree m0.dmem (lh m0)).length st' →
      st'.pc = Host.addrOf (k + 87) → Eventually ρ.tr R st') :
    Eventually ρ.tr R st := by
  obtain ⟨hl, -, -, -, -, -, -, -, l76, l87, -⟩ := labels
  obtain ⟨-, -, -, -, -, -, t36, -⟩ := tables
  obtain ⟨b40, -⟩ := scan
  have ew : ∀ j, wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 (152 + 8 * j)) 8 = fieldOf m0.dmem (lh m0) j :=
    fun j ↦ (fieldOf_off _ _ 152 j).symm
  refine mask_test C I (i := 87) t36 l87 (by omega) (by decide) (by decide) hpc fun st1 I1 hrax hpc1 ↦ ?_
  rw [show wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 160) 8 = msk m0 from ew 1] at hrax hpc1
  by_cases h0 : msk m0 = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)] at hpc1
    refine cont st1 ?_ hpc1
    rw [linksFree, ite_eq_left_of_eq_true _ _ (eq_true h0), List.append_nil]
    exact I1
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0)] at hpc1
  obtain ⟨bt, L⟩ := lk_of C h0 hok hpos hreads hpre
  have fin : ∀ st', Dn k rt S σ bl m0 mp pre st' → Eventually ρ.tr R st' := fun _ D ↦ links_end C L h0 hok hpre D cont
  -- `40`: the mask saved, the items' test.
  obtain ⟨S', x, hx, rfl, hmem, hrsp, hrbx, hr15⟩ := b40
  have hm := C.mt I1 0
  refine I1.tail.writeR C.V C.P C.G.acc (C.tin _ _ _) (sl_in C.hp (by omega) (by decide)) hx (fun _ h ↦ by cases h) (C.wf I1 0) hm
    rfl rfl (by rw [hmem]; decide) ⟨hrsp.trans (by decide), by decide⟩ hpc1 fun st2 T2 hm2 _ hpc2 ↦ ?_
  have rbx2 : st2.data.regs.get64 .rbx = reg m0 .rdi := (hm2.regs _ _ hrbx).trans (BitVec.add_zero _)
  have hloc2 : FW sF m0 st2.data.dmem 8 (msk m0) := by
    unfold FW
    rw [loc_written hm2 rfl (by decide) (v := .reg .rax) (by rw [hmem]; decide)]
    show (st1.data.regs.get64 .rax).toNat = _
    rw [hrax, toNat_field]
  have e176 : (tEnv sF 208 m0 st1.data 0).load 1 176 8 = BitVec.ofNat 64 (itm m0) := by
    rw [C.load I1 (by decide) 0]
    exact congrArg (BitVec.ofNat 64) (ew 3)
  have r152 : st2.data.regs.get64 .r15 = BitVec.ofNat 64 (itm m0) := (hm2.regs _ _ hr15).trans e176
  simp only [PcOk] at hpc2
  rw [tz_eval e176 (wordOf_lt8 _ _), sl_len (by omega), Nat.add_assoc] at hpc2
  by_cases hi0 : itm m0 = 0
  · simp only [hi0, decide_true, ↓reduceIte] at hpc2
    refine fin st2 { tail := ?_, rbx := rbx2, kept := noK, loc := hloc2, pc := hpc2.trans (C.lbl l76) }
    rw [hi0, lv_zero, List.append_nil]
    exact T2
  simp only [hi0, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc2
  have T0 : Tail sF rt S σ bl m0 mp (bl.take (pre ++ lv m0 0).length) st2 := by
    rw [lv_zero, List.append_nil]; exact T2
  exact links_first C L hi0 T0 rbx2 r152 hloc2 hpc2 fin

/-! ## The contract -/

/-- **`drop_glue::<Segment>` meets its contract in a run `ρ`**, placed at `k`, using `free`'s contract with
`Sf ≤ S - 64` bytes of stack. -/
theorem segDropE_spec (hp : Placed sCode k) (hρ : ρ.Acc) (hrt : rt = ρ.rt) (hfree : ∀ σ n, FreeFn ρ rt Sf σ n) (hS : Sf + 64 ≤ S) :
    GlueSpecE ρ ProverX64V3Clmul.Execute.SegmentsSegmentSegment.entryLabel 208 SegOk segFree segReads rt S := by
  refine glueE hρ hrt hfree (F := sF) sF_ok (by show 56 + 8 ≤ S; omega) fun σ bl m0 hok V G hA hpos hreads ↦ ?_
  obtain ⟨hl, l0, l22, l36, -, -, -, -, -, l87, l92, l97, l102, l122⟩ := labels
  obtain ⟨t0, t12, t18, t22, t26, t32, -, -, -, t102, t106, t111, t122⟩ := tables
  obtain ⟨t87, t90, t92, t95, t97, t100⟩ := vecs
  obtain ⟨fit1, fit2, hlk, fit3⟩ := hok
  have ew : ∀ j, wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 (8 * j)) 8 = fieldOf m0.dmem (reg m0 .rdi) j :=
    fun _ ↦ rfl
  have hE : segFree m0.dmem (reg m0 .rdi) =
      tableFree 40 (ptrOf m0.dmem (reg m0 .rdi) 11) (fieldOf m0.dmem (reg m0 .rdi) 12) ++
      tableFree 48 (ptrOf m0.dmem (reg m0 .rdi) 15) (fieldOf m0.dmem (reg m0 .rdi) 16) ++
      linksFree m0.dmem (lh m0) ++ vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 0) ++
      vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 24) ++ vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 48) ++
      tableFree 16 (ptrOf m0.dmem (reg m0 .rdi) 24) (fieldOf m0.dmem (reg m0 .rdi) 25) := by
    rw [BitVec.add_zero]; rfl
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := pfx7
    (tableFree 40 (ptrOf m0.dmem (reg m0 .rdi) 11) (fieldOf m0.dmem (reg m0 .rdi) 12))
    (tableFree 48 (ptrOf m0.dmem (reg m0 .rdi) 15) (fieldOf m0.dmem (reg m0 .rdi) 16))
    (linksFree m0.dmem (lh m0)) (vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 0))
    (vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 24)) (vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 48))
    (tableFree 16 (ptrOf m0.dmem (reg m0 .rdi) 24) (fieldOf m0.dmem (reg m0 .rdi) 25))
  rw [← hE] at e1 e2 e3 e4 e5 e6 e7
  refine enter hp V G (by show Sf ≤ S - (56 + 8); omega) (by decide) hA l0 t0 (by omega) (by decide)
    fun s1 C I1 hx1 p1 ↦ ?_
  have e96 := eload V (o := 96) (by decide)
  have rcx1 := (hx1 _ List.mem_cons_self).trans e96
  rw [tz_eval e96 (wordOf_lt8 _ _), hp.label l22, show wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 96) 8 =
    fieldOf m0.dmem (reg m0 .rdi) 12 from ew 12] at p1
  rw [show wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 96) 8 = fieldOf m0.dmem (reg m0 .rdi) 12 from ew 12] at rcx1
  -- The seeds' table.
  have hz1 : fieldOf m0.dmem (reg m0 .rdi) 12 < 2 ^ 63 ∧ 40 * fieldOf m0.dmem (reg m0 .rdi) 12 < 2 ^ 64 := by
    unfold TableFits at fit1; omega
  refine tbl C I1 (e := 40) (c := ptrOf m0.dmem (reg m0 .rdi) 11) (u := 48) t12 t18 rfl (by decide) (by omega) (by decide) (by decide)
    (fun _ ↦ ⟨fit1, by omega, by decide, by decide⟩) (by decide) (congrArg (BitVec.ofNat 64) (ew 11)) rcx1
    (seedZ_eval rcx1 hz1.2) e1
    (by simpa only [decide_eq_true_eq] using p1) fun s2 I2 p2 ↦ ?_
  -- The overlay's table.
  refine mask_test C I2 (i := 36) t22 l36 (by omega) (by decide) (by decide) p2 fun s3 I3 r3 p3 ↦ ?_
  rw [show wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 128) 8 = fieldOf m0.dmem (reg m0 .rdi) 16 from ew 16] at r3 p3
  refine tbl C I3 (e := 48) (m := fieldOf m0.dmem (reg m0 .rdi) 16) (c := ptrOf m0.dmem (reg m0 .rdi) 15) (u := 48) t26 t32 rfl (by decide) (by omega) (by decide) (by decide)
    (fun _ ↦ ⟨fit2, by omega, by decide, by decide⟩) (by decide) (congrArg (BitVec.ofNat 64) (ew 15)) r3
    (overZ_eval r3) 
    e2 p3 fun s4 I4 p4 ↦ ?_
  -- The links.
  refine links_spec C I4 hlk hpos hreads 
    e3 p4 fun s5 I5 p5 ↦ ?_
  -- The `Vec`s.
  refine C.vec I5 (o := 0) t87 t90 rfl rfl (by decide) rfl (by omega) (by decide) l92 (by decide)
    e4 p5 fun s6 I6 p6 ↦ ?_
  refine C.vec I6 (o := 24) t92 t95 rfl rfl (by decide) rfl (by omega) (by decide) l97 (by decide)
    e5 p6 fun s7 I7 p7 ↦ ?_
  refine C.vec I7 (o := 48) t97 t100 rfl rfl (by decide) rfl (by omega) (by decide) l102 (by decide)
    e6 p7 fun s8 I8 p8 ↦ ?_
  -- The cache's table, by a tail call.
  refine mask_test C I8 (i := 122) t102 l122 (by omega) (by decide) (by decide) p8 fun s9 I9 r9 p9 ↦ ?_
  rw [show wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 200) 8 = fieldOf m0.dmem (reg m0 .rdi) 25 from ew 25] at r9 p9
  by_cases h0 : fieldOf m0.dmem (reg m0 .rdi) 25 = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)] at p9
    rw [show tableFree 16 (ptrOf m0.dmem (reg m0 .rdi) 24) (fieldOf m0.dmem (reg m0 .rdi) 25) = [] from
      ite_eq_left_of_eq_true _ _ (eq_true h0), List.append_nil] at e7
    exact C.ret (by rw [← e7]; exact I9) t122 (by omega) (by decide) p9
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0)] at p9
  have hz : Sz 16 (fieldOf m0.dmem (reg m0 .rdi) 25) (16 * fieldOf m0.dmem (reg m0 .rdi) 25) 16
      18446744073709551583 := ⟨fit3, by omega, by decide, by decide⟩
  have hZ := cacheZ_eval (env := tEnv sF 208 m0 s9.data 0) r9
  refine C.test I9 t106 (by omega) (by decide) p9 fun s10 I10 _ hxs p10 ↦ ?_
  rw [size_test (env := tEnv sF 208 m0 s9.data 0) (M := .reg .rcx) hZ r9 hz.sum hz.lt] at p10
  simp only [Bool.false_eq_true, ↓reduceIte] at p10
  rw [show tableFree 16 (ptrOf m0.dmem (reg m0 .rdi) 24) (fieldOf m0.dmem (reg m0 .rdi) 25) = [_] from
    ite_eq_right_of_eq_false _ _ (eq_false h0), ← hz.size] at e7
  exact C.freeTail I10 t111 (by omega) (by decide) e7 (blkS_eval (by decide)
    ((C.load I10 (by decide) 0).trans (congrArg (BitVec.ofNat 64) (ew 24)))
    ((hxs _ List.mem_cons_self).trans hZ)) p10

/-- **`drop_glue::<Segment>` meets its contract**, placed at `k`, using `free`'s contract with
`Sf ≤ S - 64` bytes of stack. -/
theorem segDropH_spec (hp : Placed sCode k) (_hdk : DfKept) (hfree : FreeSpec rt Sf) (hS : Sf + 64 ≤ S) : SegmentDropSpecH rt S :=
  (segDropE_spec hp (seqCfg_acc rt) rfl (freeFn_seq hfree) hS).seq

end

end

#guard_axioms segDropE_spec
#guard_axioms segDropH_spec

end ProverX64V3Clmul.DropGlue.Seg
