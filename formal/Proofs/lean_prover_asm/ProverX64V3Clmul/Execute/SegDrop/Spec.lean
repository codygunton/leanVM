module

public import ProverX64V3Clmul.Execute.SegDrop.Tail
import ProverAsm.Heavy

/-!
# `drop_glue::<Segment>` (x86-64), whole

- `and16_apply` to `cacheZ_eval`: the tables' sizes as the code computes them;
- `Cx.tfree`: a table's free (`b1`, `b2`; `b4`, `b5`), its overflow test false;
- `seg_spec`: from the drop's entry, `Done` with `segD sg` given back; `seg_callee`: the same in the form
  `Shim.Drop.Tail.callDrop` takes, the segment at `c`.
-/

namespace ProverX64V3Clmul.Execute.SegDrop

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.Shim.Drop (Fr Pre Post Tail Pushed Blk frm Loc within_add Within wf_of_list Cover
  Done)
open ProverX64V3Clmul.Execute.SegmentsSegmentSegment
open ProverX64V3Clmul.Execute.SegWalk (SegHdrs)
open ProverX64V3Clmul.Execute.SegRun (linkBucket seedBlock)
open ProverX64V3Clmul.Execute.SegRun.Worker (fullBits fullBits_lt CtrlAt notGrpS mergeGrpS notGrp_low16
  mergeGrp_low16 iter_ctz ctz32_apply)
open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (mF mF_ok mF_cover savedAt ME eval_ptr8 got nS NE nS_reg
  gS bucketKey bucketKey_eq bkS bcS
  init_reg' kept_of xor_cond and16_cond ctzShl shl5 sub_sub_ofNat align16 cmp_eq_nat eq_ofNat add_ofNat0
  sub6 cs6 within_self eq0 and_self_eq0 sub1_toNat sub1_eq0 toNat_ofNat_of_wordAt lit_add loc_word lview lb
  tblk shape_of ctrlOff32 block_eq block_zero take_flatMap_prefix take_succ_flatMap It vblock_ne vblock_zero
  addr_add)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Runtime.HashTable (RawTable)

public section

/-! ## The tables' sizes -/

/-- Rounding down to 16, by the mask `2 ^ 64 - 16`. -/
theorem and16_nat {x : Nat} (hx : x < 2 ^ 64) : x &&& 18446744073709551600 = x / 16 * 16 := by
  rw [show (18446744073709551600 : Nat) = (2 ^ 60 - 1) <<< 4 by norm_num [Nat.shiftLeft_eq],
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

/-- `shl $4` on 64 bits. -/
theorem shl4 {x : Nat} (hx : 16 * x < 2 ^ 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * x) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 4) = 4 := by decide
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, hs]
  rw [toNat_ext, BitVec.toNat_shiftLeft, toNat_low, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Width.bits]
  rw [Nat.mod_eq_of_lt (by omega : x < 2 ^ 64), Nat.mod_eq_of_lt (by omega : x < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 16 * x < 2 ^ 64), show 2 ^ 4 = 16 from rfl, Nat.mul_comm x 16,
    Nat.mod_eq_of_lt hx]

theorem seedZ_eval [Kraken.Labels] {env : Env} {m : Nat} (h : env.regs .rcx = BitVec.ofNat 64 m)
    (hm : 40 * m < 2 ^ 64) : seedZ.eval env = BitVec.ofNat 64 (40 * m / 16 * 16) := by
  show BinOp.apply .and .W64 (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (env.regs .rcx) (BitVec.ofNat 64 8))
    (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (env.regs .rcx) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 4)))
    (BitVec.ofNat 64 18446744073709551600) = _
  rw [h, mul_apply, mul_apply, add_apply, show m * 8 + m * 8 * 4 = 40 * m by ring, and16_apply hm]

theorem overZ_eval [Kraken.Labels] {env : Env} {m : Nat} (h : env.regs .rax = BitVec.ofNat 64 m)
    (hm : 48 * m < 2 ^ 64) : overZ.eval env = BitVec.ofNat 64 (48 * m) := by
  show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (env.regs .rax) (BitVec.ofNat 64 4))
    (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (env.regs .rax) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 2)) = _
  rw [h, shl4 (by omega), mul_apply, add_apply, show 16 * m + 16 * m * 2 = 48 * m by ring]

theorem cacheZ_eval [Kraken.Labels] {env : Env} {m : Nat} (h : env.regs .rcx = BitVec.ofNat 64 m)
    (hm : 16 * m < 2 ^ 64) : cacheZ.eval env = BitVec.ofNat 64 (16 * m) := by
  show BinOp.apply .shl .W64 (env.regs .rcx) (BitVec.ofNat 64 4) = _
  rw [h, shl4 hm]

/-- A size test's sum is not the overflow's value. -/
theorem size_test [Host] {env : Env} {e e' : Sym} {z m v : Nat} (he : e.eval env = BitVec.ofNat 64 z)
    (he' : e'.eval env = BitVec.ofNat 64 m) (h : z + m < v) (hv : v < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.bin .add .W64 e e') (.lit v)).eval env = false := by
  show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (e.eval env) (e'.eval env)) (BitVec.ofNat 64 v) = false
  rw [he, he', add_apply, cmp_eq_nat (by omega) hv]
  exact decide_eq_false (by omega)

variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {sg : SegHdrs}
  {m0 mp : MachineData} {d : List Blk} {st : MachineState}

/-- The seeds' table's block, its mask odd. -/
theorem seed_blk (h0 : sg.x.seeds.mask ≠ 0) (hodd : sg.x.seeds.mask % 2 = 1) :
    seedBlock sg.x = [(sg.x.seedCtrl - BitVec.ofNat 64 (40 * sg.x.seeds.mask / 16 * 16 + 48),
      40 * (sg.x.seeds.mask + 1) + sg.x.seeds.mask + 1 + 16)] := by
  unfold seedBlock SegRun.Args.cellTableBlock
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0),
    show 40 * sg.x.seeds.mask / 16 * 16 + 48 = 40 * (sg.x.seeds.mask + 1) by omega]

section
variable (C : Cx k rt S Sf σ sg m0 mp)
include C

/-- A block of the drop's is below `2 ^ 63` bytes. -/
theorem Cx.lt63 {b : Blk} (hb : b ∈ segD sg) : b.2 < 2 ^ 63 := (C.V.pre.2.2.1.2.2 b (C.blk hb).1).2.2.2.1

/-- **A mask's test** (`b3`, `b24`): `0`, on to `lbl`, else past the test, the mask in `r`. -/
theorem Cx.tmask {off m : Nat} {r : Reg64} {bt : List Directive} {kt : Nat} {St : SState} {lbl : Label}
    {R : MachineState → Prop} (hoff : off + 8 ≤ segSz) (hkt : bt.IsInfixAt Host.prog kt)
    (hxt : exec bt tS = some (St, .cond (.cmp .eq .W64 (.bin .and .W64 (.load 1 off 8) (.load 1 off 8)) (.lit 0)) lbl))
    (hmt : St.mem = []) (hrt : St.reg .rsp = some (.ptr 0 8)) (hbt : St.reg .rbx = some (.ptr 1 0))
    (hr : St.reg r = some (.load 1 off 8)) (hw : WordAt m0.dmem (C.a + BitVec.ofNat 64 off) 8 m)
    (T : Tail mF rt S σ (segD sg) m0 mp d st) (rbx : st.data.regs.get64 .rbx = C.a) (pc : st.pc = Host.addrOf kt)
    (cont : ∀ st', Tail mF rt S σ (segD sg) m0 mp d st' → st'.data.regs.get64 .rbx = C.a →
      st'.data.regs.get64 r = BitVec.ofNat 64 m →
      st'.pc = (if m = 0 then Kraken.label! lbl else Host.addrOf (kt + bt.length)) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hm : m < 2 ^ 64 := by rw [← hw.2]; exact ProverAsm.Runtime.LibcWitness.wordOf_lt _ _
  have hl : (TE m0 st.data C.a 0).load 1 off 8 = BitVec.ofNat 64 m := C.tload T 0 hoff hw
  refine T.test C.hdk hkt hxt (C.wfT T 0) (C.mT T rbx 0) rfl hmt ⟨hrt.trans tS_rsp.symm, by rw [tS_rsp]; rfl⟩
    pc fun st1 T1 hm1 _ hpc1 ↦ ?_
  have hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 off 8) (.load 1 off 8)) (.lit 0)).eval
      (TE m0 st.data C.a 0) = decide (m = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((TE m0 st.data C.a 0).load 1 off 8)
      ((TE m0 st.data C.a 0).load 1 off 8)) (BitVec.ofNat 64 0) = _
    rw [hl, and_self_eq0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]
  rw [hc] at hpc1
  refine cont st1 T1 (by rw [hm1.regs _ _ hbt]; exact BitVec.add_zero _) (by rw [hm1.regs _ _ hr]; exact hl) ?_
  rw [hpc1]
  by_cases h0 : m = 0 <;> simp [h0]

/-- **A table's free** (`bt`, `bc`): the size computed, its overflow test false, the call of `free` on
the block, `w` below the control bytes less the size `z`. -/
theorem Cx.tfree {off z u : Nat} {r : Reg64} {bt bc : List Directive} {kt kc : Nat} {St Sc' : SState}
    {c : SBool} {lbl : Label} {e : Sym} {ctrl : BitVec 64} {blk : Blk} {R : MachineState → Prop} {rs : List Blk}
    (hoff : off + 8 ≤ segSz) (hu : 0 < u) (hu' : u ≤ 2 ^ 64) (hkt : bt.IsInfixAt Host.prog kt)
    (hxt : exec bt tS = some (St, .cond c lbl)) (hmt : St.mem = []) (hrt : St.reg .rsp = some (.ptr 0 8))
    (hbt : St.reg .rbx = some (.ptr 1 0)) (hr : St.reg r = some e)
    (hnx : kt + bt.length = kc) (hkc : bc.IsInfixAt Host.prog kc) (hxc : exec bc tS = some (Sc', .call "free"))
    (hmc : Sc'.mem = [⟨0, 0, 8, .retAddr⟩]) (hrc : Sc'.reg .rsp = some (.ptr 0 0)) (hkpc : keeps tS Sc' = true)
    (hdc : Sc'.reg .rdi = some (.bin .add .W64 (.lit (2 ^ 64 - u)) (.bin .sub .W64 (.load 1 off 8) (.reg r))))
    (hw : WordAt m0.dmem (C.a + BitVec.ofNat 64 off) 8 ctrl.toNat)
    (hblk : ctrl - BitVec.ofNat 64 (z + u) = blk.1) (hp : d ++ blk :: rs <+: segD sg)
    (T : Tail mF rt S σ (segD sg) m0 mp d st) (rbx : st.data.regs.get64 .rbx = C.a) (pc : st.pc = Host.addrOf kt)
    (hc : c.eval (TE m0 st.data C.a 0) = false) (hz : e.eval (TE m0 st.data C.a 0) = BitVec.ofNat 64 z)
    (cont : ∀ st', Tail mF rt S σ (segD sg) m0 mp (d ++ [blk]) st' → st'.data.regs.get64 .rbx = C.a →
      st'.pc = Host.addrOf (kc + bc.length) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine T.test C.hdk hkt hxt (C.wfT T 0) (C.mT T rbx 0) rfl hmt ⟨hrt.trans tS_rsp.symm, by rw [tS_rsp]; rfl⟩
    pc fun st1 T1 hm1 _ hpc1 ↦ ?_
  rw [hc] at hpc1
  simp only [Bool.false_eq_true, ↓reduceIte, hnx] at hpc1
  have rbx1 : st1.data.regs.get64 .rbx = C.a := by rw [hm1.regs _ _ hbt]; exact BitVec.add_zero _
  have hr1 : st1.data.regs.get64 r = BitVec.ofNat 64 z := by rw [hm1.regs _ _ hr]; exact hz
  have hdv : (Sym.bin .add .W64 (.lit (2 ^ 64 - u)) (.bin .sub .W64 (.load 1 off 8) (.reg r))).eval
      (TE m0 st1.data C.a (Host.addrOf (kc + bc.length)).toBitVec) = blk.1 := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ 64 - u)) (BinOp.apply .sub .W64
      ((TE m0 st1.data C.a _).load 1 off 8) (st1.data.regs.get64 r)) = _
    rw [C.tload T1 _ hoff hw, hr1]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [lit_add hu hu', sub_sub_ofNat, hblk]
  refine Shim.Drop.Tail.call C.V C.P C.hdk C.hSf C.hfree T1 hkc hxc (C.wfT T1 _) rfl (C.mT T1 rbx1 _) rfl rfl
    hmc hrc hkpc hdc hdv hpc1 hp fun st3 T3 hpc3 hsv3 _ ↦ ?_
  exact cont st3 T3 ((hsv3.1 .rbx rfl).trans rbx1) hpc3

/-- **From `b3` on**, the seeds' table given back: the overlay's (`b3` to `b5`), the links' (`Cx.links`), the
`Vec`s (`b18` to `b23`), the cache's by a tail call (`b24` to `b27`). -/
theorem Cx.rest (T : Tail mF rt S σ (segD sg) m0 mp (seedBlock sg.x) st) (rbx : st.data.regs.get64 .rbx = C.a)
    (pc : st.pc = Host.addrOf (k + b3Offset)) :
    Eventually (step1 Host.exe) (Done mF rt S σ (segD sg) m0) st := by
  -- the end, from `b24`
  have fin : ∀ st', Tail mF rt S σ (segD sg) m0 mp (preR sg ++ vecsL sg) st' → st'.data.regs.get64 .rbx = C.a →
      st'.pc = Host.addrOf (k + b24Offset) → Eventually (step1 Host.exe) (Done mF rt S σ (segD sg) m0) st' := by
    intro st' T' r' p'
    refine C.tmask (off := 200) (r := .rcx) (by decide) (b24_in_code.trans C.hp.1 (List.cons_ne_nil _ _))
      (q24_exit ▸ q24.run) q24_mem q24_regs.1 q24_regs.2.1 q24_regs.2.2 C.full.cacheM T' r' p'
      fun st1 T1 r1 hrcx p1 ↦ ?_
    have hall : segD sg = (preR sg ++ vecsL sg) ++ HashTable.block 16 sg.cx.ctrl sg.cx.t.mask := by
      simp only [segD, preR, postL, List.append_assoc]
    have ret : ∀ st2, Tail mF rt S σ (segD sg) m0 mp (segD sg) st2 → st2.data.regs.get64 .rbx = C.a →
        st2.pc = Host.addrOf (k + b27Offset) →
        Eventually (step1 Host.exe) (Done mF rt S σ (segD sg) m0) st2 := fun st2 T2 r2 p2 ↦
      Shim.Drop.ret_done C.V C.P C.hdk T2 (rest := [(C.a, segSz), got])
        (b27_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q27_exit ▸ q27.run) (C.wfT T2 0) (C.mT T2 r2 0)
        q27_mem q27_regs.1 q27_regs.2 mF_cover p2
    by_cases h0 : sg.cx.t.mask = 0
    · simp only [h0, ↓reduceIte, C.hp.label label_24_at, label_24_eq] at p1
      refine ret st1 ?_ r1 p1
      have e : segD sg = preR sg ++ vecsL sg := by rw [hall, h0]; simp [HashTable.block]
      rw [← e] at T1
      exact T1
    simp only [h0, ↓reduceIte, Nat.add_assoc, b24_next] at p1
    have hblk : HashTable.block 16 sg.cx.ctrl sg.cx.t.mask =
        [(sg.cx.ctrl - BitVec.ofNat 64 (16 * sg.cx.t.mask + 16),
          16 * (sg.cx.t.mask + 1) + sg.cx.t.mask + 1 + 16)] := by
      simp only [HashTable.block, h0, ↓reduceIte, SegWalk.ctrlOff_of_dvd (show 16 % 16 = 0 from rfl), Nat.mul_succ]
    rw [hblk] at hall
    have hlt := C.lt63 (b := _) (by rw [hall]; exact List.mem_append_right _ List.mem_cons_self)
    simp only at hlt
    have hz : cacheZ.eval (TE m0 st1.data C.a 0) = BitVec.ofNat 64 (16 * sg.cx.t.mask) :=
      cacheZ_eval hrcx (by omega)
    refine T1.test C.hdk (b25_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q25_exit ▸ q25.run) (C.wfT T1 0)
      (C.mT T1 r1 0) rfl q25_mem ⟨q25_regs.1.trans tS_rsp.symm, by rw [tS_rsp]; rfl⟩ p1
      fun st2 T2 hm2 _ hpc2 ↦ ?_
    rw [size_test hz (show (Sym.reg .rcx).eval (TE m0 st1.data C.a 0) = _ from hrcx) (by omega) (by decide)] at hpc2
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b25_next] at hpc2
    have r2 : st2.data.regs.get64 .rbx = C.a := by rw [hm2.regs _ _ q25_regs.2.1]; exact BitVec.add_zero _
    have hrax : st2.data.regs.get64 .rax = BitVec.ofNat 64 (16 * sg.cx.t.mask) := by
      rw [hm2.regs _ _ q25_regs.2.2]; exact hz
    refine Shim.Drop.free_done C.V C.P C.hdk C.hSf C.hfree hall.symm T2 (rest := [(C.a, segSz), got])
      (b26_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q26_exit ▸ q26.run) (C.wfT T2 0) (C.mT T2 r2 0)
      q26_mem q26_regs.1 q26_regs.2.2 mF_cover q26_regs.2.1 ?_ hpc2
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551600) (BinOp.apply .sub .W64
      ((TE m0 st2.data C.a 0).load 1 192 8) (st2.data.regs.get64 .rax)) = _
    rw [C.tload T2 0 (by decide) C.full.cacheC, hrax]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [show (18446744073709551600 : Nat) = 2 ^ 64 - 16 by norm_num, lit_add (by decide) (by decide),
      sub_sub_ofNat]
  -- the `Vec`s, from `b18`
  have vecs : ∀ st', Tail mF rt S σ (segD sg) m0 mp (preR sg) st' → st'.data.regs.get64 .rbx = C.a →
      st'.pc = Host.addrOf (k + b18Offset) → Eventually (step1 Host.exe) (Done mF rt S σ (segD sg) m0) st' := by
    intro st' T' r' p'
    obtain ⟨n0, v0⟩ := C.full.events
    obtain ⟨n1, v1⟩ := C.full.fixups
    obtain ⟨n2, v2⟩ := C.full.pending
    refine C.vfree (off := 0) (size := 32) (by decide) (b18_in_code.trans C.hp.1 (List.cons_ne_nil _ _))
      (q18_exit ▸ q18.run) q18_mem q18_regs.1 q18_regs.2 (by rw [Nat.add_assoc, b18_next])
      (b19_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q19_exit ▸ q19.run) q19_mem q19_regs.1 q19_keeps
      q19_regs.2 (by rw [C.hp.label label_18_at, label_18_eq, Nat.add_assoc, b19_next]) v0
      (by simp [segD, preR, postL, vecsL]) T' r' p' fun s1 T1 r1 p1 ↦ ?_
    refine C.vfree (off := 24) (size := 12) (by decide) (b20_in_code.trans C.hp.1 (List.cons_ne_nil _ _))
      (q20_exit ▸ q20.run) q20_mem q20_regs.1 q20_regs.2 (by rw [Nat.add_assoc, b20_next])
      (b21_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q21_exit ▸ q21.run) q21_mem q21_regs.1 q21_keeps
      q21_regs.2 (by rw [C.hp.label label_20_at, label_20_eq, Nat.add_assoc, b21_next]) v1
      (by simp [segD, preR, postL, vecsL]) T1 r1 (by rw [p1, Nat.add_assoc, b19_next]) fun s2 T2 r2 p2 ↦ ?_
    refine C.vfree (off := 48) (size := 8) (by decide) (b22_in_code.trans C.hp.1 (List.cons_ne_nil _ _))
      (q22_exit ▸ q22.run) q22_mem q22_regs.1 q22_regs.2 (by rw [Nat.add_assoc, b22_next])
      (b23_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q23_exit ▸ q23.run) q23_mem q23_regs.1 q23_keeps
      q23_regs.2 (by rw [C.hp.label label_22_at, label_22_eq, Nat.add_assoc, b23_next]) v2
      (by simp [segD, preR, postL, vecsL]) T2 r2 (by rw [p2, Nat.add_assoc, b21_next]) fun s3 T3 r3 p3 ↦ ?_
    exact fin s3 (by simpa only [vecsL, List.append_assoc] using T3) r3 (by rw [p3, Nat.add_assoc, b23_next])
  have links : ∀ st', Tail mF rt S σ (segD sg) m0 mp (preL sg) st' → st'.data.regs.get64 .rbx = C.a →
      st'.pc = Host.addrOf (k + b6Offset) → Eventually (step1 Host.exe) (Done mF rt S σ (segD sg) m0) st' :=
    fun st' T' r' p' ↦ C.links T' r' p' vecs
  -- the overlay's table
  refine C.tmask (off := 128) (r := .rax) (by decide) (b3_in_code.trans C.hp.1 (List.cons_ne_nil _ _))
    (q3_exit ▸ q3.run) q3_mem q3_regs.1 q3_regs.2.1 q3_regs.2.2 C.full.overM T rbx pc fun st1 T1 r1 hrax p1 ↦ ?_
  by_cases h0 : sg.x.over.mask = 0
  · simp only [h0, ↓reduceIte, C.hp.label label_6_at, label_6_eq] at p1
    exact links st1 (by rw [preL, h0]; simpa [HashTable.block] using T1) r1 p1
  simp only [h0, ↓reduceIte, Nat.add_assoc, b3_next] at p1
  have hblk : HashTable.block 48 sg.x.overCtrl sg.x.over.mask =
      [(sg.x.overCtrl - BitVec.ofNat 64 (48 * sg.x.over.mask + 48),
        48 * (sg.x.over.mask + 1) + sg.x.over.mask + 1 + 16)] := by
    simp only [HashTable.block, h0, ↓reduceIte, SegWalk.ctrlOff_of_dvd (show 48 % 16 = 0 from rfl), Nat.mul_succ]
  have hlt := C.lt63 (b := (sg.x.overCtrl - BitVec.ofNat 64 (48 * sg.x.over.mask + 48),
    48 * (sg.x.over.mask + 1) + sg.x.over.mask + 1 + 16)) (by rw [segD, preL, hblk]; simp)
  simp only at hlt
  have hz : overZ.eval (TE m0 st1.data C.a 0) = BitVec.ofNat 64 (48 * sg.x.over.mask) :=
    overZ_eval hrax (by omega)
  refine C.tfree (off := 120) (u := 48) (r := .rcx) (by decide) (by decide) (by decide)
    (b4_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q4_exit ▸ q4.run) q4_mem q4_regs.1 q4_regs.2.1 q4_regs.2.2
    (by rw [Nat.add_assoc, b4_next]) (b5_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q5_exit ▸ q5.run) q5_mem
    q5_regs.1 q5_keeps q5_regs.2 C.full.overC (blk := (sg.x.overCtrl - BitVec.ofNat 64 (48 * sg.x.over.mask + 48),
      48 * (sg.x.over.mask + 1) + sg.x.over.mask + 1 + 16)) rfl
    (rs := sg.lv ++ (HashTable.block 32 sg.x.linkCtrl sg.x.links.mask ++ postL sg)) (by rw [segD, preL, hblk]; simp)
    T1 r1 p1 (size_test hz (show (Sym.reg .rax).eval (TE m0 st1.data C.a 0) = _ from hrax) (by omega) (by decide))
    hz fun st2 T2 r2 p2 ↦ links st2 (by rw [preL, hblk]; exact T2) r2 (by rw [p2, Nat.add_assoc, b5_next])

end

/-- **`drop_glue::<Segment>` in `Run`'s form**, placed at `k`: from its entry, `Done`, given `free`'s
contract with `Sf ≤ S` bytes of stack. -/
theorem seg_spec (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S)
    (sg : SegHdrs) (σ : RtState) :
    Spec (Kraken.label! entryLabel)
      (fun m ↦ Pre mF rt S σ [(reg m .rdi, segSz)] (segD sg) m ∧ (∀ b ∈ segD sg, 0 < b.2) ∧
        SF sg (reg m .rdi) m.dmem)
      (fun m m' ↦ Post mF rt S σ (segD sg) m m' ∧ HoleKept m m') := by
  intro m0 ⟨V, hpos, hfull⟩
  rw [hp.label entry_at, entry_eq]
  have hst : Kept m0.dmem (⟨m0, 0⟩ : MachineState).data.dmem := fun _ h ↦ h
  have hmo : (reg m0 .rdi, segSz) ∈ [(reg m0 .rdi, segSz)] := List.mem_singleton_self _
  have aM := V.area_obj hst hmo within_self (show 0 < 208 by decide)
  have aG := V.area_got hst
  have hwf : (TE m0 m0 (reg m0 .rdi) 0).WF := by
    refine wf_of_list (fun x hx ↦ ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      exacts [⟨V.frm_mapped hst, V.frm_noWrap⟩, aM.1, aG.1]
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
      exact ⟨⟨aM.2, aG.2⟩, V.apart_og hmo within_self (show 0 < 208 by decide)⟩
  have hm0 : Match (TE m0 m0 (reg m0 .rdi) 0) eS m0 :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
      ⟨((frame_rsp (m0 := m0) (m := m0) (rest := [(reg m0 .rdi, segSz), got]) (mF.P + 8) 0).trans
        (BitVec.add_zero _)).symm, (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  refine df_then hdk (exec_at (R := fun st ↦ Match (TE m0 m0 (reg m0 .rdi) 0) q0.out st.data ∧
      PcOk (TE m0 m0 (reg m0 .rdi) 0) q0.exit (Host.addrOf (k + b0Offset + b0.length)) st)
    (b0_in_code.trans hp.1 (List.cons_ne_nil _ _)) q0.run hwf (fun _ h ↦ by rw [q0_exit] at h; cases h) rfl hm0
    fun st h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  have P := V.pushed hwf hm1 q0_find q0_written q0_regs.1
  have C : Cx k rt S Sf σ sg m0 st1.data := ⟨V, P, hpos, hp, hdk, hfree, hSf, hfull⟩
  have T : Tail mF rt S σ (segD sg) m0 st1.data [] st1 :=
    ⟨P.rsp, hdf1.trans V.df, ⟨σ, Frame.refl P.pre, rfl⟩, List.nil_prefix, HoleKept.refl _⟩
  have rbx1 : st1.data.regs.get64 .rbx = C.a := by
    rw [hm1.regs _ _ q0_regs.2.1]; exact BitVec.add_zero _
  have hmw := hfull.seedM
  have hml : sg.x.seeds.mask < 2 ^ 64 := by rw [← hmw.2]; exact ProverAsm.Runtime.LibcWitness.wordOf_lt _ _
  have hl : (TE m0 m0 (reg m0 .rdi) 0).load 1 96 8 = BitVec.ofNat 64 sg.x.seeds.mask := by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
    exact congrArg (BitVec.ofNat 64) hmw.2
  have hrcx : st1.data.regs.get64 .rcx = BitVec.ofNat 64 sg.x.seeds.mask := by
    rw [hm1.regs _ _ q0_regs.2.2]; exact hl
  have hc0 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 96 8) (.load 1 96 8)) (.lit 0)).eval
      (TE m0 m0 (reg m0 .rdi) 0) = decide (sg.x.seeds.mask = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((TE m0 m0 (reg m0 .rdi) 0).load 1 96 8)
      ((TE m0 m0 (reg m0 .rdi) 0).load 1 96 8)) (BitVec.ofNat 64 0) = _
    rw [hl, and_self_eq0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hml]
  rw [q0_exit] at hpc1
  simp only [PcOk, hc0] at hpc1
  by_cases h0 : sg.x.seeds.mask = 0
  · simp only [h0, decide_true, ↓reduceIte, hp.label label_3_at, label_3_eq] at hpc1
    exact C.rest (by simpa [seedBlock, h0] using T) rbx1 hpc1
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b0_next] at hpc1
  have hblk := seed_blk h0 (hfull.seedOdd h0)
  have hlt := C.lt63 (b := (sg.x.seedCtrl - BitVec.ofNat 64 (40 * sg.x.seeds.mask / 16 * 16 + 48),
    40 * (sg.x.seeds.mask + 1) + sg.x.seeds.mask + 1 + 16)) (by rw [segD, preL, hblk]; simp)
  simp only at hlt
  have hz : seedZ.eval (TE m0 st1.data C.a 0) = BitVec.ofNat 64 (40 * sg.x.seeds.mask / 16 * 16) :=
    seedZ_eval hrcx (by omega)
  refine C.tfree (off := 88) (u := 48) (r := .rax) (by decide) (by decide) (by decide)
    (b1_in_code.trans hp.1 (List.cons_ne_nil _ _)) (q1_exit ▸ q1.run) q1_mem q1_regs.1 q1_regs.2.1 q1_regs.2.2
    (by rw [Nat.add_assoc, b1_next]) (b2_in_code.trans hp.1 (List.cons_ne_nil _ _)) (q2_exit ▸ q2.run) q2_mem
    q2_regs.1 q2_keeps q2_regs.2 hfull.seedC (blk := (sg.x.seedCtrl - BitVec.ofNat 64
      (40 * sg.x.seeds.mask / 16 * 16 + 48), 40 * (sg.x.seeds.mask + 1) + sg.x.seeds.mask + 1 + 16)) rfl
    (rs := HashTable.block 48 sg.x.overCtrl sg.x.over.mask ++ (sg.lv ++
      (HashTable.block 32 sg.x.linkCtrl sg.x.links.mask ++ postL sg))) (by rw [segD, preL, hblk]; simp)
    T rbx1 hpc1 (size_test hz (show (Sym.reg .rcx).eval (TE m0 st1.data C.a 0) = _ from hrcx) (by omega)
      (by decide)) hz fun st2 T2 r2 p2 ↦ C.rest (by rw [hblk]; exact T2) r2 (by rw [p2, Nat.add_assoc, b2_next])

/-- **`drop_glue::<Segment>` as a callee** (`Shim.Drop.Tail.callDrop`), the segment at `c`. -/
theorem seg_callee (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S)
    (sg : SegHdrs) (σ : RtState) (c : BitVec 64) :
    Spec (Kraken.label! entryLabel)
      (fun m ↦ Pre mF rt S σ [(c, segSz)] (segD sg) m ∧ reg m .rdi = c ∧ (∀ b ∈ segD sg, 0 < b.2) ∧
        SF sg c m.dmem)
      (fun m m' ↦ Post mF rt S σ (segD sg) m m' ∧ HoleKept m m') := by
  intro m ⟨V, hrdi, hpos, hfull⟩
  subst hrdi
  exact seg_spec hp hdk hfree hSf sg σ m ⟨V, hpos, hfull⟩

end

end ProverX64V3Clmul.Execute.SegDrop
