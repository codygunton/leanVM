module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.PopEraseKit
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.EraseBits

/-!
# `Mem::spread` (x86-64): the erase's walks

`erase_run`: from the hit (`PopHit`, directive `83`) at the bucket `I`, the moved `Vec` `vh` of
length `len` in its bucket, `wErase` (the two `EMPTY` runs, `growth_left`), `wSet` (the control
byte) and `wMirror` (its mirror, `items`, the `Vec` moved to the frame) reach the store loop (`144`)
or, the `Vec` empty, the free (`215`), with the bucket taken out (`Erased`), RSP, R12, R15, RBP
and the direction flag kept (`BodyKept`), RBX `4 len` and R13 `0`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.MemSpread
open ProverX64V3Clmul.Execute.SegRun (linkBucket)
open ProverX64V3Clmul.Execute.SegWalk (inRange_of_off not_both_off inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Pool.Fixups (load_eval)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)

public section

/-- The erased table's control bytes: the bucket's and its mirror's the erase's byte. -/
theorem eraseT_ctrl (t : LinkT) (I j : Nat) :
    (eraseT t I).ctrl j = if j = I ∨ j = HashTable.RawTable.mirrorPos t.mask I then eraseByte t I
      else t.ctrl j := rfl

/-- The byte the erase writes, from its branch. -/
theorem eraseByte_of {t : LinkT} {I : Nat} {x : BitVec 64}
    (h : eraseDel t I = true → x.toNat % 256 = 128) (h' : eraseDel t I = false → x.toNat % 256 = 255) :
    UInt8.ofNat (x.toNat % 256) = eraseByte t I := by
  show _ = if eraseDel t I then _ else _
  cases hd : eraseDel t I
  · rw [h' hd]; rfl
  · rw [h hd]; rfl

/-- A word plus one. -/
theorem add_one_toNat {w : Nat} (hw : w + 1 < 2 ^ 64) :
    (BinOp.apply .add .W64 (BitVec.ofNat 64 w) (BitVec.ofNat 64 1)).toNat = w + 1 := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show w < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 1 < 2 ^ 64 by decide),
    Nat.mod_eq_of_lt hw]

/-- A word less one. -/
theorem sub_one_toNat {n : Nat} (hn : 0 < n) (hn' : n < 2 ^ 64) :
    (BinOp.apply .sub .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1)).toNat = n - 1 := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hn', Nat.mod_eq_of_lt (show 1 < 2 ^ 64 by decide)]
  omega

variable [Host] {c : SCtx} {k : Nat}

/-- **The hit's bucket**: a bucket, full. -/
theorem Popped.hit {s : St} {th : VecHdr} {todo : List Nat} {p I : Nat} {m : MachineData}
    (H : Popped c s th todo p m) (hf : s.hm.t.find p = some I) :
    I ≤ s.hm.t.mask ∧ (s.hm.t.ctrl I).toNat < 0x80 := by
  obtain ⟨q, hq, j, hj, hh, rfl⟩ :=
    ProverAsm.Model.Segments.RawTable.probe_some s.hm.t p _ _ _ _ Nat.and_le_right hf
  simp only [ProverAsm.Model.Segments.RawTable.hit, Bool.and_eq_true, beq_iff_eq] at hh
  exact ⟨Nat.and_le_right, H.probe.fullOf q hq j hj (by
    rw [hh.1]; exact ProverAsm.Model.Segments.RawTable.h2_lt p)⟩

omit [Host] in
theorem self_inRange (a : BitVec 64) : InRange a 1 a := by
  unfold InRange; simp

/-- **The table at the hit**, the bucket `I` full, the group before at `bef`: the table's block,
the control bytes and the bucket off the frame and the `Mem`, apart from `v`; the control bytes
the table's. -/
structure EraseAt (c : SCtx) (s : St) (I bef : Nat) (d : DataMem) : Prop where
  hI : I ≤ s.hm.t.mask
  m0 : s.hm.t.mask ≠ 0
  befLe : bef ≤ s.hm.t.mask
  mir : HashTable.RawTable.mirrorPos s.hm.t.mask I = bef + 16
  base : Base c.F c.ma c.vp d
  nwT : NoWrap (tableBlk s.hm).1 (tableBlk s.hm).2
  nwC : NoWrap s.hm.ctrl (s.hm.t.mask + 17)
  tF : Apart c.F frameBytes (tableBlk s.hm).1 (tableBlk s.hm).2
  tM : Apart c.ma 768 (tableBlk s.hm).1 (tableBlk s.hm).2
  offC : ∀ o k, o + k ≤ s.hm.t.mask + 17 → 0 < k →
    Off c.F c.ma d (s.hm.ctrl + BitVec.ofNat 64 o) k
  offB : Off c.F c.ma d (bucketA s.hm.ctrl I) 32
  vC : ∀ o k, o + k ≤ s.hm.t.mask + 17 → 0 < k → Apart c.vp 24 (s.hm.ctrl + BitVec.ofNat 64 o) k
  ctrlB : ∀ j < s.hm.t.mask + 16, d.get? (s.hm.ctrl + BitVec.ofNat 64 j) = some (s.hm.t.ctrl j)

namespace EraseAt

variable {s : St} {I bef : Nat} {d : DataMem} (E : EraseAt c s I bef d) {q : BitVec 64}
include E

omit [Host] in
theorem inT {o k : Nat} (hok : o + k ≤ s.hm.t.mask + 17)
    (hq : InRange (s.hm.ctrl + BitVec.ofNat 64 o) k q) :
    InRange (tableBlk s.hm).1 (tableBlk s.hm).2 q := by
  rw [ctrl_eq_base] at hq
  exact inRange_of_off E.nwT (by simp only [tableBlk]; omega) hq

omit [Host] in
theorem inC {o k : Nat} (hok : o + k ≤ s.hm.t.mask + 17)
    (hq : InRange (s.hm.ctrl + BitVec.ofNat 64 o) k q) : InRange s.hm.ctrl (s.hm.t.mask + 17) q :=
  inRange_of_off E.nwC hok hq

omit [Host] in
theorem tnotF (hq : InRange (tableBlk s.hm).1 (tableBlk s.hm).2 q) : ¬ InRange c.F frameBytes q :=
  not_inRange_of_apart' E.nwT E.base.frameNw (apart_symm' E.tF) hq

omit [Host] in
theorem tnotM (hq : InRange (tableBlk s.hm).1 (tableBlk s.hm).2 q) : ¬ InRange c.ma 768 q :=
  not_inRange_of_apart' E.nwT E.base.memNw (apart_symm' E.tM) hq

omit [Host] in
theorem inM {o k : Nat} (hok : o + k ≤ 768) (hq : InRange (c.ma + BitVec.ofNat 64 o) k q) :
    InRange c.ma 768 q :=
  inRange_of_off E.base.memNw hok hq

omit [Host] in
theorem mnotF (hq : InRange c.ma 768 q) : ¬ InRange c.F frameBytes q :=
  not_inRange_of_apart' E.base.memNw E.base.frameNw (apart_symm' E.base.fm) hq

omit [Host] in
/-- Two control bytes apart. -/
theorem cc {o o' : Nat} (h1 : o < s.hm.t.mask + 17) (h2 : o' < s.hm.t.mask + 17) (hne : o ≠ o')
    (hq : InRange (s.hm.ctrl + BitVec.ofNat 64 o) 1 q) :
    ¬ InRange (s.hm.ctrl + BitVec.ofNat 64 o') 1 q := by
  rw [ctrl_eq_base] at hq ⊢
  exact not_both_off E.nwT (by simp only [tableBlk]; omega) (by simp only [tableBlk]; omega)
    (by omega) hq

omit [Host] in
/-- The bucket apart from a control byte. -/
theorem bc {o : Nat} (h1 : o < s.hm.t.mask + 17) (hq : InRange (bucketA s.hm.ctrl I) 32 q) :
    ¬ InRange (s.hm.ctrl + BitVec.ofNat 64 o) 1 q := by
  have hI := E.hI
  rw [bucket_eq_base s.hm hI] at hq
  rw [ctrl_eq_base]
  exact not_both_off E.nwT (by simp only [tableBlk]; omega) (by simp only [tableBlk]; omega)
    (.inl (by omega)) hq

omit [Host] in
theorem inTb (hq : InRange (bucketA s.hm.ctrl I) 32 q) :
    InRange (tableBlk s.hm).1 (tableBlk s.hm).2 q := by
  have hI := E.hI
  rw [bucket_eq_base s.hm hI] at hq
  exact inRange_of_off E.nwT (by simp only [tableBlk]; omega) hq

end EraseAt

/-- **The table at the hit.** -/
theorem Popped.eraseAt (hP : c.Pre) {s : St} {th : VecHdr} {todo : List Nat} {p I : Nat}
    {m : MachineData} (H : Popped c s th todo p m) (hf : s.hm.t.find p = some I) :
    EraseAt c s I (HashTable.RawTable.beforeOf s.hm.t.mask I) m.dmem := by
  obtain ⟨hI, hfull⟩ := H.hit hf
  have hm0 : s.hm.t.mask ≠ 0 := H.inv.mask_ne_of_full hI hfull
  have hTb := tableBlk_mem (s := s) hm0
  have hOT := H.inv.off_held hP (List.mem_append_left _ hTb)
  refine ⟨hI, hm0, Nat.le_of_lt_succ (Nat.mod_lt _ (by omega)), rfl, H.inv.base hP, hOT.2.1, ?_,
    hOT.2.2.1, hOT.2.2.2, fun o k hok hk ↦ H.inv.table_off hP hm0 hok hk,
    H.inv.bucket_off hP hm0 hI, fun o k hok hk ↦ ?_, H.probe.ctrlB⟩
  · have := (H.inv.table_off hP hm0 (o := 0) (k := s.hm.t.mask + 17) (by omega) (by omega)).2.1
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · rw [ctrl_eq_base]; exact H.inv.table_vapart hP hm0 (by omega) hk

/-- After `wErase` (`100`): the registers, the erase's byte in DL, memory but `growth_left` as
at `d`. -/
structure Erase1 (c : SCtx) (s : St) (I bef : Nat) (d : DataMem) (rbp0 r90 : BitVec 64)
    (df0 : Bool) (m : MachineData) : Prop where
  regs : BodyRegs c m
  rbx : reg m .rbx = s.hm.ctrl
  rbp : reg m .rbp = rbp0
  r8 : reg m .r8 = BitVec.ofNat 64 I
  r9 : reg m .r9 = r90
  rcx : reg m .rcx = BitVec.ofNat 64 bef
  rdx : UInt8.ofNat ((reg m .rdx).toNat % 256) = eraseByte s.hm.t I
  kept : Kept d m.dmem
  same : ∀ q, ¬ InRange (c.ma + 712#64) 8 q → m.dmem.get? q = d.get? q
  growth : ∀ w, w + 1 < 2 ^ 64 → WordAt d (c.ma + 712#64) 8 w →
    WordAt m.dmem (c.ma + 712#64) 8 (if eraseDel s.hm.t I then w else w + 1)
  df : m.df = df0

/-- After `wSet` (`102`): the control byte at `I` written. -/
structure Erase2 (c : SCtx) (s : St) (I bef : Nat) (d : DataMem) (rbp0 r90 : BitVec 64)
    (df0 : Bool) (m : MachineData) : Prop where
  regs : BodyRegs c m
  rbx : reg m .rbx = s.hm.ctrl
  rbp : reg m .rbp = rbp0
  r9 : reg m .r9 = r90
  rcx : reg m .rcx = BitVec.ofNat 64 bef
  rdx : UInt8.ofNat ((reg m .rdx).toNat % 256) = eraseByte s.hm.t I
  kept : Kept d m.dmem
  same : ∀ q, ¬ InRange (c.ma + 712#64) 8 q → ¬ InRange (s.hm.ctrl + BitVec.ofNat 64 I) 1 q →
    m.dmem.get? q = d.get? q
  byte : m.dmem.get? (s.hm.ctrl + BitVec.ofNat 64 I) = some (eraseByte s.hm.t I)
  growth : ∀ w, w + 1 < 2 ^ 64 → WordAt d (c.ma + 712#64) 8 w →
    WordAt m.dmem (c.ma + 712#64) 8 (if eraseDel s.hm.t I then w else w + 1)
  df : m.df = df0

/-- `wMirror`'s environment: the mirror's byte (region 3), the bucket (region 4). -/
abbrev mirEnv (c : SCtx) (s : St) (I bef : Nat) (m : MachineData) : Env :=
  senv c.F c.ma c.vp m [(s.hm.ctrl + BitVec.ofNat 64 (bef + 16), 1), (bucketA s.hm.ctrl I, 32)] [4]

/-- **`wErase`** (`83` to `100`): the two `EMPTY` runs, the erase's byte, `growth_left`. -/
theorem erase_walk1 (hp : Placed code k) {s : St} {th : VecHdr} {todo : List Nat}
    {p I : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 83))
    (H : Popped c s th todo p st.data)
    (E : EraseAt c s I (HashTable.RawTable.beforeOf s.hm.t.mask I) st.data.dmem)
    (hr8 : reg st.data .r8 = BitVec.ofNat 64 I) :
    Eventually (step1 Host.exe) (fun st1 ↦ st1.pc = Host.addrOf (k + 100) ∧
      Erase1 c s I (HashTable.RawTable.beforeOf s.hm.t.mask I) st.data.dmem (reg st.data .rbp)
        (reg st.data .r9) st.data.df st1.data) st := by
  obtain ⟨n, hn, hn64⟩ : ∃ n, s.hm.t.mask + 1 = 2 ^ n ∧ n ≤ 64 := by
    obtain ⟨g, -, hgm, -, -, -, -, mp, hgr, -⟩ := H.inv.held.full.linksGen
    obtain ⟨n, hn⟩ := hgr.pow2
    refine ⟨n, hgm ▸ hn, ?_⟩
    by_contra hgt
    have h1 : 2 ^ 65 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 := H.probe.maskLt
    omega
  have hbA0 : BinOp.apply .and .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 I)
      (BitVec.ofNat 64 18446744073709551600)) (BitVec.ofNat 64 s.hm.t.mask) =
      BitVec.ofNat 64 (HashTable.RawTable.beforeOf s.hm.t.mask I) := before_apply hn hn64
  have hbA := hbA0
  simp only [BinOp.apply, low_W64, ext_W64] at hbA
  have hI := E.hI
  have hbef := E.befLe
  let env1 := senv c.F c.ma c.vp st.data
    [(s.hm.ctrl + BitVec.ofNat 64 (HashTable.RawTable.beforeOf s.hm.t.mask I), 16),
      (s.hm.ctrl + BitVec.ofNat 64 I, 16)] [3, 4]
  have hwf1 : env1.WFRo := senv_wf E.base (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact E.offC _ _ (by omega) (by simp)
      · exact E.offC _ _ (by omega) (by simp))
    fun i hi hro ↦ by
      rcases i with _ | _ | i
      · exact absurd (by simp) hro
      · exact absurd (by simp) hro
      · simp at hi
  have hm1 : Match env1 eraseS st.data :=
    match_body (sizes := [16, 16]) ⟨rfl, rfl, trivial⟩ trivial H.regs.1 H.regs.2.1 H.regs.2.2 trivial
      ⟨by
        show (mkAdd64 (.reg .rbx) (mkBin .and .W64 (mkAdd64 (.reg .r8) (.lit (2 ^ 64 - 16)))
          (.reg .rsi))).eval env1 = env1.base 3 + BitVec.ofInt 64 0
        rw [eval_mkAdd64, eval_mkBin, eval_mkAdd64, senv_base (r := 0) rfl,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        change reg st.data .rbx + ((reg st.data .r8 + BitVec.ofNat 64 18446744073709551600) &&&
          reg st.data .rsi) = _
        rw [H.probe.rbx, hr8, H.probe.rsi, hbA], by
        show (mkAdd64 (.reg .rbx) (.reg .r8)).eval env1 = env1.base 4 + BitVec.ofInt 64 0
        rw [eval_mkAdd64, senv_base (r := 1) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
          BitVec.add_zero]
        change reg st.data .rbx + reg st.data .r8 = _
        rw [H.probe.rbx, hr8], trivial⟩
  have hCb : CtrlIn env1 3 (genOf s.hm.t).ctrl
      (HashTable.RawTable.beforeOf (genOf s.hm.t).mask I) := fun j hj ↦ by
    show st.data.dmem.get? (env1.base 3 + BitVec.ofNat 64 j) =
      some (s.hm.t.ctrl (HashTable.RawTable.beforeOf s.hm.t.mask I + j))
    rw [senv_base (r := 0) rfl, add_ofNat_ofNat _ rfl]
    exact E.ctrlB _ (by omega)
  have hCa : CtrlIn env1 4 (genOf s.hm.t).ctrl I := fun j hj ↦ by
    show st.data.dmem.get? (env1.base 4 + BitVec.ofNat 64 j) = some (s.hm.t.ctrl (I + j))
    rw [senv_base (r := 1) rfl, add_ofNat_ofNat _ rfl]
    exact E.ctrlB _ (by omega)
  have hrcx1 : befPos.eval env1 = BitVec.ofNat 64 (HashTable.RawTable.beforeOf s.hm.t.mask I) := by
    show BinOp.apply .and .W64 (BinOp.apply .add .W64 (reg st.data .r8)
      (BitVec.ofNat 64 18446744073709551600)) (reg st.data .rsi) = _
    rw [hr8, H.probe.rsi, hbA0]
  have hk : ∀ {S : SState} {st1 : MachineState}, Match env1 S st1.data →
      keepsAll S [.rax, .rbx, .rbp, .rdi, .r8, .r9, .r10, .r11, .r13, .r14] = true →
      reg st1.data .rbx = s.hm.ctrl ∧ reg st1.data .rbp = reg st.data .rbp ∧
        reg st1.data .r8 = BitVec.ofNat 64 I ∧ reg st1.data .r9 = reg st.data .r9 :=
    fun hm hk ↦ ⟨(leaf_keep hm hk (by simp)).trans H.probe.rbx, leaf_keep hm hk (by simp),
      (leaf_keep hm hk (by simp)).trans hr8, leaf_keep hm hk (by simp)⟩
  obtain ⟨hb0, hmem0, hk0, hrcx0, hrdx0⟩ := wErase_S0
  obtain ⟨hb1, hmem1, hk1, hrcx1', hrdx1⟩ := wErase_S1
  refine walk_then hp wErase_eq hwf1 (by simp [AllOf, Stop.RetOk]) hpc hm1
    ⟨fun st1 ⟨hm1', hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1', hc, hpc1⟩ ↦ ?_, trivial⟩
  · have hdel : eraseDel s.hm.t I = true := by
      have h := hc.1
      dsimp only at h
      rwa [zDel_eval hCb hCa] at h
    have hd1 : st1.data.dmem = st.data.dmem := hm1'.dmem_eq_ro hwf1 hmem0
    have erdx : reg st1.data .rdx = delByte.eval env1 := hm1'.regs .rdx _ hrdx0
    obtain ⟨k1, k2, k3, k4⟩ := hk hm1' hk0
    refine .done _ ⟨hpc1, body_leaf hm1' hb0, k1, k2, k3, k4, (hm1'.regs .rcx _ hrcx0).trans hrcx1,
      ?_, hm1'.kept_ro hwf1, fun q _ ↦ by rw [hd1],
      fun w _ hw ↦ by simp only [hdel, ↓reduceIte]; rw [hd1]; exact hw, hm1'.df⟩
    rw [erdx]
    exact eraseByte_of (fun _ ↦ merge8_byte _ (by decide)) fun h ↦ absurd (hdel ▸ h) (by decide)
  · have hdel : eraseDel s.hm.t I = false := by
      have h := hc.1
      dsimp only at h
      rw [zDel_eval hCb hCa] at h
      exact h
    have erdx : reg st1.data .rdx = empByte.eval env1 := hm1'.regs .rdx _ hrdx1
    obtain ⟨k1, k2, k3, k4⟩ := hk hm1' hk1
    refine .done _ ⟨hpc1, body_leaf hm1' hb1, k1, k2, k3, k4, (hm1'.regs .rcx _ hrcx1').trans hrcx1,
      ?_, hm1'.kept_ro hwf1, fun q hq ↦ ?_, fun w hw1 hw ↦ ?_, hm1'.df⟩
    · rw [erdx]
      exact eraseByte_of (fun h ↦ absurd (hdel ▸ h) (by decide)) fun _ ↦ merge8_byte _ (by decide)
    · refine hm1'.get?_mem0_ro hwf1 (not_written fun w hw b sz hb ↦ ?_)
      rw [hmem1, List.mem_singleton] at hw
      subst hw
      simp only [env1, Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact hq
    · simp only [hdel, Bool.false_eq_true, ↓reduceIte]
      have := word_written hm1' (r := 1) rfl (o := 712) (by decide)
        (v := .bin .add .W64 (.load 1 712 8) (.lit 1)) (fun i hi ↦ by
          rw [hmem1]; interval_cases i <;> rfl)
      rwa [show (Sym.bin .add .W64 (.load 1 712 8) (.lit 1)).eval env1 =
          BinOp.apply .add .W64 (BitVec.ofNat 64 w) (BitVec.ofNat 64 1) by
        show BinOp.apply .add .W64 (env1.load 1 712 8) (BitVec.ofNat 64 1) = _
        rw [ProverAsm.Runtime.X64.Reserve.load_wordAt (by rw [senv_base1]; exact hw)],
        add_one_toNat hw1] at this

/-- **`wSet`** (`100` to `102`): the control byte at `I`. -/
theorem erase_walk2 (hp : Placed code k) {s : St} {I bef : Nat} {d : DataMem} {rbp0 r90 : BitVec 64}
    {df0 : Bool} (E : EraseAt c s I bef d) {st1 : MachineState}
    (hpc1 : st1.pc = Host.addrOf (k + 100)) (A : Erase1 c s I bef d rbp0 r90 df0 st1.data) :
    Eventually (step1 Host.exe) (fun st2 ↦ st2.pc = Host.addrOf (k + 102) ∧
      Erase2 c s I bef d rbp0 r90 df0 st2.data) st1 := by
  have hI := E.hI
  have hOI : Off c.F c.ma st1.data.dmem (s.hm.ctrl + BitVec.ofNat 64 I) 1 :=
    (E.offC _ _ (by omega) (by decide)).kept A.kept
  let env2 := senv c.F c.ma c.vp st1.data [(s.hm.ctrl + BitVec.ofNat 64 I, 1)] []
  have hwf2 : env2.WFRo := senv_wf (E.base.kept A.kept)
    (fun e he ↦ by rw [List.mem_singleton.mp he]; exact hOI)
    fun i hi _ ↦ by
      rcases i with _ | i
      · exact ⟨E.vC I 1 (by omega) (by decide),
          fun j hj hne ↦ absurd (by simp only [List.length_singleton] at hj; omega) hne⟩
      · simp at hi
  have hm2 : Match env2 setS st1.data :=
    match_body (sizes := [1]) ⟨rfl, trivial⟩ trivial A.regs.1 A.regs.2.1 A.regs.2.2 trivial ⟨by
      show (mkAdd64 (.reg .rbx) (.reg .r8)).eval env2 = env2.base 3 + BitVec.ofInt 64 0
      rw [eval_mkAdd64, senv_base (r := 0) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
        BitVec.add_zero]
      change reg st1.data .rbx + reg st1.data .r8 = _
      rw [A.rbx, A.r8], trivial⟩
  obtain ⟨hb2, hmem2, hk2⟩ := wSet_S0
  refine walk_then hp wSet_eq hwf2 (by simp [AllOf, Stop.RetOk]) hpc1 hm2
    ⟨fun st2 ⟨hm2', _, hpc2⟩ ↦ ?_, trivial⟩
  have h2S : ∀ q, ¬ InRange (s.hm.ctrl + BitVec.ofNat 64 I) 1 q →
      st2.data.dmem.get? q = st1.data.dmem.get? q := fun q hq ↦
    hm2'.get?_mem0_ro hwf2 (not_written fun w hw b sz hb ↦ by
      rw [hmem2, List.mem_singleton] at hw
      subst hw
      simp only [env2, Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      show ¬ InRange (s.hm.ctrl + BitVec.ofNat 64 I + BitVec.ofNat 64 0) 1 q
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
  have h2rdx : reg st2.data .rdx = reg st1.data .rdx := leaf_keep hm2' hk2 (by simp)
  refine .done _ ⟨hpc2, ⟨body_leaf hm2' hb2, (leaf_keep hm2' hk2 (by simp)).trans A.rbx,
    (leaf_keep hm2' hk2 (by simp)).trans A.rbp, (leaf_keep hm2' hk2 (by simp)).trans A.r9,
    (leaf_keep hm2' hk2 (by simp)).trans A.rcx, by rw [h2rdx]; exact A.rdx,
    fun q hq ↦ hm2'.kept_ro hwf2 q (A.kept q hq), fun q h1 h2 ↦ (h2S q h2).trans (A.same q h1),
    ?_, fun w hw1 hw ↦ WordAt.of_agree (A.growth w hw1 hw) fun i hi ↦ h2S _ fun h ↦
      E.tnotM (E.inT (by omega) h) (E.inM (by decide) (inRange_of_lt _ hi)),
    hm2'.df.trans A.df⟩⟩
  have := hm2'.mem 3 _ 1 rfl 0 (by decide)
  rw [hmem2, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  rw [this]
  show some (Sym.byteOf (UnOp.apply .trunc .W8 (reg st1.data .rdx)) 0) = _
  rw [byteOf_trunc8, A.rdx]

section mirror
variable {s : St} {I bef : Nat} {d : DataMem} {rbp0 r90 : BitVec 64} {df0 : Bool}
  {st2 m : MachineData} {S : SState}

/-- **What `wMirror` keeps**: all but the frame, `items` and the mirror's byte. -/
theorem mir_same (E : EraseAt c s I bef d) (hwf : (mirEnv c s I bef st2).WFRo)
    (hm : Match (mirEnv c s I bef st2) S m) (hmem : S.mem = vecW ++ mirW) :
    ∀ q, ¬ InRange c.F frameBytes q → ¬ InRange (c.ma + 720#64) 8 q →
      ¬ InRange (s.hm.ctrl + BitVec.ofNat 64 (bef + 16)) 1 q → m.dmem.get? q = st2.dmem.get? q :=
  fun q hF hM hC ↦ hm.get?_mem0_ro hwf (not_written fun w hw b sz hb ↦ by
    rw [hmem] at hw
    simp only [vecW, mirW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hb <;> obtain ⟨rfl, -⟩ := hb
    · exact fun h ↦ hF (inRange_of_off E.base.frameNw (by decide) h)
    · exact fun h ↦ hF (inRange_of_off E.base.frameNw (by decide) h)
    · exact fun h ↦ hF (inRange_of_off E.base.frameNw (by decide) h)
    · exact fun h ↦ hF (inRange_of_off E.base.frameNw (by decide) h)
    · exact hM
    · show ¬ InRange (s.hm.ctrl + BitVec.ofNat 64 (bef + 16) + BitVec.ofNat 64 0) 1 q
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])

/-- **The frame `wMirror` keeps**: all but the moved `Vec`'s slots. -/
theorem mir_frame (hm : Match (mirEnv c s I bef st2) S m) (hmem : S.mem = vecW ++ mirW) :
    ∀ i < frameBytes, ¬ eraseSlot i →
      m.dmem.get? (c.F + BitVec.ofNat 64 i) = st2.dmem.get? (c.F + BitVec.ofNat 64 i) :=
  fun i hi hs ↦ by
    rw [hm.mem 0 c.F frameBytes rfl i hi, memByte, findWrite_none fun w hw hr ↦ ?_]
    · rfl
    rw [hmem] at hw
    simp only [vecW, mirW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    unfold eraseSlot at hs
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (dsimp only; omega) | exact absurd hr (by decide)

/-- **The control bytes after `wMirror`**: the erased table's. -/
theorem mir_ctrlB (E : EraseAt c s I bef d) (B : Erase2 c s I bef d rbp0 r90 df0 st2)
    (hwf : (mirEnv c s I bef st2).WFRo) (hm : Match (mirEnv c s I bef st2) S m)
    (hmem : S.mem = vecW ++ mirW) :
    ∀ j < s.hm.t.mask + 16,
      m.dmem.get? (s.hm.ctrl + BitVec.ofNat 64 j) = some ((eraseT s.hm.t I).ctrl j) := by
  intro j hj
  have hI := E.hI
  have hb := E.befLe
  rw [eraseT_ctrl, E.mir]
  have hq := self_inRange (s.hm.ctrl + BitVec.ofNat 64 j)
  by_cases hjm : j = bef + 16
  · subst hjm
    simp only [or_true, ↓reduceIte]
    have := hm.mem 3 _ 1 rfl 0 (by decide)
    rw [hmem, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    rw [this]
    show some (Sym.byteOf (UnOp.apply .trunc .W8 (reg st2 .rdx)) 0) = _
    rw [byteOf_trunc8, B.rdx]
  · rw [mir_same E hwf hm hmem _ (E.tnotF (E.inT (by omega) hq))
      (fun h ↦ E.tnotM (E.inT (by omega) hq) (E.inM (by decide) h)) (E.cc (by omega) (by omega) hjm hq)]
    by_cases hjI : j = I
    · subst hjI
      simp only [true_or, ↓reduceIte]
      exact B.byte
    · simp only [hjI, hjm, or_self, ↓reduceIte]
      rw [B.same _ (fun h ↦ E.tnotM (E.inT (by omega) hq) (E.inM (by decide) h))
        (E.cc (by omega) (by omega) hjI hq)]
      exact E.ctrlB j hj

/-- **A leaf of `wMirror`**: the bucket taken out. -/
theorem mir_fin (E : EraseAt c s I bef d) (B : Erase2 c s I bef d rbp0 r90 df0 st2)
    (hwf : (mirEnv c s I bef st2).WFRo) {vh : VecHdr}
    (hcapI : capI.eval (mirEnv c s I bef st2) = vh.cap)
    (hptrI : ptrI.eval (mirEnv c s I bef st2) = vh.ptr) (hm : Match (mirEnv c s I bef st2) S m)
    (hmem : S.mem = vecW ++ mirW) (hb : bodyOk S = true) (hk : keepsAll S [.rbp] = true) :
    Erased c.F c.ma s.hm.ctrl s.hm.t I d vh m ∧ BodyRegs c m ∧ reg m .rbp = rbp0 ∧ m.df = df0 := by
  have hI := E.hI
  have hbf := E.befLe
  have hS3 := mir_same E hwf hm hmem
  have m720 : ∀ {q : BitVec 64}, InRange (c.ma + 720#64) 8 q → InRange (c.ma + 712#64) 16 q :=
    fun hq ↦ by
      have hnw : NoWrap (c.ma + 712#64) 16 := by
        have := E.base.memNw
        unfold NoWrap at this ⊢
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      exact inRange_of_off (o := 8) (k := 8) hnw (by decide) (by
        rwa [show c.ma + 712#64 + BitVec.ofNat 64 8 = c.ma + 720#64 by
          rw [BitVec.add_assoc]; rfl])
  have m712 : ∀ {q : BitVec 64}, InRange (c.ma + 712#64) 8 q → InRange (c.ma + 712#64) 16 q :=
    fun hq ↦ by unfold InRange at hq ⊢; omega
  refine ⟨⟨fun q hq ↦ hm.kept_ro hwf q (B.kept q hq), fun i hi hs ↦ ?_, fun q hF hM hC ↦ ?_,
    mir_ctrlB E B hwf hm hmem, fun w hw1 hw ↦ ?_, fun nI hpos hw ↦ ?_, ?_, ?_⟩,
    body_leaf hm hb, (leaf_keep hm hk (by simp)).trans B.rbp, hm.df.trans B.df⟩
  · have hq : InRange c.F frameBytes (c.F + BitVec.ofNat 64 i) := inRange_of_lt _ hi
    rw [mir_frame hm hmem i hi hs, B.same _ (fun h ↦ E.mnotF (E.inM (by decide) h) hq)
      (fun h ↦ E.tnotF (E.inT (by omega) h) hq)]
  · rw [hS3 q hF (fun h ↦ hM (m720 h)) (fun h ↦ hC (E.inC (by omega) h)),
      B.same q (fun h ↦ hM (m712 h)) (fun h ↦ hC (E.inC (by omega) h))]
  · refine WordAt.of_agree (B.growth w hw1 hw) fun i hi ↦ ?_
    have hq : InRange (c.ma + 712#64) 8 (c.ma + 712#64 + BitVec.ofNat 64 i) := inRange_of_lt _ hi
    have hqM : InRange c.ma 768 (c.ma + 712#64 + BitVec.ofNat 64 i) := E.inM (by decide) hq
    exact hS3 _ (E.mnotF hqM)
      (not_both_off (o := 712) (k := 8) (o' := 720) (k' := 8) E.base.memNw (by decide) (by decide)
        (.inl le_rfl) hq) (fun h ↦ E.tnotM (E.inT (by omega) h) hqM)
  · have hw2 : WordAt st2.dmem (c.ma + 720#64) 8 nI := WordAt.of_agree hw fun i hi ↦ by
      have hq : InRange (c.ma + 720#64) 8 (c.ma + 720#64 + BitVec.ofNat 64 i) :=
        inRange_of_lt _ hi
      have hqM : InRange c.ma 768 (c.ma + 720#64 + BitVec.ofNat 64 i) := E.inM (by decide) hq
      exact B.same _ (not_both_off (o := 720) (k := 8) (o' := 712) (k' := 8) E.base.memNw
        (by decide) (by decide) (.inr le_rfl) hq) fun h ↦ E.tnotM (E.inT (by omega) h) hqM
    have hlt : nI < 2 ^ 64 :=
      lt_of_lt_of_eq (ProverX64V3Clmul.Pool.Fixups.wordAt_lt hw) (by norm_num)
    have := word_written hm (r := 1) rfl (o := 720) (by decide)
      (v := .bin .sub .W64 (.load 1 720 8) (.lit 1)) (fun i hi ↦ by
        rw [hmem]; interval_cases i <;> rfl)
    rwa [show (Sym.bin .sub .W64 (.load 1 720 8) (.lit 1)).eval (mirEnv c s I bef st2) =
        BinOp.apply .sub .W64 (BitVec.ofNat 64 nI) (BitVec.ofNat 64 1) by
      show BinOp.apply .sub .W64 ((mirEnv c s I bef st2).load 1 720 8) (BitVec.ofNat 64 1) = _
      rw [ProverAsm.Runtime.X64.Reserve.load_wordAt (by rw [senv_base1]; exact hw2)],
      sub_one_toNat hpos hlt] at this
  · have := word_written hm (r := 0) rfl (o := 8) (by decide) (v := capI) (fun i hi ↦ by
      rw [hmem]; interval_cases i <;> rfl)
    rwa [hcapI] at this
  · have := word_written hm (r := 0) rfl (o := 24) (by decide) (v := ptrI) (fun i hi ↦ by
      rw [hmem]; interval_cases i <;> rfl)
    rwa [hptrI] at this

end mirror

/-- **`wMirror`** (`102` to `144` or `215`): the mirror's byte, `items`, the `Vec` moved to the
frame. -/
theorem erase_walk3 (hp : Placed code k) {s : St} {I bef : Nat} {d : DataMem} {rbp0 : BitVec 64}
    {df0 : Bool} (E : EraseAt c s I bef d) {st2 : MachineState}
    (hpc2 : st2.pc = Host.addrOf (k + 102))
    (B : Erase2 c s I bef d rbp0 (s.hm.ctrl - BitVec.ofNat 64 (32 * I)) df0 st2.data)
    {vh : VecHdr} {len : Nat} (hvh : VecHdrAt d (linkBucket s.hm.ctrl I + 8#64) vh len)
    (hcap : 4 * vh.cap.toNat < 2 ^ 63) :
    Eventually (step1 Host.exe) (fun st3 ↦
      st3.pc = Host.addrOf (k + if len = 0 then 215 else 144) ∧
      (Erased c.F c.ma s.hm.ctrl s.hm.t I d vh st3.data ∧ BodyRegs c st3.data ∧
        reg st3.data .rbp = rbp0 ∧ st3.data.df = df0) ∧
      (len ≠ 0 → reg st3.data .rbx = BitVec.ofNat 64 (4 * len) ∧ reg st3.data .r13 = 0#64)) st2 := by
  have hI := E.hI
  have hbf := E.befLe
  have hlenle : len ≤ vh.cap.toNat := hvh.2.2.2
  have hB2 : Base c.F c.ma c.vp st2.data.dmem := E.base.kept B.kept
  have hOm : Off c.F c.ma st2.data.dmem (s.hm.ctrl + BitVec.ofNat 64 (bef + 16)) 1 :=
    (E.offC _ _ (by omega) (by decide)).kept B.kept
  have hOb : Off c.F c.ma st2.data.dmem (bucketA s.hm.ctrl I) 32 := E.offB.kept B.kept
  have hmb : Apart (s.hm.ctrl + BitVec.ofNat 64 (bef + 16)) 1 (bucketA s.hm.ctrl I) 32 := by
    rw [ctrl_eq_base, bucket_eq_base s.hm hI]
    exact apart_offs E.nwT (by simp only [tableBlk]; omega) (by simp only [tableBlk]; omega)
      (by decide) (by decide) (.inr (by omega))
  have hwf3 : (mirEnv c s I bef st2.data).WFRo := senv_wf hB2 (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact hOm
      · exact hOb)
    fun i hi hro ↦ by
      rcases i with _ | _ | i
      · refine ⟨E.vC (bef + 16) 1 (by omega) (by decide), fun j hj hne ↦ ?_⟩
        rcases j with _ | _ | j
        · exact absurd rfl hne
        · exact hmb
        · simp at hj
      · exact absurd (by simp) hro
      · simp at hi
  have hm3 : Match (mirEnv c s I bef st2.data) mirrorS st2.data :=
    match_body (sizes := [1, 32]) ⟨rfl, rfl, trivial⟩ ⟨by
      show reg st2.data .r9 = (mirEnv c s I bef st2.data).base 4 + BitVec.ofInt 64 32
      rw [senv_base (r := 1) rfl, B.r9]
      unfold bucketA
      rw [show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 from rfl,
        show 32 * (I + 1) = 32 * I + 32 by ring, BitVec.ofNat_add]
      ring, trivial⟩ B.regs.1 B.regs.2.1 B.regs.2.2 trivial ⟨by
      show (mkAdd64 (mkAdd64 (.reg .rbx) (.reg .rcx)) (.lit 16)).eval (mirEnv c s I bef st2.data) =
        (mirEnv c s I bef st2.data).base 3 + BitVec.ofInt 64 0
      rw [eval_mkAdd64, eval_mkAdd64, senv_base (r := 0) rfl,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      change reg st2.data .rbx + reg st2.data .rcx + BitVec.ofNat 64 16 = _
      rw [B.rbx, B.rcx, add_ofNat_ofNat _ rfl], trivial⟩
  -- The bucket, as it was.
  have bword : ∀ o v, o + 8 ≤ 32 → WordAt d (bucketA s.hm.ctrl I + BitVec.ofNat 64 o) 8 v →
      WordAt (mirEnv c s I bef st2.data).mem0
        ((mirEnv c s I bef st2.data).base 4 + BitVec.ofNat 64 o) 8 v := fun o v ho hv ↦ by
    rw [senv_base (r := 1) rfl]
    refine WordAt.of_agree hv fun i hi ↦ ?_
    rw [addr_add]
    have hq : InRange (bucketA s.hm.ctrl I) 32 (bucketA s.hm.ctrl I + BitVec.ofNat 64 (o + i)) :=
      inRange_of_lt _ (by omega)
    exact B.same _ (fun h ↦ E.tnotM (E.inTb hq) (E.inM (by decide) h)) (E.bc (by omega) hq)
  have hcapW : (Sym.load 4 8 8).eval (mirEnv c s I bef st2.data) = vh.cap :=
    eval_load8 (bword 8 _ (by decide) hvh.1)
  have hptrW : (Sym.load 4 16 8).eval (mirEnv c s I bef st2.data) = vh.ptr :=
    eval_load8 (bword 16 _ (by decide) (by
      have := hvh.2.1
      rwa [show linkBucket s.hm.ctrl I + 8#64 + 8#64 = bucketA s.hm.ctrl I + BitVec.ofNat 64 16 by
        rw [BitVec.add_assoc]; rfl] at this))
  have hlenW : (Sym.load 4 24 8).eval (mirEnv c s I bef st2.data) = BitVec.ofNat 64 len :=
    load_eval (bword 24 _ (by decide) (by
      have := hvh.2.2.1
      rwa [show linkBucket s.hm.ctrl I + 8#64 + 16#64 = bucketA s.hm.ctrl I + BitVec.ofNat 64 24 by
        rw [BitVec.add_assoc]; rfl] at this))
  have hcn : capNone.eval (mirEnv c s I bef st2.data) = false := by
    rw [show capNone = SBool.cmp .eq .W64 (.load 4 8 8) (.lit 18446744073709551615) from rfl,
      eval_eq_lit, hcapW, beq_eq_false_iff_ne]
    intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat] at this
    omega
  have hlen : lenI.eval (mirEnv c s I bef st2.data) = BitVec.ofNat 64 len := by
    simp only [lenI, Sym.eval, hcn, Bool.false_eq_true, ↓reduceIte]
    exact hlenW
  have hcapI : capI.eval (mirEnv c s I bef st2.data) = vh.cap := by
    simp only [capI, Sym.eval, hcn, Bool.false_eq_true, ↓reduceIte]
    exact hcapW
  have hptrI : ptrI.eval (mirEnv c s I bef st2.data) = vh.ptr := by
    simp only [ptrI, Sym.eval, hcn, Bool.false_eq_true, ↓reduceIte]
    exact hptrW
  have hlenlt : len < 2 ^ 64 := by omega
  obtain ⟨hb31, hmem31, hk31⟩ := wMirror_S1
  obtain ⟨hb32, hmem32, hk32, hrbx32, hr1332⟩ := wMirror_S2
  refine walk_then hp wMirror_eq hwf3 (by simp [AllOf, Stop.RetOk]) hpc2 hm3
    ⟨fun st3 ⟨_, hc, _⟩ ↦ ?_, fun st3 ⟨hm3', hc, hpc3⟩ ↦ ?_, fun st3 ⟨hm3', hc, hpc3⟩ ↦ ?_,
      trivial⟩
  · have h := hc.1
    dsimp only at h
    rw [hcn] at h
    exact absurd h (by decide)
  · have h := hc.1
    dsimp only at h
    rw [eval_eq_lit] at h
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self, hlen, beq_iff_eq] at h
    have hl0 : len = 0 := by
      by_contra hne
      exact ofNat_ne_zero (by omega) hlenlt h
    exact .done _ ⟨by simp only [hl0, ↓reduceIte]; exact hpc3,
      mir_fin E B hwf3 hcapI hptrI hm3' hmem31 hb31 hk31, fun h ↦ absurd hl0 h⟩
  · have h := hc.1
    dsimp only at h
    rw [eval_eq_lit] at h
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self, hlen] at h
    have hl0 : len ≠ 0 := by
      intro h0
      rw [h0] at h
      exact absurd h (by decide)
    refine .done _ ⟨by simp only [hl0, ↓reduceIte]; exact hpc3,
      mir_fin E B hwf3 hcapI hptrI hm3' hmem32 hb32 hk32, fun _ ↦ ⟨?_, ?_⟩⟩
    · refine (hm3'.regs .rbx _ hrbx32).trans ?_
      show BinOp.apply .shl .W64 (lenI.eval (mirEnv c s I bef st2.data)) (BitVec.ofNat 64 2) = _
      rw [hlen, eval_shl2]
    · exact (hm3'.regs .r13 _ hr1332).trans rfl

/-- **The erase's walks**: from the hit at the bucket `I`, its `Vec` `vh` of length `len`, the
bucket taken out, at the store loop or, `len = 0`, the free. -/
theorem erase_run (hP : c.Pre) (hp : Placed code k) {s : St} {th : VecHdr} {todo : List Nat}
    {p I : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 83))
    (H : Popped c s th todo p st.data) (hf : s.hm.t.find p = some I)
    (hr8 : reg st.data .r8 = BitVec.ofNat 64 I)
    (hr9 : reg st.data .r9 = s.hm.ctrl - BitVec.ofNat 64 (32 * I)) {vh : VecHdr} {len : Nat}
    (hvh : VecHdrAt st.data.dmem (linkBucket s.hm.ctrl I + 8#64) vh len)
    (hcap : 4 * vh.cap.toNat < 2 ^ 63) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Host.addrOf (k + if len = 0 then 215 else 144) ∧
      Erased c.F c.ma s.hm.ctrl s.hm.t I st.data.dmem vh st'.data ∧ BodyKept st.data st'.data ∧
      (len ≠ 0 → reg st'.data .rbx = BitVec.ofNat 64 (4 * len) ∧ reg st'.data .r13 = 0#64)) st := by
  have E := H.eraseAt hP hf
  refine (erase_walk1 hp hpc H E hr8).bind fun st1 ⟨hpc1, A⟩ ↦ ?_
  rw [hr9] at A
  refine (erase_walk2 hp E hpc1 A).bind fun st2 ⟨hpc2, B⟩ ↦ ?_
  refine (erase_walk3 hp E hpc2 B hvh hcap).mono fun st3 ⟨hpc3, ⟨hE, hR, hrbp, hdf⟩, hreg⟩ ↦ ?_
  exact ⟨hpc3, hE, ⟨hR.1.trans H.regs.1.symm, hR.2.1.trans H.regs.2.1.symm,
    hR.2.2.trans H.regs.2.2.symm, hrbp, hdf⟩, hreg⟩

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
