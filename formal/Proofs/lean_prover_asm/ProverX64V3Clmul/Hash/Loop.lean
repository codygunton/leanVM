module

public import ProverX64V3Clmul.Hash.StepExit

/-!
# hashbrown's `reserve_rehash` copies, x86v3clmul: the in-place loop's kit

- `Ip`, `Lp`, `Bk` after a leaf's writes (`Ip.wr`, `Lp.frame`, `Bk.frame`, `LiveAt.wr`).
- The measure: `cnt_eq` (the `DELETED` bytes are the table's), `μI_o`, `μI_next`.
- `to264`, `to284`, `to193`, `to199`, `to239`, `to204`, `to210`: a step's end at the loop's cuts.
-/

namespace ProverX64V3Clmul.Hash

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable ProverAsm.Statement.TranscriptTier

public section

/-! ## Values -/

section
variable [Kraken.Labels] {env : Env}

/-- A byte loaded. -/
theorem load1 (r : Nat) : env.load r 0 1 = BitVec.ofNat 64 ((env.mem0.get? (env.base r)).getD 0).toNat := by
  rw [ProverX64V3Clmul.Mle.EqEval.load_eq_wordOf', show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  congr 1
  unfold wordOf
  rw [show List.range 1 = [0] from rfl]
  simp

theorem eq0 {x : Sym} : (SBool.cmp .eq .W64 x (.lit 0)).eval env = decide ((x.eval env).toNat = 0) := by
  show (low .W64 (x.eval env) == low .W64 (BitVec.ofNat 64 0)) = _
  rw [low_W64, low_W64, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.toNat_eq]
  rfl

theorem eqv {x y : Sym} : (SBool.cmp .eq .W64 x y).eval env = decide ((x.eval env).toNat = (y.eval env).toNat) := by
  show (low .W64 (x.eval env) == low .W64 (y.eval env)) = _
  rw [low_W64, low_W64, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.toNat_eq]

/-- **`negb x; jno`**: the byte at region 5 is not `DELETED`. -/
theorem del_eval : (SBool.cmp .subV .W8 (.lit 0) (.load 5 0 1)).eval env =
    decide ((env.mem0.get? (env.base 5)).getD 0 = ctrlDeleted) := by
  show CmpOp.apply .subV .W8 (BitVec.ofNat 64 0) (env.load 5 0 1) = _
  rw [load1, (by decide +kernel : ∀ n < 256, CmpOp.apply .subV .W8 (BitVec.ofNat 64 0) (BitVec.ofNat 64 n) =
    decide (n = ctrlDeleted.toNat)) _ (UInt8.toNat_lt _)]
  exact decide_eq_decide.mpr UInt8.toNat_inj

/-- A byte loaded, zero-extended. -/
theorem zext_eval : ((Sym.un (.zext .W8) .W32 (.load 5 0 1)).eval env).toNat =
    ((env.mem0.get? (env.base 5)).getD 0).toNat := by
  show (UnOp.apply (.zext .W8) .W32 (env.load 5 0 1)).toNat = _
  rw [load1]
  exact (by decide +kernel : ∀ n < 256, (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 n)).toNat = n) _
    (UInt8.toNat_lt _)

/-- **The same group**, as the machine tests it. -/
theorem sameS_eval : sameS.eval env =
    sameGroup (env.vars 22).toNat (env.vars 51).toNat (env.vars 47).toNat (env.vars 55).toNat := by
  show CmpOp.apply .ult .W64 (BinOp.apply .and .W64 (BinOp.apply .xor .W64
    (BinOp.apply .sub .W64 (env.vars 55) (env.vars 51)) (BinOp.apply .sub .W64 (env.vars 47) (env.vars 51)))
    (env.vars 22)) (BitVec.ofNat 64 16) = _
  have hs : ∀ x p : BitVec 64, (x - p).toNat = (x.toNat + 2 ^ 64 - p.toNat) % 2 ^ 64 := fun x p => by
    have := p.isLt
    rw [BitVec.toNat_sub, show 2 ^ 64 - p.toNat + x.toNat = x.toNat + 2 ^ 64 - p.toNat by omega]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.ult, BitVec.toNat_and, BitVec.toNat_xor, hs]
  unfold sameGroup
  rw [Nat.xor_comm]
  rfl

end

/-! ## Memory -/

variable [Kraken.Labels] {C : Copy} {c : Ctx C} {d d' : MachineData} {T T' : Tab C}

/-- The in-place path's table has at least four buckets. -/
theorem Ip.m3 (he : Entry c) {x1 x2 x3 cp : BitVec 64} (h : Ip c x1 x2 x3 cp d) : 3 ≤ c.t.mask := by
  rcases he.rep.small with h0 | h3
  · have := h.path
    rw [h0] at this
    simp [capOf] at this
  · exact h3

/-- The old block's bytes, from its live block. -/
theorem Ip.wr (he : Entry c) {x1 x2 x3 cp : BitVec 64} (h : Ip c x1 x2 x3 cp d) {B : BitVec 64 → Prop}
    (hw : Wr c B d d')
    (hB : ∀ a, B a → InRange (blkOf C.esz c.ctrl c.t.mask).1 (blkOf C.esz c.ctrl c.t.mask).2 a) :
    Ip c x1 x2 x3 cp d' := by
  have h3 := h.m3 he
  refine ⟨hw.base h.base, h.path, h.rt.wr he hw fun a ha => ⟨_, (he.live _ ?_).1, hB a ha⟩, h.cap⟩
  rw [blk_eq he (by omega)]
  exact List.mem_singleton_self _

/-- **The live buckets' entries after writes**: `T'`'s live buckets outside `is` are `T`'s. -/
theorem LiveAt.wr (he : Entry c) (h : LiveAt d.dmem c.ctrl T) (hm : T.mask = c.t.mask) (hm' : T'.mask = c.t.mask)
    {js is : List Nat} (hw : Wr c (WB C.esz c.ctrl js is) d d') {D : MachineData}
    (hW : Win c D (blkOf C.esz c.ctrl c.t.mask).1 (blkOf C.esz c.ctrl c.t.mask).2) (hN : BlkN C.esz c.ctrl c.t.mask)
    (hjs : ∀ j ∈ js, j < c.t.mask + 17) (his : ∀ i ∈ is, i ≤ c.t.mask)
    (hl : ∀ i ≤ c.t.mask, i ∉ is → T'.Live i → T.Live i ∧ T'.key i = T.key i ∧ T'.val i = T.val i)
    (hi : ∀ i ∈ is, BytesAt d'.dmem (HashTable.bucketAt c.ctrl C.esz i) (C.enc (T'.key i) (T'.val i))) :
    LiveAt d'.dmem c.ctrl T' := fun i hle hlv => by
  rw [hm'] at hle
  by_cases his' : i ∈ is
  · exact hi i his'
  · obtain ⟨h1, h2, h3⟩ := hl i hle his' hlv
    rw [h2, h3]
    exact bytes_wr (h i (by rw [hm]; exact hle) h1) (he.ok.len _ _) hw he.frame_clean.1 hW hN hle hjs his his'

/-- The loop's table after writes to the frame alone. -/
theorem Lp.frame (he : Entry c) (h0 : c.t.mask ≠ 0) (hk : Kept c.m0.dmem d.dmem) {i : Nat} (h : Lp c T i d)
    (hw : Wr c (fun _ => False) d d') : Lp c T i d' := by
  have hW := win_oldBlk he hk h0
  have hN := old_blkN he h0
  have hw' : Wr c (WB C.esz c.ctrl [] []) d d' := hw.mono fun _ h => h.elim
  exact ⟨h.ctrl.wr hw' he.frame_clean.1 hW hN (by omega) (by simp) (by simp) (fun _ _ _ => rfl) (by simp),
    h.elems.wr he h.mask h.mask hw' hW hN (by simp) (by simp) (fun i _ _ hl => ⟨hl, rfl, rfl⟩) (by simp),
    h.inv, h.mask, h.items⟩

theorem Ip.frame (he : Entry c) {x1 x2 x3 cp : BitVec 64} (h : Ip c x1 x2 x3 cp d)
    (hw : Wr c (fun _ => False) d d') : Ip c x1 x2 x3 cp d' := h.wr he hw fun _ h => h.elim

theorem Bk.frame (he : Entry c) (hk : Kept c.m0.dmem d.dmem) {x1 x2 x3 cp i di r8 : BitVec 64}
    (h : Bk c x1 x2 x3 cp i di r8 T d) (hw : Wr c (fun _ => False) d d') : Bk c x1 x2 x3 cp i di r8 T d' :=
  ⟨h.ip.frame he hw, h.le, h.lp.frame he (by have := h.ip.m3 he; omega) hk hw, h.del, h.di, h.r8⟩

/-- **The table's group at `p`**: its mask's bits. -/
theorem Lp.bits {i : Nat} (h : Lp c T i d) {env : Env} (hmem : env.mem0 = d.dmem) {r p : Nat} (hp : p ≤ c.t.mask)
    (hb : env.base r = c.ctrl + BitVec.ofNat 64 p) (q : Nat) :
    ((msk r).eval env).toNat.testBit q = (decide (q < 16) && decide (0x80 ≤ (T.ctrl (p + q)).toNat)) := by
  have h1 := h.ctrl
  rw [← hmem] at h1
  exact msk_ctrl hb h1 (by omega) q

/-- A `DELETED` bucket is not full. -/
theorem del_nf {i : Nat} (h : T.ctrl i = ctrlDeleted) : ¬T.Full i := by
  unfold RawTable.Full; rw [h]; exact deleted_not_full

theorem Bk.free {x1 x2 x3 cp i di r8 : BitVec 64} (h : Bk c x1 x2 x3 cp i di r8 T d) :
    ∃ e ≤ T.mask, ¬T.Full e := ⟨i.toNat, by rw [h.lp.mask]; exact h.le, del_nf h.del⟩

/-! ## The measure -/

/-- **The `DELETED` bytes among the buckets** are the table's. -/
theorem cnt_eq {g : Nat → BitVec 64} {f : Nat → UInt8} (h21 : g 21 = c.ctrl) (h22 : (g 22).toNat = c.t.mask)
    (h : CtrlAt d.dmem c.ctrl f (c.t.mask + 16)) :
    cntDel g d = ((List.range (c.t.mask + 1)).filter fun j ↦ f j == ctrlDeleted).length := by
  unfold cntDel
  rw [h21, h22]
  congr 1
  refine List.filter_congr fun j hj => ?_
  rw [h j (by have := List.mem_range.1 hj; omega)]
  simp

/-- Two tables of the same buckets' bytes have the same `DELETED` ones. -/
theorem cnt_keep {g g' : Nat → BitVec 64} {f f' : Nat → UInt8} (h21 : g 21 = c.ctrl) (h22 : (g 22).toNat = c.t.mask)
    (h : CtrlAt d.dmem c.ctrl f (c.t.mask + 16)) (h21' : g' 21 = c.ctrl) (h22' : (g' 22).toNat = c.t.mask)
    (h' : CtrlAt d'.dmem c.ctrl f' (c.t.mask + 16)) (hf : ∀ j ≤ c.t.mask, f' j = f j) : cntDel g' d' = cntDel g d := by
  rw [cnt_eq h21 h22 h, cnt_eq h21' h22' h']
  congr 1
  refine List.filter_congr fun j hj => ?_
  rw [hf j (by have := List.mem_range.1 hj; omega)]

theorem cnt_le (g : Nat → BitVec 64) (d : MachineData) : cntDel g d ≤ 2 ^ 64 := by
  unfold cntDel
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  rw [List.length_range]
  exact (g 22).isLt

theorem μI_o {m i n o o' : Nat} (h : o' < o) : μI m i n o' < μI m i n o := by
  unfold μI
  omega

theorem μI_next {m i i' n n' o o' : Nat} (hi : i ≤ m) (hi' : i' = i + 1) (hn : n' ≤ 2 ^ 64) (ho : o' ≤ 2 ^ 100) :
    μI m i' n' o' < μI m i n o := by
  unfold μI
  subst hi'
  have : m + 1 - i = (m + 1 - (i + 1)) + 1 := by omega
  rw [this, Nat.add_mul]
  omega

/-- The next bucket. -/
theorem next_toNat {x m : BitVec 64} (h : x.toNat < m.toNat) :
    (BinOp.apply .add .W64 x (BitVec.ofNat 64 1)).toNat = x.toNat + 1 := by
  have := m.isLt
  rw [add64, toNat_add_of (by rw [toNat_lt64 (by decide)]; omega), toNat_lt64 (by decide)]

/-- A byte written: a byte of the control bytes. -/
theorem InRange.one {b a : BitVec 64} (h : InRange b 1 a) : a = b := by
  obtain ⟨i, hi, rfl⟩ := inRange_off h
  rw [show i = 0 by omega]
  exact BitVec.add_zero _

end

public section

variable [Host] {k : Nat} {C : Copy} {c : Ctx C} {code : List Directive} {jt : List (Nat × Nat)}
  {g : Nat → BitVec 64} {st st' : MachineState}

/-! ## The cuts' windows -/

theorem cut161 : CutOk C (node C 12) [(31, 32)] := ⟨rfl, rfl, rfl, rfl⟩
theorem cut173 : CutOk C (node C 13) [(31, 16)] := ⟨rfl, rfl, rfl, rfl⟩
theorem cut178 : CutOk C (node C 14) [] := ⟨rfl, rfl, rfl, rfl⟩
theorem cut188 : CutOk C (node C 15) [] := ⟨rfl, rfl, rfl, rfl⟩
theorem cut264 : CutOk C (node C 16) [(31, 1)] := ⟨rfl, rfl, rfl, rfl⟩
theorem cut193 : CutOk C (node C 17) [(31, C.ksz)] := ⟨rfl, rfl, rfl, rfl⟩
theorem cut199 : CutOk C (node C 18) [(31, 16)] := ⟨rfl, rfl, rfl, rfl⟩
theorem cut239 : CutOk C (node C 19) [(31, 16)] := ⟨rfl, rfl, rfl, rfl⟩
theorem cut204 : CutOk C (node C 20) [(31, 1), (21, 16)] := ⟨rfl, rfl, rfl, rfl⟩
theorem cut210 : CutOk C (node C 21) [(31, 1)] := ⟨rfl, rfl, rfl, rfl⟩
theorem cut254 : CutOk C (node C 22) [(31, 1)] := ⟨rfl, rfl, rfl, rfl⟩
theorem cut259 : CutOk C (node C 23) [(31, 1)] := ⟨rfl, rfl, rfl, rfl⟩
theorem cut228 : CutOk C (node C 24) [(31, 1), (48, C.esz), (58, C.esz), (60, 1)] := ⟨rfl, rfl, rfl, rfl⟩
theorem cut280 : CutOk C (node C 25) [(31, 1), (48, C.esz), (58, C.esz)] := ⟨rfl, rfl, rfl, rfl⟩
theorem cut284 : CutOk C (node C 26) [] := ⟨rfl, rfl, rfl, rfl⟩

section
variable {j j' : Nat} {S : SState} {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
  {ws : List (Nat × Nat)}

/-- **A window over the old table's control bytes** after a leaf. -/
theorem Ip.at (he : Entry c) {x1 x2 x3 cp x : BitVec 64} {d : MachineData} (h : Ip c x1 x2 x3 cp d)
    (hk : Kept c.m0.dmem d.dmem) {n : Nat} (hn : 0 < n) (hx : x.toNat + n ≤ c.t.mask + 17) :
    Win c d (BinOp.apply .add .W64 x1 x) n := by
  have h0 : c.t.mask ≠ 0 := by have := h.m3 he; omega
  rw [add64, h.base.ctrl, ← ofNat_self x]
  exact win_ctrl (win_oldBlk he hk h0) (old_blkN he h0) hn hx

/-- **A step's end at a bucket's turn** (links' 264). -/
theorem to264 (he : Entry c) (L : Leave k c j g st S st' σ lim ws 16)
    (h31 : gN k C j σ g st.data 31 = BinOp.apply .add .W64 (gN k C j σ g st.data 21) (gN k C j σ g st.data 47))
    (hP : P264 c (gN k C j σ g st.data) st'.data)
    (hμ : μ c 16 (gN k C j σ g st.data) st'.data < μ c j g st.data) : End k c j g st st' := by
  refine L.go he.ok cut264 ⟨?_, trivial⟩ ⟨trivial, trivial⟩ ⟨alias_zero h31.symm, trivial⟩ trivial hP hμ
  show Win c st'.data (gN k C j σ g st.data 31) 1
  rw [h31]
  exact hP.ip.at he (L.kept he.ok) (by decide) (by have := hP.le; omega)

/-- **A step's end past the last bucket** (links' 284). -/
theorem to284 (he : Entry c) (L : Leave k c j g st S st' σ lim ws 26)
    (hP : P284 c (gN k C j σ g st.data) st'.data) (hμ : 0 < μ c j g st.data) : End k c j g st st' :=
  L.go he.ok cut284 trivial trivial trivial trivial hP hμ

/-- **A step's end at a `DELETED` bucket's entry** (links' 193). -/
theorem to193 (he : Entry c) (L : Leave k c j g st S st' σ lim ws 17)
    (h31 : gN k C j σ g st.data 31 = BinOp.apply .sub .W64 (gN k C j σ g st.data 49) (BitVec.ofNat 64 C.esz))
    (hP : P193 c (gN k C j σ g st.data) st'.data)
    (hμ : μ c 17 (gN k C j σ g st.data) st'.data < μ c j g st.data) : End k c j g st st' := by
  obtain ⟨T, hB⟩ := hP
  have h0 : c.t.mask ≠ 0 := by have := hB.ip.m3 he; omega
  refine L.go he.ok cut193 ⟨?_, trivial⟩ ⟨trivial, trivial⟩ ⟨?_, trivial⟩ trivial ⟨T, hB⟩ hμ
  · show Win c st'.data (gN k C j σ g st.data 31) C.ksz
    rw [h31, sub64, hB.r8, BitVec.add_sub_cancel]
    exact win_bk (win_oldBlk he (L.kept he.ok) h0) (old_blkN he h0) hB.le (he.ok.k2.trans he.ok.e1)
  · show gN k C j σ g st.data 49 = gN k C j σ g st.data 31 + BitVec.ofInt 64 (C.esz : Int)
    rw [h31, sub64, BitVec.ofInt_natCast, BitVec.sub_add_cancel]

/-- **A step's end at the probe's next group** (links' 239). -/
theorem to239 (he : Entry c) (L : Leave k c j g st S st' σ lim ws 19)
    (h31 : gN k C j σ g st.data 31 = BinOp.apply .add .W64 (gN k C j σ g st.data 21)
      (BinOp.apply .and .W64 (BinOp.apply .add .W64 (gN k C j σ g st.data 52) (gN k C j σ g st.data 53))
        (gN k C j σ g st.data 22)))
    (hP : P239 c (gN k C j σ g st.data) st'.data)
    (hμ : μ c 19 (gN k C j σ g st.data) st'.data < μ c j g st.data) : End k c j g st st' := by
  refine L.go he.ok cut239 ⟨?_, trivial⟩ ⟨trivial, trivial⟩ ⟨alias_zero h31.symm, trivial⟩ trivial hP hμ
  obtain ⟨T, hB, -⟩ := hP
  show Win c st'.data (gN k C j σ g st.data 31) 16
  rw [h31]
  have := and_le (BinOp.apply .add .W64 (gN k C j σ g st.data 52) (gN k C j σ g st.data 53)) (gN k C j σ g st.data 22)
  rw [hB.ip.base.mask] at this
  exact hB.ip.at he (L.kept he.ok) (by decide) (by omega)

/-- **A step's end at a group with a special byte** (links' 204). -/
theorem to204 (he : Entry c) (L : Leave k c j g st S st' σ lim ws 20)
    (h31 : gN k C j σ g st.data 31 = BinOp.apply .add .W64 (gN k C j σ g st.data 21)
      (BinOp.apply .and .W64 (BinOp.apply .add .W64 (gN k C j σ g st.data 53)
        (UnOp.apply .ctz .W32 (gN k C j σ g st.data 54))) (gN k C j σ g st.data 22)))
    (hP : P204 c (gN k C j σ g st.data) st'.data)
    (hμ : μ c 20 (gN k C j σ g st.data) st'.data < μ c j g st.data) : End k c j g st st' := by
  obtain ⟨T, hB, hrest⟩ := hP
  have h0 : c.t.mask ≠ 0 := by have := hB.ip.m3 he; omega
  refine L.go he.ok cut204 ⟨?_, ?_, trivial⟩
    ⟨⟨fun h => absurd h (by simp [node, Copy.c204]), trivial⟩, trivial, trivial⟩
    ⟨alias_zero h31.symm, alias_zero rfl, trivial⟩ ⟨align16 ?_, trivial⟩ ⟨T, hB, hrest⟩ hμ
  · show Win c st'.data (gN k C j σ g st.data 31) 1
    rw [h31]
    have := and_le (BinOp.apply .add .W64 (gN k C j σ g st.data 53)
      (UnOp.apply .ctz .W32 (gN k C j σ g st.data 54))) (gN k C j σ g st.data 22)
    rw [hB.ip.base.mask] at this
    exact hB.ip.at he (L.kept he.ok) (by decide) (by omega)
  · show Win c st'.data (gN k C j σ g st.data 21) 16
    rw [hB.ip.base.ctrl]
    exact win_ctrl0 (win_oldBlk he (L.kept he.ok) h0) (old_blkN he h0)
  · show (gN k C j σ g st.data 21).toNat % 16 = 0
    rw [hB.ip.base.ctrl]
    exact he.tab.align

/-- **A step's end at the slot** (links' 210). -/
theorem to210 (he : Entry c) (L : Leave k c j g st S st' σ lim ws 21)
    (h31 : gN k C j σ g st.data 31 = BinOp.apply .add .W64 (gN k C j σ g st.data 21) (gN k C j σ g st.data 55))
    (hP : P210 c (gN k C j σ g st.data) st'.data)
    (hμ : μ c 21 (gN k C j σ g st.data) st'.data < μ c j g st.data) : End k c j g st st' := by
  refine L.go he.ok cut210 ⟨?_, trivial⟩ ⟨trivial, trivial⟩ ⟨alias_zero h31.symm, trivial⟩ trivial hP hμ
  obtain ⟨T, hB, -, hsl⟩ := hP
  show Win c st'.data (gN k C j σ g st.data 31) 1
  rw [h31]
  have := (slotOf_spec hB.lp.inv.shape hB.free (gN k C j σ g st.data 50).toNat).1
  rw [hB.lp.mask, ← hsl] at this
  exact hB.ip.at he (L.kept he.ok) (by decide) (by omega)

end

end

end ProverX64V3Clmul.Hash
