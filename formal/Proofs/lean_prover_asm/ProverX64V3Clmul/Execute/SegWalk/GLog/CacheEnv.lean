module

public import ProverX64V3Clmul.Execute.SegWalk.GLog.IdxEnv
public import ProverX64V3Clmul.Execute.SegWalk.GLog.CacheModel
public import ProverX64V3Clmul.Execute.SegWalk.Cache
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Values
public import ProverX64V3Clmul.Pool.Fixups.GroupScan
public import ProverX64V3Clmul.Pool.Fixups.Probe

/-!
# `walk::<Segment>`'s inlined `g_log_below` (x86-64): the segment's cache in a walk's environment

Every copy probes the segment's cache (`HashMap<u64, u32>` at the segment's `192`, `CacheAt`) with
the same code, up to the register of its control bytes: the key's hash (`hashOf`), its `h2` in
XMM0 (`h2Of`), a group of 16 control bytes in region `3` (`sGrp`, the masks `grpMask` and
`emptyMask` of `Mem::spread`'s probe), the lowest matching byte's bucket (`GroupScan`), its key
against the key (`keyC`, region `3` the bucket, `sBkt`), the group in XMM1 tested for `EMPTY`
(`emptyMask1`).

- `genv_none`, `genv_grp`, `genv_bkt`: a walk at no region of its own, at a group, at a full
  bucket: well formed, matching, the bytes the probe reads;
- `eval_hashOf`, `h2_bytes`, `grp_bits`, `empty_zero`, `eval_keyC`, `eval_bucketEnd`: the terms'
  values;
- `cache_none_of_empty`: a cache without items has no exponent.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.GLog

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Runtime.HashTable (RawTable h2 ctrlEmpty)
open ProverX64V3Clmul.Execute.WalkMem.Spread (grpL xL onesL zeroOf grpMask emptyMask emptyMask1
  byteV_xL byteV_onesL byteV_grpL mask_zero_iff)
open ProverX64V3Clmul.Pool.Fixups (byteV vbyte movmsk_cmpeq_getLsbD bucketIdxOf eval_bucketIdxOf
  uint8_beq_toNat)
open LeanVM.Parameters (K)

@[expose] public section

/-- `Fold`'s hash of the key `k`: the high and low words of its product by `0x9E3779B97F4A7C15`,
xored. -/
def hashOf (k : Sym) : Sym :=
  .bin .xor .W64 (.bin .mulhi .W64 (.lit 11400714819323198485) k)
    (.bin .mul .W64 (.lit 11400714819323198485) k)

/-- XMM0 after `vmovd; vpbroadcastb` of the hash's top 7 bits: `h2` in each byte. -/
def h2Of (k : Sym) : List Sym :=
  mkLanes 2 fun _ ↦ rep8 (mkUn .trunc .W8 (.un .trunc .W32 (.bin .shr .W64 (hashOf k) (.lit 57))))

/-- The bucket's key (region `3`'s word at `0`) is `k`. -/
def keyC (k : Sym) : SBool := .cmp .eq .W64 k (.load 3 0 8)

theorem uint8_toNat_ff' {b : UInt8} : b.toNat = 0xFF ↔ b = ctrlEmpty := by
  constructor
  · intro h; exact UInt8.toNat_inj.mp (by rw [h]; rfl)
  · rintro rfl; rfl

end

public section

variable [Kraken.Labels] {z : HCtx} {m : MachineData}

/-! ## The cache in memory -/

theorem cache_at (H : HFrame z) :
    CacheAt z.m0.dmem (z.sa + 192#64) z.h.cx z.s.seg.cache :=
  H.on.held.full.cache

theorem cache_rep (H : HFrame z) : ∃ mp : UInt64 → Option UInt32,
    z.h.cx.t.Rep foldHash64 mp ∧ ∀ k, (mp k).map UInt32.toNat = z.s.seg.cache ⟨k⟩ :=
  (cache_at H).2

omit [Kraken.Labels] in
/-- A full bucket's entry: the key's word at `0`, the exponent's `u32` at `8`. -/
theorem enc64_words {d : DataMem} {a : BitVec 64} {k : UInt64} {v : UInt32}
    (h : BytesAt d a (enc64 k v)) : WordAt d a 8 k.toNat ∧ WordAt d (a + 8#64) 4 v.toNat := by
  have hl : (enc64 k v).length = 12 := by simp [enc64, u64Bytes, HashTable.u32Bytes]
  refine ⟨wordAt_of_digits (lt_of_lt_of_eq k.toNat_lt (by norm_num)) fun i hi ↦ ?_,
    wordAt_of_digits (lt_of_lt_of_eq v.toNat_lt (by norm_num)) fun i hi ↦ ?_⟩
  · have := h i (by omega)
    rw [this]
    simp [enc64, u64Bytes, List.getElem_append_left, hi]
  · have := h (8 + i) (by omega)
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add,
      this]
    simp [enc64, u64Bytes, HashTable.u32Bytes, List.getElem_append_right]

/-- **A cache without items** has no exponent. -/
theorem cache_none_of_empty (H : HFrame z) (h0 : z.h.cx.t.items = 0) (x : K) :
    z.s.seg.cache x = none := by
  obtain ⟨mp, hr, hmp⟩ := cache_rep H
  rcases hv : mp x.lane with _ | v
  · have := hmp x.lane
    rw [hv] at this
    exact this.symm
  · obtain ⟨n, hn, j, hj, hf, -, -⟩ := hr.reach _ _ hv
    have hc := hr.items
    rw [h0, RawTable.count] at hc
    have hmem : (z.h.cx.t.probeAt (foldHash64 x.lane) n + j) &&& z.h.cx.t.mask ∈
        (List.range (z.h.cx.t.mask + 1)).filter fun i ↦ decide (z.h.cx.t.Full i) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le Nat.and_le_right),
        decide_eq_true hf⟩
    rw [List.eq_nil_of_length_eq_zero hc.symm] at hmem
    cases hmem

/-- **The cache's block**, for a table of more than one bucket: its buckets, then its control
bytes. -/
theorem cblock_ok (H : HFrame z) (hm : z.h.cx.t.mask ≠ 0) :
    let b : Region := (z.h.cx.ctrl - BitVec.ofNat 64 (16 * (z.h.cx.t.mask + 1)),
      16 * (z.h.cx.t.mask + 1) + z.h.cx.t.mask + 1 + 16)
    Mapped z.m0.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ ∀ r ∈ gRegs z, Apart b.1 b.2 r.1 r.2 := by
  intro b
  have hb : b ∈ z.h.blocks := by
    rw [blocks_cache]
    simp only [cacheBlock, HashTable.block, hm, ↓reduceIte, ctrlOff_of_dvd (show 16 % 16 = 0 from rfl),
      List.mem_append, List.mem_singleton]
    exact .inl (.inr rfl)
  obtain ⟨-, hmp, hnw⟩ := H.on.held.live b hb
  exact ⟨hmp, hnw, hblock_fixed H hb⟩

/-- **The static empty group**, the control bytes of a table of one bucket. -/
theorem cstatic_ok (H : HFrame z) (hm : z.h.cx.t.mask = 0) :
    Mapped z.m0.dmem (z.h.cx.ctrl) 16 ∧ NoWrap (z.h.cx.ctrl) 16 ∧
      ∀ r ∈ gRegs z, Apart (z.h.cx.ctrl) 16 r.1 r.2 := by
  have hc : z.h.cx.ctrl ∈ emptyCtrls z.h := by simp [emptyCtrls, hm]
  obtain ⟨hnw, hmp, -, -, hap, -⟩ := H.on.held.empty _ hc
  refine ⟨hmp, hnw, fun r hr ↦ ?_⟩
  simp only [gRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact (H.frame.empty _ hc).symm
  · exact hap _ List.mem_cons_self
  · exact hap _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-! ## A walk's environment -/

/-- RAX the `GPow`, in a walk's environment. -/
theorem raxG_ok {ex : List Region} {ret : BitVec 64} (hax : reg m .rax = z.ga) :
    ∀ p ∈ raxG, m.regs.get64 p.1 = p.2.eval (genv z m ex ret) := by
  intro p hp
  simp only [raxG, List.mem_singleton] at hp
  subst hp
  exact hax.trans genv_gpow.symm

/-- **At no region of its own** (`sNone`, RAX the `GPow`): well formed, matching. -/
theorem genv_none (H : HFrame z) (hd : m.dmem = z.m0.dmem) (hr : rspOf m = z.R)
    (hw : GWords z m.dmem) (hax : reg m .rax = z.ga) (ret : BitVec 64) :
    (genv z m [] ret).WFRo ∧ Match (genv z m [] ret) sNone m :=
  ⟨genv_wf H (fun p hp ↦ hd ▸ hp) (by simp) (by simp),
    genv_match hr hw (raxG_ok hax) (by simp)⟩

/-- **At the group at `pos`** (`sGrp c`, `c` the control bytes, RCX & RSI `pos`, RAX the `GPow`):
region `3` the group's 16 bytes; well formed, matching, the bytes the table's. -/
theorem genv_grp (H : HFrame z) (hd : m.dmem = z.m0.dmem) (hr : rspOf m = z.R)
    (hw : GWords z m.dmem) {c : Reg64} {pos : Nat} (hpos : pos ≤ z.h.cx.t.mask)
    (hc : reg m c = z.h.cx.ctrl) (hand : reg m .rcx &&& reg m .rsi = BitVec.ofNat 64 pos)
    (hax : reg m .rax = z.ga) (ret : BitVec 64) :
    let env := genv z m [(z.h.cx.ctrl + BitVec.ofNat 64 pos, 16)] ret
    env.WFRo ∧ Match env (sGrp c) m ∧
      ∀ j < 16, byteV env (grpL 3) j = (z.h.cx.t.ctrl (pos + j)).toNat := by
  intro env
  have hok : ∀ e ∈ [(z.h.cx.ctrl + BitVec.ofNat 64 pos, 16)], (Mapped m.dmem e.1 e.2 ∧ NoWrap e.1 e.2) ∧
      ∀ r ∈ gRegs z, Apart e.1 e.2 r.1 r.2 := by
    by_cases hm : z.h.cx.t.mask = 0
    · obtain ⟨hmp, hnw, hfix⟩ := cstatic_ok H hm
      have := sub_ok (b := (z.h.cx.ctrl, 16)) hd hmp hnw hfix (o := 0) (n := 16) (by simp) (by decide)
      rwa [show pos = 0 by omega]
    · obtain ⟨hmp, hnw, hfix⟩ := cblock_ok H hm
      have := sub_ok hd hmp hnw hfix (o := 16 * (z.h.cx.t.mask + 1) + pos) (n := 16)
        (by show 16 * (z.h.cx.t.mask + 1) + pos + 16 ≤
          16 * (z.h.cx.t.mask + 1) + z.h.cx.t.mask + 1 + 16; omega) (by decide)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
  have hb3 : env.base 3 = z.h.cx.ctrl + BitVec.ofNat 64 pos :=
    genv_base_ex (j := 0) (show [(z.h.cx.ctrl + BitVec.ofNat 64 pos, 16)][0]? = some _ from rfl)
  refine ⟨genv_wf H (fun p hp ↦ hd ▸ hp) (fun e he ↦ (hok e he).1) (fun e he ↦ (hok e he).2),
    genv_match hr hw (raxG_ok hax) (fun p hp ↦ ?_), fun j hj ↦ ?_⟩
  · simp only [List.mem_singleton] at hp
    subst hp
    simp only [grpAt, eval_mkAdd64, eval_mkBin, Sym.eval, BinOp.apply, low_W64, ext_W64]
    change reg m c + (reg m .rcx &&& reg m .rsi) = env.base 3 + BitVec.ofInt 64 0
    rw [hc, hand, hb3, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · rw [byteV_grpL 3 hj, hb3, show env.mem0 = m.dmem from rfl, hd, BitVec.add_assoc,
      ← BitVec.ofNat_add, (cache_at H).1.ctrlBytes (pos + j) (by show pos + j < z.h.cx.t.mask + 16; omega)]
    rfl

/-- **At the full bucket `I`** (`sBkt .r9`, R9 the bucket's end `ctrl - 16 I`, RAX the `GPow`):
region `3` the bucket's 16 bytes; well formed, matching, its key and exponent. -/
theorem genv_bkt (H : HFrame z) (hd : m.dmem = z.m0.dmem) (hr : rspOf m = z.R)
    (hw : GWords z m.dmem) {I : Nat} (hI : I ≤ z.h.cx.t.mask) (hf : z.h.cx.t.Full I)
    (h9 : reg m .r9 = z.h.cx.ctrl - BitVec.ofNat 64 (16 * I)) (hax : reg m .rax = z.ga)
    (ret : BitVec 64) :
    let env := genv z m [(HashTable.bucketAt (z.h.cx.ctrl) 16 I, 16)] ret
    env.WFRo ∧ Match env (sBkt .r9) m ∧ env.load 3 0 8 = (z.h.cx.t.key I).toBitVec ∧
      env.load 3 8 4 = BitVec.ofNat 64 (z.h.cx.t.val I).toNat := by
  intro env
  obtain ⟨mp, hrep, -⟩ := cache_rep H
  have hm : z.h.cx.t.mask ≠ 0 := by
    intro h0
    have := (hrep.empty h0).2.2 0 (by decide)
    rw [show I = 0 by omega] at hf
    unfold RawTable.Full at hf
    rw [this] at hf
    exact absurd hf (by decide)
  obtain ⟨hmp, hnw, hfix⟩ := cblock_ok H hm
  have hbk : HashTable.bucketAt (z.h.cx.ctrl) 16 I =
      z.h.cx.ctrl - BitVec.ofNat 64 (16 * (z.h.cx.t.mask + 1)) +
        BitVec.ofNat 64 (16 * (z.h.cx.t.mask - I)) := by
    unfold HashTable.bucketAt
    rw [show 16 * (z.h.cx.t.mask + 1) = 16 * (z.h.cx.t.mask - I) + 16 * (I + 1) by
      rw [← Nat.mul_add]; congr 1; omega, BitVec.ofNat_add]
    generalize BitVec.ofNat 64 (16 * (z.h.cx.t.mask - I)) = a
    generalize BitVec.ofNat 64 (16 * (I + 1)) = b
    bv_omega
  have hok := sub_ok hd hmp hnw hfix (o := 16 * (z.h.cx.t.mask - I)) (n := 16)
    (by show 16 * (z.h.cx.t.mask - I) + 16 ≤ 16 * (z.h.cx.t.mask + 1) + z.h.cx.t.mask + 1 + 16
        omega) (by decide)
  rw [← hbk] at hok
  have hb3 : env.base 3 = HashTable.bucketAt (z.h.cx.ctrl) 16 I :=
    genv_base_ex (j := 0)
      (show [(HashTable.bucketAt (z.h.cx.ctrl) 16 I, 16)][0]? = some _ from rfl)
  obtain ⟨hkw, hvw⟩ := enc64_words ((cache_at H).1.elems I hI hf)
  refine ⟨genv_wf H (fun p hp ↦ hd ▸ hp) (fun e he ↦ (hok e he).1) (fun e he ↦ (hok e he).2),
    genv_match hr hw (raxG_ok hax) (fun p hp ↦ ?_), ?_, ?_⟩
  · simp only [List.mem_singleton] at hp
    subst hp
    show reg m .r9 = env.base 3 + BitVec.ofInt 64 16
    rw [h9, hb3]
    unfold HashTable.bucketAt
    rw [show 16 * (I + 1) = 16 * I + 16 by omega, BitVec.ofNat_add,
      show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl]
    generalize BitVec.ofNat 64 (16 * I) = a
    bv_omega
  · rw [LoopEnv.load_of_wordAt (o := 0) hb3 (by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, show env.mem0 = m.dmem from rfl,
        hd]; exact hkw)]
    show BitVec.ofNat 64 (z.h.cx.t.key I).toBitVec.toNat = _
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · exact LoopEnv.load_of_wordAt (o := 8) hb3 (by
      rw [show env.mem0 = m.dmem from rfl, hd]; exact hvw)

/-! ## The terms' values -/

variable {env : Env}

omit [Kraken.Labels] in
/-- `Fold`'s hash of a `u64`: the product's high word xor its low word. -/
theorem foldHash64_hi_lo (y : UInt64) :
    foldHash64 y = (11400714819323198485 * y.toNat / 2 ^ 64) ^^^
      (11400714819323198485 * y.toNat % 2 ^ 64) := by
  unfold foldHash64
  rw [Nat.mul_comm y.toNat, Nat.xor_comm]

/-- **The key's hash**: `Fold`'s `foldHash64`. -/
theorem eval_hashOf {k : Sym} {y : UInt64} (hk : k.eval env = y.toBitVec) :
    (hashOf k).eval env = BitVec.ofNat 64 (foldHash64 y) := by
  have hy := y.toNat_lt
  have hmh : BitVec.ofInt 64 (((BitVec.ofNat 64 11400714819323198485).unsigned *
      y.toBitVec.unsigned) >>> (64 : Nat)) =
      BitVec.ofNat 64 (11400714819323198485 * y.toNat / 2 ^ 64) := by
    simp only [BitVec.unsigned, BitVec.toNat_ofNat]
    rw [← Int.natCast_mul, ← Int.natCast_shiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.ofInt_natCast]
    rfl
  simp only [hashOf, Sym.eval, hk, BinOp.apply, low_W64, ext_W64, Width.bits]
  rw [hmh, foldHash64_hi_lo]
  apply BitVec.eq_of_toNat_eq
  have hhi : 11400714819323198485 * y.toNat / 2 ^ 64 < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (by
      have : 11400714819323198485 * y.toNat < 2 ^ 64 * 2 ^ 64 :=
        Nat.mul_lt_mul_of_lt_of_lt (by norm_num) hy
      exact this)
  have hlt := Nat.xor_lt_two_pow hhi (Nat.mod_lt (11400714819323198485 * y.toNat)
    (show 0 < 2 ^ 64 by decide))
  simp only [BitVec.toNat_xor, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hhi, Nat.mod_eq_of_lt hlt]
  rfl

/-- Byte `q < 64` of a vector whose lanes are `ls`. -/
theorem vbyte_of_vecOk {ls : List Sym} {zv : BitVec 512} (hv : VecOk env ls zv) {q : Nat}
    (hq : q < 64) : vbyte zv q = byteV env ls q := by
  unfold vbyte byteV
  rw [hv (q / 8) (by omega)]

/-- **XMM0's bytes are the key's `h2`.** -/
theorem h2_bytes {k : Sym} {y : UInt64} (hk : k.eval env = y.toBitVec) {zv : BitVec 512}
    (hv : VecOk env (h2Of k) zv) : ∀ q < 16, vbyte zv q = (h2 (foldHash64 y)).toNat := by
  intro q hq
  rw [vbyte_of_vecOk hv (by omega)]
  have hl : vlaneAt (h2Of k) (q / 8) =
      rep8 (mkUn .trunc .W8 (.un .trunc .W32 (.bin .shr .W64 (hashOf k) (.lit 57)))) := by
    rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h | h <;> simp [vlaneAt, h2Of, mkLanes, h]
  have hh := foldHash64_lt y
  unfold byteV
  rw [hl, eval_rep8, ProverX64V3Clmul.Pool.Fixups.rep8bv_byte _ (Nat.mod_lt _ (by decide)),
    toNat_low]
  simp only [Sym.eval, UnOp.apply, BinOp.apply, low_W64, ext_W64, eval_hashOf hk, toNat_ext,
    toNat_low, Width.bits]
  rw [show shiftCount .W64 (BitVec.ofNat 64 57) = 57 from rfl,
    ProverX64V3Clmul.Pool.Fixups.toNat_ushiftRight', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh,
    Nat.shiftRight_eq_div_pow, h2, UInt8.toNat_ofNat']
  have : foldHash64 y / 2 ^ 57 < 2 ^ 7 := Nat.div_lt_of_lt_mul (by omega)
  omega

/-- **The group's `h2` mask**, bit by bit: the group's bytes equal to XMM0's `h2`. -/
theorem grp_bits {t : RawTable UInt64 UInt32} {pos : Nat} {y : UInt64}
    (hg : ∀ j < 16, byteV env (grpL 3) j = (t.ctrl (pos + j)).toNat)
    (hx : ∀ q < 16, vbyte (env.zmms .mm0) q = (h2 (foldHash64 y)).toNat) (j : Nat) :
    ((grpMask.eval env).toNat).testBit j =
      (decide (j < 16) && t.ctrl (pos + j) == h2 (foldHash64 y)) := by
  rw [ProverX64V3Clmul.Execute.WalkMem.Spread.grpMask_testBit]
  by_cases hj : j < 16
  · rw [hg j hj, byteV_xL .mm0 hj, hx j hj, uint8_beq_toNat]
  · simp [hj]

/-- **An `EMPTY` mask** of 16 bytes `byteV env a`, a group's: zero exactly when no byte is
`EMPTY`. -/
theorem empty_zero {a : List Sym} {t : RawTable UInt64 UInt32} {pos : Nat}
    (hg : ∀ j < 16, byteV env a j = (t.ctrl (pos + j)).toNat) :
    ((movmskB 16 (cmpeqBLanes 2 a onesL)).eval env).toNat = 0 ↔ ¬ HasEmpty t pos := by
  have hbits : ∀ j, ((movmskB 16 (cmpeqBLanes 2 a onesL)).eval env).toNat.testBit j =
      (decide (j < 16) && decide ((t.ctrl (pos + j)).toNat = 0xFF)) := by
    intro j
    rw [← BitVec.getLsbD, movmsk_cmpeq_getLsbD]
    by_cases hj : j < 16
    · rw [hg j hj, byteV_onesL hj]
    · simp [hj]
  rw [mask_zero_iff hbits]
  unfold HasEmpty
  constructor
  · rintro h ⟨j, hj, he⟩
    have := h j hj
    rw [he] at this
    exact absurd this (by decide)
  · intro h j hj
    rw [decide_eq_false_iff_not, uint8_toNat_ff']
    exact fun he ↦ h ⟨j, hj, he⟩

/-- **The key's comparison** with a bucket's key. -/
theorem eval_keyC {k : Sym} {y kI : UInt64} (hk : k.eval env = y.toBitVec)
    (hl : env.load 3 0 8 = kI.toBitVec) : (keyC k).eval env = decide (kI = y) := by
  simp only [keyC, SBool.eval, CmpOp.apply, low_W64, Sym.eval, hk, hl]
  by_cases h : kI = y
  · simp [h]
  · have : y.toBitVec ≠ kI.toBitVec := fun e ↦ h (UInt64.toBitVec_inj.mp e).symm
    simp [h, this]

/-- **The bucket's end**: `ctrl - 16 I`, the position in `p`, the mask in `m`. -/
theorem eval_bucketEnd {c p m : Reg64} {ctrl : BitVec 64} {pos R mask : Nat}
    (hc : env.regs c = ctrl) (hp : env.regs p = BitVec.ofNat 64 pos)
    (hb : env.regs .r8 = BitVec.ofNat 64 R) (hm : env.regs m = BitVec.ofNat 64 mask)
    (hmask : mask < 2 ^ 64) :
    (Sym.bin .sub .W64 (.reg c) (.bin .shl .W64 (bucketIdxOf p .r8 m) (.lit 4))).eval env =
      ctrl - BitVec.ofNat 64 (16 * ((pos + (BitVec.ofNat 32 R).ctz.toNat) &&& mask)) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hc, eval_bucketIdxOf hp hb hm hmask]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]
  rw [Nat.mul_comm]

end

end ProverX64V3Clmul.Execute.SegWalk.GLog
