module

public import ProverX64V3Clmul.Execute.HeapBaseRun

/-!
# `heap_base::<Mem>`'s run (x86-64): the index's probe

From 38, the word's low limb `x` in RBX: the home slot's tag test (`k_step`, the walk `wK`), then the
probe loop (`loop_step`, the walk `wLoop`), against the model's `Index.find`: a tag bit not set or an
empty slot reaches the call of `GPow::log_miss` with the key not in the index (`Miss`); the key in a
slot returns its exponent. The bounds checks' panics contradict the index's well-formedness.
-/

namespace ProverX64V3Clmul.Execute.HeapBase

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Calib
open ProverAsm.Statement.TranscriptTier ProverAsm.Model.Hints ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.ExecuteMem2 ProverX64V3Clmul.Execute.Word
open ProverX64V3Clmul.Hints.FindProof (mixB mixMul mixB_lt idx_eq tagBit_iff mix_eq and_pred_eq_mod
  find_of_tag find_of_found find_of_empty exists_empty exists_offset two_le_of_pow)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt)
open ProverX64V3Clmul.Execute.Grow (load_word)

/-! ## The code's arithmetic -/

public section

theorem mix_apply (x : BitVec 64) :
    BinOp.apply .shr .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 11400714819323198485) x)
      (BitVec.ofNat 64 32) = mixB x := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
  simp only [BinOp.apply, low, ext, hs, Width.bits, BitVec.setWidth_eq, mixB, BitVec.ushiftRight_eq]
  rw [BitVec.mul_comm]

/-- `n - 1`, as the code computes it. -/
theorem pred_apply {n : Nat} (hn1 : 1 ≤ n) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n + BitVec.ofNat 64 18446744073709551615 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The home slot: the mix masked by `n - 1` in 32 bits. -/
theorem idx_apply (y : BitVec 64) (n : Nat) (hn1 : 1 ≤ n) (hn : n < 2 ^ 64) :
    (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (BitVec.ofNat 64 n)
      (BitVec.ofNat 64 18446744073709551615))) (mixB y)).toNat = (mixB y).toNat &&& (n - 1) := by
  have hlt := mixB_lt y
  have h1 := pred_apply hn1 hn
  simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, h1]
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  generalize (mixB y).toNat = M at hlt ⊢
  rw [Nat.mod_eq_of_lt (a := n - 1) (by omega), Nat.mod_eq_of_lt (a := M) hlt]
  have hA : (n - 1) % 4294967296 % 18446744073709551616 = (n - 1) % 4294967296 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hA, Nat.mod_mod_of_dvd _ (by decide)]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right (by omega : M < 2 ^ 64))]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_mod_two_pow]
  by_cases hi : i < 32
  · simp [hi, Bool.and_comm]
  · have : M.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [this, hi]

/-- `tzcnt` of a power of two. -/
theorem ctz_apply : ∀ e : Fin 64,
    UnOp.apply .ctz .W64 (BitVec.ofNat 64 (2 ^ e.val)) = BitVec.ofNat 64 e.val := by
  decide +kernel

/-- The tag test: `bt` of the tag byte's zero extension at the bit `(z >> e) & 7`. -/
theorem tag_apply (b : UInt8) (z : BitVec 64) (e : Nat) (he : e < 64) (hz : z.toNat < 2 ^ 32) :
    CmpOp.apply .bit .W32 (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 b.toNat))
      (BinOp.apply .and .W32 (BinOp.apply .shr .W64 z (BitVec.ofNat 64 e)) (BitVec.ofNat 64 7)) =
      decide (b &&& (1 : UInt8) <<< ((z.toNat >>> e) &&& 7).toUInt8 ≠ 0) := by
  have hk : (z.toNat >>> e) &&& 7 < 8 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← tagBit_iff b _ hk]
  have hs : shiftCount .W64 (BitVec.ofNat 64 e) = e := by
    simp only [shiftCount, shiftMask, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [show 63 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  simp only [CmpOp.apply, BinOp.apply, UnOp.apply, low, ext, hs, Width.bits]
  apply Iff.of_eq
  congr 2
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt8.toNat_toBitVec]
    have := b.toNat_lt
    omega
  · have hu : (z.ushiftRight e).toNat = z.toNat >>> e := BitVec.toNat_ushiftRight z e
    simp only [BitVec.setWidth_eq, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, hu]
    have hq : z.toNat >>> e < 2 ^ 32 := by
      rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hz
    rw [Nat.mod_eq_of_lt hq]
    simp only [Nat.reducePow, Nat.reduceMod]
    omega

/-- `i << 4`, a slot's offset. -/
theorem shl4_apply (i : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * i) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 4) = 4 := by decide
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, hs, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  omega

/-- The next slot: `(i + 1) & (n - 1)`, `n` a power of two. -/
theorem next_apply {n i : Nat} (hn : ∃ e, 0 < e ∧ n = 2 ^ e) (hn64 : n < 2 ^ 64) (hi : i < n) :
    BinOp.apply .and .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 (n - 1)) = BitVec.ofNat 64 ((i + 1) % n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := i % 2 ^ 64 + 1 % 2 ^ 64) (by omega), Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt (a := n - 1) (by omega), Nat.mod_eq_of_lt (a := (i + 1) % n)
      (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hn64.le), show 1 % 2 ^ 64 = 1 from rfl,
    and_pred_eq_mod hn]

end

/-! ## The index as the probe reads it -/

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {pp pg x : BitVec 64}
  {h : GPowHdr} {t : GPow} {tb : Option GPowHdr} {m0 : MachineData} {d : DataMem}

/-- The index's words and blocks, as the probe reads them from the `Mem`, in memory `d`. -/
structure Idx (m0 : MachineData) (h : GPowHdr) (t : GPow) (d : DataMem) : Prop where
  slots : WordAt d (reg m0 .rsi + 80#64) 8 h.index.slots.toNat
  n : WordAt d (reg m0 .rsi + 88#64) 8 t.index.slots.size
  tags : WordAt d (reg m0 .rsi + 104#64) 8 h.index.tags.toNat
  ntags : WordAt d (reg m0 .rsi + 112#64) 8 t.index.slots.size
  slotAt : ∀ i (hi : i < t.index.slots.size),
    SlotAt d (h.index.slots + BitVec.ofNat 64 (16 * i)) t.index.slots[i]
  tagsSize : t.index.tags.size = t.index.slots.size
  tagBytes : BytesAt d h.index.tags t.index.tags.toList

theorem HeapCore.idx (H : HeapCore rt S σ0 h t tb m0) {d : DataMem} (P : Pushed m0 d) :
    Idx m0 h t d := by
  obtain ⟨-, -, -, hi, -⟩ := H.gpow_at P
  obtain ⟨⟨-, hs8, hs16, -⟩, ⟨-, ht8, ht16, -⟩, -, hsl, hts, htb⟩ := hi
  simp only [gpOf, indexOff, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hs8 hs16 ht8 ht16
  exact ⟨hs8, hs16, ht8, ht16, hsl, hts, htb⟩

omit [Host] in
/-- The index's slot count: a power of two `2 ^ e`, `0 < e < 64`. -/
theorem Idx.pow (I : Idx m0 h t d) (hwf : t.index.WF) :
    ∃ e, 0 < e ∧ e < 64 ∧ t.index.slots.size = 2 ^ e := by
  obtain ⟨e, he0, hn⟩ := hwf.pow
  have hnlt : t.index.slots.size < 2 ^ 64 := I.n.2 ▸ wordOf8_lt _ _
  rw [hn] at hnlt
  exact ⟨e, he0, (Nat.pow_lt_pow_iff_right (by decide)).1 hnlt, hn⟩

omit [Host] in
/-- The index's blocks. -/
theorem slots_mem : (h.index.slots, 16 * t.index.slots.size) ∈ h.blocks t := by
  simp [GPowHdr.blocks, IndexHdr.blocks]

omit [Host] in
theorem tags_mem : (h.index.tags, t.index.slots.size) ∈ h.blocks t := by
  simp [GPowHdr.blocks, IndexHdr.blocks]

/-- The probe's environment: the frame, the `Mem`, the result, `len` bytes at offset `o` of a
block of the `GPow`; the `Mem` and the block read-only. -/
abbrev pEnv (m0 dm : MachineData) (a : BitVec 64) (len : Nat) : Env :=
  { frameEnv m0 dm hbFrame [(reg m0 .rsi, 744), (reg m0 .rdi, 48), (a, len)] with
    roRegions := [1, 3] }

theorem HeapCore.pEnv_wf (H : HeapCore rt S σ0 h t tb m0) {d : DataMem} (P : Pushed m0 d)
    {dm : MachineData} (hd : dm.dmem = d) {b : Region} (hb : b ∈ h.blocks t) {o len : Nat}
    (hlen : 0 < len) (hol : o + len ≤ b.2) :
    (pEnv m0 dm (b.1 + BitVec.ofNat 64 o) len).WFRo := by
  have hk : Kept m0.dmem dm.dmem := hd ▸ P.kept
  have hbl := H.heap.1 b hb
  have hbnw := hbl.2.2
  unfold NoWrap at hbnw
  have hao : (b.1 + BitVec.ofNat 64 o).toNat = b.1.toNat + o := toNat_add_of_lt (by omega)
  have hfa := H.frame_win (H.heap_win (List.mem_cons_of_mem _ hb))
  have hfr : Apart (stackBelow m0 hbFrame) (hbFrame + 8) (b.1 + BitVec.ofNat 64 o) len :=
    (apart_sub hfa.symm (by rw [hao]; omega) (by rw [hao]; omega)).symm
  have hor : Apart (reg m0 .rdi) 48 (b.1 + BitVec.ofNat 64 o) len :=
    (apart_sub (H.outFar.2.2 b hb).symm (by rw [hao]; omega) (by rw [hao]; omega)).symm
  have hout := H.frame_out
  refine Env.wf_of_ro ⟨⟨fun i hi ↦ hk _ (H.stackOk.2.2 i hi), frame_noWrap H.stackOk⟩,
    ⟨fun i hi ↦ hk _ (H.mem i hi), H.memAway.1⟩, ⟨fun i hi ↦ hk _ (H.out i hi), H.outNW⟩,
    ⟨fun i hi ↦ ?_, by unfold NoWrap; rw [hao]; omega⟩, trivial⟩ ?_
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hk _ (hbl.2.1 (o + i) (by omega))
  intro r r' b1 b2 n1 n2 hr hne h1 h2
  have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
  have hr'4 : r' < 4 := (List.getElem?_eq_some_iff.mp h2).1
  interval_cases r <;> simp at hr <;>
    simp only [frameEnv, Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at h1 <;>
    obtain ⟨rfl, rfl⟩ := h1 <;>
    interval_cases r' <;> simp only [frameEnv, Env.ofMachine, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h2 <;>
      obtain ⟨rfl, rfl⟩ := h2
  all_goals first
    | exact absurd rfl hne
    | exact H.frame_win H.memAway.2.1.symm | exact hout | exact hfr
    | exact hout.symm | exact H.memAway.2.2.symm | exact hor

/-- The home slot of `x` in the index. -/
abbrev homeOf (t : GPow) (x : BitVec 64) : Nat := (home t.index.slots.size (kOf x)).1

omit [Host] in
theorem homeOf_eq (t : GPow) (x : BitVec 64) :
    homeOf t x = (mixB x).toNat &&& (t.index.slots.size - 1) := by
  show mix (kOf x) &&& _ = _
  rw [mix_eq]

/-- **The state after a block of the probe without writes**: as the state before. -/
theorem Base.of_kept {d : DataMem} {st st' : MachineState} (B : Base m0 x d st) {a : BitVec 64}
    {len : Nat} (hwf : (pEnv m0 st.data a len).WFRo) {Sy : SState}
    (hm : Match (pEnv m0 st.data a len) Sy st'.data) (hk : KeptAt Sy) : Base m0 x d st' := by
  obtain ⟨hrsp, hrsi, hrdi, hrbx, hrbp, hr13, hrcx, hr8, hmem⟩ := hk
  refine ⟨(hm.regs .rsp _ hrsp).trans ?_, (hm.regs .rsi _ hrsi).trans (add_ofInt_zero' _),
    (hm.regs .rdi _ hrdi).trans (add_ofInt_zero' _), (hm.regs .rbx _ hrbx).trans B.rbx,
    (hm.regs .rbp _ hrbp).trans B.rbp, (hm.regs .r13 _ hr13).trans B.r13,
    (hm.regs .rcx _ hrcx).trans B.rcx, (hm.regs .r8 _ hr8).trans B.r8, hm.df.trans B.df,
    (hm.dmem_eq_ro hwf hmem).trans B.mem⟩
  exact congrArg (stackBelow m0 hbFrame + ·) (by decide : BitVec.ofInt 64 8 = 8#64)

/-- **At the miss** (83): the key not in the index. -/
structure Miss (k : Nat) (m0 : MachineData) (t : GPow) (x : BitVec 64) (d : DataMem)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 83)
  base : Base m0 x d st
  none : t.index.find (kOf x) = none

/-- **At the probe loop's head** (60), `e` slots past the home slot, each full with another key. -/
structure LoopAt (k : Nat) (m0 : MachineData) (h : GPowHdr) (t : GPow) (x : BitVec 64)
    (d : DataMem) (e : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 60)
  base : Base m0 x d st
  lt : e < t.index.slots.size
  rax : reg st.data .rax = BitVec.ofNat 64 ((homeOf t x + e) % t.index.slots.size)
  rdx : reg st.data .rdx = BitVec.ofNat 64 (t.index.slots.size - 1)
  r9 : reg st.data .r9 = h.index.slots
  full : ∀ e' < e, (t.index.slots[(homeOf t x + e') % t.index.slots.size]!).1 ≠ 0 ∧
    (t.index.slots[(homeOf t x + e') % t.index.slots.size]!).1 ≠ kOf x

/-- The `Mem`'s word at `o` in the probe's environment. -/
theorem pEnv_load {d : DataMem} {st : MachineState} (B : Base m0 x d st) {a : BitVec 64} {len o v : Nat}
    (hw : WordAt d (reg m0 .rsi + BitVec.ofNat 64 o) 8 v) :
    (pEnv m0 st.data a len).load 1 o 8 = BitVec.ofNat 64 v :=
  load_word (by show WordAt st.data.dmem _ 8 v; rw [B.mem]; exact hw)

/-- **The tag test** (38): a tag bit not set, the miss; else the loop's head at the home slot. -/
theorem k_step (hp : Placed code k) (H : HeapCore rt S σ0 h t tb m0) {d : DataMem}
    (P : Pushed m0 d) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 38)) (B : Base m0 x d st) :
    Eventually (step1 Host.exe) (fun st' ↦ Miss k m0 t x d st' ∨ LoopAt k m0 h t x d 0 st') st := by
  have I := H.idx P
  have hwfI := H.inv.index_wf
  obtain ⟨e, he0, he64, hn⟩ := I.pow hwfI
  have hn2 := two_le_of_pow hwfI.pow
  have hnlt : t.index.slots.size < 2 ^ 64 := I.n.2 ▸ wordOf8_lt _ _
  have hh := homeOf_eq t x
  have hidx : homeOf t x < t.index.slots.size := by
    rw [hh]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  have hwf := H.pEnv_wf P B.mem tags_mem (o := homeOf t x) (len := 1) one_pos (by simpa using hidx)
  have hl88 := pEnv_load (a := h.index.tags + BitVec.ofNat 64 (homeOf t x)) (len := 1) B I.n
  have hl104 := pEnv_load (a := h.index.tags + BitVec.ofNat 64 (homeOf t x)) (len := 1) B I.tags
  have hl112 := pEnv_load (a := h.index.tags + BitVec.ofNat 64 (homeOf t x)) (len := 1) B I.ntags
  have hl80 := pEnv_load (a := h.index.tags + BitVec.ofNat 64 (homeOf t x)) (len := 1) B I.slots
  set env := pEnv m0 st.data (h.index.tags + BitVec.ofNat 64 (homeOf t x)) 1 with henv
  have hmix : mixS.eval env = mixB x := by
    show BinOp.apply .shr .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 11400714819323198485)
      (reg st.data .rbx)) (BitVec.ofNat 64 32) = _
    rw [B.rbx, mix_apply]
  have hidxS : idxS.eval env = BitVec.ofNat 64 (homeOf t x) := by
    show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (env.load 1 88 8)
      (BitVec.ofNat 64 18446744073709551615))) (mixS.eval env) = _
    rw [hl88, hmix]
    apply BitVec.eq_of_toNat_eq
    rw [idx_apply x _ (by omega) hnlt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hh]
  have hm0 : Match env kS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ trivial trivial
      ⟨?_, trivial⟩
    · exact B.rsp.trans (congrArg (stackBelow m0 hbFrame + ·) (by decide : 8#64 = BitVec.ofInt 64 8))
    · exact B.rsi.trans (add_ofInt_zero' _).symm
    · exact B.rdi.trans (add_ofInt_zero' _).symm
    · show BinOp.apply .add .W64 (env.load 1 104 8) (idxS.eval env) = _ + BitVec.ofInt 64 0
      rw [hl104, hidxS, add64_eval, add_ofInt_zero', BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rfl
  have hl3 : env.load 3 0 1 = BitVec.ofNat 64 (t.index.tags[homeOf t x]!).toNat := by
    have hb : st.data.dmem.get? (h.index.tags + BitVec.ofNat 64 (homeOf t x)) =
        some t.index.tags[homeOf t x]! := by
      rw [B.mem, I.tagBytes (homeOf t x) (by simp [I.tagsSize]; omega),
        getElem!_pos t.index.tags (homeOf t x) (by rw [I.tagsSize]; omega)]
      simp
    have hbase : env.base 3 = h.index.tags + BitVec.ofNat 64 (homeOf t x) := rfl
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hbase]
    congr 1
    have hw : wordOf st.data.dmem (h.index.tags + BitVec.ofNat 64 (homeOf t x) + BitVec.ofNat 64 0) 1 =
        ((st.data.dmem.get? (h.index.tags + BitVec.ofNat 64 (homeOf t x) + BitVec.ofNat 64 0)).getD 0).toNat := by
      unfold wordOf
      rw [List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.pow_zero,
        Nat.mul_one, Nat.add_zero, add_ofNat_zero']
    have hmem0 : env.mem0 = st.data.dmem := rfl
    rw [hmem0, hw, add_ofNat_zero', hb, Option.getD_some]
  have h114 : (SBool.cmp .ult .W64 idxS (.load 1 112 8)).not.eval env = false := by
    simp only [SBool.eval, Sym.eval, hidxS, hl112, CmpOp.apply, low_W64, BitVec.ult,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnlt, Nat.mod_eq_of_lt (by omega : homeOf t x < 2 ^ 64)]
    simpa using hidx
  obtain ⟨hk1, hk3, hrax, hrdx, hr9⟩ := k_leaves
  refine walk_then hp wK hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ hpc hm0
    ⟨?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc, -⟩, -⟩
    change (SBool.cmp .ult .W64 idxS (.load 1 112 8)).not.eval env = true at hc
    rw [h114] at hc
    exact absurd hc (by decide)
  · rintro st' ⟨hm, ⟨hc, -⟩, hpc'⟩
    refine .done _ (.inl ⟨hpc', B.of_kept hwf hm hk1, ?_⟩)
    change (SBool.cmp .bit .W32 (.un (.zext .W8) .W32 (.load 3 0 1))
      (.bin .and .W32 (.bin .shr .W64 mixS (.un .ctz .W64 (.load 1 88 8))) (.lit 7))).not.eval env =
      true at hc
    simp only [SBool.eval, Sym.eval] at hc
    rw [hl3, hmix, hl88, hn, ctz_apply ⟨e, he64⟩, tag_apply _ _ e he64 (mixB_lt x)] at hc
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hc
    apply find_of_tag
    show t.index.tags[homeOf t x]! &&& (1 : UInt8) <<< ((mix (kOf x) >>> Nat.log2 t.index.slots.size)
      &&& 7).toUInt8 = 0
    rw [mix_eq, hn, Nat.log2_two_pow]
    exact hc
  · rintro st' ⟨-, ⟨hc, -⟩, -⟩
    change (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 88 8) (.load 1 88 8)) (.lit 0)).eval env =
      true at hc
    simp only [SBool.eval, Sym.eval, hl88, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      BitVec.and_self, beq_iff_eq] at hc
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnlt] at this
    omega
  · rintro st' ⟨hm, -, hpc'⟩
    refine .done _ (.inr ⟨hpc', B.of_kept hwf hm hk3, by omega, ?_, ?_, ?_,
      fun e' he' ↦ absurd he' (Nat.not_lt_zero _)⟩)
    · refine (hm.regs .rax _ hrax).trans ?_
      rw [hidxS, Nat.add_zero, Nat.mod_eq_of_lt hidx]
    · refine (hm.regs .rdx _ hrdx).trans ?_
      simp only [Sym.eval, hl88, add64_eval]
      exact pred_apply (by omega) hnlt
    · refine (hm.regs .r9 _ hr9).trans ?_
      show env.load 1 80 8 = _
      rw [hl80, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

/-! ## The probe loop -/

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {pp pg x : BitVec 64}
  {h : GPowHdr} {t : GPow} {tb : Option GPowHdr} {m0 : MachineData}

omit [Host] in
theorem pEnv_regs [Kraken.Labels] {dm : MachineData} {a : BitVec 64} {len : Nat} (r : Reg64) :
    (pEnv m0 dm a len).regs r = reg dm r := rfl

omit [Host] in
/-- A key's word is the key. -/
theorem k_eq_iff (a : LeanVM.Parameters.K) (y : BitVec 64) : BitVec.ofNat 64 a.lane.toNat = y ↔ a = kOf y := by
  obtain ⟨l⟩ := a
  constructor
  · rintro rfl
    simp [kOf]
  · intro h
    cases h
    simp

omit [Host] in
theorem k_zero_iff (a : LeanVM.Parameters.K) :
    BitVec.ofNat 64 a.lane.toNat = BitVec.ofNat 64 0 ↔ a = 0 := by
  obtain ⟨l⟩ := a
  constructor
  · intro h
    have : l.toBitVec = 0 := by simpa using h
    show LeanVM.Parameters.K.ofLane l = LeanVM.Parameters.K.ofLane 0
    rw [show l = 0 from UInt64.toBitVec_inj.1 this]
  · intro h
    cases h
    rfl

omit [Host] in
/-- `setb` of `v < 2 ^ 28`, compared with `1`. -/
theorem setb_eval [Kraken.Labels] {env : Env} {a : Sym} {v : Nat} (hv : a.eval env = BitVec.ofNat 64 v)
    (hv32 : v < 2 ^ 32) :
    (SBool.cmp .eq .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W32 a (.lit 268435456)) (.lit 1)
      (.lit 0))) (.lit 1)).eval env = decide (v < 2 ^ 28) := by
  have hc : CmpOp.apply .ult .W32 (BitVec.ofNat 64 v) (BitVec.ofNat 64 268435456) =
      decide (v < 2 ^ 28) := by
    simp only [CmpOp.apply, low, Width.bits, BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := v) (by omega), Nat.mod_eq_of_lt (a := v) (by omega)]
    rfl
  simp only [SBool.eval, Sym.eval, hv, hc]
  by_cases hlt : v < 2 ^ 28 <;> simp only [hlt, decide_true, decide_false, ↓reduceIte] <;> decide

omit [Host] in
theorem setbN_eval [Kraken.Labels] {env : Env} {a : Sym} {v : Nat}
    (hv : a.eval env = BitVec.ofNat 64 v) (hv32 : v < 2 ^ 32) :
    (SBool.cmp .eq .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W32 a (.lit 268435456)) (.lit 1)
      (.lit 0))) (.lit 1)).not.eval env = !decide (v < 2 ^ 28) := by
  rw [← setb_eval hv hv32]
  rfl

/-- **The key found**, `kk` its exponent below `MAX_CELLS`: the return (`Ret`), the result
`Ok kk`. -/
structure Found (m0 : MachineData) (t : GPow) (x : BitVec 64) (kk : Nat) (st : MachineState) : Prop
    extends Ret m0 st where
  find : t.index.find (kOf x) = some kk
  lt : kk < 2 ^ 28
  w0 : WordAt st.data.dmem (reg m0 .rdi) 4 (2 ^ 32 - 1)
  w4 : WordAt st.data.dmem (reg m0 .rdi + 4#64) 4 kk

/-- **The key found, its exponent `kk` at or past `MAX_CELLS`**: the return (`Ret`), the result
`NotAGPower`. -/
structure Big (m0 : MachineData) (t : GPow) (x : BitVec 64) (kk : Nat) (st : MachineState) : Prop
    extends Ret m0 st where
  find : t.index.find (kOf x) = some kk
  ge : ¬ kk < 2 ^ 28
  out : AGOut st.data.dmem (reg m0 .rdi) x (reg m0 .rcx) (reg m0 .r8)

/-- **The probe's end, the key found**: `Found` or `Big`. -/
abbrev Done (m0 : MachineData) (t : GPow) (x : BitVec 64) (st : MachineState) : Prop :=
  ∃ kk, Found m0 t x kk st ∨ Big m0 t x kk st

/-- The return address, which the pushes keep. -/
theorem HeapCore.pEnv_ret (H : HeapCore rt S σ0 h t tb m0) {d : DataMem} (P : Pushed m0 d)
    {dm : MachineData} (hd : dm.dmem = d) {a : BitVec 64} {len : Nat} :
    Int64.ofBitVec ((pEnv m0 dm a len).load 0 48 8) = retOf m0 := by
  refine load_ret (m := dm) (F := hbFrame) H.stackOk fun j hj ↦ ?_
  rw [hd]
  refine P.same _ fun hq ↦ ?_
  have hT48 := H.T48
  have htop := H.top
  have hsb := stackBelow_toNat (F := hbFrame) hT48
  have hsb8 : (stackBelow m0 hbFrame + 8#64).toNat = (rspOf m0).toNat - 40 := by
    rw [toNat_add_of_lt (i := 8) (by rw [hsb]; unfold hbFrame; omega), hsb]; unfold hbFrame; omega
  rw [inRange_iff (by rw [hsb8]; omega), hsb8, toNat_add_of_lt (by omega)] at hq
  omega

/-- A word of the frame the pushes wrote: a saved register. -/
theorem pEnv_saved {d : DataMem} (P : Pushed m0 d) {dm : MachineData} (hd : dm.dmem = d)
    {a : BitVec 64} {len : Nat} {y : Nat × Reg64} (hy : y ∈ pushed) :
    (pEnv m0 dm a len).load 0 y.1 8 = reg m0 y.2 := by
  rw [load_word (v := (reg m0 y.2).toNat) (by show WordAt dm.dmem _ 8 _; rw [hd]; exact P.saves y hy),
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A slot of the probe** (60): the key empty, the miss; the key `x`, the return with `Ok` of
its exponent below `MAX_CELLS`, else with `NotAGPower`; another key, the next slot. -/
theorem loop_step (hp : Placed code k) (H : HeapCore rt S σ0 h t tb m0) {d : DataMem}
    (P : Pushed m0 d) {e : Nat} {st : MachineState} (L : LoopAt k m0 h t x d e st) :
    Eventually (step1 Host.exe) (fun st' ↦ Done m0 t x st' ∨ Miss k m0 t x d st' ∨
      LoopAt k m0 h t x d (e + 1) st') st := by
  have B := L.base
  have I := H.idx P
  have hwfI := H.inv.index_wf
  obtain ⟨E, hE0, hE64, hn⟩ := I.pow hwfI
  have hn2 := two_le_of_pow hwfI.pow
  have hnlt : t.index.slots.size < 2 ^ 64 := I.n.2 ▸ wordOf8_lt _ _
  have hn60 : t.index.slots.size ≤ 2 ^ 60 := by
    have hb := (H.heap.1 _ slots_mem).2.2
    unfold NoWrap at hb
    omega
  set n := t.index.slots.size with hn_def
  set i := (homeOf t x + e) % n with hi_def
  have hi : i < n := Nat.mod_lt _ (by omega)
  have hwf := H.pEnv_wf P B.mem slots_mem (o := 16 * i) (len := 16) (by decide) (by simp; omega)
  obtain ⟨hsk, hse⟩ := I.slotAt i hi
  have hl0 : (pEnv m0 st.data (h.index.slots + BitVec.ofNat 64 (16 * i)) 16).load 3 0 8 =
      BitVec.ofNat 64 (t.index.slots[i]).1.lane.toNat :=
    load_word (by show WordAt st.data.dmem _ 8 _; rw [B.mem, add_ofNat_zero']; exact hsk)
  have hl8 : (pEnv m0 st.data (h.index.slots + BitVec.ofNat 64 (16 * i)) 16).load 3 8 4 =
      BitVec.ofNat 64 (t.index.slots[i]).2 := by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
    have hb3 : (pEnv m0 st.data (h.index.slots + BitVec.ofNat 64 (16 * i)) 16).base 3 =
        h.index.slots + BitVec.ofNat 64 (16 * i) := rfl
    have hm3 : (pEnv m0 st.data (h.index.slots + BitVec.ofNat 64 (16 * i)) 16).mem0 = st.data.dmem := rfl
    rw [hb3, hm3, B.mem, hse.2]
  have hrbx : (pEnv m0 st.data (h.index.slots + BitVec.ofNat 64 (16 * i)) 16).regs .rbx = x := B.rbx
  have hm0 : Match (pEnv m0 st.data (h.index.slots + BitVec.ofNat 64 (16 * i)) 16) lS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ trivial trivial
      ⟨?_, trivial⟩
    · exact B.rsp.trans (congrArg (stackBelow m0 hbFrame + ·) (by decide : 8#64 = BitVec.ofInt 64 8))
    · exact B.rsi.trans (add_ofInt_zero' _).symm
    · exact B.rdi.trans (add_ofInt_zero' _).symm
    · show BinOp.apply .add .W64 (reg st.data .r9) (BinOp.apply .shl .W64 (reg st.data .rax)
        (BitVec.ofNat 64 4)) = h.index.slots + BitVec.ofNat 64 (16 * i) + BitVec.ofInt 64 0
      rw [L.r9, L.rax, shl4_apply, add64_eval, add_ofInt_zero']
  -- The slot's key: not empty, and whether it is `x`.
  have hempty : ∀ b, (SBool.cmp .eq .W64 (.bin .and .W64 (.load 3 0 8) (.load 3 0 8)) (.lit 0)).eval
      (pEnv m0 st.data (h.index.slots + BitVec.ofNat 64 (16 * i)) 16) = b →
      (b ↔ (t.index.slots[i]).1 = 0) := by
    intro b hb
    simp only [SBool.eval, Sym.eval, hl0, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      BitVec.and_self] at hb
    rw [← hb, beq_iff_eq, k_zero_iff]
  have hkey : ∀ b, (SBool.cmp .eq .W64 (.load 3 0 8) (.reg .rbx)).eval
      (pEnv m0 st.data (h.index.slots + BitVec.ofNat 64 (16 * i)) 16) = b →
      (b ↔ (t.index.slots[i]).1 = kOf x) := by
    intro b hb
    simp only [SBool.eval, Sym.eval, hl0, CmpOp.apply, low_W64] at hb
    rw [hrbx] at hb
    rw [← hb, beq_iff_eq, k_eq_iff]
  have hslot : t.index.slots[i]? = some ((t.index.slots[i]).1, (t.index.slots[i]).2) :=
    Array.getElem?_eq_getElem hi
  have hbang : t.index.slots[i]! = t.index.slots[i] := getElem!_pos t.index.slots i hi
  -- The key `x` found: its exponent, below `MAX_INDEX`.
  have hfound : (t.index.slots[i]).1 ≠ 0 → (t.index.slots[i]).1 = kOf x →
      t.index.find (kOf x) = some (t.index.slots[i]).2 ∧ (t.index.slots[i]).2 < 2 ^ 32 := by
    intro h0 hx
    have hx0 : kOf x ≠ 0 := hx ▸ h0
    rw [hx] at hslot
    refine ⟨find_of_found hwfI hx0 hslot, ?_⟩
    have := (H.inv.index _ _ ⟨hx0, i, hslot⟩).2
    rw [maxIndex_eq] at this
    omega
  -- A return leaf writing only the result: memory else the run's.
  have hsame_out : ∀ {Sy : SState} {st' : MachineState},
      Match (pEnv m0 st.data (h.index.slots + BitVec.ofNat 64 (16 * i)) 16) Sy st'.data →
      (∀ w ∈ Sy.mem, w.r = 2 ∧ w.off + w.n ≤ 48) →
      SameOutside d st'.data.dmem (InRange (reg m0 .rdi) 48) := by
    intro Sy st' hm hw2 q hq
    have hnw := H.outNW
    unfold NoWrap at hnw
    rw [← B.mem]
    refine hm.get?_mem0_ro hwf fun hw ↦ hq ?_
    obtain ⟨w, hwm, b, sz, hb, h1, h2⟩ := hw
    obtain ⟨hr, hon⟩ := hw2 w hwm
    rw [hr] at hb
    simp only [frameEnv, Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [inRange_iff (by omega)]
    omega
  obtain ⟨hk0, hk3, hrax, hrdx, hr9⟩ := l_leaves
  refine walk_then hp wLoop hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ L.pc hm0
    ⟨?_, ?_, ?_, ?_, trivial⟩
  · -- An empty slot: the miss.
    rintro st' ⟨hm, ⟨hc, -⟩, hpc'⟩
    refine .done _ (.inr (.inl ⟨hpc', B.of_kept hwf hm hk0, ?_⟩))
    exact find_of_empty hwfI L.lt L.full (by rw [hbang]; exact (hempty true hc).1 rfl)
  · -- The key `x`, its exponent past `MAX_CELLS`: `NotAGPower` and the return.
    rintro st' ⟨hm, ⟨hc1, hc2, hc3, -⟩, hpc'⟩
    have h0 : (t.index.slots[i]).1 ≠ 0 := fun h ↦ by simpa using (hempty false hc3).2 h
    obtain ⟨hf, h32⟩ := hfound h0 ((hkey true hc2).1 rfl)
    have hc := hc1.symm.trans (setbN_eval hl8 h32)
    have hge : ¬ (t.index.slots[i]).2 < 2 ^ 28 := by simpa using hc
    obtain ⟨hmemB, hlB⟩ := l_big
    have hw8 : ∀ (o : Nat) (v : Sym), o + 8 ≤ 48 →
        (∀ j < 8, findWrite 2 (o + j) wLoop.S1.mem = some (v, j)) →
        WordAt st'.data.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 (v.eval
          (pEnv m0 st.data (h.index.slots + BitVec.ofNat 64 (16 * i)) 16)).toNat :=
      fun o v ho hf ↦ ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf
        (hm.bytesAt_write (r := 2) (o := o) (n := 8) (v := v) rfl ho hf)
    obtain ⟨hrsp, hsv⟩ := ret_saved hm rfl (fun y hy ↦ pEnv_saved P B.mem hy) B.rbp B.r13 hlB
    refine .done _ (.inl ⟨(t.index.slots[i]).2, .inr ⟨Ret.of_pushed P
      (hpc'.trans (H.pEnv_ret P B.mem)) hrsp hsv (hm.df.trans B.df) (by rw [← B.mem]; exact hm.kept_ro hwf)
      (hsame_out hm (by rw [hmemB]; decide)), hf, hge, ?_, ?_, ?_, ?_⟩⟩)
    · have hb := hm.bytesAt_write (r := 2) (o := 0) (n := 4) (v := .lit 3) rfl (by decide)
        fun j hj ↦ by rw [hmemB]; interval_cases j <;> rfl
      rw [add_ofNat_zero'] at hb
      exact wordAt4_of_byteOf (x := BitVec.ofNat 64 3) (by decide) hb
    · have := hw8 8 (.reg .rbx) (by decide) fun j hj ↦ by rw [hmemB]; interval_cases j <;> rfl
      rwa [show (Sym.reg .rbx).eval (pEnv m0 st.data (h.index.slots + BitVec.ofNat 64 (16 * i)) 16)
        = x from B.rbx] at this
    · have := hw8 16 (.reg .rcx) (by decide) fun j hj ↦ by rw [hmemB]; interval_cases j <;> rfl
      rwa [show (Sym.reg .rcx).eval (pEnv m0 st.data (h.index.slots + BitVec.ofNat 64 (16 * i)) 16)
        = reg m0 .rcx from B.rcx] at this
    · have := hw8 24 (.reg .r8) (by decide) fun j hj ↦ by rw [hmemB]; interval_cases j <;> rfl
      rwa [show (Sym.reg .r8).eval (pEnv m0 st.data (h.index.slots + BitVec.ofNat 64 (16 * i)) 16)
        = reg m0 .r8 from B.r8] at this
  · -- The key `x`: the return with its exponent.
    rintro st' ⟨hm, ⟨hc1, hc2, hc3, -⟩, hpc'⟩
    have h0 : (t.index.slots[i]).1 ≠ 0 := fun h ↦ by simpa using (hempty false hc3).2 h
    obtain ⟨hf, h32⟩ := hfound h0 ((hkey true hc2).1 rfl)
    have hc := hc1.symm.trans (setbN_eval hl8 h32)
    have hlt28 : (t.index.slots[i]).2 < 2 ^ 28 := by simpa using hc
    obtain ⟨hmem2, hl2⟩ := l_ok
    have hwrite : ∀ (o : Nat) (v : Sym), o + 4 ≤ 48 →
        (∀ j < 4, findWrite 2 (o + j) wLoop.S2.mem = some (v, j)) →
        BytesAt st'.data.dmem (reg m0 .rdi + BitVec.ofNat 64 o) ((List.range 4).map (byteOf (v.eval
          (pEnv m0 st.data (h.index.slots + BitVec.ofNat 64 (16 * i)) 16)))) :=
      fun o v ho hw ↦ hm.bytesAt_write (r := 2) rfl ho hw
    obtain ⟨hrsp, hsv⟩ := ret_saved hm rfl (fun y hy ↦ pEnv_saved P B.mem hy) B.rbp B.r13 hl2
    refine .done _ (.inl ⟨(t.index.slots[i]).2, .inl ⟨Ret.of_pushed P
      (hpc'.trans (H.pEnv_ret P B.mem)) hrsp hsv (hm.df.trans B.df) (by rw [← B.mem]; exact hm.kept_ro hwf)
      (hsame_out hm (by rw [hmem2]; decide)), hf, hlt28, ?_, ?_⟩⟩)
    · have hb := hwrite 0 (.lit 4294967295) (by decide) fun j hj ↦ by
        rw [hmem2]; interval_cases j <;> rfl
      rw [add_ofNat_zero'] at hb
      exact wordAt4_of_byteOf (x := BitVec.ofNat 64 4294967295) (by decide) hb
    · have hb := hwrite 4 (.load 3 8 4) (by decide) fun j hj ↦ by
        rw [hmem2]; interval_cases j <;> rfl
      have hv : (Sym.load 3 8 4).eval (pEnv m0 st.data (h.index.slots + BitVec.ofNat 64 (16 * i)) 16) =
          BitVec.ofNat 64 (t.index.slots[i]).2 := hl8
      rw [hv] at hb
      have := wordAt4_of_byteOf (x := BitVec.ofNat 64 (t.index.slots[i]).2)
        (by rw [BitVec.toNat_ofNat]; omega) hb
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  · -- Another key: the next slot.
    rintro st' ⟨hm, ⟨hc1, hc2, -⟩, hpc'⟩
    have h0 : (t.index.slots[i]).1 ≠ 0 := fun h ↦ by simpa using (hempty false hc2).2 h
    have hx : (t.index.slots[i]).1 ≠ kOf x := fun h ↦ by simpa using (hkey false hc1).2 h
    have hfull : ∀ e' < e + 1, (t.index.slots[(homeOf t x + e') % n]!).1 ≠ 0 ∧
        (t.index.slots[(homeOf t x + e') % n]!).1 ≠ kOf x := by
      intro e' he'
      rcases Nat.lt_succ_iff_lt_or_eq.1 he' with he' | rfl
      · exact L.full e' he'
      · rw [← hi_def, hbang]; exact ⟨h0, hx⟩
    have hlt : e + 1 < n := by
      by_contra hge
      obtain ⟨j, hj, hj0⟩ := exists_empty hwfI
      obtain ⟨d', hd', hdj⟩ := exists_offset (by omega : 0 < n) (homeOf t x) hj
      exact (hfull d' (by omega)).1 (by rw [hdj]; exact hj0)
    refine .done _ (.inr (.inr ⟨hpc', B.of_kept hwf hm hk3, hlt, ?_, ?_, ?_, hfull⟩))
    · refine (hm.regs .rax _ hrax).trans ?_
      have hr1 : (pEnv m0 st.data (h.index.slots + BitVec.ofNat 64 (16 * i)) 16).regs .rax =
          BitVec.ofNat 64 i := L.rax
      have hr2 : (pEnv m0 st.data (h.index.slots + BitVec.ofNat 64 (16 * i)) 16).regs .rdx =
          BitVec.ofNat 64 (n - 1) := L.rdx
      show BinOp.apply .and .W64 (BinOp.apply .add .W64
        ((pEnv m0 st.data (h.index.slots + BitVec.ofNat 64 (16 * i)) 16).regs .rax)
        (BitVec.ofNat 64 1)) ((pEnv m0 st.data (h.index.slots + BitVec.ofNat 64 (16 * i)) 16).regs .rdx) = _
      rw [hr1, hr2, next_apply hwfI.pow hnlt hi, hi_def, Nat.mod_add_mod, Nat.add_assoc]
    · exact (hm.regs .rdx _ hrdx).trans L.rdx
    · exact (hm.regs .r9 _ hr9).trans L.r9

/-- **The probe loop**, from a slot `e` past the home slot: the key found, or the miss. -/
theorem probe (hp : Placed code k) (H : HeapCore rt S σ0 h t tb m0) {d : DataMem}
    (P : Pushed m0 d) : ∀ j e st, t.index.slots.size - e = j → LoopAt k m0 h t x d e st →
    Eventually (step1 Host.exe) (fun st' ↦ Done m0 t x st' ∨ Miss k m0 t x d st') st := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro e st hj L
    refine Eventually.bind (loop_step hp H P L) fun st' hst ↦ ?_
    rcases hst with hf | hm | L'
    · exact .done _ (.inl hf)
    · exact .done _ (.inr hm)
    · exact ih _ (by have := L'.lt; omega) (e + 1) st' rfl L'

/-- **From 38**: the key found, or the miss. -/
theorem lookup_step (hp : Placed code k) (H : HeapCore rt S σ0 h t tb m0) {d : DataMem}
    (P : Pushed m0 d) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 38)) (B : Base m0 x d st) :
    Eventually (step1 Host.exe) (fun st' ↦ Done m0 t x st' ∨ Miss k m0 t x d st') st :=
  Eventually.bind (k_step hp H P hpc B) fun st' hst ↦ by
    rcases hst with hm | L
    · exact .done _ (.inr hm)
    · exact probe hp H P _ 0 st' rfl L

end

end ProverX64V3Clmul.Execute.HeapBase
