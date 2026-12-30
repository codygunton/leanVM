module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Search
public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.View
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Arith

/-!
# The cache's insert (x86-64): the new entry's writes

`Wrote`: what the slot's writes (`75` to `92`) leave: the slot's control byte and its mirror, the header's
`growth_left` and `items`, the bucket's key. `write_stage`: the writes run. `Wrote.tbl`: the table after
them, holding the key (its value the bucket's bytes as they were).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime
open ProverAsm.Runtime.HashTable
open ProverAsm.Runtime.HashTable.RawTable (mirrorPos)
open ProverX64V3Clmul.Execute.SegWalk.Callee.Over (OkAt lowBit eval_lowBit byteOf_trunc8 mirror_eval mirror_le
  word_of_write bounds_align inRange_part inRange_of_le)
open ProverX64V3Clmul.Pool.Fixups (load_eval bucket_alias)
open ProverX64V3Clmul.Hash (add64 and64 sub64 shl4 mul_ofNat bucket_end toNat_lt64 blkOf BlkN hash64_lt enc16)
open ProverX64V3Clmul.Execute.ExecuteFoldInsert (code)
open ProverAsm.Runtime (RunCfg)

@[expose] public section

/-- **The slot's writes**, from `d` to `d'`. -/
structure Wrote (a ctrl : BitVec 64) (g : CT) (key : UInt64) (I : Nat) (d d' : DataMem) : Prop where
  kept : Kept d d'
  other : ∀ p, ¬InRange (a + BitVec.ofNat 64 16) 16 p → ¬InRange (bucketAt ctrl 16 I) 16 p →
    p ≠ ctrl + BitVec.ofNat 64 I → p ≠ ctrl + BitVec.ofNat 64 (mirrorPos g.mask I) → d'.get? p = d.get? p
  ctrlI : d'.get? (ctrl + BitVec.ofNat 64 I) = some (h2 (ProverX64V3Clmul.Hash.hash64 key))
  ctrlM : d'.get? (ctrl + BitVec.ofNat 64 (mirrorPos g.mask I)) = some (h2 (ProverX64V3Clmul.Hash.hash64 key))
  growth : WordAt d' (a + BitVec.ofNat 64 16) 8 (if g.ctrl I = ctrlEmpty then g.growth - 1 else g.growth)
  items : WordAt d' (a + BitVec.ofNat 64 24) 8 (g.items + 1)
  key : WordAt d' (bucketAt ctrl 16 I) 8 key.toNat
  mapped : Mapped d' (bucketAt ctrl 16 I) 16

end

public section

variable {a ctrl : BitVec 64} {key : UInt64} {mp : UInt64 → Option UInt32} {g : CT}
  {gm : UInt64 → Option (Vector UInt8 8)} {d d' : DataMem} {I : Nat}

/-- **The table after the slot's writes.** -/
theorem Wrote.tbl (w : Wrote a ctrl g key I d d') (h : Tbl a ctrl key mp g gm d) (hno : gm key = none)
    (hs : g.findInsertSlot (ProverX64V3Clmul.Hash.hash64 key) = some I) (hgr : 0 < g.growth)
    (hN : BlkN 16 ctrl g.mask) (hhn : NoWrap a 32)
    (hhb : ∀ p, InRange a 32 p → ¬InRange (blkOf 16 ctrl g.mask).1 (blkOf 16 ctrl g.mask).2 p) :
    Tbl a ctrl key mp (g.setSlot I key (last8 d' ctrl I) (h2 (ProverX64V3Clmul.Hash.hash64 key)))
      (fun k ↦ if k = key then some (last8 d' ctrl I) else gm k) d' := by
  obtain ⟨hI, hnf, -⟩ := h.rep.findInsertSlot_spec hs
  obtain ⟨hM1, hM2⟩ := mirror_le g I
  set M := mirrorPos g.mask I with hMd
  have hbi : ∀ {p}, InRange (bucketAt ctrl 16 I) 16 p → InRange (blkOf 16 ctrl g.mask).1 (blkOf 16 ctrl g.mask).2 p :=
    fun {p} hp ↦ by
      obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Hash.inRange_off hp
      exact hN.in_bk hI hi
  have hw : ∀ {o n v}, o + n ≤ 16 → WordAt d (a + BitVec.ofNat 64 o) n v → WordAt d' (a + BitVec.ofNat 64 o) n v :=
    fun {o n v} ho hw ↦ hw.of_agree fun i hi ↦ by
      rw [addr_add]
      have hp : InRange a 32 (a + BitVec.ofNat 64 (o + i)) := ProverX64V3Clmul.Hints.inRange_off0 (by omega)
      have hx := hhb _ hp
      unfold NoWrap at hhn
      refine w.other _ (fun h' ↦ ?_) (fun h' ↦ hx (hbi h')) (fun h' ↦ hx (h' ▸ hN.in_ctrl (by omega)))
        (fun h' ↦ hx (h' ▸ hN.in_ctrl (by omega)))
      have h16 : (a + BitVec.ofNat 64 16).toNat = a.toNat + 16 := toNat_add_ofNat _ _ (by omega)
      rw [inRange_iff (by omega), h16, toNat_add_ofNat _ _ (by omega)] at h'
      omega
  refine ⟨⟨?_, hw (o := 8) (by decide) h.tab.mask, w.growth, w.items, h.tab.align, fun j hj ↦ ?_, fun j hj hf ↦ ?_⟩,
    h.rep.insert hno (hash64_lt _) hs fun _ ↦ hgr, fun k hk ↦ ?_⟩
  · have := h.tab.ptr
    rw [← BitVec.add_zero a] at this ⊢
    exact hw (o := 0) (by decide) this
  · have hj' : j < g.mask + 16 := hj
    show _ = some (if j = I ∨ j = M then _ else g.ctrl j)
    by_cases hx : j = I ∨ j = M
    · rw [ite_eq_left hx]
      rcases hx with rfl | hx
      · exact w.ctrlI
      · rw [hx]; exact w.ctrlM
    · rw [ite_eq_right hx, not_or] at *
      rw [w.other _ (fun h' ↦ hhb _ (inRange_part (o := 16) hhn (by decide) h') (hN.in_ctrl (by omega)))
        (hN.ctrl_bk hI (by omega)) (hN.ctrl_ne (by omega) (by omega) hx.1) (hN.ctrl_ne (by omega) (by omega) hx.2)]
      exact h.tab.ctrlBytes j hj
  · have hj' : j ≤ g.mask := hj
    show BytesAt d' _ (enc16 (if j = I then key else g.key j) (if j = I then last8 d' ctrl I else g.val j))
    by_cases hx : j = I
    · subst hx
      rw [ite_eq_left rfl, ite_eq_left rfl]
      refine entry_iff.2 ⟨w.key, fun i hi ↦ ?_⟩
      rw [last8_get d' ctrl j hi]
      have h0 : (d'.get? (bucketAt ctrl 16 j + BitVec.ofNat 64 (8 + i))).isSome := by
        have := w.mapped (8 + i) (by omega)
        exact this
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h0
      rw [hb]; rfl
    · rw [ite_eq_right hx, ite_eq_right hx]
      have hf' : g.Full j := by
        have hf0 : ((g.setSlot I key (last8 d' ctrl I) (h2 (ProverX64V3Clmul.Hash.hash64 key))).ctrl j).toNat < 0x80 := hf
        rw [ProverX64V3Clmul.Execute.Links.setSlot_ctrl_other h.rep.shape hI hj' hx] at hf0
        exact hf0
      intro i hi
      have hi' : i < 16 := by rw [enc16_len] at hi; exact hi
      rw [w.other _ (fun h' ↦ hhb _ (inRange_part (o := 16) hhn (by decide) h') (hN.in_bk hj' hi'))
        (hN.bk_bk hj' hI hx hi') (hN.bk_ctrl hj' (by omega) hi') (hN.bk_ctrl hj' (by omega) hi')]
      exact h.tab.elems j hj' hf' i hi
  · rw [ite_eq_right hk]
    exact h.rel k hk

variable [Host] {k : Nat} {E : RunCfg}

/-- **The slot's writes run** (`75` to `92`). -/
theorem write_stage {F rbx rbp : BitVec 64} (hE : E.Ok) (hp : Placed code k) (h : Tbl a ctrl key mp g gm d) (hb : CBase F a d)
    (hN : BlkN 16 ctrl g.mask) (hblk : COff F a d (blkOf 16 ctrl g.mask).1 (blkOf 16 ctrl g.mask).2)
    (hpool : WordAt d (addrOf poolLabel + BitVec.ofNat 64 8) 8 18446744073709551615 ∧ (addrOf poolLabel).toNat % 16 = 0 ∧
      COff F a d (addrOf poolLabel) 16 ∧
      Apart (addrOf poolLabel) 16 (blkOf 16 ctrl g.mask).1 (blkOf 16 ctrl g.mask).2)
    (hU : Frd E F a) (hrp : ∀ d q, InRange (addrOf poolLabel) 16 q → E.Rd d q)
    (hacc : ∀ d', Kept d d' → SameOutside d d' (InRange (blkOf 16 ctrl g.mask).1 (blkOf 16 ctrl g.mask).2) →
      ∀ q, InRange (blkOf 16 ctrl g.mask).1 (blkOf 16 ctrl g.mask).2 q → E.Rd d' q ∧ E.Wr d' q)
    (hs : g.findInsertSlot (ProverX64V3Clmul.Hash.hash64 key) = some I) (hgr : 0 < g.growth) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 75))
    (hA : At (⟨F, a, ctrl, g, key, rbx, rbp⟩ : Cx (Vector UInt8 8)) d st.data)
    (hrsi : reg st.data .rsi = BitVec.ofNat 64 I) (hr8 : reg st.data .r8 = BitVec.ofNat 64 (g.ctrl I).toNat) :
    Eventually E.tr (fun st' ↦ st'.pc = Host.addrOf (k + 92) ∧ Wrote a ctrl g key I d st'.data.dmem ∧
      rspOf st'.data = F + 8#64 ∧ reg st'.data .rdi = a ∧ reg st'.data .rax = ctrl ∧ reg st'.data .rbx = rbx ∧
      reg st'.data .rbp = rbp ∧ st'.data.df = false ∧ reg st'.data .r11 = - BitVec.ofNat 64 I) st := by
  obtain ⟨hI, hnf, -⟩ := h.rep.findInsertSlot_spec hs
  have hsh := h.rep.shape
  have hlt := h.maskLt
  obtain ⟨hM1, hM2⟩ := mirror_le g I
  set M := mirrorPos g.mask I with hMd
  have hmem := hA.mem
  -- the block's parts
  have hsub : ∀ {b : BitVec 64} {o n : Nat}, b = (blkOf 16 ctrl g.mask).1 + BitVec.ofNat 64 o →
      o + n ≤ (blkOf 16 ctrl g.mask).2 → 0 < n → COff F a d b n := fun hb h1 h2 ↦ hb ▸ hblk.sub h1 h2
  have eC : ∀ j, ctrl + BitVec.ofNat 64 j = (blkOf 16 ctrl g.mask).1 + BitVec.ofNat 64 (16 * (g.mask + 1) + j) := fun j ↦ by
    show _ = ctrl - BitVec.ofNat 64 (16 * (g.mask + 1)) + _
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have eB : bucketAt ctrl 16 I = (blkOf 16 ctrl g.mask).1 + BitVec.ofNat 64 (16 * (g.mask - I)) := by
    show ctrl - BitVec.ofNat 64 (16 * (I + 1)) = ctrl - BitVec.ofNat 64 (16 * (g.mask + 1)) + _
    rw [show 16 * (g.mask + 1) = 16 * (I + 1) + 16 * (g.mask - I) by omega, BitVec.ofNat_add, ← BitVec.sub_sub,
      BitVec.sub_add_cancel]
  have hbl : (blkOf 16 ctrl g.mask).2 = 16 * (g.mask + 1) + g.mask + 1 + 16 := rfl
  have hbyte : ∀ {env : Env}, (env.regs .rcx).toNat = (h2 (ProverX64V3Clmul.Hash.hash64 key)).toNat →
      Sym.byteOf ((Sym.un .trunc .W8 (.reg .rcx)).eval env) 0 = h2 (ProverX64V3Clmul.Hash.hash64 key) := fun h ↦ h2_byte h
  -- the slot's byte
  have hoI : COff F a st.data.dmem (ctrl + BitVec.ofNat 64 I) 1 := by
    rw [hmem]; exact hsub (eC I) (by omega) (by decide)
  have hwf1 : (cenv F a st.data [(ctrl + BitVec.ofNat 64 I, 1)] []).WFRo := cenv_one (hmem ▸ hb) hoI
  have hmt1 : Match (cenv F a st.data [(ctrl + BitVec.ofNat 64 I, 1)] []) slotS st.data :=
    match_c (sizes := [1]) ⟨rfl, trivial⟩ (body_ok hA.rsp hA.rdi) trivial trivial
      ⟨by
        show (mkAdd64 (.reg .rax) (.reg .rsi)).eval _ = Env.base _ 2 + BitVec.ofInt 64 0
        rw [eval_mkAdd64, cenv_base (r := 0) rfl, ofInt0]
        show reg st.data .rax + reg st.data .rsi = _
        rw [show reg st.data .rax = ctrl from hA.rax, hrsi], trivial⟩
  refine walk_c hE hp walk_slot hU (.own fun i hi ↦ hacc _ (fun _ h ↦ hmem ▸ h) (fun _ _ ↦ by rw [hmem]) _ (by
      obtain rfl : i = 0 := by omega
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hN.in_ctrl (by omega))) hwf1 (by simp [slotE, AllOf, Stop.RetOk]) hpc hmt1 ⟨fun S hok st1 hm1 _ hpc1 ↦ ?_, trivial⟩
  have O := OkAt.of hm1 hok
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept_ro hwf1
  have hr1 : (cenv F a st.data [(ctrl + BitVec.ofNat 64 I, 1)] []).regions[2]? = some (ctrl + BitVec.ofNat 64 I, 1) := rfl
  have hg1 : ∀ p, p ≠ ctrl + BitVec.ofNat 64 I → st1.data.dmem.get? p = d.get? p := by
    intro p hpI
    rw [← hmem]
    refine hm1.get?_mem0_ro hwf1 fun ⟨w, hw, b, sz, hb', h1, h2⟩ ↦ ?_
    rw [O.mem, List.mem_singleton] at hw
    subst hw
    rw [hr1, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, -⟩ := hb'
    dsimp only at h1 h2
    exact hpI (BitVec.eq_of_toNat_eq (by omega))
  have hgI : st1.data.dmem.get? (ctrl + BitVec.ofNat 64 I) = some (h2 (ProverX64V3Clmul.Hash.hash64 key)) := by
    have := hm1.mem 2 _ 1 hr1 0 (by decide)
    rw [BitVec.add_zero] at this
    rw [this]
    unfold memByte
    rw [O.mem]
    exact congrArg some (hbyte hA.rcx)
  have ks : ∀ r ∈ keepR ++ [Reg64.rsi], reg st1.data r = reg st.data r := O.ks
  have hrsp1 : rspOf st1.data = F + 8#64 := by rw [O.rsp]; rfl
  have hrdi1 : reg st1.data .rdi = a := O.rdi rfl
  have hrax1 : reg st1.data .rax = ctrl := (ks _ (by simp [keepR])).trans hA.rax
  have hrsi1 : reg st1.data .rsi = BitVec.ofNat 64 I := (ks _ (by simp [keepR])).trans hrsi
  have hr91 : reg st1.data .r9 = BitVec.ofNat 64 (M - 16) := by
    rw [O.rv (.r9, .bin .and .W64 (.bin .add .W64 (.reg .rsi) (.lit 18446744073709551600)) (.reg .rdx)) (by simp)]
    show BinOp.apply .and .W64 (BinOp.apply .add .W64 (reg st.data .rsi) (BitVec.ofNat 64 18446744073709551600))
      (reg st.data .rdx) = _
    rw [add64, and64, hrsi, show reg st.data .rdx = BitVec.ofNat 64 g.mask from hA.rdx]
    exact mirror_eval hsh hlt I
  have hr81 : reg st1.data .r8 = if g.ctrl I = ctrlEmpty then 1#64 else 0#64 := by
    rw [O.rv (.r8, lowBit) (by simp)]
    refine eval_lowBit (env := cenv F a st.data [(ctrl + BitVec.ofNat 64 I, 1)] []) hr8 ?_
    rcases hsh.ctrlOk I hI with h | h | h
    · exact .inl h
    · exact .inr h
    · exact absurd h hnf
  have hdf1 : st1.data.df = false := hm1.df.trans hA.df
  clear hok O
  -- the mirror, the bucket, the pool
  have hk1' : Kept d st1.data.dmem := hmem ▸ hk1
  have hoM := (hsub (eC M) (n := 1) (by omega) (by decide)).kept hk1'
  have hoB := (hsub eB (n := 16) (by omega) (by decide)).kept hk1'
  obtain ⟨hpw, hpa, hpo, hpb⟩ := hpool
  have hbn : NoWrap (blkOf 16 ctrl g.mask).1 (blkOf 16 ctrl g.mask).2 := hblk.2.1
  have aPart : ∀ {b : BitVec 64} {o n : Nat}, b = (blkOf 16 ctrl g.mask).1 + BitVec.ofNat 64 o →
      o + n ≤ (blkOf 16 ctrl g.mask).2 → 0 < n → Apart (addrOf poolLabel) 16 b n := fun {b o n} hb h1 h2 ↦ by
    subst hb
    exact ProverX64V3Clmul.Execute.SegWalk.Callee.Over.apart_sub hpb hbn h1 h2
  let rs : List (BitVec 64 × Nat) :=
    [(ctrl + BitVec.ofNat 64 M, 1), (bucketAt ctrl 16 I, 16), (addrOf poolLabel, 16)]
  have aMB : Apart (ctrl + BitVec.ofNat 64 M) 1 (bucketAt ctrl 16 I) 16 := by
    rw [eC M, eB]
    exact ProverX64V3Clmul.Execute.SegWalk.Callee.Over.apart_offs hbn (by omega) (by omega) (by decide) (by decide)
      (.inr (by omega))
  have hwf2 : (cenv F a st1.data rs [4]).WFRo := by
    refine cenv_wf (hb.kept hk1') (fun e he ↦ ?_) ?_
    · simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact hoM
      · exact hoB
      · exact hpo.kept hk1'
    · simp only [rs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        List.Pairwise.nil, and_true, false_implies, implies_true]
      exact ⟨⟨aMB, ProverX64V3Clmul.Hints.apart_symm (aPart (eC M) (by omega) (by decide))⟩,
        ProverX64V3Clmul.Hints.apart_symm (aPart eB (by omega) (by decide))⟩
  have hso : slotOff.eval (cenv F a st1.data rs [4]) = - BitVec.ofNat 64 (16 * I) := by
    show UnOp.apply .neg .W64 (BinOp.apply .shl .W64 (reg st1.data .rsi) (BitVec.ofNat 64 4)) = _
    rw [shl4, mul_ofNat, hrsi1, toNat_lt64 (Nat.lt_of_le_of_lt hI hlt)]
    simp only [UnOp.apply, low_W64, ext_W64]
  have hmt2 : Match (cenv F a st1.data rs [4]) mirrorS st1.data :=
    match_c (sizes := [1, 16, 16]) ⟨rfl, rfl, rfl, trivial⟩ (body_ok hrsp1 hrdi1) ⟨rfl, trivial⟩
      (bounds_align (b := addrOf poolLabel) rfl hpa)
      ⟨by
        show (mkAdd64 (.reg .rax) (.reg .r9)).eval (cenv F a st1.data rs [4]) = ctrl + BitVec.ofNat 64 M + BitVec.ofInt 64 (-16)
        rw [eval_mkAdd64]
        show reg st1.data .rax + reg st1.data .r9 = _
        rw [hrax1, hr91, show BitVec.ofInt 64 (-16) = - BitVec.ofNat 64 16 from by decide,
          show BitVec.ofNat 64 M = BitVec.ofNat 64 (M - 16) + BitVec.ofNat 64 16 from by
            rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)]
        ring, by
        show (mkAdd64 (.reg .rax) slotOff).eval (cenv F a st1.data rs [4]) = bucketAt ctrl 16 I + BitVec.ofInt 64 16
        rw [eval_mkAdd64, hso]
        show reg st1.data .rax + _ = _
        rw [hrax1, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, ← bucket_end, BitVec.sub_eq_add_neg], trivial⟩
  have hac1 := hacc _ hk1' fun p hp' ↦ hg1 p fun h' ↦ hp' (h' ▸ hN.in_ctrl (by omega))
  have hrs2 : RAcc E st1.data.dmem [4] rs := by
    intro r b n hr i hi
    match r, hr with
    | 0, hr =>
      cases hr
      obtain rfl : i = 0 := by omega
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact (hac1 _ (hN.in_ctrl (by omega))).imp_right fun h _ ↦ h
    | 1, hr => cases hr; exact (hac1 _ (hN.in_bk hI hi)).imp_right fun h _ ↦ h
    | 2, hr => cases hr; exact ⟨hrp _ _ (ProverX64V3Clmul.Hash.inRange_add _ hi), fun h ↦ absurd (List.mem_singleton_self _) h⟩
  refine walk_c hE hp walk_mirror hU hrs2 hwf2 (by simp [mirrorE, AllOf, Stop.RetOk]) hpc1 hmt2
    ⟨fun S hok st2 hm2 _ hpc2 ↦ ?_, trivial⟩
  have O := OkAt.of hm2 hok
  have hr21 : (cenv F a st1.data rs [4]).regions[1]? = some (a, 32) := rfl
  have hr22 : (cenv F a st1.data rs [4]).regions[2]? = some (ctrl + BitVec.ofNat 64 M, 1) := rfl
  have hr23 : (cenv F a st1.data rs [4]).regions[3]? = some (bucketAt ctrl 16 I, 16) := rfl
  have hhn := hb.hdrNw
  have hg2 : ∀ p, ¬InRange (a + BitVec.ofNat 64 16) 16 p → ¬InRange (bucketAt ctrl 16 I) 16 p →
      p ≠ ctrl + BitVec.ofNat 64 M → st2.data.dmem.get? p = st1.data.dmem.get? p := by
    intro p n1 n2 n3
    refine hm2.get?_mem0_ro hwf2 fun ⟨w, hw, b, sz, hb', h1, h2⟩ ↦ ?_
    rw [O.mem] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · rw [hr23, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, -⟩ := hb'
      exact n2 (inRange_of_le (by dsimp only at h1; omega) (by dsimp only at h2; omega))
    iterate 2
      rw [hr21, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, -⟩ := hb'
      exact n1 (ProverX64V3Clmul.Execute.SegWalk.Callee.Over.inRange_add (by dsimp only at h1; omega)
        (by dsimp only at h2; omega))
    · rw [hr22, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, -⟩ := hb'
      dsimp only at h1 h2
      exact n3 (BitVec.eq_of_toNat_eq (by omega))
  have hInB : InRange (blkOf 16 ctrl g.mask).1 (blkOf 16 ctrl g.mask).2 (ctrl + BitVec.ofNat 64 I) := hN.in_ctrl (by omega)
  have offI : ∀ {b : BitVec 64} {n : Nat}, NoWrap b n → Apart b n (blkOf 16 ctrl g.mask).1 (blkOf 16 ctrl g.mask).2 →
      ∀ p, InRange b n p → p ≠ ctrl + BitVec.ofNat 64 I := fun h1 h2 p hp he ↦
    ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' h1 hbn h2 hp (he ▸ hInB)
  have hvM : st2.data.dmem.get? (ctrl + BitVec.ofNat 64 M) = some (h2 (ProverX64V3Clmul.Hash.hash64 key)) := by
    have := hm2.mem 2 _ 1 hr22 0 (by decide)
    rw [BitVec.add_zero] at this
    rw [this]
    unfold memByte
    rw [O.mem]
    refine congrArg some (hbyte ?_)
    show (reg st1.data .rcx).toNat = _
    rw [ks _ (by simp [keepR])]
    exact hA.rcx
  have hvI : st2.data.dmem.get? (ctrl + BitVec.ofNat 64 I) = some (h2 (ProverX64V3Clmul.Hash.hash64 key)) := by
    by_cases hIM : ctrl + BitVec.ofNat 64 I = ctrl + BitVec.ofNat 64 M
    · rw [hIM]; exact hvM
    · rw [hg2 _ (fun h' ↦ offI hhn hblk.2.2.2 _ (inRange_part (o := 16) hhn (by decide) h') rfl)
        (hN.ctrl_bk hI (by omega)) hIM]
      exact hgI
  -- the header's words as loaded
  have hld : ∀ {o v}, o + 8 ≤ 32 → WordAt d (a + BitVec.ofNat 64 o) 8 v →
      (Sym.load 1 o 8).eval (cenv F a st1.data rs [4]) = BitVec.ofNat 64 v := fun {o v} ho hw ↦
    load_eval (hw.of_agree fun i hi ↦ hg1 _ (offI hhn hblk.2.2.2 _ (by
      rw [addr_add]; exact ProverX64V3Clmul.Hints.inRange_off0 (by omega))))
  have hgl := hld (o := 16) (by decide) h.tab.growth
  have hit := hld (o := 24) (by decide) h.tab.items
  have hpwd : (Sym.load 4 8 8).eval (cenv F a st1.data rs [4]) = BitVec.ofNat 64 18446744073709551615 :=
    load_eval (hpw.of_agree fun i hi ↦ hg1 _ (offI hpo.2.1 hpb _ (by
      rw [addr_add]; exact ProverX64V3Clmul.Hints.inRange_off0 (by omega))))
  have hgrlt : g.growth < 2 ^ 64 := lt_of_lt_of_le (ProverX64V3Clmul.Pool.Fixups.wordAt_lt h.tab.growth) (by decide)
  have hcap : g.items + 1 < 2 ^ 64 := by
    have h1 := h.rep.growth
    have h2 := RawTable.capOf_lt g.mask
    omega
  refine .done _ ⟨hpc2, ⟨fun p hp' ↦ hm2.kept_ro hwf2 p (hk1' p hp'), fun p h1 h2 h3 h4 ↦
      (hg2 p h1 h2 h4).trans (hg1 p h3), hvI, hvM, ?_, ?_, ?_, fun i hi ↦ hm2.kept_ro hwf2 _ (hoB.1 i hi)⟩,
    by rw [O.rsp]; rfl, O.rdi rfl, (O.ks .rax (by simp [keepR])).trans hrax1,
    ((O.ks .rbx (by simp [keepR])).trans (ks .rbx (by simp [keepR]))).trans hA.rbx,
    ((O.ks .rbp (by simp [keepR])).trans (ks .rbp (by simp [keepR]))).trans hA.rbp, hm2.df.trans hdf1, ?_⟩
  · refine word_of_write hm2 hr21 (o := 16) (by decide) (v := .bin .sub .W64 (.load 1 16 8) (.reg .r8))
      (fun i hi ↦ ?_) ?_ ?_
    · rw [O.mem, findWrite_cons, ite_eq_right (by simp), findWrite_cons, ite_eq_right (by dsimp only; omega)]
      exact findWrite_head hi
    · show (BinOp.apply .sub .W64 _ (reg st1.data .r8)).toNat = _
      rw [hgl, hr81, sub64]
      split
      · rw [show BitVec.ofNat 64 g.growth - 1#64 = BitVec.ofNat 64 (g.growth - 1) from by
          obtain ⟨n, hn⟩ : ∃ n, g.growth = n + 1 := ⟨g.growth - 1, by omega⟩
          rw [hn, BitVec.ofNat_add, Nat.add_sub_cancel, BitVec.add_sub_cancel], toNat_lt64 (by omega)]
      · rw [BitVec.sub_zero, toNat_lt64 hgrlt]
    · show _ < 2 ^ 64
      split <;> omega
  · refine word_of_write hm2 hr21 (o := 24) (by decide) (v := .bin .sub .W64 (.load 1 24 8) (.load 4 8 8))
      (fun i hi ↦ ?_) ?_ hcap
    · rw [O.mem, findWrite_cons, ite_eq_right (by simp)]
      exact findWrite_head hi
    · show (BinOp.apply .sub .W64 _ _).toNat = _
      rw [hit, hpwd, sub64, show BitVec.ofNat 64 g.items - BitVec.ofNat 64 18446744073709551615 =
        BitVec.ofNat 64 (g.items + 1) from by rw [BitVec.ofNat_add, sub_eq_add_neg]; congr 1, toNat_lt64 hcap]
  · have := word_of_write hm2 hr23 (o := 0) (n := 8) (by decide) (v := .reg .r14) (x := key.toNat)
      (fun i hi ↦ by rw [O.mem]; exact findWrite_head hi) (by
        show (reg st1.data .r14).toNat = _
        rw [ks _ (by simp [keepR])]
        exact congrArg BitVec.toNat hA.r14) key.toNat_lt
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · rw [O.rv (.r11, .un .neg .W64 (.reg .rsi)) (by simp)]
    show UnOp.apply .neg .W64 (reg st1.data .rsi) = _
    rw [hrsi1]
    simp only [UnOp.apply, low_W64, ext_W64]

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert
