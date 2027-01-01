module

public import ProverX64V3Clmul.Execute.Links.Find

/-!
# `link` (x86-64): an empty `Vec` inserted

`insert_stage`: from the insert slot's search with room for an entry, the key `x` absent, the machine
finds the slot (`slot_spec`), writes its control byte (`put`) and its mirror, the entry `(x, vec![])`
and the header's `growth_left` and `items` (`mir`), and reaches the growth of `x`'s `Vec`: the table
holds `x` with no links (`LTab.insert`), its `Vec` of capacity zero.
-/

namespace ProverX64V3Clmul.Execute.Links

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Runtime.HashTable (foldHash32)
open ProverX64V3Clmul.Execute.SegRun (linkBucket)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange vec_agree poolBytes not_both_off)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' toNat_add_of_lt)
open ProverX64V3Clmul.Hints (inRange_off0)
open ProverX64V3Clmul.Pool.Fixups (load_eval and_mask_mod)

@[expose] public section

/-- **At a full bucket `i`'s `Vec`**: `bR` the bucket's end, `iR` the `Vec`'s length; R14 `self`
unless `iR` took it. -/
structure VecRegs (c : LCtx) (ctrl : BitVec 64) (g : LinkG) (i : Nat) (m : MachineData) : Prop where
  le : i ≤ g.mask
  full : g.Full i
  r14 : c.L.last = false → reg m .r14 = c.a
  bR : reg m c.L.bR = ctrl - BitVec.ofNat 64 (32 * i)
  iR : reg m c.L.iR = BitVec.ofNat 64 (g.val i).length

end

public section

/-! ## Writes -/

theorem inRange_add {b p : BitVec 64} {o n : Nat} (h1 : b.toNat + o ≤ p.toNat)
    (h2 : p.toNat < b.toNat + o + n) : InRange (b + BitVec.ofNat 64 o) n p := by
  unfold InRange
  rw [BitVec.toNat_sub, toNat_add_of_lt (by omega)]
  omega

/-- **A word written**: the newest write covering its `n` bytes. -/
theorem word_of_write [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}
    (hm : Match env S m) {r o n : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) (hle : o + n ≤ sz) {v : Sym}
    (hw : ∀ i < n, findWrite r (o + i) S.mem = some (v, i)) {x : Nat}
    (hx : (v.eval env).toNat = x) (hlt : x < 256 ^ n) :
    WordAt m.dmem (b + BitVec.ofNat 64 o) n x :=
  wordAt_of_digits hlt fun i hi ↦ by
    have := hm.bytesAt_write hb hle hw i (by simpa using hi)
    simp only [List.getElem_map, List.getElem_range] at this
    rw [this, ProverX64V3Clmul.Hints.byteOf_eq', hx]

theorem trunc32_toNat (v : BitVec 64) : (UnOp.apply .trunc .W32 v).toNat = v.toNat % 2 ^ 32 := by
  simp only [UnOp.apply, toNat_ext, toNat_low, Width.bits]

theorem byteOf_trunc8 (v : BitVec 64) :
    Sym.byteOf (UnOp.apply .trunc .W8 v) 0 = UInt8.ofNat (v.toNat % 256) := by
  simp only [Sym.byteOf, UnOp.apply, toNat_ext, toNat_low, Width.bits, Nat.mul_zero, Nat.pow_zero,
    Nat.div_one]

/-- Two parts of a range at separate offsets are apart. -/
theorem apart_offs {b : BitVec 64} {m o k o' k' : Nat} (hnw : NoWrap b m) (h1 : o + k ≤ m)
    (h2 : o' + k' ≤ m) (hk : 0 < k) (hk' : 0 < k') (hs : o + k ≤ o' ∨ o' + k' ≤ o) :
    Apart (b + BitVec.ofNat 64 o) k (b + BitVec.ofNat 64 o') k' := by
  unfold Apart NoWrap at *
  rw [toNat_add_of_lt (by omega), toNat_add_of_lt (by omega)]
  omega

/-- A part of a range apart from another. -/
theorem apart_sub {a b : BitVec 64} {n m o k : Nat} (h : Apart a n b m) (hnw : NoWrap b m)
    (hk : o + k ≤ m) (hk0 : 0 < k) : Apart a n (b + BitVec.ofNat 64 o) k := by
  unfold Apart NoWrap at *
  rw [toNat_add_of_lt (by omega)]
  omega

/-- A control byte as an offset in the table's block. -/
theorem ctrl_off (ctrl : BitVec 64) (mask j : Nat) : ctrl + BitVec.ofNat 64 j =
    (tblk ctrl mask).1 + BitVec.ofNat 64 (32 * (mask + 1) + j) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← ctrl_base]

/-- `set_ctrl`'s mirror: `((I - 16) & mask) + 16`. -/
theorem mirror_eval {K V : Type} {g : HashTable.RawTable K V} (hs : g.Shape)
    (hm : g.mask < 2 ^ 64) (I : Nat) :
    ((BitVec.ofNat 64 I + BitVec.ofNat 64 18446744073709551600) &&& BitVec.ofNat 64 g.mask) =
      BitVec.ofNat 64 (HashTable.RawTable.mirrorPos g.mask I - 16) := by
  obtain ⟨b, hb⟩ := hs.pow2
  have hb64 : b ≤ 64 := by
    by_contra h
    have : 2 ^ 65 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨q, hq⟩ : g.mask + 1 ∣ 2 ^ 64 := by rw [hb]; exact Nat.pow_dvd_pow 2 hb64
  have e : (I + 18446744073709551600) % (g.mask + 1) = (I + 16 * g.mask) % (g.mask + 1) := by
    have h1 : (I + 18446744073709551600 + (g.mask + 1) * 16) % (g.mask + 1) =
        (I + 18446744073709551600) % (g.mask + 1) := Nat.add_mul_mod_self_left _ _ _
    have h2 : (I + 16 * g.mask + (g.mask + 1) * q) % (g.mask + 1) =
        (I + 16 * g.mask) % (g.mask + 1) := Nat.add_mul_mod_self_left _ _ _
    rw [← h1, ← h2, ← hq]
    congr 1
    omega
  rw [← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm,
    and_mask_mod hm, hs.and_mask, e, HashTable.RawTable.mirrorPos, Nat.add_sub_cancel,
    BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.succ_pos _)) hm)).symm

theorem mirror_le {K V : Type} (g : HashTable.RawTable K V) (I : Nat) :
    16 ≤ HashTable.RawTable.mirrorPos g.mask I ∧
      HashTable.RawTable.mirrorPos g.mask I ≤ g.mask + 16 := by
  have := Nat.mod_lt (I + 16 * g.mask) (show 0 < g.mask + 1 by omega)
  unfold HashTable.RawTable.mirrorPos
  omega

theorem bounds_align {env : Env} [Kraken.Labels] {r : Nat} {b : BitVec 64} (hb : env.base r = b)
    (ha : b.toNat % 16 = 0) :
    AllOf (fun p : Sym × Nat => (p.1.eval env).toNat < p.2) [alignFact r 16] := by
  refine ⟨?_, trivial⟩
  show ((Sym.bin .and .W64 (.ptr r 0) (.lit 15)).eval env).toNat < 1
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hb]
  rw [ofInt0, BitVec.toNat_and, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The lookups' second word: `-1`. -/
theorem pool_word {d : DataMem} {q : BitVec 64} (h : BytesAt d q poolBytes) :
    WordAt d (q + BitVec.ofNat 64 8) 8 18446744073709551615 :=
  have key : ∀ i < 8, ∀ hi : 8 + i < SegWalk.poolBytes.length,
      SegWalk.poolBytes[8 + i] = UInt8.ofNat (18446744073709551615 / 256 ^ i) := by decide +kernel
  wordAt_of_digits (by decide) fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, h (8 + i) (by simp [SegWalk.poolBytes]; omega)]
    exact congrArg some (key i hi _)

variable [Host] {c : LCtx} {x y : UInt32} {r9 ctrl : BitVec 64} {g : LinkG}
  {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {k : Nat} {σ : RtState}
  {mp : UInt32 → Option (List Nat)} {lvh : Nat → VecHdr}

/-- A constant pool is a further region of the walks. -/
theorem off_pool {d : DataMem} (H : LH c σ d ctrl g mp lvh) (G : c.Geo) :
    Off c.F c.a c.L.sz d (addrOf c.L.pool) 16 := by
  obtain ⟨hnw, -, h1, h2⟩ := G.pool _ (.inl rfl)
  refine ⟨fun i hi ↦ (H.off _ (.inr (.inr (.inl (inRange_off0 hi))))).1, hnw, ?_, h2⟩
  have hF : c.stk.1.toNat + c.S = c.F.toNat := by
    have := G.S_le
    simp only [LCtx.stk]
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le this]; omega
  unfold Apart at h1 ⊢
  simp only [LCtx.stk] at h1 hF
  omega

/-- **The insert's writes**: memory `d'` is `d` but for the slot `I`'s control byte and its mirror,
the header's `growth_left` and `items`, and the slot's bucket. -/
structure Wrote (c : LCtx) (ctrl : BitVec 64) (g : LinkG) (x : UInt32) (I : Nat) (d d' : DataMem) :
    Prop where
  kept : Kept d d'
  other : ∀ p, ¬ InRange (c.hdr + 16#64) 16 p → ¬ InRange (linkBucket ctrl I) 32 p →
    p ≠ ctrl + BitVec.ofNat 64 I →
    p ≠ ctrl + BitVec.ofNat 64 (HashTable.RawTable.mirrorPos g.mask I) → d'.get? p = d.get? p
  ctrlI : d'.get? (ctrl + BitVec.ofNat 64 I) = some (HashTable.h2 (foldHash32 x))
  ctrlM : d'.get? (ctrl + BitVec.ofNat 64 (HashTable.RawTable.mirrorPos g.mask I)) =
    some (HashTable.h2 (foldHash32 x))
  growth : WordAt d' (c.hdr + 16#64) 8
    (if g.ctrl I = HashTable.ctrlEmpty then g.growth - 1 else g.growth)
  items : WordAt d' (c.hdr + 24#64) 8 (g.items + 1)
  key : WordAt d' (linkBucket ctrl I) 4 x.toNat
  vec : VecHdrAt d' (linkBucket ctrl I + 8#64) ⟨0, 4⟩ 0

/-- **The links held after the insert's writes.** -/
theorem Wrote.held {m m' : MachineData} (H : LH c σ m.dmem ctrl g mp lvh) (G : c.Geo) {I : Nat}
    (hw : Wrote c ctrl g x I m.dmem m'.dmem) (hx : mp x = none) (hroom : 0 < g.growth)
    (hs : g.findInsertSlot (foldHash32 x) = some I) :
    LStep c σ (lb ctrl g lvh) σ (lb ctrl (g.setSlot I x [] (HashTable.h2 (foldHash32 x)))
        fun j ↦ if j = I then ⟨0, 4⟩ else lvh j) m m' ∧
      LH c σ m'.dmem ctrl (g.setSlot I x [] (HashTable.h2 (foldHash32 x)))
        (fun k' ↦ if k' = x then some [] else mp k') fun j ↦ if j = I then ⟨0, 4⟩ else lvh j := by
  obtain ⟨hI, hnf, -⟩ := H.tab.rep.findInsertSlot_spec hs
  have hsh := H.tab.rep.shape
  have hm : g.mask ≠ 0 := fun h0 ↦ by have := (H.tab.rep.empty h0).2.1; omega
  have hT := LH.mem_tblk (ctrl := ctrl) (lvh := lvh) hm
  have hTn := (H.blk hT).2.1
  obtain ⟨hM1, hM2⟩ := mirror_le g I
  set M := HashTable.RawTable.mirrorPos g.mask I with hMd
  have hc2 : (HashTable.h2 (foldHash32 x)).toNat < 0x80 :=
    HashTable.RawTable.h2_lt (ProverAsm.Model.Segments.RawTable.foldHash_lt _)
  -- The writes lie in the header and the table's block.
  have hinT : ∀ {o n p}, o + n ≤ 32 * (g.mask + 1) + g.mask + 1 + 16 →
      InRange ((tblk ctrl g.mask).1 + BitVec.ofNat 64 o) n p →
      InRange (tblk ctrl g.mask).1 (tblk ctrl g.mask).2 p := fun ho hp ↦
    inRange_part hTn (by simp only [tblk]; omega) hp
  have hbI : linkBucket ctrl I = _ := bucket_base ctrl hI
  have one : ∀ {q p : BitVec 64}, p = q → InRange q 1 p := fun h ↦ by
    subst h; unfold InRange; rw [BitVec.sub_self]; decide
  have hout : ∀ p, ¬ InRange (c.hdr + 16#64) 16 p →
      ¬ InRange (tblk ctrl g.mask).1 (tblk ctrl g.mask).2 p → m'.dmem.get? p = m.dmem.get? p :=
    fun p h1 h2 ↦ hw.other p h1 (fun h ↦ h2 (hinT (by omega) (hbI ▸ h)))
      (fun h ↦ h2 (hinT (n := 1) (by omega) (ctrl_off ctrl g.mask I ▸ one h)))
      (fun h ↦ h2 (hinT (n := 1) (by omega) (ctrl_off ctrl g.mask M ▸ one h)))
  have hhn : NoWrap c.hdr 32 := by
    have h1 := G.selfNw; have h2 := G.hdrIn
    unfold NoWrap at h1 ⊢
    rw [LCtx.hdr, toNat_add_of_lt (by omega)]; omega
  have hhp : ∀ {p}, InRange (c.hdr + 16#64) 16 p → InRange c.hdr 32 p := fun h ↦
    inRange_part (o := 16) hhn (by decide) h
  have hhT : ∀ {p}, InRange c.hdr 32 p → ¬ InRange (tblk ctrl g.mask).1 (tblk ctrl g.mask).2 p :=
    fun h1 h2 ↦ (H.off _ (G.wr (.inr h1))).2.2 ⟨_, hT, h2⟩
  have hblocks : lb ctrl (g.setSlot I x [] (HashTable.h2 (foldHash32 x)))
      (fun j ↦ if j = I then ⟨0, 4⟩ else lvh j) = lb ctrl g lvh := by
    unfold lb
    rw [gBlocks_empty (g := g) (g' := g.setSlot I x [] (HashTable.h2 (foldHash32 x))) (lvh := lvh)
      (lvh' := fun j ↦ if j = I then ⟨0, 4⟩ else lvh j) (i := I) rfl hnf (by simp) fun j hj hne ↦
      ⟨setSlot_ctrl_other hsh hI hj hne _ _ _, by simp only [hne, ↓reduceIte]⟩]
    rfl
  have hstep : LStep c σ (lb ctrl g lvh) σ (lb ctrl g lvh) m m' := H.writes G hw.kept
    (fun p hp ↦ hout p (fun h ↦ hp (.inl (.inr (hhp h)))) fun h ↦ hp (.inr ⟨_, hT, h⟩)) fun _ ↦ .rfl
  -- The table.
  have hd : ∀ {o n o' n' p}, o + n ≤ 32 * (g.mask + 1) + g.mask + 1 + 16 →
      o' + n' ≤ 32 * (g.mask + 1) + g.mask + 1 + 16 → (o + n ≤ o' ∨ o' + n' ≤ o) →
      InRange ((tblk ctrl g.mask).1 + BitVec.ofNat 64 o) n p →
      ¬ InRange ((tblk ctrl g.mask).1 + BitVec.ofNat 64 o') n' p := fun h1 h2 h3 h4 ↦
    not_both_off hTn (by simp only [tblk]; omega) (by simp only [tblk]; omega) h3 h4
  have htab : LTab m'.dmem c.hdr ctrl (g.setSlot I x [] (HashTable.h2 (foldHash32 x)))
      (fun k' ↦ if k' = x then some [] else mp k') fun j ↦ if j = I then ⟨0, 4⟩ else lvh j := by
    refine H.tab.insert hx hs (fun _ ↦ hroom) (AgreeAt.of_inRange fun p hp ↦ hout p (fun h ↦ ?_)
      (hhT (inRange_mono hp (by decide)))) hw.growth hw.items (fun j hj ↦ ?_)
      ⟨hw.key, fun i hi ↦ hw.kept _ ((H.off_bucket G hm hI).1 i hi)⟩ hw.vec fun j hj hf ↦ ?_
    · exact not_both_off (o := 0) (k := 16) (o' := 16) (k' := 16) hhn (by decide) (by decide)
        (.inl (by decide)) (by simpa using hp) h
    · unfold HashTable.ctrlLen at hj
      show _ = some (if j = I ∨ j = M then _ else g.ctrl j)
      by_cases h : j = I ∨ j = M
      · rw [ite_eq_left h]
        rcases h with rfl | rfl
        · exact hw.ctrlI
        · exact hw.ctrlM
      · rw [ite_eq_right h, not_or] at *
        have hjr : InRange ((tblk ctrl g.mask).1 + BitVec.ofNat 64 (32 * (g.mask + 1) + j)) 1
            (ctrl + BitVec.ofNat 64 j) := ctrl_off ctrl g.mask j ▸ one rfl
        rw [hw.other _ (fun h' ↦ hhT (hhp h') (hinT (by omega) hjr))
          (fun h' ↦ hd (by omega) (by omega) (.inr (by omega)) hjr (hbI ▸ h'))
          (fun h' ↦ hd (n' := 1) (by omega) (by omega) (by omega) hjr (ctrl_off ctrl g.mask I ▸ one h'))
          (fun h' ↦ hd (n' := 1) (by omega) (by omega) (by omega) hjr (ctrl_off ctrl g.mask M ▸ one h'))]
        exact H.tab.tab.ctrlBytes j hj
    · have hjI : j ≠ I := fun e ↦ hnf (e ▸ hf)
      have hbj : linkBucket ctrl j = _ := bucket_base ctrl hj
      refine ⟨AgreeAt.of_inRange fun p hp ↦ ?_, vec_agree (fun b hb ↦ AgreeAt.of_inRange fun p hp ↦
        ?_) (H.tab.hdr j hj hf).2.2.2⟩
      · rw [hbj] at hp
        refine hw.other p (fun h' ↦ hhT (hhp h') (hinT (by omega) hp))
          (fun h' ↦ hd (by omega) (by omega) (by omega) hp (hbI ▸ h'))
          (fun h' ↦ hd (n' := 1) (by omega) (by omega) (.inl (by omega)) hp
            (ctrl_off ctrl g.mask I ▸ one h'))
          (fun h' ↦ hd (n' := 1) (by omega) (by omega) (.inl (by omega)) hp
            (ctrl_off ctrl g.mask M ▸ one h'))
      · have hbB : b ∈ gBlocks g lvh := mem_gBlocks.2 ⟨j, hj, hf, hb⟩
        have hbl : b ∈ lb ctrl g lvh := List.mem_append_right _ hbB
        refine hout p (fun h' ↦ (H.off p (G.wr (.inr (hhp h')))).2.2 ⟨b, hbl, hp⟩) fun h' ↦ ?_
        have hpw := H.disj
        rw [lb, List.pairwise_append, tableBlock_eq hm] at hpw
        exact not_inRange_of_apart' hTn (H.blk hbl).2.1
          (hpw.2.2 _ (List.mem_singleton_self _) b hbB) h' hp
  rw [hblocks]
  refine ⟨hstep, ?_⟩
  have := H.next (g' := g.setSlot I x [] (HashTable.h2 (foldHash32 x)))
    (lvh' := fun j ↦ if j = I then ⟨0, 4⟩ else lvh j) (ctrl' := ctrl) (σ' := σ) G
    (by rw [hblocks]; exact hstep) htab (by rw [hblocks]; exact H.disj) fun h0 ↦ absurd h0 hm
  exact this

/-- **The insert's writes run** (`put`, `mir`), from the slot found. -/
theorem write_stage (hp : Placed code k) (W : Walks code jt cuts c.L) (G : c.Geo)
    (st : MachineState) (H : LH c σ st.data.dmem ctrl g mp lvh) (B : Body c x y r9 st.data)
    (h14 : reg st.data .r14 = c.a) (hrax : reg st.data .rax = ctrl)
    (hrcx : reg st.data .rcx = BitVec.ofNat 64 g.mask)
    (htR : (reg st.data c.L.tR).toNat % 256 = (HashTable.h2 (foldHash32 x)).toNat)
    (hroom : 0 < g.growth) {I : Nat} (hs : g.findInsertSlot (foldHash32 x) = some I)
    (hrdx : reg st.data .rdx = BitVec.ofNat 64 I)
    (hrsi : reg st.data .rsi = BitVec.ofNat 64 (g.ctrl I).toNat)
    (hpc : st.pc = Host.addrOf (k + c.L.put)) :
    Eventually (step1 Host.exe) (fun st' ↦ Wrote c ctrl g x I st.data.dmem st'.data.dmem ∧
      Body c x y r9 st'.data ∧ (c.L.last = false → reg st'.data .r14 = c.a) ∧
      reg st'.data c.L.bR = ctrl - BitVec.ofNat 64 (32 * I) ∧ reg st'.data c.L.iR = 0#64 ∧
      st'.pc = Host.addrOf (k + c.L.grow)) st := by
  obtain ⟨hI, hnf, -⟩ := H.tab.rep.findInsertSlot_spec hs
  have hsh := H.tab.rep.shape
  have hm0 : g.mask ≠ 0 := fun h0 ↦ by have := (H.tab.rep.empty h0).2.1; omega
  have hT := LH.mem_tblk (ctrl := ctrl) (lvh := lvh) hm0
  have hTn := (H.blk hT).2.1
  have hoT := H.off_blk G hT
  obtain ⟨hM1, hM2⟩ := mirror_le g I
  set M := HashTable.RawTable.mirrorPos g.mask I with hMd
  have hb256 : (HashTable.h2 (foldHash32 x)).toNat < 256 := UInt8.toNat_lt _
  have hbyte : Sym.byteOf (UnOp.apply .trunc .W8 (reg st.data c.L.tR)) 0 =
      HashTable.h2 (foldHash32 x) := by
    rw [byteOf_trunc8, htR, UInt8.ofNat_toNat]
  -- The slot's byte.
  have hcI := ctrl_off ctrl g.mask I
  have hoI : Off c.F c.a c.L.sz st.data.dmem (ctrl + BitVec.ofNat 64 I) 1 := by
    rw [hcI]; exact hoT.sub (by simp only [tblk]; omega) (by decide)
  let env1 := lenv c.F c.a c.L.sz st.data [(ctrl + BitVec.ofNat 64 I, 1)] []
  have hwf1 : env1.WFRo := lenv_wf (H.base G) (by simpa using hoI) fun i hi _ j hj hne ↦ by
    simp at hi hj; omega
  have hb1 : env1.base 2 = ctrl + BitVec.ofNat 64 I := lenv_base (r := 0) rfl
  have hr1 : env1.regions[2]? = some (ctrl + BitVec.ofNat 64 I, 1) := rfl
  have hmt1 : Match env1 c.L.putS st.data := by
    refine match_body (rs := [(ctrl + BitVec.ofNat 64 I, 1)]) (noSelf := false) ⟨rfl, trivial⟩ B.rsp
      (fun _ ↦ h14) trivial ⟨?_, trivial⟩ trivial trivial
    dsimp only
    rw [eval_mkAdd64, ofInt0, hb1]
    change reg st.data .rax + reg st.data .rdx = _
    rw [hrax, hrdx]
  refine walk_exp hp W.put hwf1 (by simp [Lay.putE, AllOf, Stop.RetOk]) hpc hmt1
    ⟨fun S hS st1 hm1 _ hpc1 ↦ ?_, trivial⟩
  have O := OkAt.of hm1 hS
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept_ro hwf1
  have hg1 : ∀ p, p ≠ ctrl + BitVec.ofNat 64 I → st1.data.dmem.get? p = st.data.dmem.get? p := by
    intro p hpI
    refine hm1.get?_mem0_ro hwf1 fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ ?_
    rw [O.mem, List.mem_singleton] at hw
    subst hw
    rw [hr1, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    dsimp only at h1 h2
    exact hpI (BitVec.eq_of_toNat_eq (by omega))
  have hgI : st1.data.dmem.get? (ctrl + BitVec.ofNat 64 I) = some (HashTable.h2 (foldHash32 x)) := by
    have := hm1.mem 2 _ 1 hr1 0 (by decide)
    rw [BitVec.add_zero] at this
    rw [this]
    unfold memByte
    rw [O.mem]
    show some (Sym.byteOf (UnOp.apply .trunc .W8 (reg st.data c.L.tR)) 0) = _
    rw [hbyte]
  have h141 : reg st1.data .r14 = c.a := (O.r14 rfl).trans lenv_base1
  have hrsp1 : rspOf st1.data = c.F + 8#64 := by rw [O.rsp, lenv_base0]; rfl
  have hsk1 : ∀ r ∈ .rsi :: .rdx :: c.L.sk, reg st1.data r = reg st.data r := O.ks
  have hrdi1 : reg st1.data .rdi = BitVec.ofNat 64 (M - 16) := by
    rw [O.rv (.rdi, _) List.mem_cons_self]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    change (reg st.data .rdx + BitVec.ofNat 64 18446744073709551600) &&& reg st.data .rcx = _
    rw [hrdx, hrcx]
    exact mirror_eval hsh H.maskLt I
  -- The mirror, the bucket, the pool.
  have hcM := ctrl_off ctrl g.mask M
  have hbI : linkBucket ctrl I = _ := bucket_base ctrl hI
  have hoM : Off c.F c.a c.L.sz st1.data.dmem (ctrl + BitVec.ofNat 64 M) 1 := by
    rw [hcM]; exact (hoT.sub (by simp only [tblk]; omega) (by decide)).kept hk1
  have hoB : Off c.F c.a c.L.sz st1.data.dmem (linkBucket ctrl I) 32 :=
    (H.off_bucket G hm0 hI).kept hk1
  have hoP : Off c.F c.a c.L.sz st1.data.dmem (addrOf c.L.pool) 16 := (off_pool H G).kept hk1
  have hPT : Apart (addrOf c.L.pool) 16 (tblk ctrl g.mask).1 (tblk ctrl g.mask).2 :=
    H.apart_blk hT hoP.2.1 (by decide) fun q hq ↦ .inr (.inr (.inl hq))
  let rs2 : List (BitVec 64 × Nat) :=
    [(ctrl + BitVec.ofNat 64 M, 1), (linkBucket ctrl I, 32), (addrOf c.L.pool, 16)]
  let env2 := lenv c.F c.a c.L.sz st1.data rs2 [4]
  have aMB : Apart (ctrl + BitVec.ofNat 64 M) 1 (linkBucket ctrl I) 32 := by
    rw [hcM, hbI]
    exact apart_offs hTn (by simp only [tblk]; omega) (by simp only [tblk]; omega) (by decide)
      (by decide) (.inr (by omega))
  have aPM : Apart (addrOf c.L.pool) 16 (ctrl + BitVec.ofNat 64 M) 1 := by
    rw [hcM]; exact apart_sub hPT hTn (by simp only [tblk]; omega) (by decide)
  have aPB : Apart (addrOf c.L.pool) 16 (linkBucket ctrl I) 32 := by
    rw [hbI]; exact apart_sub hPT hTn (by simp only [tblk]; omega) (by decide)
  have hwf2 : env2.WFRo := by
    refine lenv_wf ((H.base G).kept hk1) (fun e he ↦ ?_) fun i hi hro j hj hne ↦ ?_
    · simp only [rs2, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact hoM
      · exact hoB
      · exact hoP
    · have hi3 : i < 3 := hi
      have hj3 : j < 3 := hj
      have hi2 : i ≠ 2 := fun e ↦ hro (by rw [e]; exact List.mem_singleton_self _)
      interval_cases i <;> interval_cases j
      · exact absurd rfl hne
      · exact aMB
      · exact apart_symm aPM
      · exact apart_symm aMB
      · exact absurd rfl hne
      · exact apart_symm aPB
      all_goals exact absurd rfl hi2
  have hb22 : env2.base 2 = ctrl + BitVec.ofNat 64 M := lenv_base (r := 0) rfl
  have hb23 : env2.base 3 = linkBucket ctrl I := lenv_base (r := 1) rfl
  have hb24 : env2.base 4 = addrOf c.L.pool := lenv_base (r := 2) rfl
  have hrax1 : reg st1.data .rax = ctrl := (hsk1 _ (by simp [Lay.sk])).trans hrax
  have hrdx1 : reg st1.data .rdx = BitVec.ofNat 64 I := (hsk1 _ (by simp)).trans hrdx
  have hoff5 : Lay.off5.eval env2 = BitVec.ofNat 64 (32 * I) := by
    show BinOp.apply .shl .W64 (reg st1.data .rdx) (BitVec.ofNat 64 5) = _
    rw [hrdx1, eval_shl5]
  have hmt2 : Match env2 c.L.mirS st1.data := by
    refine match_body (rs := rs2) (noSelf := false) ⟨rfl, rfl, rfl, trivial⟩ hrsp1 (fun _ ↦ h141)
      trivial ⟨?_, ?_, ?_, trivial⟩ (bounds_align hb24 (G.pool _ (.inl rfl)).2.1) ⟨hb24, trivial⟩
    · dsimp only
      rw [eval_mkAdd64, hb22]
      change reg st1.data .rax + reg st1.data .rdi = _
      rw [hrax1, hrdi1, show BitVec.ofInt 64 (-16) = - BitVec.ofNat 64 16 from by decide,
        show BitVec.ofNat 64 M = BitVec.ofNat 64 (M - 16) + BitVec.ofNat 64 16 from by
          rw [← BitVec.ofNat_add, Nat.sub_add_cancel hM1]]
      ring
    · dsimp only
      rw [eval_mkBin, hoff5, hb23, ← bucket_alias]
      change BinOp.apply .sub .W64 (reg st1.data .rax) _ = _
      rw [hrax1]
      simp only [BinOp.apply, low_W64, ext_W64]
    · dsimp only
      rw [eval_mkAdd64, eval_mkUn, hoff5, hb23, ← bucket_alias]
      change reg st1.data .rax + UnOp.apply .neg .W64 _ = _
      rw [hrax1]
      simp only [UnOp.apply, low_W64, ext_W64]
      ring
  refine walk_exp hp W.mir hwf2 (by simp [Lay.mirE, AllOf, Stop.RetOk]) hpc1 hmt2
    ⟨fun S hS st2 hm2 _ hpc2 ↦ ?_, trivial⟩
  have O2 := OkAt.of hm2 hS
  have hsz := G.hdrIn
  have hr21 : env2.regions[1]? = some (c.a, c.L.sz) := rfl
  have hr22 : env2.regions[2]? = some (ctrl + BitVec.ofNat 64 M, 1) := rfl
  have hr23 : env2.regions[3]? = some (linkBucket ctrl I, 32) := rfl
  have eh : ∀ o, c.hdr + BitVec.ofNat 64 o = c.a + BitVec.ofNat 64 (c.L.o + o) := fun o ↦ by
    rw [LCtx.hdr, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hg2 : ∀ p, ¬ InRange (c.hdr + 16#64) 16 p → ¬ InRange (linkBucket ctrl I) 32 p →
      p ≠ ctrl + BitVec.ofNat 64 M → st2.data.dmem.get? p = st1.data.dmem.get? p := by
    intro p n1 n2 n3
    have n1' : ¬ InRange (c.a + BitVec.ofNat 64 (c.L.o + 16)) 16 p := by rw [← eh]; exact n1
    refine hm2.get?_mem0_ro hwf2 fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ ?_
    rw [O2.mem] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    have hB : ∀ o n, o + n ≤ 32 → (linkBucket ctrl I).toNat + o ≤ p.toNat →
        p.toNat < (linkBucket ctrl I).toNat + o + n → False := fun o n h h1 h2 ↦
      n2 (by
        have := inRange_add (b := linkBucket ctrl I) (p := p) (o := 0) (n := 32) (by omega) (by omega)
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this)
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hr21, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact n1' (inRange_add (by dsimp only at h1; omega) (by dsimp only at h2; omega))
    · rw [hr21, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact n1' (inRange_add (by dsimp only at h1; omega) (by dsimp only at h2; omega))
    · rw [hr23, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact hB _ _ (Nat.le_of_ble_eq_true rfl) h1 h2
    · rw [hr23, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact hB _ _ (Nat.le_of_ble_eq_true rfl) h1 h2
    · rw [hr23, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact hB _ _ (Nat.le_of_ble_eq_true rfl) h1 h2
    · rw [hr23, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact hB _ _ (Nat.le_of_ble_eq_true rfl) h1 h2
    · rw [hr22, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      dsimp only at h1 h2
      exact n3 (BitVec.eq_of_toNat_eq (by omega))
  have hsc1 : ∀ r ∈ c.L.sk, reg st1.data r = reg st.data r := fun r hr ↦ hsk1 r (by simp [hr])
  have hkR1 : reg st1.data c.L.kR = reg st.data c.L.kR := hsc1 _ (by simp [Lay.sk])
  have hyR1 : reg st1.data c.L.yR = reg st.data c.L.yR := hsc1 _ (by simp [Lay.sk])
  have htR1 : reg st1.data c.L.tR = reg st.data c.L.tR := hsc1 _ (by simp [Lay.sk])
  -- The control bytes.
  have hvM : st2.data.dmem.get? (ctrl + BitVec.ofNat 64 M) = some (HashTable.h2 (foldHash32 x)) := by
    have := hm2.mem 2 _ 1 hr22 0 (by decide)
    rw [BitVec.add_zero] at this
    rw [this]
    unfold memByte
    rw [O2.mem]
    show some (Sym.byteOf (UnOp.apply .trunc .W8 (reg st1.data c.L.tR)) 0) = _
    rw [htR1, hbyte]
  have hInr : InRange ((tblk ctrl g.mask).1 + BitVec.ofNat 64 (32 * (g.mask + 1) + I)) 1
      (ctrl + BitVec.ofNat 64 I) := by
    rw [← hcI]; unfold InRange; rw [BitVec.sub_self]; decide
  have hInT : InRange (tblk ctrl g.mask).1 (tblk ctrl g.mask).2 (ctrl + BitVec.ofNat 64 I) :=
    inRange_part hTn (by simp only [tblk]; omega) hInr
  have hhn : NoWrap c.hdr 32 := by
    have h1 := G.selfNw
    unfold NoWrap at h1 ⊢
    rw [LCtx.hdr, toNat_add_of_lt (by omega)]; omega
  have hhp : ∀ {p}, InRange (c.hdr + 16#64) 16 p → InRange c.hdr 32 p := fun h ↦
    inRange_part (o := 16) hhn (by decide) h
  have hnh : ∀ {p}, InRange c.hdr 32 p → p ≠ ctrl + BitVec.ofNat 64 I := fun h e ↦
    (H.off _ (G.wr (.inr h))).2.2 ⟨_, hT, e ▸ hInT⟩
  have hvI : st2.data.dmem.get? (ctrl + BitVec.ofNat 64 I) = some (HashTable.h2 (foldHash32 x)) := by
    by_cases hIM : ctrl + BitVec.ofNat 64 I = ctrl + BitVec.ofNat 64 M
    · rw [hIM]; exact hvM
    · rw [hg2 _ (fun h ↦ hnh (hhp h) rfl) (fun h ↦ ?_) hIM]; exact hgI
      rw [hbI] at h
      exact not_both_off hTn (by simp only [tblk]; omega) (by simp only [tblk]; omega)
        (.inr (by omega)) hInr h
  -- The header's words before.
  have hw1 : ∀ o v, o + 8 ≤ 32 → WordAt st.data.dmem (c.hdr + BitVec.ofNat 64 o) 8 v →
      (Sym.load 1 (c.L.o + o) 8).eval env2 = BitVec.ofNat 64 v := fun o v ho hw ↦ by
    refine load_eval ?_
    rw [show env2.base 1 = c.a from lenv_base1, ← eh]
    exact hw.of_agree fun i hi ↦ hg1 _ (hnh (inRange_part hhn (by omega) (inRange_off0 hi)))
  have hgl := hw1 16 _ (by decide) H.tab.tab.growth
  have hit := hw1 24 _ (by decide) H.tab.tab.items
  have hpw : (Sym.load 4 8 8).eval env2 = BitVec.ofNat 64 18446744073709551615 := by
    refine load_eval ?_
    rw [hb24]
    refine (pool_word H.pool).of_agree fun i hi ↦ hg1 _ fun e ↦ ?_
    have hP : InRange (addrOf c.L.pool) 16 (addrOf c.L.pool + BitVec.ofNat 64 8 + BitVec.ofNat 64 i) :=
      inRange_part hoP.2.1 (o := 8) (k := 8) (by decide) (inRange_off0 hi)
    exact not_inRange_of_apart' hoP.2.1 hTn hPT hP (e ▸ hInT)
  have hlow : lowBit.eval env2 = if g.ctrl I = HashTable.ctrlEmpty then 1#64 else 0#64 := by
    refine eval_lowBit (env := env2) ((hsk1 _ (by simp)).trans hrsi) ?_
    rcases hsh.ctrlOk I hI with h | h | h
    · exact .inl h
    · exact .inr h
    · exact absurd h hnf
  have hgr := H.growthLt
  have hcap : g.items + 1 < 2 ^ 64 := by
    have h1 := H.tab.rep.growth
    have h2 := HashTable.RawTable.capOf_lt g.mask
    have h3 := H.maskLt
    omega
  refine .done _ ⟨⟨fun p hp' ↦ hm2.kept_ro hwf2 p (hk1 p hp'), fun p h1 h2 h3 h4 ↦
      (hg2 p h1 h2 h4).trans (hg1 p h3), hvI, hvM, ?_, ?_, ?_, ?_, ?_, ?_, Nat.zero_le _⟩,
    ⟨by rw [O2.rsp, lenv_base0]; rfl, ?_, ?_, fun h9 ↦ ?_, hm2.df.trans (hm1.df.trans B.df)⟩,
    fun hl ↦ (O2.r14 (by rw [hl]; rfl)).trans lenv_base1, ?_, O2.rv (c.L.iR, .lit 0) (by simp), hpc2⟩
  · -- `growth_left`
    rw [show c.hdr + 16#64 = _ from eh 16]
    refine word_of_write hm2 hr21 (by omega) (v := .bin .sub .W64 (.load 1 (c.L.o + 16) 8) lowBit)
      (fun i hi ↦ ?_) ?_ ?_
    · rw [O2.mem, findWrite_cons, ite_eq_right (by dsimp only; omega)]
      exact findWrite_head hi
    · show (BinOp.apply .sub .W64 _ _).toNat = _
      rw [hgl, hlow]
      simp only [BinOp.apply, low_W64, ext_W64]
      split
      · rw [show BitVec.ofNat 64 g.growth - 1#64 = BitVec.ofNat 64 (g.growth - 1) from by
          obtain ⟨n, hn⟩ : ∃ n, g.growth = n + 1 := ⟨g.growth - 1, by omega⟩
          rw [hn, BitVec.ofNat_add, Nat.add_sub_cancel, BitVec.add_sub_cancel],
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      · rw [BitVec.sub_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hgr]
    · show _ < 2 ^ 64
      split <;> omega
  · -- `items`
    rw [show c.hdr + 24#64 = _ from eh 24]
    refine word_of_write hm2 hr21 (by omega)
      (v := .bin .sub .W64 (.load 1 (c.L.o + 24) 8) (.load 4 8 8)) (fun i hi ↦ ?_) ?_ hcap
    · rw [O2.mem]; exact findWrite_head hi
    · show (BinOp.apply .sub .W64 _ _).toNat = _
      rw [hit, hpw]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show BitVec.ofNat 64 g.items - BitVec.ofNat 64 18446744073709551615 =
        BitVec.ofNat 64 (g.items + 1) from by
          rw [BitVec.ofNat_add, sub_eq_add_neg]; congr 1,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap]
  · -- The key.
    have := word_of_write hm2 hr23 (o := 0) (n := 4) (by decide) (v := .un .trunc .W32 (.reg c.L.kR))
      (x := x.toNat) (fun i hi ↦ by
        rw [O2.mem]
        rw [findWrite_cons, ite_eq_right (by simp), findWrite_cons, ite_eq_right (by simp),
          findWrite_cons,
          ite_eq_right (by dsimp only; omega), findWrite_cons, ite_eq_right (by dsimp only; omega),
          findWrite_cons, ite_eq_right (by dsimp only; omega)]
        exact findWrite_head hi) (by
        show (UnOp.apply .trunc .W32 (reg st1.data c.L.kR)).toNat = _
        rw [trunc32_toNat, hkR1]; exact B.kR) x.toNat_lt
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · -- The `Vec`'s capacity.
    refine word_of_write hm2 hr23 (o := 8) (n := 8) (by decide) (v := .lit 0) (fun i hi ↦ ?_) rfl
      (by decide)
    rw [O2.mem]
    rw [findWrite_cons, ite_eq_right (by simp), findWrite_cons, ite_eq_right (by simp),
          findWrite_cons,
      ite_eq_right (by dsimp only; omega), findWrite_cons, ite_eq_right (by dsimp only; omega)]
    exact findWrite_head hi
  · -- Its pointer.
    rw [show linkBucket ctrl I + 8#64 + 8#64 = linkBucket ctrl I + BitVec.ofNat 64 16 from by
      rw [BitVec.add_assoc]; rfl]
    refine word_of_write hm2 hr23 (o := 16) (n := 8) (by decide) (v := .lit 4) (fun i hi ↦ ?_) rfl
      (by decide)
    rw [O2.mem]
    rw [findWrite_cons, ite_eq_right (by simp), findWrite_cons, ite_eq_right (by simp),
          findWrite_cons,
      ite_eq_right (by dsimp only; omega)]
    exact findWrite_head hi
  · -- Its length.
    rw [show linkBucket ctrl I + 8#64 + 16#64 = linkBucket ctrl I + BitVec.ofNat 64 24 from by
      rw [BitVec.add_assoc]; rfl]
    refine word_of_write hm2 hr23 (o := 24) (n := 8) (by decide) (v := .lit 0) (fun i hi ↦ ?_) rfl
      (by decide)
    rw [O2.mem]
    rw [findWrite_cons, ite_eq_right (by simp), findWrite_cons, ite_eq_right (by simp)]
    exact findWrite_head hi
  · rw [O2.ks _ (by simp [Lay.yk])]
    show (reg st1.data c.L.kR).toNat % _ = _
    rw [hkR1]; exact B.kR
  · rw [O2.ks _ (by simp [Lay.yk])]
    show (reg st1.data c.L.yR).toNat % _ = _
    rw [hyR1]; exact B.yR
  · rw [O2.ks _ (r9_yk h9)]
    exact (hsc1 _ (r9_sk h9)).trans (B.r9 h9)
  · rw [O2.rv (c.L.bR, .bin .sub .W64 (.reg .rax) Lay.off5) List.mem_cons_self]
    show BinOp.apply .sub .W64 (reg st1.data .rax) (Lay.off5.eval env2) = _
    rw [hoff5, hrax1]
    simp only [BinOp.apply, low_W64, ext_W64]

/-- **An empty `Vec` inserted for `x`.** -/
theorem insert_stage (hp : Placed code k) (W : Walks code jt cuts c.L) (G : c.Geo)
    (st : MachineState) (H : LH c σ st.data.dmem ctrl g mp lvh) (B : Body c x y r9 st.data)
    (T : TabRegs c ctrl g x st.data) (hx : mp x = none) (hroom : 0 < g.growth)
    (hpc : st.pc = Host.addrOf (k + c.L.slot)) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ (g' : LinkG) (lvh' : Nat → VecHdr) (i : Nat),
      LStep c σ (lb ctrl g lvh) σ (lb ctrl g' lvh') st.data st'.data ∧
      LH c σ st'.data.dmem ctrl g' (fun k' ↦ if k' = x then some [] else mp k') lvh' ∧
      Body c x y r9 st'.data ∧ VecRegs c ctrl g' i st'.data ∧ g'.key i = x ∧
      (lvh' i).cap.toNat = (g'.val i).length ∧ g'.val i = [] ∧
      st'.pc = Host.addrOf (k + c.L.grow)) st := by
  have hlt : foldHash32 x < 2 ^ 64 := ProverAsm.Model.Segments.RawTable.foldHash_lt _
  obtain ⟨I, hI⟩ := H.tab.rep.findInsertSlot_isSome (foldHash32 x)
  obtain ⟨hIm, hnf, -⟩ := H.tab.rep.findInsertSlot_spec hI
  refine (slot_spec hp W st (H.slotAt G B.rsp T.r14 T.rax T.rcx) hpc hlt T.hR hI).bind
    fun st1 ⟨hpc1, hs1, hrdx, hrsi⟩ ↦ ?_
  have hd := hs1.mem
  have B1 : Body c x y r9 st1.data := B.of_same hs1 (by simp [Lay.sk]) (by simp [Lay.sk]) r9_sk
  refine (write_stage hp W G st1 (hd ▸ H) B1 (hs1.r14.trans T.r14)
    ((hs1.ks _ (by simp [Lay.sk])).trans T.rax) ((hs1.ks _ (by simp [Lay.sk])).trans T.rcx)
    (by rw [hs1.ks _ (by simp [Lay.sk])]; exact T.tR) hroom hI hrdx hrsi hpc1).mono
    fun st2 ⟨hw, B2, h14, hbR, hiR, hpc2⟩ ↦ ?_
  rw [hd] at hw
  obtain ⟨hstep, H2⟩ := hw.held (m := st.data) H G hx hroom hI
  have ev : (g.setSlot I x [] (HashTable.h2 (foldHash32 x))).val I = [] := ite_eq_left rfl
  refine ⟨_, _, I, hstep, H2, B2, ⟨hIm, (setSlot_full H.tab.rep.shape hIm hIm _ _
    (HashTable.RawTable.h2_lt hlt)).2 (.inl rfl), h14, hbR, ?_⟩, ite_eq_left rfl, ?_, ev, hpc2⟩
  · rw [ev]; exact hiR
  · rw [ev, ite_eq_left rfl]; rfl

end

end ProverX64V3Clmul.Execute.Links
