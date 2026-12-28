module

public import ProverX64V3Clmul.Execute.Links.Call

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

end

end ProverX64V3Clmul.Execute.Links
