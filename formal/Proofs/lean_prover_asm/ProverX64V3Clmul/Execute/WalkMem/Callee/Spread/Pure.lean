module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.EraseKit
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.PopEmpty
public import ProverX64V3Clmul.Execute.SegWalk.Glue
public import ProverAsm.Runtime.X64.Reserve
public import Bridge.ProverAsm.Statement.RawVec

/-!
# `spread` (x86-64): facts that `Mem::spread`'s and `Segment::spread`'s proofs share

Words, blocks, the links' table with a bucket erased, a leaf's words: none of them about a caller's context.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)
open ProverX64V3Clmul.Execute.SegWalk (inRange_of_lt)

public section

variable {d d' : DataMem}

/-- A `Vec`'s block, of capacity `0`: none. -/
theorem VecHdr.block_of_eq {h : VecHdr} {n : Nat} (hc : h.cap = 0) : h.block n = [] := by
  unfold VecHdr.block
  split
  · rfl
  · exact absurd hc ‹_›

/-- A `Vec`'s block, of capacity not `0`. -/
theorem VecHdr.block_of_ne {h : VecHdr} {n : Nat} (hc : h.cap ≠ 0) :
    h.block n = [(h.ptr, n * h.cap.toNat)] := by
  unfold VecHdr.block
  split
  · exact absurd ‹_› hc
  · rfl

/-- No write of `ws` to region `r` covers byte `i`. -/
theorem findWrite_none {r i : Nat} :
    ∀ {ws : List Write}, (∀ w ∈ ws, w.r = r → w.off + w.n ≤ i ∨ i < w.off) → findWrite r i ws = none
  | [], _ => rfl
  | w :: ws, h => by
    rw [findWrite_cons, ite_neg fun ⟨hr, h1, h2⟩ ↦ by
      rcases h w List.mem_cons_self hr with h3 | h3 <;> omega]
    exact findWrite_none fun w' hw' ↦ h w' (List.mem_cons_of_mem _ hw')

/-- A word of a `Vec<u32>`'s block. -/
theorem vec_word {th : VecHdr} {n i : Nat} (hi : i < n) (hn : n ≤ th.cap.toNat)
    (hag : ∀ q, InRegions (th.block 4) q → d'.get? q = d.get? q) {v : Nat}
    (hw : WordAt d (th.ptr + BitVec.ofNat 64 (4 * i)) 4 v) :
    WordAt d' (th.ptr + BitVec.ofNat 64 (4 * i)) 4 v :=
  WordAt.of_agree hw fun j hj ↦ hag _ ⟨(th.ptr, 4 * th.cap.toNat), by
    rw [VecHdr.block_of_ne fun h0 ↦ by rw [h0] at hn; simp at hn; omega]
    exact List.mem_singleton_self _, by rw [addr_add]; exact inRange_of_lt _ (by omega)⟩

/-- **The links' `Vec`s' blocks** after the erase at `I`, with bucket `I`'s. -/
theorem linkBlocks_perm {g : HashTable.RawTable UInt32 (Vector UInt8 28)}
    {mp : UInt32 → Option (Vector UInt8 28)} {t : LinkT} {I : Nat} (E : EraseFacts t I g mp)
    (lvh : Nat → VecHdr) :
    (linkBlocks t lvh).Perm (linkBlocks (eraseT t I) lvh ++ (lvh I).block 4) := by
  have hIm : I ≤ t.mask := E.mask ▸ E.hI
  have hfI : (t.ctrl I).toNat < 0x80 := by
    have := E.full
    unfold HashTable.RawTable.Full at this
    rwa [E.ctrl] at this
  have hd : ((List.range (t.mask + 1)).filter fun i ↦
      decide (((eraseT t I).ctrl i).toNat < 0x80)).Nodup := List.nodup_range.filter _
  have hp : ((List.range (t.mask + 1)).filter fun i ↦ decide ((t.ctrl i).toNat < 0x80)).Perm
      (((List.range (t.mask + 1)).filter fun i ↦ decide (((eraseT t I).ctrl i).toNat < 0x80)) ++
        [I]) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _)
      (hd.append (List.nodup_singleton I) fun a ha hb ↦ ?_)).mpr fun i ↦ ?_
    · rw [List.mem_singleton] at hb
      subst hb
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at ha
      exact (E.full' (by omega) ha.2).1 rfl
    · simp only [List.mem_append, List.mem_filter, List.mem_range, decide_eq_true_eq,
        List.mem_singleton]
      constructor
      · rintro ⟨hi, hfi⟩
        by_cases hiI : i = I
        · exact .inr hiI
        · exact .inl ⟨hi, by rw [E.ctrl_other (by omega) hiI]; exact hfi⟩
      · rintro (⟨hi, hfi⟩ | rfl)
        · exact ⟨hi, (E.full' (by omega) hfi).2⟩
        · exact ⟨by omega, hfI⟩
  have := hp.flatMap_right (fun i ↦ (lvh i).block 4)
  simpa [linkBlocks, List.flatMap_append] using this

/-- **A cell `find` misses has no links.** -/
theorem links_nil_of_find {d : DataMem} {a ctrl : BitVec 64} {t : LinkT} {links : Nat → List Nat}
    (hl : SegRun.LinksAt d a ctrl t links) {p : Nat} (hf : t.find p = none) : links p = [] := by
  obtain ⟨mp, hr, hget⟩ := hl.rep
  rw [← hget p]
  rcases hmp : mp p with _ | v
  · rfl
  · obtain ⟨i, hi, -⟩ := ProverAsm.Model.Segments.RawTable.find_of_mem hr hmp
    rw [hf] at hi
    cases hi

/-- The popped cell's address: `RAX + 4 RBP - 4`, RBP the stack's length `L + 1`. -/
theorem popA_arith (L : Nat) (hL : 4 * (L + 1) < 2 ^ 64) :
    BitVec.ofNat 64 (L + 1) * BitVec.ofNat 64 4 + BitVec.ofNat 64 (2 ^ 64 - 4) =
      BitVec.ofNat 64 (4 * L) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show L + 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 4 < 2 ^ 64 by decide), Nat.mod_eq_of_lt (show (L + 1) * 4 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 2 ^ 64 - 4 < 2 ^ 64 by decide),
    show (L + 1) * 4 + (2 ^ 64 - 4) = 4 * L + 2 ^ 64 by omega, Nat.add_mod_right]

/-- The stack's top, last. -/
theorem reverse_cons_last (p : Nat) (todo : List Nat) :
    (p :: todo).reverse[todo.length]'(by simp) = p := by
  simp

/-- The stack below its top. -/
theorem reverse_cons_lt (p : Nat) (todo : List Nat) {i : Nat} (hi : i < todo.length) :
    (p :: todo).reverse[i]'(by simp; omega) = todo.reverse[i]'(by simpa using hi) := by
  simp only [List.reverse_cons]
  exact List.getElem_append_left (by simpa using hi)

theorem ofNat_ne_zero {n : Nat} (h1 : 0 < n) (h2 : n < 2 ^ 64) : BitVec.ofNat 64 n ≠ 0#64 := by
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2] at this
  simp at this
  omega

/-- A block appears once among live blocks that are pairwise apart. -/
theorem not_mem_erase_self {l : List Region} (hl : l.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2)
    {a : Region} (ha : 0 < a.2) : a ∉ l.erase a := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.pairwise_cons] at hl
    by_cases hx : x = a
    · subst hx
      rw [List.erase_cons_head]
      exact fun h ↦ by
        have := hl.1 _ h
        unfold Apart at this
        omega
    · rw [List.erase_cons_tail (by simpa using hx)]
      intro h
      rcases List.mem_cons.mp h with h | h
      · exact hx h.symm
      · exact ih hl.2 h

theorem trunc32_toNat (x : BitVec 64) : (UnOp.apply .trunc .W32 x).toNat = x.toNat % 2 ^ 32 := by
  simp [UnOp.apply, ext, low, Width.bits]
  exact lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)

/-- **A part of a range** apart from another. -/
theorem apart_sub {a b : BitVec 64} {n m o k : Nat} (h : Apart a n b m) (hnw : NoWrap b m)
    (hk : o + k ≤ m) (hk0 : 0 < k) : Apart a n (b + BitVec.ofNat 64 o) k := by
  unfold Apart NoWrap at *
  rw [toNat_add_of_lt (by omega)]
  omega

/-- `4 n` (`shlq $2`). -/
theorem eval_shl2 (n : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 2) = BitVec.ofNat 64 (4 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp [BinOp.apply, low, ext, Width.bits, shiftCount, shiftMask, Nat.shiftLeft_eq]
  omega

/-- **Two parts of a range** at separate offsets are apart. -/
theorem apart_offs {b : BitVec 64} {m o k o' k' : Nat} (hnw : NoWrap b m) (h1 : o + k ≤ m)
    (h2 : o' + k' ≤ m) (hk : 0 < k) (hk' : 0 < k') (hs : o + k ≤ o' ∨ o' + k' ≤ o) :
    Apart (b + BitVec.ofNat 64 o) k (b + BitVec.ofNat 64 o') k' := by
  unfold Apart NoWrap at *
  rw [toNat_add_of_lt (by omega), toNat_add_of_lt (by omega)]
  omega

theorem self_inRange (a : BitVec 64) : InRange a 1 a := by
  unfold InRange; simp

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

/-- A `Vec`'s block, when it has one, is not empty. -/
theorem block4_pos {hv : VecHdr} {b : Region} (hb : b ∈ hv.block 4) : 0 < b.2 := by
  unfold VecHdr.block at hb
  split at hb
  · exact absurd hb List.not_mem_nil
  · rename_i hc
    rw [List.mem_singleton] at hb
    subst hb
    have : hv.cap.toNat ≠ 0 := fun h0 ↦ hc (BitVec.eq_of_toNat_eq h0)
    show 0 < 4 * hv.cap.toNat
    omega

theorem block4_pairwise {hv : VecHdr} {R : Region → Region → Prop} : (hv.block 4).Pairwise R := by
  unfold VecHdr.block
  split <;> simp

/-- **Erasing a block from a list of apart blocks** removes it, the block not empty. -/
theorem mem_erase_apart {l : List (BitVec 64 × Nat)} {a b : BitVec 64 × Nat}
    (hl : l.Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2) (ha : 0 < a.2) :
    b ∈ l.erase a ↔ b ∈ l ∧ b ≠ a := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.pairwise_cons] at hl
    by_cases hx : x = a
    · subst hx
      rw [List.erase_cons_head]
      constructor
      · intro hb
        refine ⟨List.mem_cons_of_mem _ hb, fun hbx ↦ ?_⟩
        subst hbx
        have := hl.1 b hb
        unfold Apart at this
        omega
      · rintro ⟨hb, hne⟩
        rcases List.mem_cons.1 hb with h | h
        · exact absurd h hne
        · exact h
    · have e : (x :: t).erase a = x :: t.erase a := by simp [hx]
      rw [e, List.mem_cons, List.mem_cons, ih hl.2]
      constructor
      · rintro (rfl | ⟨hb, hne⟩)
        · exact ⟨.inl rfl, hx⟩
        · exact ⟨.inr hb, hne⟩
      · rintro ⟨rfl | hb, hne⟩
        · exact .inl rfl
        · exact .inr ⟨hb, hne⟩

/-- Erasing a `Vec`'s block (none or one, not empty) from a list of apart blocks. -/
theorem mem_foldl_erase_block {l : List (BitVec 64 × Nat)} {h : VecHdr} {size : Nat} (hs : 0 < size)
    (hl : l.Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2) {b : BitVec 64 × Nat} :
    b ∈ (h.block size).foldl List.erase l ↔ b ∈ l ∧ b ∉ h.block size := by
  unfold VecHdr.block
  split_ifs with h0
  · simp
  · have hpos : 0 < size * h.cap.toNat := Nat.mul_pos hs (by
      have : h.cap.toNat ≠ 0 := fun e ↦ h0 (BitVec.eq_of_toNat_eq (by simpa using e))
      omega)
    simp only [List.foldl_cons, List.foldl_nil, List.mem_singleton]
    exact mem_erase_apart hl hpos

/-! ## A leaf's words -/

variable [Kraken.Labels] {env : Env} {S : SState} {st : MachineData}

/-- **A word no write covers** keeps the value it had in `env.mem0`. -/
theorem word_kept (hm : Match env S st) {r : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) {o n v : Nat} (hon : o + n ≤ sz)
    (hw : ∀ w ∈ S.mem, w.r = r → w.off + w.n ≤ o ∨ o + n ≤ w.off)
    (hv : WordAt env.mem0 (b + BitVec.ofNat 64 o) n v) : WordAt st.dmem (b + BitVec.ofNat 64 o) n v :=
  WordAt.of_agree hv fun i hi ↦ by
    rw [addr_add, hm.mem r b sz hb (o + i) (by omega), memByte,
      findWrite_none fun w hw' hr ↦ (hw w hw' hr).imp (by omega) (by omega)]

/-- **A word a leaf writes whole**: the value's low bytes. -/
theorem word_written (hm : Match env S st) {r : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) {o : Nat} (hle : o + 8 ≤ sz) {v : Sym}
    (hw : ∀ i < 8, findWrite r (o + i) S.mem = some (v, i)) :
    WordAt st.dmem (b + BitVec.ofNat 64 o) 8 (v.eval env).toNat :=
  ProverAsm.Runtime.X64.Reserve.wordAt_of_bytes fun i hi ↦ by
    have := hm.bytesAt_write hb hle hw i (by simpa using hi)
    simpa using this

/-- A word of 8 bytes loaded. -/
theorem eval_load8 {r o : Nat} {v : BitVec 64}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) 8 v.toNat) : (Sym.load r o 8).eval env = v := by
  show env.load r o 8 = v
  rw [ProverAsm.Runtime.X64.Reserve.load_wordAt h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A GOT slot's function**, the slot region `r`'s first word. -/
theorem got_pc {r : Nat} {l : Label} (hb : env.base r = gotAddr l)
    (hw : WordAt env.mem0 (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat) :
    Int64.ofBitVec ((Sym.load r 0 8).eval env) = Kraken.label! l := by
  rw [eval_load8 (o := 0) (by
    rw [hb, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hw),
    Int64.ofBitVec_toBitVec]

theorem eval_eq_lit (x : Sym) (n : Nat) :
    (SBool.cmp .eq .W64 x (.lit n)).eval env = (x.eval env == BitVec.ofNat 64 n) := by
  simp [SBool.eval, Sym.eval, CmpOp.apply]

/-- **A `u32` a leaf writes whole.** -/
theorem word_written4 (hm : Match env S st) {r : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) {o : Nat} (hle : o + 4 ≤ sz) {v : Sym}
    (hw : ∀ i < 4, findWrite r (o + i) S.mem = some (v, i)) (hv : (v.eval env).toNat < 2 ^ 32) :
    WordAt st.dmem (b + BitVec.ofNat 64 o) 4 (v.eval env).toNat :=
  wordAt_of_digits (by simpa using hv) fun i hi ↦ by
    have := hm.bytesAt_write hb hle hw i (by simpa using hi)
    simp only [List.getElem_map, List.getElem_range] at this
    rw [this]
    unfold Sym.byteOf
    rw [Nat.pow_mul]

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
