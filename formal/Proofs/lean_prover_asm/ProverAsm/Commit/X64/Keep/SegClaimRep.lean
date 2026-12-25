module

public import ProverAsm.Commit.X64.Keep.SegFill
public import ProverAsm.Runtime.MerkleInst.Segments

/-!
# The representation after the claim

The model's claim step (`cstep_claim`) allocates the flags at `a` unless their `Once` is complete and sets the
block's flag (`claimMem`). The machine's run to right after the `xchgb` does the same with the flags at the
address `a'` that `calloc` returned. Memory that holds, on the job's bytes, the claim at `a'` of memory that
represents the model represents the model after its claim step (`claim_rep`):

- `initFlags_same2`: the flags' allocation at two addresses of `Arena` respects the renaming;
- `claimMem_agree`: the claim at a fixed address of two memories that agree on the header agrees on every byte
  where the two agree, and on the flags it allocates;
- `claimMem_hdr`: the header after the claim, its `Once` complete, its flags `G0` at the old pointer or `a'`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle
  ProverAsm.Contract.Commit.Merkle

@[expose] public section

section
variable {cx : Ctx} {p base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {Arena Free : BitVec 64 → Prop}
  {a a' : BitVec 64}

/-- **The flags' allocation at two addresses of `Arena` respects the renaming**, in memories whose `Once` is not
complete. The flags it allocates are in `Arena`, so `ptrKept` holds vacuously. -/
theorem initFlags_same2 (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    (hfa' : NoWrap a' cx.G0 ∧ ∀ i < cx.G0, Arena (a' + BitVec.ofNat 64 i)) {d d' : DataMem}
    (h : MerkleSame p Arena Free d d') :
    MerkleSame p Arena Free (initFlags cx p (fun _ ↦ a) d) (initFlags cx p (fun _ ↦ a') d') := by
  have hA : ∀ q, (q - a).toNat < cx.G0 → Arena q := fun q hq ↦ by rw [eq_add_of_inRange hq]; exact hfa.2 _ hq
  have hA' : ∀ q, (q - a').toNat < cx.G0 → Arena q := fun q hq ↦ by rw [eq_add_of_inRange hq]; exact hfa'.2 _ hq
  have hAH : ∀ q, Arena q → ¬ Hdr p q := fun q hq ⟨i, hi, e⟩ ↦ (hL.hdr i hi).2.1 (e ▸ hq)
  have hlen := initFlags_len (cx := cx) (p := p) (fa := fun _ ↦ a) d
  have hlen' := initFlags_len (cx := cx) (p := p) (fa := fun _ ↦ a') d'
  have hptr := initFlags_ptr (cx := cx) (p := p) (fa := fun _ ↦ a) d
  have hptr' := initFlags_ptr (cx := cx) (p := p) (fa := fun _ ↦ a') d'
  have hG := G0_le cx
  refine ⟨fun q h1 h2 h3 ↦ ?_, fun i hi hp ↦ ?_, fun i hi ↦ ?_, fun _ i hi ↦ ?_, fun _ ↦ ?_, fun _ hn ↦ ?_⟩
  · rw [initFlags_get, initFlags_get]
    split
    · rfl
    · split
      · rfl
      · split
        · rename_i hP; exact absurd hP h3
        · rw [ite_eq_right fun hq ↦ h1 (hA q hq), ite_eq_right fun hq ↦ h1 (hA' q hq)]
          exact h.outside q h1 h2 h3
  · rw [initFlags_get, initFlags_get]
    split
    · rfl
    · split
      · rfl
      · split
        · rename_i hP; exact absurd ((ptrWord_hdr p hi).mp hP) hp
        · have hn : ¬ (p + BitVec.ofNat 64 i - a).toNat < cx.G0 := fun hq ↦ hAH _ (hA _ hq) ⟨i, hi, rfl⟩
          have hn' : ¬ (p + BitVec.ofNat 64 i - a').toNat < cx.G0 := fun hq ↦ hAH _ (hA' _ hq) ⟨i, hi, rfl⟩
          rw [ite_eq_right hn, ite_eq_right hn']
          exact h.header i hi hp
  · rw [initFlags_ptr_mapped d hi, initFlags_ptr_mapped d' hi]
  · rw [hlen] at hi
    have hnh := hAH _ (hfa.2 i hi)
    have hnh' := hAH _ (hfa'.2 i hi)
    rw [hptr, hptr', initFlags_get, initFlags_get]
    simp only [show ¬ (a + BitVec.ofNat 64 i - (p + BitVec.ofNat 64 mbOnce)).toNat < 4 from
        fun h' ↦ hnh (hdr_of_sub (by decide) h'),
      show ¬ (a + BitVec.ofNat 64 i - (p + BitVec.ofNat 64 mbFlagsLen)).toNat < 8 from
        fun h' ↦ hnh (hdr_of_sub (by decide) h'),
      show ¬ (a + BitVec.ofNat 64 i - (p + BitVec.ofNat 64 mbFlagsPtr)).toNat < 8 from
        fun h' ↦ hnh (hdr_of_sub (by decide) h'),
      show ¬ (a' + BitVec.ofNat 64 i - (p + BitVec.ofNat 64 mbOnce)).toNat < 4 from
        fun h' ↦ hnh' (hdr_of_sub (by decide) h'),
      show ¬ (a' + BitVec.ofNat 64 i - (p + BitVec.ofNat 64 mbFlagsLen)).toNat < 8 from
        fun h' ↦ hnh' (hdr_of_sub (by decide) h'),
      show ¬ (a' + BitVec.ofNat 64 i - (p + BitVec.ofNat 64 mbFlagsPtr)).toNat < 8 from
        fun h' ↦ hnh' (hdr_of_sub (by decide) h'), ↓reduceIte,
      show (a + BitVec.ofNat 64 i - a).toNat < cx.G0 by rw [off_sub _ (by omega)]; exact hi,
      show (a' + BitVec.ofNat 64 i - a').toNat < cx.G0 by rw [off_sub _ (by omega)]; exact hi]
  · unfold FlagsIn
    rw [hptr, hptr', hlen, hlen']
    exact ⟨fun _ ↦ hfa', fun _ ↦ hfa⟩
  · -- the flags just allocated are in `Arena`: `ptrKept` holds vacuously
    refine absurd ?_ hn
    unfold FlagsIn
    rw [hptr, hlen]
    exact hfa

/-- Once the `Once` is complete, `preClaim` is the memory itself. -/
theorem preClaim_done {d : DataMem} (h : OnceDone p d) : preClaim cx p (fun _ ↦ a') d = d := by
  unfold preClaim; exact ite_eq_left h

/-- Before, `preClaim` allocates the flags. -/
theorem preClaim_new {d : DataMem} (h : ¬ OnceDone p d) :
    preClaim cx p (fun _ ↦ a') d = initFlags cx p (fun _ ↦ a') d := by
  unfold preClaim; exact ite_eq_right h

/-- **The claim at a fixed address of two memories that agree on the header agrees** on every byte where the two
agree, and on the flags it allocates. -/
theorem claimMem_agree {M d : DataMem}
    (hh : ∀ i < mbBytes, M.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) (t : Nat) {q : BitVec 64}
    (hq : M.get? q = d.get? q ∨ (¬ OnceDone p M ∧ (q - a').toNat < cx.G0)) :
    (claimMem cx p (fun _ ↦ a') M t).get? q = (claimMem cx p (fun _ ↦ a') d t).get? q := by
  obtain ⟨ho, hp, -, -, -⟩ := hdr_words (cx := cx) (Arena := fun _ ↦ True) (p := p) (d := d) (d' := M) hh
  by_cases e : OnceDone p M
  · rw [claimMem_eq, claimMem_eq, preClaim_done e, preClaim_done (ho.mp e), setFlag_get, setFlag_get, hp]
    split
    · rfl
    · exact hq.resolve_right fun h' ↦ h'.1 e
  · have e' : ¬ OnceDone p d := fun h' ↦ e (ho.mpr h')
    rw [claimMem_eq, claimMem_eq, preClaim_new e, preClaim_new e', setFlag_get, setFlag_get, initFlags_ptr,
      initFlags_ptr]
    split
    · rfl
    · rw [initFlags_get, initFlags_get]
      split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · rename_i hn; exact hq.resolve_right fun h' ↦ hn h'.2

/-- **The claim keeps the bytes it does not write**: off the header and the flags' block. -/
theorem claimMem_unw {d : DataMem} {t : Nat} (ht : t < cx.G0) {q : BitVec 64} (hh : ¬ Hdr p q)
    (hb : ¬ InRange (flagsPtr p (preClaim cx p (fun _ ↦ a') d)) cx.G0 q) :
    (claimMem cx p (fun _ ↦ a') d t).get? q = d.get? q := by
  rw [claimMem_eq, setFlag_get,
    ite_eq_right fun h' ↦ hb (by rw [eq_of_sub_lt_one h']; exact Runtime.inRange_add ht)]
  by_cases e : OnceDone p d
  · rw [preClaim_done e]
  · rw [preClaim_new e] at hb ⊢
    rw [initFlags_ptr] at hb
    rw [initFlags_get, ite_eq_right fun h' ↦ hh (hdr_of_sub (by decide) h'),
      ite_eq_right fun h' ↦ hh (hdr_of_sub (by decide) h'), ite_eq_right fun h' ↦ hh (hdr_of_sub (by decide) h'),
      ite_eq_right (show ¬ (q - a').toNat < cx.G0 from hb)]

end

/-! ## The representation after the claim -/

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {first0 wt : Nat}
  {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {a a' : BitVec 64}

/-- **Memory that holds the claim at `a'` represents the model after its claim step**: from memory `M` that
represents `s` (`sinkRep`), the claim holding task `t` not, which the model does not skip, memory `M'` that keeps
`M`'s mapped memory and holds, on the job's bytes, the claim of `M` with the flags (if allocated) at `a'`, `G0`
bytes of `Arena`, represents the model's state after the claim step; the job's heap is the flags' block once
allocated (`hH`, `hHf`), the header the job's (`hJ`). -/
theorem claim_rep (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (hw0 : 0 < wt) (hw : wt ∣ first0)
    {c : Claim} (hc : c.stop ≤ wt) {t : Nat} (ht : t ∈ Ctx.claimBlocks first0 c) (hJ : ∀ q, Hdr p q → J q)
    (hH : ∀ d, OnceDone p d → (flagsPtr p d, flagsLen p d) ∈ H d)
    (hHf : ∀ d b, b ∈ H d → b = (flagsPtr p d, flagsLen p d)) {M M' : DataMem}
    {s : DataMem × (Claim → MLoc)} (h : sinkRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H M s)
    (hx : s.2 c t = none) (hns : ¬ Skip cx p Arena s.1 t)
    (hfa' : NoWrap a' cx.G0 ∧ ∀ i < cx.G0, Arena (a' + BitVec.ofNat 64 i)) (hk : Kept M M')
    (hM' : ∀ q, JobByte J H M' q → M'.get? q = (claimMem cx p (fun _ ↦ a') M t).get? q) :
    sinkRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H M'
      (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) s) := by
  obtain ⟨hQ, d, hd, hkd, ha⟩ := h
  have hQ' := mq_step hL hfa hw0 hw hc ht hQ
  have htG : t < cx.G0 := Nat.lt_of_not_le fun h' ↦ hns (.inl h')
  have hG := G0_le cx
  have e1 : (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) s).1 =
      claimMem cx p (fun _ ↦ a) s.1 t := by
    show (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (s.1, s.2 c)).1 = _
    rw [cstep_claim (s := (s.1, s.2 c)) hx hns]
  -- the header: `M`'s and `d`'s
  have hh : ∀ i < mbBytes, M.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) :=
    fun i hi ↦ ha _ (.inl (hJ _ ⟨i, hi, rfl⟩))
  obtain ⟨hoMd, hpMd, hlMd, hiMd, -⟩ := hdr_words (cx := cx) (Arena := Arena) (p := p) (d := d) (d' := M) hh
  -- the flags, once allocated, `G0` bytes of `Arena` in `s.1`, `d` and `M`
  have hgs : OnceDone p s.1 → FlagsIn p Arena s.1 ∧ flagsLen p s.1 = cx.G0 := fun ho ↦
    Classical.byContradiction fun hn ↦ hns (.inr ⟨ho, .inr hn⟩)
  have hgd : OnceDone p d → FlagsIn p Arena d ∧ flagsLen p d = cx.G0 := fun ho ↦ by
    have := hgs (hd.once_iff.mp ho)
    exact ⟨(hd.flagsIn ho).mpr this.1, by rw [hd.len_eq]; exact this.2⟩
  have hgM : OnceDone p M → FlagsIn p Arena M ∧ flagsLen p M = cx.G0 := fun ho ↦ by
    have := hgd (hoMd.mp ho)
    exact ⟨hiMd.mpr this.1, by rw [hlMd]; exact this.2⟩
  -- the claim's header: `M'`'s is `preClaim`'s of `M`
  have hP : OnceDone p (preClaim cx p (fun _ ↦ a') M) ∧ flagsLen p (preClaim cx p (fun _ ↦ a') M) = cx.G0 ∧
      ∀ i < cx.G0, Arena (flagsPtr p (preClaim cx p (fun _ ↦ a') M) + BitVec.ofNat 64 i) := by
    by_cases e : OnceDone p M
    · rw [preClaim_done e]; exact ⟨e, (hgM e).2, fun i hi ↦ (hgM e).1.2 i (by rw [(hgM e).2]; exact hi)⟩
    · rw [preClaim_new e, initFlags_ptr]; exact ⟨initFlags_once M, initFlags_len M, hfa'.2⟩
  have hhM' : ∀ i < mbBytes, M'.get? (p + BitVec.ofNat 64 i) =
      (preClaim cx p (fun _ ↦ a') M).get? (p + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [hM' _ (.inl (hJ _ ⟨i, hi, rfl⟩)), claimMem_eq]
    exact setFlag_hdr hL (hP.2.2 t htG) hi
  obtain ⟨hoM', hpM', hlM', -, -⟩ := hdr_words (cx := cx) (Arena := Arena) (p := p) hhM'
  -- `preClaim`'s pointer of `M` and of `d`
  have hpp : flagsPtr p (preClaim cx p (fun _ ↦ a') d) = flagsPtr p (preClaim cx p (fun _ ↦ a') M) := by
    by_cases e : OnceDone p M
    · rw [preClaim_done e, preClaim_done (hoMd.mp e), hpMd]
    · rw [preClaim_new e, preClaim_new fun h' ↦ e (hoMd.mpr h'), initFlags_ptr, initFlags_ptr]
  -- a byte of `M'`'s flags' block: `M` and `d` agree there, or the claim allocates it
  have hblk : ∀ q, InRange (flagsPtr p (preClaim cx p (fun _ ↦ a') M)) cx.G0 q →
      M.get? q = d.get? q ∨ (¬ OnceDone p M ∧ (q - a').toNat < cx.G0) := fun q hq ↦ by
    by_cases e : OnceDone p M
    · rw [preClaim_done e] at hq
      refine .inl (ha q (.inr ⟨_, hH M e, ?_⟩))
      rw [(hgM e).2]; exact hq
    · rw [preClaim_new e, initFlags_ptr] at hq
      exact .inr ⟨e, hq⟩
  -- the job's bytes of `M'`: the header or the flags' block of `preClaim`
  have hjob : ∀ q, JobByte J H M' q → M.get? q = d.get? q ∨ (¬ OnceDone p M ∧ (q - a').toNat < cx.G0) :=
    fun q hq ↦ by
      rcases hq with hq | ⟨b, hb, hq⟩
      · exact .inl (ha q (.inl hq))
      · rw [hHf M' b hb, hpM', hlM', hP.2.1] at hq
        exact hblk q hq
  have hjobM' : ∀ q, InRange (flagsPtr p (preClaim cx p (fun _ ↦ a') M)) cx.G0 q → JobByte J H M' q :=
    fun q hq ↦ .inr ⟨_, hH M' (hoM'.mpr hP.1), by rw [hpM', hlM', hP.2.1]; exact hq⟩
  refine ⟨hQ', claimMem cx p (fun _ ↦ a') d t, ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · -- the renaming
    rw [e1]
    by_cases e : OnceDone p d
    · rw [claimMem_eq, claimMem_eq, preClaim_done e, preClaim_done (hd.once_iff.mp e)]
      exact (setFlag_same hL hd e (hgd e) htG).1
    · have e' : ¬ OnceDone p s.1 := fun h' ↦ e (hd.once_iff.mpr h')
      rw [claimMem_eq, claimMem_eq, preClaim_new e, show preClaim cx p (fun _ ↦ a) s.1 = initFlags cx p (fun _ ↦ a) s.1
        from preClaim_new e']
      refine (setFlag_same hL (initFlags_same2 hL hfa' hfa hd) (initFlags_once d) ⟨?_, initFlags_len d⟩ htG).1
      unfold FlagsIn
      rw [initFlags_ptr, initFlags_len]
      exact hfa'
  · -- mapped memory kept
    by_cases hh' : Hdr p q
    · have hj : JobByte J H M' q := .inl (hJ q hh')
      rw [hM' q hj, claimMem_agree hh t (hjob q hj)]; exact hq
    · by_cases hb : InRange (flagsPtr p (preClaim cx p (fun _ ↦ a') d)) cx.G0 q
      · rw [hpp] at hb
        have hj := hjobM' q hb
        rw [hM' q hj, claimMem_agree hh t (hjob q hj)]; exact hq
      · rw [claimMem_unw htG hh' hb] at hq
        exact hk q (hkd q hq)
  · -- the job's bytes
    rw [hM' q hq]
    exact claimMem_agree hh t (hjob q hq)

end

end

#guard_axioms initFlags_same2
#guard_axioms claimMem_agree
#guard_axioms claimMem_unw
#guard_axioms claim_rep

end ProverAsm.Commit.X64.Keep
