module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.RowsJob
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.Draw
public import ProverX64V3Clmul.Mle.MleEval.Pre

/-!
# The invariant of the rows' dispatch, in `open`'s frame (x86-64)

- `RowsFile`: what the two dispatches need of the linked file besides the entry's facts;
- `RdAt`: where a byte is that a claim reads: in the frame, in a block of the run, or a byte that `open` only reads;
- `rows_inv`: the job's invariant (`RsInv`) from the words of its view in the frame;
- `f192s_of`: elements as the claims' contract states them.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Statement.Bus (EsAt)
open ProverAsm.FieldE
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- **What the two dispatches of the rows need of the linked file**: no byte of it is one that the pool uses; `WORKER_ID` has no offset in its thread-local block; the closures' tables do not wrap around. -/
structure RowsFile [Kraken.Labels] (c : OCall) (vt1 vt2 : Label) : Prop where
  free : ImgFree c
  idx : WordAt c.m0.dmem (addrOf (workerId ++ "@TLSLD") + 8#64) 8 0
  vt1 : NoWrap (addrOf vt1) (vtableCall + 8)
  vt2 : NoWrap (addrOf vt2) (vtableCall + 8)

/-- The `n` bytes from the code's offset `o` are in the frame, off the site's slots. -/
def okSite (K : DispKit.DispSite) (o n : Nat) : Bool := decide (o + 16 + n ≤ 840) && K.slots.all fun s ↦ decide (o + 16 + n ≤ s.1) || decide (s.1 + s.2.1 ≤ o + 16)

/-- **Where a byte that a claim reads is**: in the frame, in one of the blocks `bs`, or a byte that the call only reads. -/
def RdAt [Kraken.Labels] (K : DispKit.DispSite) (c : OCall) (bs : List Region) (q : BitVec 64) : Prop := (∃ o n, okSite K o n = true ∧ InRange (c.of o) n q) ∨ InRegions bs q ∨ RoB c q

/-- The bytes of the reduction's constant. -/
def spillBytes : List UInt8 := [0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195]

end

public section

theorem idx_fixed [Kraken.Labels] : (addrOf (workerId ++ "@TLSLD"), 16) ∈ proveImageAll.fixed :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨workerId ++ "@TLSLD", by decide +kernel, rfl⟩))

theorem of_add (c : OCall) (o i : Nat) : c.of o + BitVec.ofNat 64 i = c.of (o + i) := by
  rw [of_eq, of_eq, Prove.add_add_ofNat]; exact congrArg (c.l + BitVec.ofNat 64 ·) (by omega)

/-- **Elements of memory** as the claims' contract has them. -/
theorem f192s_eat {d : DataMem} {a : BitVec 64} {n : Nat} {x : ℕ → E} (h : ∀ j < n, ProverX64V3Clmul.Mle.EqEval.EAt d (a + BitVec.ofNat 64 (24 * j)) (x j)) : F192sAt d a n fun j ↦ lE (x j) := by
  intro j hj i hi
  obtain ⟨h1, h2, h3⟩ := h j hj
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  unfold f192Byte
  by_cases h8 : i < 8
  · simp only [h8, ite_true, Nat.mod_eq_of_lt h8]; exact h1.byte h8
  by_cases h16 : i < 16
  · have := h2.byte (i := i - 8) (by omega)
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Prove.add_add_ofNat, show 8 + (i - 8) = i by omega] at this
    simp only [h8, h16, ite_true, ite_false, show i % 8 = i - 8 by omega]; exact this
  · have := h3.byte (i := i - 16) (by omega)
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, Prove.add_add_ofNat, show 16 + (i - 16) = i by omega] at this
    simp only [h8, h16, ite_false, show i % 8 = i - 16 by omega]; exact this

/-- **Elements of a slice** as the claims' contract has them. -/
theorem f192s_of {d : DataMem} {a : BitVec 64} {xs : List E} (h : EsAt d a xs) {n : Nat} {f : ℕ → F192} (hn : n ≤ xs.length) (hf : ∀ j < n, f j = lE (xs.getD j 0)) : F192sAt d a n f := by
  intro j hj i hi
  rw [hf j hj]
  refine f192s_eat (n := n) (x := fun j ↦ xs.getD j 0) (fun j hj ↦ ?_) j hj i hi
  have := ProverX64V3Clmul.Mle.MleEval.esAt_of_flatMap h.1 h.2 j (by omega)
  rwa [show xs[j]'(by omega) = xs.getD j 0 by simp [List.getD, List.getElem?_eq_getElem (show j < xs.length by omega)]] at this

section
variable [Host] {K : DispKit.DispSite} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl bs : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {m : MachineData} {q : BitVec 64} {vt1 vt2 : Label}

theorem okSite_site {o n : Nat} (h : okSite K o n = true) (hq : InRange (c.of o) n q) : SiteG K c bl q := by
  simp only [okSite, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
  refine .inl ⟨o + 16 + j, by omega, by omega, fun s hs ↦ ?_, by rw [of_eq, Prove.add_add_ofNat]⟩
  have := h.2 s hs
  omega

theorem RdAt.site (h : RdAt K c bs q) (hbs : ∀ b ∈ bs, b ∈ bl) : SiteG K c bl q := by
  rcases h with ⟨o, n, h1, h2⟩ | ⟨b, hb, h⟩ | h
  · exact okSite_site h1 h2
  · exact .inr (.inl (.inr ⟨b, hbs b hb, h⟩))
  · exact .inr (.inr h)

/-- Another block of the run has no such byte. -/
theorem RdAt.off (he : OEntry c) (R : ORun c lines bl sp pf pv σ m) (hbs : ∀ b ∈ bs, b ∈ bl) {b : Region} (hb : b ∈ bl) (hn : b ∉ bs) (hq : InRange b.1 b.2 q) : ¬RdAt K c bs q := by
  rintro (⟨o, n, h1, h2⟩ | ⟨b', hb', h⟩ | h)
  · simp only [okSite, Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h2
    refine (R.block_off he hb hq).1 (he.stk_ret ?_)
    have := he.frameOk.1.frame_stack (o := o + 16 + j) (show _ < 840 by omega)
    rwa [of_eq, Prove.add_add_ofNat]
  · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (R.blk_apart hb (hbs b' hb') fun e ↦ hn (e ▸ hb')) (R.block_reg he hb).2.2.1 (R.block_reg he (hbs b' hb')).2.2.1 h hq
  · exact h.not_ours R (.inr ⟨b, hb, hq⟩)

theorem of_noWrap (he : OEntry c) {o n : Nat} (h : o + 16 + n ≤ 840) (h0 : 0 < n) : NoWrap (c.of o) n := by
  have h1 := he.frameOk.1.top
  have h2 : (c.dc.base + BitVec.ofNat 64 (o + 16)).toNat = c.dc.base.toNat + (o + 16) := he.frameOk.1.base_add (show o + 16 < 840 by omega)
  have h3 : openK.fsz = 840 := rfl
  rw [of_eq]
  unfold NoWrap
  show (c.dc.base + BitVec.ofNat 64 (o + 16)).toNat + n ≤ 2 ^ 64
  omega

omit [Host] in
/-- Words of the frame, as the claims' contract has them. -/
theorem words2 {o : Nat} {a b : BitVec 64} (h1 : FW c m o a.toNat) (h2 : FW c m (o + 8) b.toNat) : WordsAt m.dmem (c.of o) 2 fun j ↦ [a, b].getD j 0 := by
  intro j hj
  rw [of_add]
  interval_cases j
  · exact h1
  · exact h2

omit [Host] in
theorem words3 {o : Nat} {a b e : BitVec 64} (h1 : FW c m o a.toNat) (h2 : FW c m (o + 8) b.toNat) (h3 : FW c m (o + 16) e.toNat) : WordsAt m.dmem (c.of o) 3 fun j ↦ [a, b, e].getD j 0 := by
  intro j hj
  rw [of_add]
  interval_cases j
  · exact h1
  · exact h2
  · exact h3

/-- **The job's invariant at the head**, and where the bytes are that its claims read. -/
theorem rows_inv (he : OEntry c) (F : RowsFile c vt1 vt2) (R : ORun c lines bl sp pf pv σ m) {oe ov ou om of' ow : Nat} {rwN sl : BitVec 64} {src : RowSrc} {lc : Label} {T n : Nat} (hl : (lc, spillBytes) ∈ proveImageAll.tables) (ha : (lc, 16) ∈ proveImageAll.aligns)
    (hok : (okSite K oe 16 && okSite K ov 24 && okSite K (ou + 16) 8 && okSite K om 16 && okSite K of' 8 && okSite K ow 24) = true) (w1 : FW c m oe (c.of ov).toNat ∧ FW c m (oe + 8) (c.of ou).toNat)
    (w2 : FW c m ov sl.toNat ∧ FW c m (ov + 8) 1 ∧ FW c m (ov + 16) T) (w3 : FW c m (ou + 16) (c.of om).toNat) (w4 : FW c m om (c.of of').toNat ∧ FW c m (om + 8) (c.of ow).toNat) (w5 : FW c m of' src.cl.toNat)
    (w6 : FW c m ow rwN.toNat ∧ FW c m (ow + 8) 1024 ∧ FW c m (ow + 16) n) (hI : src.Inv m.dmem) (hR : ∀ q, src.Rd q → RdAt K c bs q) (hbs : ∀ b ∈ bs, b ∈ bl) (hrw : (rwN, 96 * n) ∈ bl) (hsl : (sl, 128 * T) ∈ bl)
    (hrb : (rwN, 96 * n) ∉ bs) (hsb : (sl, 128 * T) ∉ bs) (hne : (rwN, 96 * n) ≠ (sl, 128 * T)) :
    RsInv ⟨c.of oe, c.of ov, c.of ou, c.of om, c.of of', c.of ow, rwN, sl⟩ src lc T n m.dmem ∧ ∀ q, RsRd ⟨c.of oe, c.of ov, c.of ou, c.of om, c.of of', c.of ow, rwN, sl⟩ src lc q → SiteG K c bl q := by
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩ := hok
  have e16 : c.of ou + 16#64 = c.of (ou + 16) := of_add c ou 16
  have rd : ∀ q, RsRd ⟨c.of oe, c.of ov, c.of ou, c.of om, c.of of', c.of ow, rwN, sl⟩ src lc q → RdAt K c bs q := by
    rintro q (h | h | h | h | h | h | h | h | h)
    · exact .inl ⟨_, _, o1, h⟩
    · exact .inl ⟨_, _, o2, h⟩
    · exact .inl ⟨_, _, o3, e16 ▸ h⟩
    · exact .inl ⟨_, _, o4, h⟩
    · exact .inl ⟨_, _, o5, h⟩
    · exact .inl ⟨_, _, o6, h⟩
    · exact hR q h
    · exact .inr (.inr (.of_img he F.free ⟨_, table_fixed hl, h⟩))
    · exact .inr (.inr (.of_img he F.free ⟨_, idx_fixed, h⟩))
  obtain ⟨r1, r2, r3, -⟩ := R.block_reg he hrw
  obtain ⟨s1, s2, s3, -⟩ := R.block_reg he hsl
  have r3' : rwN.toNat + 96 * n ≤ 2 ^ 64 := r3
  have s3' : sl.toNat + 128 * T ≤ 2 ^ 64 := s3
  obtain ⟨tb, tn⟩ := R.table he hl
  have ro := fun q h ↦ (R.ro_get he (RoB.of_img he F.free (q := q) h)).1
  have idm : ∀ i < 16, m.dmem.get? (addrOf (workerId ++ "@TLSLD") + BitVec.ofNat 64 i) = c.m0.dmem.get? (addrOf (workerId ++ "@TLSLD") + BitVec.ofNat 64 i) := fun i hi ↦ ro _ ⟨_, idx_fixed, inRange_of_lt _ hi⟩
  have nf : ∀ {o n : Nat}, okSite K o n = true → 0 < n → NoWrap (c.of o) n := fun h h0 ↦ of_noWrap he (by simp only [okSite, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1) h0
  have eT : T = (BitVec.ofNat 64 T).toNat := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have eN : n = (BitVec.ofNat 64 n).toNat := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, fun q hq ↦ (rd q hq).site hbs⟩
  exact
    { env := words2 w1.1 w1.2
      view := words3 w2.1 w2.2.1 (eT ▸ w2.2.2)
      run := by show WordAt _ (c.of ou + 16#64) 8 _; rw [e16]; exact w3
      mrc := words2 w4.1 w4.2
      fcl := w5
      rowsV := words3 w6.1 w6.2.1 (eN ▸ w6.2.2)
      srcInv := hI
      const := ⟨wordAt_of_digits (by decide) fun i hi ↦ (tb i hi).trans (by interval_cases i <;> rfl), he.link.align _ ha⟩
      tls := ⟨fun i hi ↦ by rw [idm i hi]; exact (he.image.2 _ ⟨_, idx_fixed, inRange_of_lt _ hi⟩).1, F.idx.of_agree fun i hi ↦ by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Prove.add_add_ofNat]; exact idm _ (by omega)⟩
      rowsMapped := r2
      slotsMapped := s2
      noWrap := ⟨nf o1 (by decide), nf o2 (by decide), e16 ▸ nf o3 (by decide), nf o4 (by decide), nf o5 (by decide), nf o6 (by decide), tn, he.link.noWrap _ (List.mem_append_left _ idx_fixed), r3, s3⟩
      rowsApart := fun q hq ↦ ⟨fun h ↦ RdAt.off he R hbs hrw hrb hq (rd q h), fun h ↦ ProverX64V3Clmul.Runtime.not_inRange_of_apart (R.blk_apart hrw hsl hne) r3 s3 h hq⟩
      slotsApart := fun q hq h ↦ RdAt.off he R hbs hsl hsb hq (rd q h) }

end

end

#guard_axioms rows_inv

end ProverX64V3Clmul.KeccakGkr.OpenFn
