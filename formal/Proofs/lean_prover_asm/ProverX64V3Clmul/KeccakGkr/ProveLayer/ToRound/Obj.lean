module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.Kit
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Input
import ProverAsm.Heavy

/-!
# The objects of `prove_layer` in a walk (x86-64)

- `KeptB.apart`: two different objects of the call, blocks of the run or regions that the caller gave, have no common byte;
- `KeptB.sub`: a part of an object as a region of a walk;
- `walk_eff`: what a walk that writes parts of some objects keeps of the others;
- `ColsAt`: the first positions of a row of `1600` positions, one column of words for each part of an element; `ColsAt.step`: a turn of a loop over the positions;
- `LRun.weightAt`: a weight of the claim.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt scratchBlocks claimBlocks vecBlock)
open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-- **The words of the first `j` positions of a row**, `n` columns of `1600` words from `B`: column `t` of position `i` is `f i t`. -/
def ColsAt (d : DataMem) (B : BitVec 64) (n : Nat) (f : Nat → Nat → Nat) (j : Nat) : Prop := ∀ i < j, ∀ t < n, WordAt d (B + BitVec.ofNat 64 (8 * (1600 * t + i))) 8 (f i t)

/-- The written words of a row with `n` columns, at position `j` the region's start. -/
abbrev colR (n : Nat) : List (Nat × Nat) := (List.range n).map fun t ↦ (12800 * t, 12800 * t + 8)

end

public section

section
variable [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {m : MachineData} {a b : Region}

theorem KeptB.ok (he : LEntry c) (R : LRun c lines bl sp pf pv σ m) (h : KeptB c bl b) : NoWrap b.1 b.2 :=
  h.elim (fun h ↦ (R.frame.2.2.1.2.2 b (R.blocks b h).1).2.1) fun h ↦ (he.rsOk b h).1

/-- **Two objects have no common byte.** -/
theorem KeptB.apart (he : LEntry c) (R : LRun c lines bl sp pf pv σ m) (ha : KeptB c bl a) (hb : KeptB c bl b) (hne : a ≠ b) {q : BitVec 64} (hq : InRange a.1 a.2 q) : ¬InRange b.1 b.2 q := fun hq' ↦ by
  have sy : Std.Symm fun a b : Region ↦ Apart a.1 a.2 b.1 b.2 := ⟨fun _ _ h ↦ h.symm⟩
  rcases ha with h1 | h1 <;> rcases hb with h2 | h2
  · exact apart_not (KeptB.ok he R (.inl h1)) (KeptB.ok he R (.inl h2)) (R.blApart.forall h1 h2 hne) hq hq'
  · exact (R.block_off he h1 hq).2.2 ⟨b, h2, hq'⟩
  · exact (R.block_off he h2 hq').2.2 ⟨a, h1, hq⟩
  · exact apart_not (KeptB.ok he R (.inr h1)) (KeptB.ok he R (.inr h2)) (he.rsApart.forall h1 h2 hne) hq hq'

/-- The run's blocks are different. -/
theorem run_nodup (R : LRun c lines bl sp pf pv σ m) : bl.Nodup :=
  (List.pairwise_iff_getElem.mpr fun i j hi hj hij e ↦ by
    have h := List.pairwise_iff_getElem.mp R.blApart i j hi hj hij
    rw [e] at h
    have := (R.blocks _ (List.getElem_mem hj)).2.1
    unfold Apart at h
    omega : bl.Pairwise (· ≠ ·))

omit [Kraken.Labels] in
/-- A part of an object is in it. -/
theorem sub_in {o n : Nat} (h : o + n ≤ b.2) {q : BitVec 64} (hq : InRange (b.1 + BitVec.ofNat 64 o) n q) : InRange b.1 b.2 q := by
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_of_lt _ (by omega)

/-- **A part of an object as a region of a walk.** -/
theorem KeptB.sub (he : LEntry c) (R : LRun c lines bl sp pf pv σ m) {r : Nat} (hr : rspOf m = c.l + BitVec.ofNat 64 r) (hdf : m.df = false) (h : KeptB c bl b) {o n : Nat} (hn : 0 < n) (hle : o + n ≤ b.2) :
    Reg1 c.dc m (b.1 + BitVec.ofNat 64 o, n) := by
  refine (R.lst he hr hdf).regX hn ?_ fun q hq ↦ h.keep he R (sub_in hle hq)
  have := h.ok he R
  unfold NoWrap at this ⊢
  have hb := b.1.isLt
  by_cases ho : b.1.toNat + o < 2 ^ 64
  · rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ ho]; omega
  · omega

/-- The same, the whole object. -/
theorem KeptB.reg (he : LEntry c) (R : LRun c lines bl sp pf pv σ m) {r : Nat} (hr : rspOf m = c.l + BitVec.ofNat 64 r) (hdf : m.df = false) (h : KeptB c bl b) (hn : 0 < b.2) : Reg1 c.dc m b := by
  have := h.sub he R hr hdf (o := 0) hn (by omega)
  rwa [show b.1 + BitVec.ofNat 64 0 = b.1 from BitVec.add_zero _] at this

/-- Parts of different objects are apart. -/
theorem KeptB.apartB (he : LEntry c) (R : LRun c lines bl sp pf pv σ m) {r : Nat} (hr : rspOf m = c.l + BitVec.ofNat 64 r) (hdf : m.df = false) (ha : KeptB c bl a) (hb : KeptB c bl b) (hne : a ≠ b) {o n o' n' : Nat} (hn : 0 < n)
    (hle : o + n ≤ a.2) (hn' : 0 < n') (hle' : o' + n' ≤ b.2) : Apart (a.1 + BitVec.ofNat 64 o) n (b.1 + BitVec.ofNat 64 o') n' :=
  ProverX64V3Clmul.KeccakGkr.ProveLayer.apartB (a := (_, n)) (b := (_, n')) (ha.sub he R hr hdf hn hle).2.2.1 (hb.sub he R hr hdf hn' hle').2.2.1 hn hn' fun _ hq hq' ↦ ha.apart he R hb hne (sub_in hle hq) (sub_in hle' hq')

/-- **What a walk keeps**: the frame off `W`, and the objects `K` but those that it writes in. -/
theorem walk_eff {m' : MachineData} {σ' : RtState} {r : Nat} {W : List (Nat × Nat)} {w K : List Region} (he : LEntry c) (R : LRun c lines bl sp pf pv σ m)
    (L : LSt c.dc r (KeepBut c σ m.dmem (fun _ ↦ False) (BlB w)) W m σ' m') (hK : ∀ b ∈ K, KeptB c bl b) (hw : ∀ x ∈ w, ∃ B, KeptB c bl B ∧ B ∉ K ∧ ∀ q, InRange x.1 x.2 q → InRange B.1 B.2 q) :
    Eff c K W m.dmem m'.dmem := L.eff fun b hb q hq ↦ ⟨(hK b hb).keep he R hq, id, fun ⟨x, hx, hq'⟩ ↦ by
  obtain ⟨B, h1, h2, h3⟩ := hw x hx
  exact (hK b hb).apart he R h1 (fun e ↦ h2 (e ▸ hb)) hq (h3 q hq')⟩

end

/-! ## Rows by columns -/

theorem ColsAt.zero {d : DataMem} {B : BitVec 64} {n : Nat} {f : Nat → Nat → Nat} : ColsAt d B n f 0 := fun _ h ↦ absurd h (Nat.not_lt_zero _)

theorem ColsAt.same {d d' : DataMem} {b : Region} {n : Nat} {f : Nat → Nat → Nat} {j : Nat} (h : ColsAt d b.1 n f j) (hs : Same (InRange b.1 b.2) d d') (hb : 12800 * n ≤ b.2) (hj : j ≤ 1600) : ColsAt d' b.1 n f j :=
  fun i hi t ht ↦ wordSame hs (h i hi t ht) fun k hk ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_of_lt _ (by omega)

/-- **All positions are the row's words.** -/
theorem ColsAt.words {d : DataMem} {B : BitVec 64} {n : Nat} {f : Nat → Nat → Nat} (h : ColsAt d B n f 1600) (hN : NoWrap B (8 * (1600 * n))) {g : Nat → Nat} (hg : ∀ i < 1600, ∀ t < n, g (1600 * t + i) = f i t) :
    Layer.RoundAdd.WordsAt d B (1600 * n) g := ⟨hN, fun j hj ↦ by
  have e : 1600 * (j / 1600) + j % 1600 = j := Nat.div_add_mod j 1600
  have h1 : j % 1600 < 1600 := Nat.mod_lt _ (by decide)
  have h2 : j / 1600 < n := Nat.div_lt_of_lt_mul hj
  have := h _ h1 _ h2
  rwa [← hg _ h1 _ h2, e] at this⟩

section
variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {st st' : MachineState}

/-- **A turn over the positions**: the walk writes position `j`'s words alone. -/
theorem ColsAt.step {env : Env} {T : To} (W : Went k c lines bl sp pf pv σ env T st st') {b : Region} {n r j : Nat} {f : Nat → Nat → Nat} (h : ColsAt st.data.dmem b.1 n f j) (hp : T.hp = [(r, colR n)])
    (hr : env.regions[r]? = some (b.1 + BitVec.ofNat 64 (8 * j), 12800 * (n - 1) + 8)) (hN : NoWrap b.1 b.2) (hb : 12800 * n ≤ b.2) (hj : j < 1600) (hk : ∀ q, InRange b.1 b.2 q → Keep c σ st.data.dmem q)
    (hw : ∀ t < n, WordAt st'.data.dmem (b.1 + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 (12800 * t)) 8 (f j t)) : ColsAt st'.data.dmem b.1 n f (j + 1) := fun i hi t ht ↦ by
  by_cases hij : i = j
  · subst hij
    have := hw t ht
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * i + 12800 * t = 8 * (1600 * t + i) by omega] at this
  have hi : i < j := by omega
  refine (h i hi t ht).of_agree fun s hs ↦ W.byte (hk _ ?_) fun x hx b' n' hb' j' hj' e ↦ ?_
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_of_lt _ (by omega)
  rw [hp, List.mem_singleton] at hx
  subst hx
  rw [hr] at hb'
  cases hb'
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at e
  have e1 := congrArg BitVec.toNat e
  unfold NoWrap at hN
  rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)] at e1
  intro ab hab hin
  obtain ⟨t', -, rfl⟩ := List.mem_map.mp hab
  simp only at hin
  omega

end

/-! ## The claim's weights -/

section
variable [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {m : MachineData}

/-- **Weight `i` of the claim**, along the run. -/
theorem LRun.weightAt (he : LEntry c) (h : LRun c lines bl sp pf pv σ m) {i : Nat} (hi : i < c.cl.weights.length) :
    ElemAt m.dmem (c.wb.1 + BitVec.ofNat 64 (24 * i)) (c.cl.weights.getD i 0) ∧ KeptB c bl (c.wb.1, 24 * c.wb.2) ∧ 24 * c.cl.weights.length ≤ 24 * c.wb.2 := by
  obtain ⟨-, -, -, ⟨cap, ptr, ⟨w1l, w1⟩, ⟨w2l, w2⟩, -, hle, -, -, -, hnw, hel⟩, w3, w4, -⟩ := he.claimAt
  have hcap : cap = c.wb.2 := by
    have := ProverX64V3Clmul.Trace.wordAt_of_bytesAt (word_of_leBytes (v := BitVec.ofNat 64 cap) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w1l]; exact w1.1))
    have := this.2.symm.trans w3.2
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w1l] at this
  have hptr : ptr = c.wb.1.toNat := by
    have := ProverX64V3Clmul.Trace.wordAt_of_bytesAt (word_of_leBytes (v := BitVec.ofNat 64 ptr) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w2l]; exact w2.1))
    have e : ProverAsm.Statement.at' (ProverAsm.Statement.at' c.ca 24) 8 = ProverAsm.Statement.at' c.ca 32 := ProverX64V3Clmul.KeccakGkr.Prove.add_add_ofNat ..
    have := this.2.symm.trans ((congrArg (wordOf c.m0.dmem · 8) e).trans w4.2)
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w2l] at this
  subst hcap hptr
  have hb : vecBlock c.wb ∈ claimBlocks c.pb c.wb := by
    unfold claimBlocks
    rw [ite_eq_right (show ¬c.wb.2 = 0 by omega)]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have hmem : vecBlock c.wb ∈ c.rs := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hb)))
  refine ⟨?_, .inr hmem, Nat.mul_le_mul_left _ hle⟩
  have hin : ∀ j < 24, InRange c.wb.1 (24 * c.wb.2) (c.wb.1 + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j) := fun j hj ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_of_lt _ (show _ < 24 * c.wb.2 by omega)
  have key := fun j hj ↦ (h.claim_same he ⟨_, hb, hin j hj⟩).1
  obtain ⟨e0, e1, e2⟩ := hel i hi
  have ep : BitVec.ofNat 64 (c.wb.1.toNat + 24 * i) = c.wb.1 + BitVec.ofNat 64 (24 * i) := by rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [ep] at e0 e1 e2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have mv : ∀ {o : Nat} {v : BitVec 64}, o + 8 ≤ 24 → KeccakF.WordAt c.m0.dmem (c.wb.1 + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o) v → KeccakF.WordAt m.dmem (c.wb.1 + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o) v :=
    fun {o v} ho hw j hj ↦ by
      have hj' : j < 8 := by simpa using hj
      refine Eq.trans ?_ (hw j hj)
      have := key (o + j) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  refine ⟨?_, mv (by decide) (word_of_leBytes e1.2.1), mv (by decide) (word_of_leBytes e2.2.1)⟩
  have := mv (o := 0) (by decide) (v := (toF (c.cl.weights[i])).c0) (by rw [BitVec.add_zero]; exact word_of_leBytes e0.2.1)
  rwa [BitVec.add_zero] at this

omit [Kraken.Labels] in
/-- An element at an address as three words of a walk. -/
theorem elem_words {d : DataMem} {p : BitVec 64} {x : E} (h : ElemAt d p x) :
    WordAt d (p + BitVec.ofNat 64 0) 8 (toF x).c0.toNat ∧ WordAt d (p + BitVec.ofNat 64 8) 8 (toF x).c1.toNat ∧ WordAt d (p + BitVec.ofNat 64 16) 8 (toF x).c2.toNat := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [show p + BitVec.ofNat 64 0 = p from BitVec.add_zero _]; exact Round.wordAt_of_kw h1, Round.wordAt_of_kw h2, Round.wordAt_of_kw h3⟩

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.KeptB.apartB
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.walk_eff
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.ColsAt.step
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.LRun.weightAt
