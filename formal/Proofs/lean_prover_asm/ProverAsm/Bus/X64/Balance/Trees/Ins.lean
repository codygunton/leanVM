module

public import ProverAsm.Bus.X64.Balance.Trees.Last
import all ProverAsm.Bus.X64.Balance.Trees.T2Cuts
public import ProverAsm.Bus.X64.Balance.Trees.T2Cuts
import ProverAsm.Heavy

/-!
# The insertion sort of a side's ranges (x86-64)

Fewer than 21 ranges are sorted in place. `AtIns i ys` is the loop's head (3334): the buffer has `ys`, whose first `i` are in order. `AtHole i q w zs` is the shift (3341): the range `w` is out of the list, and its place `q` is free. `AtPlace` has the place found (3352).
-/

namespace ProverAsm.Bus.X64.Balance.Trees

open LeanVM.Parameters LeanVM.Prover
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance.CutState ProverAsm.Bus.X64.Balance.Leaves ProverAsm.Bus.X64.Balance.Serial ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Model.Bus.Stages (BusState)
open LeanVM.Protocol.Compile (Sponge)
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

set_option Elab.async false

/-! ## Insertion, on lists -/

@[expose] public section

/-- Range `j` of the list. -/
def el (ys : List (Nat × Nat)) (j : Nat) : Nat × Nat := ys.getD j (0, 0)

/-- The first `i` ranges are in order. -/
def Sd (ys : List (Nat × Nat)) (i : Nat) : Prop := ∀ a b, a < b → b < i → (el ys a).1 ≤ (el ys b).1

/-- **The range `w` is to go to a place at `q` or before**: with `w` at `q` the list is a permutation of `A`, the other ranges up to `i` are in order, and those behind `q` start later than `w`. -/
structure Hole (A zs : List (Nat × Nat)) (i q : Nat) (w : Nat × Nat) : Prop where
  perm : (zs.set q w).Perm A
  lt : q ≤ i ∧ i < zs.length
  sorted : ∀ a b, a < b → b ≤ i → a ≠ q → b ≠ q → (el zs a).1 ≤ (el zs b).1
  upper : ∀ j, q < j → j ≤ i → w.1 ≤ (el zs j).1

end

public section

section
variable {A ys zs : List (Nat × Nat)} {i q j : Nat} {w v : Nat × Nat}

theorem el_eq (h : j < ys.length) : el ys j = ys[j] := by unfold el; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem el_set (h : q < ys.length) : el (ys.set q v) j = if j = q then v else el ys j := by
  unfold el
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases e : j = q
  · subst e; simp [h]
  · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]

theorem hole_start (hp : ys.Perm A) (hs : Sd ys i) (hi : i < ys.length) : Hole A ys i i (el ys i) := by
  refine ⟨?_, ⟨Nat.le_refl _, hi⟩, fun a b h1 h2 _ h4 ↦ hs a b h1 (by omega), fun j h1 h2 ↦ absurd h1 (by omega)⟩
  rw [el_eq hi, List.set_getElem_self]
  exact hp

/-- **The range before the place moves to it.** -/
theorem hole_move (h : Hole A zs i q w) (hq : 1 ≤ q) (hw : w.1 < (el zs (q - 1)).1) : Hole A (zs.set q (el zs (q - 1))) i (q - 1) w := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := h
  have hql : q < zs.length := by omega
  refine ⟨?_, ⟨by omega, by rw [List.length_set]; exact h3⟩, fun a b g1 g2 g3 g4 ↦ ?_, fun j g1 g2 ↦ ?_⟩
  · have hq1 : q - 1 < zs.length := by omega
    have := List.set_set_perm (as := zs.set q w) (i := q) (j := q - 1) (by rw [List.length_set]; omega) (by rw [List.length_set]; omega)
    rw [List.getElem_set_self, List.getElem_set_ne (show q ≠ q - 1 by omega), List.set_set] at this
    rw [el_eq hq1]
    exact this.trans h1
  · rw [el_set hql, el_set hql]
    split <;> split
    · omega
    · exact h4 _ _ (by omega) g2 (by omega) (by omega)
    · exact h4 _ _ (by omega) (by omega) (by omega) (by omega)
    · exact h4 _ _ g1 g2 (by omega) (by omega)
  · rw [el_set hql]
    split
    · omega
    · exact h5 j (by omega) g2

/-- **The range goes to its place.** -/
theorem hole_fill (h : Hole A zs i q w) (hw : q = 0 ∨ (el zs (q - 1)).1 ≤ w.1) : (zs.set q w).Perm A ∧ Sd (zs.set q w) (i + 1) := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := h
  have hql : q < zs.length := by omega
  refine ⟨h1, fun a b g1 g2 ↦ ?_⟩
  rw [el_set hql, el_set hql]
  split <;> split
  · omega
  · exact h5 b (by omega) (by omega)
  · by_cases e : a = q - 1
    · subst e; omega
    · have := h4 a (q - 1) (by omega) (by omega) (by omega) (by omega)
      omega
  · exact h4 a b g1 (by omega) (by omega) (by omega)

theorem sd_pairwise (h : Sd ys ys.length) : ys.Pairwise fun x y ↦ x.1 ≤ y.1 := by
  refine List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ ?_
  have := h a b hab hb
  rwa [el_eq ha, el_eq hb] at this

theorem ranges_el {d : DataMem} {p : BitVec 64} (h : RangesAt d p ys) (hj : j < ys.length) : UsizeAt d (off p (16 * j)) (el ys j).1 ∧ UsizeAt d (off p (16 * j + 8)) (el ys j).2 := by rw [el_eq hj]; exact h.2 j hj

/-- **The ranges after some were written.** -/
theorem ranges_upd {d d' : DataMem} {p : BitVec 64} (h : RangesAt d p ys) (hl : zs.length = ys.length)
    (H : ∀ j < ys.length, (el zs j = el ys j ∧ Eqs d d' (off p (16 * j)) 16) ∨ (UsizeAt d' (off p (16 * j)) (el zs j).1 ∧ UsizeAt d' (off p (16 * j + 8)) (el zs j).2)) : RangesAt d' p zs := by
  refine ⟨by rw [hl]; exact h.1, fun j hj ↦ ?_⟩
  rw [← el_eq hj]
  rcases H j (hl ▸ hj) with ⟨e, h1⟩ | h1
  · obtain ⟨u1, u2⟩ := ranges_el h (hl ▸ hj)
    rw [e]
    have h8 : Eqs d d' (off p (16 * j)) 8 := fun i hi ↦ h1 i (by omega)
    refine ⟨h8.usize u1, Eqs.usize (d := d) (fun i hi ↦ ?_) u2⟩
    have := h1 (8 + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, show off p (16 * j) + BitVec.ofNat 64 8 = off p (16 * j + 8) from off_off _ _ _] at this
  · exact h1

end

end

/-! ## The states -/

@[expose] public section

/-- **The sort's head** (3334): the buffer has `ys`, whose first `i` are in order. -/
structure AtIns [Host] (k : Nat) (c : Call) (F : Fix) (B : Blk) (V : Lev) (G : Grp) (ts : BitVec 64 × Nat) (s : BusState) (sp : Sponge) (lines : Nat → BitVec 64 × Nat) (O : Nat → BitVec 64 × Nat) (l : Nat) (b : BitVec 64 × Nat) (i : Nat) (ys : List (Nat × Nat))
    (st : MachineState) : Prop where
  rng : Rng c F B V G ts s sp lines O l ys b st.data
  perm : ys.Perm (acc c.a s l (lbsOf c.a s).length)
  sorted : Sd ys i
  lt : 1 ≤ i ∧ i < ys.length
  pc : st.pc = Host.addrOf (k + 3334)
  rdi : reg st.data .rdi = off b.1 (16 * (i - 1))
  rsi : reg st.data .rsi = off b.1 (16 * i)
  rax : reg st.data .rax = off b.1 (16 * ys.length)
  rcx : reg st.data .rcx = N (16 * i)
  r14 : reg st.data .r14 = N b.2
  r12 : reg st.data .r12 = N (3 * l)
  ptr : FW c st.data 16 b.1.toNat

/-- **The shift** (`e = 3341`), or the place is found (`e = 3352`). -/
structure AtHole [Host] (e : Nat) (k : Nat) (c : Call) (F : Fix) (B : Blk) (V : Lev) (G : Grp) (ts : BitVec 64 × Nat) (s : BusState) (sp : Sponge) (lines : Nat → BitVec 64 × Nat) (O : Nat → BitVec 64 × Nat) (l : Nat) (b : BitVec 64 × Nat) (i q : Nat) (w : Nat × Nat)
    (zs : List (Nat × Nat)) (st : MachineState) : Prop where
  rng : Rng c F B V G ts s sp lines O l zs b st.data
  hole : Hole (acc c.a s l (lbsOf c.a s).length) zs i q w
  num : w.1 < 2 ^ 64 ∧ w.2 < 2 ^ 64
  one : 1 ≤ i
  pc : st.pc = Host.addrOf (k + e)
  rdi : reg st.data .rdi = N w.2
  rsi : reg st.data .rsi = N w.1
  rax : reg st.data .rax = off b.1 (16 * zs.length)
  rcx : reg st.data .rcx = N (16 * i)
  rdx : reg st.data .rdx = off b.1 (16 * i)
  r14 : reg st.data .r14 = N b.2
  r12 : reg st.data .r12 = N (3 * l)
  ptr : FW c st.data 16 b.1.toNat
  at9 : e = 3341 → 1 ≤ q ∧ reg st.data .r9 = N (16 * q) ∧ w.1 < (el zs (q - 1)).1
  at8 : e = 3352 → reg st.data .r8 = N (16 * q) ∧ (q = 0 ∨ (el zs (q - 1)).1 ≤ w.1)

/-! ## The walks' facts -/

def cEnd (x y : Sym) : SBool := .cmp .eq .W64 x y
def cGe : SBool := .not (.cmp .ult .W64 (va 3) (va 2))
def p16 (x : Sym) : Sym := .bin .add .W64 x (.lit 16)

def U2 : Prop := ∃ S0 S1 S2, run code jtT [3278, 3334, 3341] s2.i s2.S = some [⟨[(cEnd (.ptr 1 32) (va 0), true), (cGe, true)], S0, .at 3278⟩, ⟨[(cEnd (.ptr 1 32) (va 0), false), (cGe, true)], S1, .at 3334⟩, ⟨[(cGe, false)], S2, .at 3341⟩] ∧
  lfOk [32] 1 s2 8 [] [(.r14, .reg .r14), (.r12, .reg .r12)] [] S0 = true ∧
  lfOk [32] 1 s2 8 [] [(.rdi, .ptr 1 16), (.rsi, .ptr 1 32), (.rax, va 0), (.rcx, .bin .add .W64 (.lit 16) (va 1)), (.r14, .reg .r14), (.r12, .reg .r12)] [] S1 = true ∧
  lfOk [32] 1 s2 8 [] [(.rdi, va 4), (.rsi, va 3), (.rax, va 0), (.rcx, va 1), (.rdx, .ptr 1 16), (.r9, va 1), (.r14, .reg .r14), (.r12, .reg .r12)] [] S2 = true

def U3 : Prop := ∃ S0 S1, run code jtT [3278, 3334] s3.i s3.S = some [⟨[(cEnd (p16 (va 2)) (va 4), true)], S0, .at 3278⟩, ⟨[(cEnd (p16 (va 2)) (va 4), false)], S1, .at 3334⟩] ∧
  (lfOk [32] 1 s3 8 [(1, 0, 32)] [(.r14, .reg .r14), (.r12, .reg .r12)] [] S0 && hasWord s3 S0 1 0 (va 0) && hasWord s3 S0 1 8 (va 1) && hasWord s3 S0 1 16 (va 5) && hasWord s3 S0 1 24 (va 6)) = true ∧
  (lfOk [32] 1 s3 8 [(1, 0, 32)] [(.rdi, va 2), (.rsi, p16 (va 2)), (.rax, va 4), (.rcx, .bin .add .W64 (.lit 16) (va 3)), (.r14, .reg .r14), (.r12, .reg .r12)] [] S1 && hasWord s3 S1 1 0 (va 0) && hasWord s3 S1 1 8 (va 1) && hasWord s3 S1 1 16 (va 5) &&
    hasWord s3 S1 1 24 (va 6)) = true

def cFst : SBool := .cmp .eq .W64 (va 0) (.lit 16)
def cLt : SBool := .cmp .ult .W64 (va 1) (va 3)
def m16 (x : Sym) : Sym := .bin .add .W64 x (.lit 18446744073709551600)
def holeR : List (Reg64 × Sym) := [(.rdi, .reg .rdi), (.rsi, va 1), (.rax, .reg .rax), (.rcx, .reg .rcx), (.rdx, .reg .rdx), (.r14, .reg .r14), (.r12, .reg .r12), (.r9, m16 (va 0)), (.r8, m16 (va 0))]
def holeW (S : SState) : Bool := lfOk [48] 1 s4 8 [(1, 32, 48)] holeR [] S && hasWord s4 S 1 0 (va 3) && hasWord s4 S 1 8 (va 6) && hasWord s4 S 1 16 (va 4) && hasWord s4 S 1 24 (va 5) && hasWord s4 S 1 32 (va 4) && hasWord s4 S 1 40 (va 5)

def U4 : Prop := ∃ S0 S1 S2, run code jtT [3323, 3341, 3352] s4.i s4.S = some [⟨[(cFst, true)], S0, .at 3323⟩, ⟨[(cLt, true), (cFst, false)], S1, .at 3341⟩, ⟨[(cLt, false), (cFst, false)], S2, .at 3352⟩] ∧ holeW S1 = true ∧ holeW S2 = true

def U5 : Prop := ∃ S0 S1, run code jtT [3278, 3334] s5.i s5.S = some [⟨[(cEnd (p16 (va 3)) (va 5), true)], S0, .at 3278⟩, ⟨[(cEnd (p16 (va 3)) (va 5), false)], S1, .at 3334⟩] ∧
  (lfOk [16] 1 s5 8 [(1, 0, 16)] [(.r14, .reg .r14), (.r12, .reg .r12)] [] S0 && hasWord s5 S0 1 0 (va 1) && hasWord s5 S0 1 8 (va 2)) = true ∧
  (lfOk [16] 1 s5 8 [(1, 0, 16)] [(.rdi, va 3), (.rsi, p16 (va 3)), (.rax, va 5), (.rcx, .bin .add .W64 (.lit 16) (va 4)), (.r14, .reg .r14), (.r12, .reg .r12)] [] S1 && hasWord s5 S1 1 0 (va 1) && hasWord s5 S1 1 8 (va 2)) = true

end

public section

theorem u2_ok : U2 := ⟨_, _, _, z2, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem u3_ok : U3 := ⟨_, _, z3, by decide +kernel, by decide +kernel⟩
theorem u4_ok : U4 := ⟨_, _, _, z4, by decide +kernel, by decide +kernel⟩
theorem u5_ok : U5 := ⟨_, _, z5, by decide +kernel, by decide +kernel⟩

section
variable [Host] {c : Call} {F : Fix} {B : Blk} {V : Lev} {G : Grp} {ts : BitVec 64 × Nat} {s : BusState} {sp : Sponge} {σ' σ'' : RtState} {lines : Nat → BitVec 64 × Nat} {O : Nat → BitVec 64 × Nat} {s0 st : MachineState} {k l j i q : Nat} {b : BitVec 64 × Nat}
  {rs rs' ys zs : List (Nat × Nat)} {w : Nat × Nat} {m m' : MachineData}

theorem Rng.wrap (h : Rng c F B V G ts s sp lines O l rs b m) : b.1.toNat + 16 * b.2 < 2 ^ 64 := by
  obtain ⟨σ', h1⟩ := h.tr
  exact (own_live h1.body.call (List.mem_append_right (ownT c F B V G ts s O l) h.held)).2.2.2.2.2

/-- A part of the buffer, as a region of a walk. -/
theorem Rng.part (h : Rng c F B V G ts s sp lines O l rs b m) {o n : Nat} (ho : o + n ≤ 16 * b.2) : ∀ r ∈ [(off b.1 o, n)], ∃ y ∈ vb 16 b, ∀ q, InRange r.1 r.2 q → InRange y.1 y.2 q := fun r hr ↦ ⟨_, h.held, fun q hq ↦ by
  obtain rfl := List.mem_singleton.mp hr
  have hw := h.wrap
  have e : (off b.1 o).toNat = b.1.toNat + o := toNat_add_ofNat _ _ (by omega)
  have := (inRange_iff (show (off b.1 o).toNat + n ≤ 2 ^ 64 by omega)).mp hq
  exact (inRange_iff (show b.1.toNat + 16 * b.2 ≤ 2 ^ 64 by omega)).mpr (by omega)⟩

/-- **A walk writes a part of the buffer alone.** -/
theorem Rng.put (hE : AtEntry c) (h : Rng c F B V G ts s sp lines O l rs b m) (hl : l < 3) (bd : Body c σ' lines (ownT c F B V G ts s O l ++ vb 16 b) 0 m) {o n : Nat} (ho : o + n ≤ 16 * b.2) {lim : List (Nat × Nat × Nat)}
    (K : Kp c σ' lines (ownT c F B V G ts s O l ++ vb 16 b) [(off b.1 o, n)] lim 0 m m') (hL : ((frOf lim).all fun r ↦ Nat.ble r.2 r.1) = true) (hlen : rs'.length = rs.length)
    (H : ∀ j < rs.length, (16 * j + 16 ≤ o ∨ o + n ≤ 16 * j) ∧ el rs' j = el rs j ∨ (UsizeAt m'.dmem (off b.1 (16 * j)) (el rs' j).1 ∧ UsizeAt m'.dmem (off b.1 (16 * j + 8)) (el rs' j).2)) :
    Rng c F B V G ts s sp lines O l rs' b m' ∧ ∀ {o v}, FW c m o v → o + 8 ≤ 2528 → FW c m' o v := by
  have hw := h.wrap
  have hst : Stay c [] (psRegion c :: ownT c F B V G ts s O l) m m' := Kp.stayT K hE bd (h.part ho) (List.all_eq_true.mpr fun r hr ↦ Bool.or_eq_true_iff.mpr (.inl (List.all_eq_true.mp hL r hr)))
  have hh := h.held
  have hY : (b.1, 16 * b.2) ∈ ownT c F B V G ts s O l ++ vb 16 b := List.mem_append_right _ hh
  have fw : ∀ {o v}, FW c m o v → o + 8 ≤ 2528 → FW c m' o v := fun h ho ↦ hst.fw h rfl ho
  obtain ⟨⟨σ1, h1⟩, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨⟨⟨σ', h1.step hE (by omega) K.body ⟨hst.fr.mono rfl, hst.own⟩⟩, h2, h3, by rw [hlen]; exact h4, ranges_upd h5 hlen fun j hj ↦ (H j hj).imp_left fun ⟨hd, e⟩ ↦ ⟨e, fun x hx ↦ ?_⟩, ?_, fw h7 (by omega), fw h8 (by omega), by rw [hlen]; exact fw h9 (by omega)⟩, fw⟩
  · obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, -⟩ := h6
    exact ⟨fw w1 (by omega), fw w2 (by omega), fw w3 (by omega), fw w4 (by omega), fw w5 (by omega), fw w6 (by omega), fw w7 (by omega), fw w8 (by omega), fw w9 (by omega), fw w10 (by omega), trivial⟩
  · rw [show off b.1 (16 * j) + BitVec.ofNat 64 x = b.1 + BitVec.ofNat 64 (16 * j + x) from off_off b.1 (16 * j) x]
    refine K.off _ (mine_stk hE bd (bs := [(b.1, 16 * b.2)]) (fun y hy ↦ .inr (List.mem_singleton.mp hy ▸ hY)) (List.mem_singleton_self _) (inRange_lt' (by have := h4.2; omega))) fun p hp h0 r hr hin ↦ ?_
    obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hr)
    have e1 : (off b.1 o).toNat = b.1.toNat + o := toNat_add_ofNat _ _ (by omega)
    have e2 : (b.1 + BitVec.ofNat 64 (16 * j + x)).toNat = b.1.toNat + (16 * j + x) := toNat_add_ofNat _ _ (by have := h4.2; omega)
    have := (inRange_iff (show (off b.1 o).toNat + n ≤ 2 ^ 64 by omega)).mp hin
    omega

/-- The sorted buffer. -/
theorem sorted_ones (h : Rng c F B V G ts s sp lines O l ys b st.data) (hp : ys.Perm (acc c.a s l (lbsOf c.a s).length)) (hs : Sd ys ys.length) (hpc : st.pc = Host.addrOf (k + 3278)) (r1 : reg st.data .r14 = N b.2) (r2 : reg st.data .r12 = N (3 * l))
    (w16 : FW c st.data 16 b.1.toNat) : AtSorted k c F B V G ts s sp lines O l b st :=
  ⟨ones_sorted hp (sd_pairwise hs) ▸ h, hpc, r1, r2, w16⟩

omit [Host] in
theorem add16 (p : BitVec 64) (i : Nat) : BinOp.apply .add .W64 (off p (16 * i)) (BitVec.ofNat 64 16) = off p (16 * (i + 1)) := by rw [add_off, off_off]; exact congrArg (off p) (by omega)

omit [Host] in
theorem cx16 (i : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 16) (N (16 * i)) = N (16 * (i + 1)) := by rw [add_N]; exact congrArg N (by omega)

omit [Host] in
theorem sub16 {q : Nat} (h : 1 ≤ q) : BinOp.apply .add .W64 (N (16 * q)) (BitVec.ofNat 64 18446744073709551600) = N (16 * (q - 1)) := by
  rw [add_N]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

omit [Host] in
/-- The loop's test of its end. -/
theorem end_dec {p : BitVec 64} {i n : Nat} {r : Bool} (h1 : 16 * (i + 1) < 2 ^ 64) (h2 : 16 * n < 2 ^ 64) (h : CmpOp.eq.apply .W64 (off p (16 * (i + 1))) (off p (16 * n)) = r) : r = decide (i + 1 = n) := by
  rw [eq_dec h]
  exact decide_eq_decide.mpr ((offs_inj h1 h2).trans (by omega))

omit [Host] in
/-- A test of two starts. -/
theorem lt_dec {x y : Nat} {r : Bool} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : CmpOp.ult.apply .W64 (N x) (N y) = r) : r = decide (x < y) := by
  rw [ult_dec h, ofNat_nat hx, ofNat_nat hy]

/-- **The next range is compared with the one before it.** -/
theorem ins_step (hp : Placed code k) (hE : AtEntry c) (hS : 2464 ≤ c.S) (h : AtIns k c F B V G ts s sp lines O l b i ys st) (hl : l < 3) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (AtSorted k c F B V G ts s sp lines O l b st' ∨ AtIns k c F B V G ts s sp lines O l b (i + 1) ys st' ∨ AtHole 3341 k c F B V G ts s sp lines O l b i i (el ys i) ys st') ∧ Reaches s0 st') st := by
  obtain ⟨hR, hperm, hsd, ⟨hi1, hi⟩, hpc, r1, r2, r3, r4, r5, r6, w16⟩ := h
  obtain ⟨σ', h⟩ := hR.tr
  have bd := h.body
  obtain ⟨S0, S1, S2, hw, n1, n2, n3⟩ := u2_ok
  have hlen := hR.len.2
  have hwr := hR.wrap
  have hY : (b.1, 16 * b.2) ∈ ownT c F B V G ts s O l ++ vb 16 b := List.mem_append_right _ hR.held
  obtain ⟨n, hn⟩ : ∃ n, ys.length = n := ⟨_, rfl⟩
  rw [hn] at hlen r3
  obtain ⟨a1, -⟩ := ranges_el hR.ranges (show i - 1 < ys.length by omega)
  obtain ⟨a2, a3⟩ := ranges_el hR.ranges hi
  let vs : List (BitVec 64) := [off b.1 (16 * n), N (16 * i), N (el ys (i - 1)).1, N (el ys i).1, N (el ys i).2]
  let rw' : List (BitVec 64 × Nat) := [(off b.1 (16 * (i - 1)), 32)]
  have e1 : off (off b.1 (16 * (i - 1))) 16 = off b.1 (16 * i) := by rw [off_off]; exact congrArg (off b.1) (by omega)
  have e2 : off (off b.1 (16 * (i - 1))) 32 = off b.1 (16 * (i + 1)) := by rw [off_off]; exact congrArg (off b.1) (by omega)
  have e3 : off (off b.1 (16 * (i - 1))) 24 = off b.1 (16 * i + 8) := by rw [off_off]; exact congrArg (off b.1) (by omega)
  have tend : ∀ {r}, CmpOp.eq.apply .W64 (off (off b.1 (16 * (i - 1))) 32) (off b.1 (16 * n)) = r → r = decide (i + 1 = n) := fun h ↦ end_dec (by omega) (by omega) (e2 ▸ h)
  have tge : ∀ {r}, (!CmpOp.ult.apply .W64 (N (el ys i).1) (N (el ys (i - 1)).1)) = r → r = !decide ((el ys i).1 < (el ys (i - 1)).1) := fun {r} h ↦ by rw [← h, lt_dec a2.1 a1.1 rfl]
  have hsd' : ¬ (el ys i).1 < (el ys (i - 1)).1 → Sd ys (i + 1) := fun h a b' g1 g2 ↦ by
    by_cases e : b' = i
    · subst e
      by_cases e' : a = b' - 1
      · subst e'; omega
      · have := hsd a (b' - 1) (by omega) (by omega)
        omega
    · exact hsd a b' g1 (by omega)
  refine tm_walk hE bd hS hp rw' [] vs hw hpc rfl rfl (Nat.le_of_ble_eq_true rfl) (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact ⟨_, hY, 16 * (i - 1), rfl, show 16 * (i - 1) + 32 ≤ 16 * b.2 by omega, show 0 < 32 by decide⟩) (List.pairwise_singleton _ _)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st1 hl1 hr1 hk1 ↦ .done _ ⟨.inl ?_, hr.trans hr1⟩, fun st1 hl1 hr1 hk1 ↦ .done _ ⟨.inr (.inl ?_), hr.trans hr1⟩, fun st1 hl1 hr1 hk1 ↦ .done _ ⟨.inr (.inr ?_), hr.trans hr1⟩, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact r1.trans (add_zero0 _).symm
    · exact r2.trans e1.symm
    · exact r3
    · exact r4
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · refine ⟨rfl, ?_⟩
      show WordAt _ (off (off b.1 (16 * (i - 1))) 0) 8 (N _).toNat
      rw [off_off, ofNat_nat a1.1]
      exact ProverAsm.Bus.X64.wordAt_of_usizeAt a1
    · refine ⟨rfl, ?_⟩
      show WordAt _ (off (off b.1 (16 * (i - 1))) 16) 8 (N _).toNat
      rw [e1, ofNat_nat a2.1]
      exact ProverAsm.Bus.X64.wordAt_of_usizeAt a2
    · refine ⟨rfl, ?_⟩
      show WordAt _ (off (off b.1 (16 * (i - 1))) 24) 8 (N _).toNat
      rw [e3, ofNat_nat a3.1]
      exact ProverAsm.Bus.X64.wordAt_of_usizeAt a3
  · obtain ⟨K, ⟨g1, g2, -⟩, -⟩ := lf_out (rw := rw') (rr := []) (vs := vs) hl1 hk1 n1
    have hst : Stay c [] (psRegion c :: (ownT c F B V G ts s O l ++ vb 16 b)) st.data st1.data := K.stay0 hE bd (fun y hy ↦ List.mem_cons.mp hy) rfl rfl
    have t1 := of_decide_eq_true (tend hl1.2.1.1).symm
    have t2 : ¬ (el ys i).1 < (el ys (i - 1)).1 := by simpa using (tge hl1.2.1.2.1).symm
    exact sorted_ones (hR.keep hE hl K.body hst rfl rfl) hperm (by rw [hn, ← t1]; exact hsd' t2) hl1.2.2 (g1.trans r5) (g2.trans r6) (hst.fw w16 rfl (by omega))
  · obtain ⟨K, ⟨g1, g2, g3, g4, g5, g6, -⟩, -⟩ := lf_out (rw := rw') (rr := []) (vs := vs) hl1 hk1 n2
    have hst : Stay c [] (psRegion c :: (ownT c F B V G ts s O l ++ vb 16 b)) st.data st1.data := K.stay0 hE bd (fun y hy ↦ List.mem_cons.mp hy) rfl rfl
    have t1 := of_decide_eq_false (tend hl1.2.1.1).symm
    have t2 : ¬ (el ys i).1 < (el ys (i - 1)).1 := by simpa using (tge hl1.2.1.2.1).symm
    exact ⟨hR.keep hE hl K.body hst rfl rfl, hperm, hsd' t2, ⟨by omega, by omega⟩, hl1.2.2, g1.trans e1, g2.trans e2, by rw [hn]; exact g3, g4.trans (cx16 i), g5.trans r5, g6.trans r6, hst.fw w16 rfl (by omega)⟩
  · obtain ⟨K, ⟨g1, g2, g3, g4, g5, g6, g7, g8, -⟩, -⟩ := lf_out (rw := rw') (rr := []) (vs := vs) hl1 hk1 n3
    have hst : Stay c [] (psRegion c :: (ownT c F B V G ts s O l ++ vb 16 b)) st.data st1.data := K.stay0 hE bd (fun y hy ↦ List.mem_cons.mp hy) rfl rfl
    have t2 : (el ys i).1 < (el ys (i - 1)).1 := by simpa using (tge hl1.2.1.1).symm
    exact ⟨hR.keep hE hl K.body hst rfl rfl, hole_start hperm hsd hi, ⟨a2.1, a3.1⟩, hi1, hl1.2.2, g1, g2, by rw [hn]; exact g3, g4, g5.trans e1, g7.trans r5, g8.trans r6, hst.fw w16 rfl (by omega), fun _ ↦ ⟨hi1, g6, t2⟩, fun h ↦ absurd h (by decide)⟩

end

#guard_axioms hole_move
#guard_axioms hole_fill
#guard_axioms Rng.put
#guard_axioms ins_step

end

end ProverAsm.Bus.X64.Balance.Trees
