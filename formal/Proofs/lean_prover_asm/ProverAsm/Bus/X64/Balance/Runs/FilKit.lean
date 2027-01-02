module

public import ProverAsm.Bus.X64.Balance.Runs.FilTmpl
public import ProverAsm.Bus.X64.Balance.Runs.GrpSort
public import ProverAsm.Bus.X64.Balance.DeltaModel
import ProverAsm.Bus.X64.Balance.Runs.Levels
import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
import ProverAsm.Bus.X64.Kit
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# A group's blocks in `leaf::prove_balance`: what the cuts from 1904 to 1985 have

- `Src`: the sides' blocks with their terms. `SrcAt`: one of them, as a walk reads it.
- `Held`: the sorted pointers, and beside them the blocks `X`. `Fil`: `filled` with the blocks `fs`.
- `lb_words`, `lb_of_words`: a `LeafBlock`'s nine words. `Walk.byte`: a byte that a walk leaves.
- `copy_terms`: the call of `memcpy` that copies a block's terms.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Rows ProverAsm.Contract.Sort
open ProverAsm.Contract.Bus.BalanceCallees (leafBlockGrowOneLabel termGrowOneLabel)
open ProverAsm.Contract.Bus.Callees (TermAt TermsAt LeafBlockAt)
open ProverX64V3Clmul.Runtime (GrowOneAbortFor)
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Bus.Leaves (LeafBlock Term sortedOf)
open ProverAsm.Bus.X64.Balance.Steps (limbW limbW_lt e_usize usize_e filledOf filledOf_length)

@[expose] public section

/-- **The library and the two `grow_one`s**, as the groups' blocks use them. -/
structure FilLib [Host] (c : Call) (Sr : Nat) : Prop where
  alloc : RustAllocSpec c.rt Sr
  cpy : MemcpySpec c.rt Sr
  free : FreeSpec c.rt Sr
  term : GrowOneAbortFor termGrowOneLabel 48 8 c.rt (Sr + 128)
  block : GrowOneAbortFor leafBlockGrowOneLabel 88 8 c.rt (Sr + 128)

/-- **The sides' blocks** in their buffer, the terms of block `j` in the buffer `T j`. -/
structure Src (bs : List LeafBlock) (buf : BitVec 64 × Nat) (T : Nat → BitVec 64 × Nat) (own1 : List (BitVec 64 × Nat)) (d1 : MachineData) : Prop where
  at_ : ∀ j < bs.length, LeafBlockAt d1.dmem (off buf.1 (88 * j)) (T j).1 (bs.getD j default)
  terms : ∀ j < bs.length, (bs.getD j default).terms.size ≤ (T j).2 ∧ ∀ b ∈ vb 48 (T j), b ∈ own1
  onto : ∀ j < bs.length, (bs.getD j default).onto = false

/-- **The block `b` at `a`**, its terms in the buffer `tb`, not one that adds onto the block before. -/
structure SrcAt (d : DataMem) (own : List (BitVec 64 × Nat)) (a : BitVec 64) (tb : BitVec 64 × Nat) (b : LeafBlock) : Prop where
  at_ : LeafBlockAt d a tb.1 b
  le : b.terms.size ≤ tb.2
  held : ∀ x ∈ vb 48 tb, x ∈ own
  onto : b.onto = false
  part : PartOf own (a, 88)

/-- The terms `ts` from `p`. -/
def TermsIn (d : DataMem) (p : BitVec 64) (ts : Array Term) : Prop := ∀ t (h : t < ts.size), TermAt d (off p (48 * t)) ts[t]

/-- The sorted blocks. -/
def blksOf (bs : List LeafBlock) (js : List Nat) : List LeafBlock := js.map (bs.getD · default)

/-- The address of the sorted block `i`. -/
def blkPtr (buf : BitVec 64 × Nat) (js : List Nat) (i : Nat) : BitVec 64 := off buf.1 (88 * js.getD i 0)

/-- **The sorted pointers `js`** in the buffer `ps` (its capacity at `96`, its address at `160`), and beside them the blocks `X`. -/
structure Held [Kraken.Labels] (c : Call) (bs : List LeafBlock) (buf : BitVec 64 × Nat) (own1 : List (BitVec 64 × Nat)) (lines : Nat → BitVec 64 × Nat) (d1 : MachineData) (js : List Nat) (ps : BitVec 64 × Nat) (X : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  body : ∃ σ'', Body c σ'' lines (X ++ (vb 8 ps ++ own1)) 0 m
  stay : Stay c gcL ((balancePs c.m0, 288) :: own1) d1 m
  len : 0 < js.length ∧ js.length ≤ ps.2
  range : ∀ j ∈ js, j < bs.length
  nodup : js.Nodup
  ptrs : ElemsAt UsizeAt 8 m.dmem ps.1 (js.map (ptrTo buf))
  cap : FW c m 96 ps.2
  ptr : FW c m 160 ps.1.toNat

/-- **`filled` has the blocks `fs`**: its `Vec` at `2080`, its buffer `fb`, the terms' buffers `ft`. Beside them the blocks `X`. -/
structure Fil [Kraken.Labels] (c : Call) (bs : List LeafBlock) (buf : BitVec 64 × Nat) (own1 : List (BitVec 64 × Nat)) (lines : Nat → BitVec 64 × Nat) (d1 : MachineData) (js : List Nat) (ps fb : BitVec 64 × Nat) (ft : Nat → BitVec 64 × Nat) (fs : List LeafBlock)
    (X : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  held : Held c bs buf own1 lines d1 js ps (X ++ lbBlocks fb ft fs.length) m
  at_ : LeafBlocksAt m.dmem (bf c.m0 2080) fb ft fs
  pos : 0 < fs.length

/-- **The window `j`** is next (directive 1991): `filled` has the model's first `j + 1` blocks. -/
structure Win [Kraken.Labels] (c : Call) (bs : List LeafBlock) (buf : BitVec 64 × Nat) (own1 : List (BitVec 64 × Nat)) (lines : Nat → BitVec 64 × Nat) (d1 : MachineData) (js : List Nat) (ps fb : BitVec 64 × Nat) (ft : Nat → BitVec 64 × Nat) (j : Nat) (X : List (BitVec 64 × Nat))
    (m : MachineData) : Prop where
  fil : Fil c bs buf own1 lines d1 js ps fb ft ((filledOf (blksOf bs js)).take (j + 1)) X m
  range : j + 1 < js.length
  pair : FW c m 104 (off ps.1 (8 * j)).toNat
  left : FW c m 608 (js.length - j)

/-- The buffers `ft`, and `q` for block `n`. -/
def setAt (ft : Nat → BitVec 64 × Nat) (n : Nat) (q : BitVec 64 × Nat) (j : Nat) : BitVec 64 × Nat := if j = n then q else ft j

end

public section

section
variable {m0 : MachineData} {vs : List (BitVec 64)}

theorem pG_at {i : Nat} {v : BitVec 64} (h : vs.getD i 0 = v) : pG m0 vs (18 + i) = v := by
  unfold pG
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  exact h

theorem pG_32 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 : BitVec 64} : pG m0 (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: v8 :: v9 :: v10 :: v11 :: v12 :: v13 :: v14 :: vs) 32 = v14 := rfl
theorem pG_33 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : BitVec 64} : pG m0 (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: v8 :: v9 :: v10 :: v11 :: v12 :: v13 :: v14 :: v15 :: vs) 33 = v15 := rfl
theorem pG_34 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 : BitVec 64} : pG m0 (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: v8 :: v9 :: v10 :: v11 :: v12 :: v13 :: v14 :: v15 :: v16 :: vs) 34 = v16 := rfl
theorem pG_35 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 : BitVec 64} : pG m0 (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: v8 :: v9 :: v10 :: v11 :: v12 :: v13 :: v14 :: v15 :: v16 :: v17 :: vs) 35 = v17 := rfl

end

theorem nat64 {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem ofNat_ptr (a : BitVec 64) : BitVec.ofNat 64 a.toNat = a := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A small word that is a `usize`. -/
theorem uw {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 (BitVec.ofNat 64 v).toNat) (hv : v < 2 ^ 64) : UsizeAt d a v := by
  rw [nat64 hv] at h
  exact wordU h

/-- The same, where a frame's word is asked for. -/
theorem uwF {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 (BitVec.ofNat 64 v).toNat) (hv : v < 2 ^ 64) : WordAt d a 8 v := by
  rwa [nat64 hv] at h

/-! ## Terms and blocks -/

section
variable {d d' : DataMem} {a p q : BitVec 64} {t : Term} {ts : Array Term} {b : LeafBlock}

theorem Moved.head {n m : Nat} (h : Moved d d' p q n) (hm : m ≤ n) : Moved d d' p q m := fun i hi ↦ h i (by omega)

theorem term_moved (h : TermAt d p t) (he : Moved d d' p q 48) : TermAt d' q t := by
  obtain ⟨hs, hb⟩ := h
  refine ⟨?_, (he.sub (o := 24) (k := 24) (by decide)).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes _)) hb⟩
  have e0 : Moved d d' p q 8 := he.head (by decide)
  have e8 : Moved d d' (off p 8) (off q 8) 8 := he.sub (by decide)
  have e16 : Moved d d' (off p 16) (off q 16) 8 := he.sub (by decide)
  rcases t with ⟨_ | _ | _, _⟩ <;> dsimp only at hs ⊢
  · exact ⟨e0.usize hs.1, e8.usize hs.2⟩
  · exact ⟨e0.usize hs.1, e8.usize hs.2.1, e16.usize hs.2.2⟩
  · exact e0.usize hs

theorem TermsIn.move (h : TermsIn d p ts) (he : Moved d d' p q (48 * ts.size)) : TermsIn d' q ts := fun i hi ↦ term_moved (h i hi) (he.sub (by omega))

/-- **The words of a block.** -/
theorem lb_words (h : LeafBlockAt d a p b) : WordAt d (off a 8) 8 p.toNat ∧ WordAt d (off a 16) 8 (BitVec.ofNat 64 b.terms.size).toNat ∧ WordAt d (off a 24) 8 (BitVec.ofNat 64 b.side).toNat ∧ WordAt d (off a 32) 8 (BitVec.ofNat 64 b.offset).toNat ∧
    WordAt d (off a 40) 8 (BitVec.ofNat 64 b.kappa).toNat ∧ WordAt d (off a 48) 8 (BitVec.ofNat 64 b.rows).toNat ∧ WordAt d (off a 56) 8 (BitVec.ofNat 64 (limbW b.constPart 0)).toNat ∧ WordAt d (off a 64) 8 (BitVec.ofNat 64 (limbW b.constPart 1)).toNat ∧
    WordAt d (off a 72) 8 (BitVec.ofNat 64 (limbW b.constPart 2)).toNat := by
  obtain ⟨⟨⟨_, -, h1, h2, -⟩, -⟩, h3, h4, h5, h6, h7, -⟩ := h
  have l : ∀ k < 3, WordAt d (off a (56 + 8 * k)) 8 (BitVec.ofNat 64 (limbW b.constPart k)).toNat := fun k hk ↦ by
    have := un (e_usize h7 hk)
    rwa [off_add] at this
  exact ⟨ProverAsm.Bus.X64.wordAt_of_usizeAt h1, un h2, un h3, un h4, un h5, un h6, l 0 (by decide), l 1 (by decide), l 2 (by decide)⟩

/-- **A block from its words**, the flag `onto` and its terms. -/
theorem lb_of_words {cap : Nat} (h0 : UsizeAt d a cap) (hc : cap < 2 ^ 63) (hle : b.terms.size ≤ cap) (hp : p ≠ 0 ∧ p.toNat % 8 = 0) (w8 : WordAt d (off a 8) 8 p.toNat) (w16 : UsizeAt d (off a 16) b.terms.size) (w24 : UsizeAt d (off a 24) b.side) (w32 : UsizeAt d (off a 32) b.offset)
    (w40 : UsizeAt d (off a 40) b.kappa) (w48 : UsizeAt d (off a 48) b.rows) (wl : ∀ k < 3, UsizeAt d (off a (56 + 8 * k)) (limbW b.constPart k)) (hb : BytesAt d (off a 80) [if b.onto then 1 else 0]) (ht : TermsIn d p b.terms) :
    LeafBlockAt d a p b :=
  ⟨⟨⟨cap, h0, wordU w8, w16, hle, hc, hp.1, hp.2⟩, ht⟩, w24, w32, w40, w48, usize_e fun k hk ↦ by rw [off_add]; exact wl k hk, hb⟩

theorem lb_bounds (h : LeafBlockAt d a p b) : b.terms.size < 2 ^ 64 ∧ b.side < 2 ^ 64 ∧ b.offset < 2 ^ 64 ∧ b.kappa < 2 ^ 64 ∧ b.rows < 2 ^ 64 := by
  obtain ⟨⟨⟨_, -, -, h2, -⟩, -⟩, h3, h4, h5, h6, -⟩ := h
  exact ⟨h2.1, h3.1, h4.1, h5.1, h6.1⟩

theorem one_byte {x : UInt8} (h : d.get? a = some x) : BytesAt d a [x] := fun i hi ↦ by
  obtain rfl : i = 0 := by simpa using hi
  simpa using h

end

/-- **Two slots of a buffer are apart.** -/
theorem slots_apart {p : BitVec 64} {N s i k : Nat} (hw : NoWrap p N) (h : i ≠ k) (h1 : s * i + s ≤ N) (h2 : s * k + s ≤ N) (h0 : 0 < s) : Apart (off p (s * i)) s (off p (s * k)) s := by
  have mono : ∀ {a b : Nat}, a < b → s * a + s ≤ s * b := fun h ↦ by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left s h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact parts_apart hw (mono h) h2 h0 h0
  · exact (parts_apart hw (mono h) h1 h0 h0).symm

section
variable [Host] {k : Nat} {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {st st2 : MachineState} {rs : List (BitVec 64 × Nat)} {A : Cut2} {g : Nat → BitVec 64} {lf : Leaf}

/-- **A leaf that calls `l`**, having written the frame and region `j`, a part of the held block `(p, N)`: the other blocks stay, and the bytes of that one outside the part. -/
theorem Walk.callsWrote (W : Walk k c own σ' lines rs A g st) (hl : lf.Holds (A.envAt k g st.data) k st2) {l : Label} {i : Nat} {lim : List (Nat × Nat × Nat)} {ks : List Reg64} {j n N : Nat} {x p : BitVec 64} (h : CutState.calls l i lim ks lf = true)
    (hlim : (lim.all fun p ↦ (Nat.beq p.1 0 && Nat.ble (p.2.2 + 40) 2456) || (Nat.beq p.1 (j + 1) && Nat.ble p.2.2 n)) = true) (hr : rs[j]? = some (x, n)) (hb : (p, N) ∈ own) {o : Nat} (h0 : 0 < n) (ho : x = off p o) (hn : o + n ≤ N) :
    st2.pc = Kraken.label! l ∧ retOf st2.data = Host.addrOf (k + i) ∧ Body c σ' lines own 8 st2.data ∧ (∀ keep : List (BitVec 64 × Nat), (∀ b' ∈ keep, b' ∈ own ∧ b' ≠ (p, N)) → Stay c (frOf lim) ((balancePs c.m0, 288) :: keep) st.data st2.data) ∧
      (∀ i, i < N → (i < o ∨ o + n ≤ i) → st2.data.dmem.get? (p + BitVec.ofNat 64 i) = st.data.dmem.get? (p + BitVec.ofNat 64 i)) ∧ ∀ r ∈ ks, reg st2.data r = reg st.data r := by
  obtain ⟨r, er⟩ : ∃ r, r = (x, n) := ⟨_, rfl⟩
  obtain ⟨b, eb⟩ : ∃ b, b = (p, N) := ⟨_, rfl⟩
  rw [← er] at hr
  rw [← eb] at hb
  rw [show n = r.2 by rw [er]] at hlim h0 hn ⊢
  rw [show N = b.2 by rw [eb]] at hn ⊢
  rw [show p = b.1 by rw [eb], show (b.1, b.2) = b from rfl]
  rw [show x = r.1 by rw [er], show p = b.1 by rw [eb]] at ho
  simp only [CutState.calls, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨p1, p2⟩ := call_pc hl (beq_iff_eq.mp h1)
  have hP : PartOf own r := ⟨h0, b, hb, o, ho, hn⟩
  have H := W.entry.home
  have hk := W.body.call
  obtain ⟨b1, b2, b3⟩ := W.leaf hl (o := 0) (δ := 8) (beq_iff_eq.mp h2) rfl h3 (wr := [r]) fun p hp ↦ by
    have := List.all_eq_true.mp hlim p hp
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at this
    exact this.imp_right fun h ↦ ⟨j, r, h.1, hr, h.2, List.mem_singleton_self _, hP⟩
  have hw := W.noWrap b hb
  have hw' := hw
  unfold NoWrap at hw'
  have e1 : r.1.toNat = b.1.toNat + o := by rw [ho]; exact toNat_add_ofNat _ _ (by omega)
  have hwr : NoWrap r.1 r.2 := by unfold NoWrap; omega
  have hsub : ∀ q, InRange r.1 r.2 q → InRange b.1 b.2 q := fun q hq ↦ by
    have := (NativeRustcX64.Sym.inRange_iff hwr).mp hq
    exact (NativeRustcX64.Sym.inRange_iff hw).mpr (by omega)
  refine ⟨p1, p2, b1, fun keep hkeep ↦ ⟨b2, fun b' hb' q hq ↦ b3 q (fun hst ↦ ?_) fun ⟨r', hr', hin⟩ ↦ ?_⟩, fun i hi hio ↦ b3 _ (fun hst ↦ hk.own_stk H hb (inRange_lt' hi) hst) fun ⟨r', hr', hin⟩ ↦ ?_, regs_same hl h4⟩
  · rcases List.mem_cons.mp hb' with rfl | hb'
    · exact H.stk_blocks hst ⟨_, List.mem_cons_self, hq⟩
    · exact hk.own_stk H (hkeep b' hb').1 hq hst
  · obtain rfl := List.mem_singleton.mp hr'
    rcases List.mem_cons.mp hb' with rfl | hb'
    · exact hk.own_ps H hb (hsub q hin) hq
    · exact (hkeep b' hb').2 (ProverAsm.Whir.Open.own_eq hk (hkeep b' hb').1 hb hq (hsub q hin))
  · obtain rfl := List.mem_singleton.mp hr'
    have h1 := (NativeRustcX64.Sym.inRange_iff hwr).mp hin
    have h2 : (b.1 + BitVec.ofNat 64 i).toNat = b.1.toNat + i := toNat_add_ofNat _ _ (by omega)
    omega

end

/-! ## Lists of blocks -/

section
variable {bs : List LeafBlock} {js : List Nat} {buf q fb : BitVec 64 × Nat} {ft : Nat → BitVec 64 × Nat} {i n : Nat}

theorem blksOf_length : (blksOf bs js).length = js.length := List.length_map _

theorem blksOf_getD (h : i < js.length) : (blksOf bs js).getD i default = bs.getD (js.getD i 0) default := by
  unfold blksOf
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact h), List.getElem_map, List.getD_eq_getElem _ _ h]

theorem getD_mem (h : i < js.length) : js.getD i 0 ∈ js := by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem ptrs_get {d : DataMem} {p : BitVec 64} (h : ElemsAt UsizeAt 8 d p (js.map (ptrTo buf))) (hi : i < js.length) : WordAt d (off p (8 * i)) 8 (blkPtr buf js i).toNat := by
  have := h i (by rw [List.length_map]; exact hi)
  rw [List.getElem_map] at this
  have := ProverAsm.Bus.X64.wordAt_of_usizeAt this
  rw [blkPtr, List.getD_eq_getElem _ _ hi]
  exact this

theorem setAt_same : setAt ft n q n = q := ite_eq_left rfl
theorem setAt_lt {j : Nat} (h : j < n) : setAt ft n q j = ft j := ite_eq_right (by omega)

/-- One block more, its terms in the buffer `q`. -/
theorem lbBlocks_push : (lbBlocks fb (setAt ft n q) (n + 1)).Perm (vb 48 q ++ lbBlocks fb ft n) := by
  unfold lbBlocks
  rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, setAt_same]
  have e : (List.range n).flatMap (fun j ↦ vb 48 (setAt ft n q j)) = (List.range n).flatMap fun j ↦ vb 48 (ft j) := by
    simp only [List.flatMap]
    congr 1
    exact List.map_congr_left fun j hj ↦ by rw [setAt_lt (List.mem_range.mp hj)]
  rw [e, ← List.append_assoc]
  exact List.perm_append_comm

theorem mem_lb {j : Nat} (hj : j < n) {x : BitVec 64 × Nat} (hx : x ∈ vb 48 (ft j)) : x ∈ lbBlocks fb ft n := List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hx⟩)

theorem vb_mem {k : Nat} {b : BitVec 64 × Nat} (h : b.2 ≠ 0) : (b.1, k * b.2) ∈ vb k b := by rw [vb, ite_eq_right h]; exact List.mem_singleton_self _

end

section
variable [Host] {k Sr : Nat} {c : Call} {bs : List LeafBlock} {buf ps fb : BitVec 64 × Nat} {T ft : Nat → BitVec 64 × Nat} {own own0 own1 X X' : List (BitVec 64 × Nat)} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat} {d0 d1 m m' : MachineData} {σ' : RtState} {js : List Nat}
  {fs : List LeafBlock} {R : MachineState → Prop}

/-- The sides' blocks in a later state, with more blocks held. -/
theorem Src.later {L : List (Nat × Nat)} (S : Src bs buf T own0 d0) (C : GrpCtx k Sr c bs buf own0 d0 s0) (ho : ∀ b ∈ own0, b ∈ own1) (hs : Stay c L ((balancePs c.m0, 288) :: own0) d0 d1) : Src bs buf T own1 d1 where
  at_ j hj := by
    have hsz := C.size
    have he : Eqs d0.dmem d1.dmem (off buf.1 (88 * j)) 88 := (hs.held (.inr ⟨_, List.mem_cons_of_mem _ C.mem, rfl, Nat.le_refl _⟩) : Eqs _ _ buf.1 (88 * buf.2)).sub (by omega)
    exact ProverAsm.Bus.X64.Balance.Steps.lb_agree (S.at_ j hj) he (Eqs.ofOwn hs.own (held_vb (b := T j) (n := 48) (fun x hx ↦ List.mem_cons_of_mem _ ((S.terms j hj).2 x hx)) (S.terms j hj).1))
  terms j hj := ⟨(S.terms j hj).1, fun b hb ↦ ho b ((S.terms j hj).2 b hb)⟩
  onto := S.onto

theorem Held.fits (h : Held c bs buf own1 lines d1 js ps X m) : (ps.1, 8 * ps.2) ∈ vb 8 ps ++ own1 := by
  have := h.len
  exact List.mem_append_left _ (vb_mem (by omega))

/-- A step that leaves the pointers' buffer and the blocks held before. -/
theorem Held.keep (h : Held c bs buf own1 lines d1 js ps X m) {σ'' : RtState} {L : List (Nat × Nat)} (hb : Body c σ'' lines (X' ++ (vb 8 ps ++ own1)) 0 m') (hs : Stay c L ((balancePs c.m0, 288) :: (vb 8 ps ++ own1)) m m') (hc : (clear L 96 && clear L 160) = true)
    (hL : (L.all fun r ↦ Nat.ble r.2 r.1 || gcL.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true) : Held c bs buf own1 lines d1 js ps X' m' where
  body := ⟨_, hb⟩
  stay := h.stay.more hs (sub_cons _ _) hL
  len := h.len
  range := h.range
  nodup := h.nodup
  ptrs i hi := ((hs.held (.inr ⟨_, List.mem_cons_of_mem _ h.fits, rfl, Nat.le_refl _⟩) : Eqs _ _ ps.1 (8 * ps.2)).sub (by have := h.len; rw [List.length_map] at hi; omega)).usize (h.ptrs i hi)
  cap := hs.fw h.cap (Bool.and_eq_true_iff.mp hc).1 (by decide)
  ptr := hs.fw h.ptr (Bool.and_eq_true_iff.mp hc).2 (by decide)

/-- **The sorted block `i`**, as a walk reads it. -/
theorem Held.src (S : Src bs buf T own1 d1) (C : GrpCtx k Sr c bs buf own1 d1 s0) (h : Held c bs buf own1 lines d1 js ps X m) {i : Nat} (hi : i < js.length) : SrcAt m.dmem own1 (blkPtr buf js i) (T (js.getD i 0)) ((blksOf bs js).getD i default) := by
  have hj := h.range _ (getD_mem hi)
  rw [blksOf_getD hi]
  have hsz := C.size
  have he : Eqs d1.dmem m.dmem (off buf.1 (88 * js.getD i 0)) 88 := (h.stay.held (.inr ⟨_, List.mem_cons_of_mem _ C.mem, rfl, Nat.le_refl _⟩) : Eqs _ _ buf.1 (88 * buf.2)).sub (by omega)
  exact ⟨ProverAsm.Bus.X64.Balance.Steps.lb_agree (S.at_ _ hj) he (Eqs.ofOwn h.stay.own (held_vb (b := T (js.getD i 0)) (n := 48) (fun x hx ↦ List.mem_cons_of_mem _ ((S.terms _ hj).2 x hx)) (S.terms _ hj).1)), (S.terms _ hj).1, (S.terms _ hj).2, S.onto _ hj, C.block hj fun _ h ↦ h⟩

omit [Host] in
theorem SrcAt.mono {d : DataMem} {a : BitVec 64} {tb : BitVec 64 × Nat} {b : LeafBlock} (h : SrcAt d own a tb b) (ho : ∀ x ∈ own, x ∈ own0) : SrcAt d own0 a tb b :=
  ⟨h.at_, h.le, fun x hx ↦ ho x (h.held x hx), h.onto, let ⟨h1, x, h2, h3⟩ := h.part; ⟨h1, x, ho x h2, h3⟩⟩

/-- A step that leaves `filled`. -/
theorem Fil.keep (h : Fil c bs buf own1 lines d1 js ps fb ft fs X m) {σ'' : RtState} {L : List (Nat × Nat)} (hb : Body c σ'' lines (X' ++ lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1)) 0 m') (hs : Stay c L ((balancePs c.m0, 288) :: (lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1))) m m')
    (hc : (clear L 96 && clear L 160) = true) (hc' : clear L 2080 24 = true) (hL : (L.all fun r ↦ Nat.ble r.2 r.1 || gcL.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true) : Fil c bs buf own1 lines d1 js ps fb ft fs X' m' where
  held := h.held.keep hb ⟨hs.fr, hs.own.sub (sub_cons _ _)⟩ hc hL
  at_ := leafBlocks_same h.at_ (hs.eqs hc' (by decide)) hs.own fun _ hx ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hx)
  pos := h.pos

theorem Win.keep {j : Nat} (h : Win c bs buf own1 lines d1 js ps fb ft j X m) {σ'' : RtState} {L : List (Nat × Nat)} (hb : Body c σ'' lines (X' ++ lbBlocks fb ft ((filledOf (blksOf bs js)).take (j + 1)).length ++ (vb 8 ps ++ own1)) 0 m')
    (hs : Stay c L ((balancePs c.m0, 288) :: (lbBlocks fb ft ((filledOf (blksOf bs js)).take (j + 1)).length ++ (vb 8 ps ++ own1))) m m') (hc : (clear L 96 && clear L 160) = true) (hc' : clear L 2080 24 = true) (hc2 : (clear L 104 && clear L 608) = true)
    (hL : (L.all fun r ↦ Nat.ble r.2 r.1 || gcL.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true) : Win c bs buf own1 lines d1 js ps fb ft j X' m' :=
  ⟨h.fil.keep hb hs hc hc' hL, h.range, hs.fw h.pair (Bool.and_eq_true_iff.mp hc2).1 (by decide), hs.fw h.left (Bool.and_eq_true_iff.mp hc2).2 (by decide)⟩

/-- Parts of two held blocks are apart. -/
theorem two_apart (hb : Body c σ' lines own 0 m) {b b' : BitVec 64 × Nat} (hm : b ∈ own) (hm' : b' ∈ own) (hne : b ≠ b') {o n o' n' : Nat} (h0 : 0 < n) (h0' : 0 < n') (h : o + n ≤ b.2) (h' : o' + n' ≤ b'.2) : Apart (off b.1 o) n (off b'.1 o') n' := by
  have hw : ∀ x ∈ own, NoWrap x.1 x.2 := fun _ hx ↦ (ProverAsm.Whir.Open.own_live hb.call hx).2.1
  have part : ∀ {x : BitVec 64 × Nat} {o n : Nat}, x ∈ own → 0 < n → o + n ≤ x.2 → NoWrap (off x.1 o) n ∧ ∀ q, InRange (off x.1 o) n q → InRange x.1 x.2 q := fun {x o n} hx h0 h ↦ by
    have w := hw x hx
    have w' := w
    unfold NoWrap at w'
    have e1 : (off x.1 o).toNat = x.1.toNat + o := toNat_add_ofNat _ _ (by omega)
    have w2 : NoWrap (off x.1 o) n := by unfold NoWrap; omega
    exact ⟨w2, fun q hq ↦ by
      have := (NativeRustcX64.Sym.inRange_iff w2).mp hq
      exact (NativeRustcX64.Sym.inRange_iff w).mpr (by omega)⟩
  obtain ⟨w1, s1⟩ := part hm h0 h
  obtain ⟨w2, s2⟩ := part hm' h0' h'
  exact Fragment.apart_of_disjoint h0 h0' w1 w2 fun q hq hq' ↦ hne (ProverAsm.Whir.Open.own_eq hb.call hm hm' (s1 q hq) (s2 q hq'))

/-- **A byte that the leaf leaves** in a region. -/
theorem Walk.byte {rs : List (BitVec 64 × Nat)} {A : Cut2} {g : Nat → BitVec 64} {lf : Leaf} {st2 : MachineState} (W : Walk k c own σ' lines rs A g st) (hl : lf.Holds (A.envAt k g st.data) k st2) {r o : Nat} {v : Sym} (h : hasByte r o v lf = true) (ho : 8 ≤ o + 8 * r)
    (hr : o < ((A.regions g).getD r (0, 0)).2) : st2.data.dmem.get? (adr c rs r o) = some (Sym.byteOf (v.eval (A.envAt k g st.data)) 0) := by
  have hr' : r < (A.regions g).length := by
    rcases Nat.lt_or_ge r (A.regions g).length with h | h
    · exact h
    · rw [List.getD_eq_default _ _ h] at hr
      exact absurd hr (Nat.not_lt_zero _)
  rw [List.getD_eq_getElem _ _ hr'] at hr
  have hb : (A.envAt k g st.data).regions[r]? = some ((A.regions g)[r].1, (A.regions g)[r].2) := List.getElem?_eq_getElem hr'
  have e : (A.envAt k g st.data).base r = (A.regions g)[r].1 := Env.base_eq hb
  have := hl.1.withKnownMemory.mem r _ _ hb o hr
  rw [← e, W.adr_eq ho] at this
  rw [this]
  unfold memByte
  rw [beq_iff_eq.mp h]

/-- The flag `onto` of the block in region 1 is clear. -/
theorem onto_zero {env : Env} {b : LeafBlock} {p : BitVec 64} (h : LeafBlockAt env.mem0 (env.base 1) p b) (ho : b.onto = false) : ontoS.eval env = 0 := by
  have h80 := h.2.2.2.2.2.2
  rw [ho] at h80
  simp only [ontoS, Sym.eval]
  rw [Env.load_of_bytesAt (bs := [0]) (n := 1) rfl h80]
  decide

/-- A part of one of the blocks `own1` is apart from another held block. -/
theorem PartOf.apart {r b : BitVec 64 × Nat} (h : PartOf own1 r) (hb : Body c σ' lines own 0 m) (ho : ∀ x ∈ own1, x ∈ own ∧ x ≠ b) (hm : b ∈ own) {o n : Nat} (h0 : 0 < n) (hn : o + n ≤ b.2) : Apart r.1 r.2 (off b.1 o) n := by
  obtain ⟨h1, x, hx, o', e, h2⟩ := h
  rw [e]
  exact two_apart hb (ho x hx).1 hm (ho x hx).2 h1 h0 h2 hn

omit [Host] in
theorem vb_pos {n : Nat} {b : BitVec 64 × Nat} (h : b.2 ≠ 0) : vb n b = [(b.1, n * b.2)] := ite_eq_right h

omit [Host] in
theorem getD_term {ts : Array Term} {k : Nat} (h : k < ts.size) : ts.getD k default = ts[k] := by simp [Array.getD, h]

theorem add1_nat {env : Env} {v : Sym} {n : Nat} (h : v.eval env = BitVec.ofNat 64 n) : (add1 v).eval env = BitVec.ofNat 64 (n + 1) := by
  rw [add1_eval, h, BitVec.ofNat_add]

theorem add48_eval {env : Env} {v : Sym} {x : BitVec 64} (h : v.eval env = x) : (add48 v).eval env = 48#64 + x := by
  simp only [add48, Sym.eval, h, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq]

/-- A pointer's word. -/
theorem pw {env : Env} {d : DataMem} {a p : BitVec 64} {s : Sym} (h : WordAt d a 8 p.toNat) (e : s.eval env = p) : WordAt d a 8 (s.eval env).toNat := by rw [e]; exact h

theorem x48_eval {env : Env} {v : Sym} {n : Nat} (h : v.eval env = BitVec.ofNat 64 n) : (x48 v).eval env = BitVec.ofNat 64 (48 * n) := by
  simp only [x48, Sym.eval, h, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq, ProverAsm.Bus.X64.LayoutOf.DyingNext.mul_eq, shl4]
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1
  omega

theorem m48_eval {env : Env} {v : Sym} {n : Nat} (h : v.eval env = BitVec.ofNat 64 n) : (m48 v).eval env = BitVec.ofNat 64 (48 * n) := by
  simp only [m48, Sym.eval, h, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq, ProverAsm.Bus.X64.LayoutOf.DyingNext.mul_eq]
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, shl4]
  congr 1
  omega

omit [Host] in
/-- The header of a `Vec` at `o` of the frame. -/
theorem vecOf_words {o len : Nat} {b : BitVec 64 × Nat} (h0 : FW c m o b.2) (h1 : FW c m (o + 8) b.1.toNat) (h2 : FW c m (o + 16) len) (hl : len ≤ b.2) (hc : b.2 < 2 ^ 63) (hp : b.1 ≠ 0 ∧ b.1.toNat % 8 = 0) : VecOf m.dmem (bf c.m0 o) b len := by
  have u1 : UsizeAt m.dmem (off (bf c.m0 o) 8) b.1.toNat := by rw [bf_off]; exact wordU h1
  have u2 : UsizeAt m.dmem (off (bf c.m0 o) 16) len := by rw [bf_off]; exact wordU h2
  exact ⟨⟨b.2, wordU h0, u1, u2, hl, hc, hp.1, hp.2⟩, wordU h0⟩

/-- The pointers of a group, with the blocks `X` beside them, from their buffer's state. -/
theorem PtrBuf.held (h : PtrBuf c own1 lines d1 (js.map (ptrTo buf)) ps m) {σ'' : RtState} {L : List (Nat × Nat)} (hb : Body c σ'' lines (X ++ (vb 8 ps ++ own1)) 0 m') (hs : Stay c L ((balancePs c.m0, 288) :: (vb 8 ps ++ own1)) m m')
    (hL : (L.all fun r ↦ Nat.ble r.2 r.1 || gcL.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true) (hr : ∀ j ∈ js, j < bs.length) (hn : js.Nodup) (h1 : FW c m' 96 ps.2) (h2 : FW c m' 160 ps.1.toNat) : Held c bs buf own1 lines d1 js ps X m' where
  body := ⟨_, hb⟩
  stay := h.stay.more hs (sub_cons _ _) hL
  len := by have := h.len; rwa [List.length_map] at this
  range := hr
  nodup := hn
  ptrs i hi := ((hs.held (.inr ⟨_, List.mem_cons_of_mem _ h.fits, rfl, Nat.le_refl _⟩) : Eqs _ _ ps.1 (8 * ps.2)).sub (by have := h.len; omega)).usize (h.ptrs i hi)
  cap := h1
  ptr := h2

/-- **The terms `ts` are copied** from the held block at `p` to the new block at `q` (the call of `memcpy` at `i`). -/
theorem copy_terms (C : GrpCtx k Sr c bs buf own1 d1 s0) (hL : FilLib c Sr) {i ret : Nat} {r1 r2 : Reg64} {ks : List Reg64} {p q : BitVec 64} {N : Nat} {ts : Array Term} (hok : walkOk flCuts (flG i ret r1 r2) (flGLf ret ks) = true) (hks : ks.all calleeSaved = true)
    (hb : Body c σ' lines ((q, 48 * ts.size) :: own) 0 st.data) (hp : (p, 48 * N) ∈ own) (hN : ts.size ≤ N) (h0 : 0 < ts.size) (eax : reg st.data .rax = q) (e1 : reg st.data r1 = p) (e2 : reg st.data r2 = BitVec.ofNat 64 (48 * ts.size)) (ht : TermsIn st.data.dmem p ts)
    (hpc : st.pc = Host.addrOf (k + i)) (hs : Reaches s0 st)
    (cont : ∀ st2, st2.pc = Host.addrOf (k + ret) → Body c σ' lines ((q, 48 * ts.size) :: own) 0 st2.data → Stay c [] ((balancePs c.m0, 288) :: own) st.data st2.data → (∀ r ∈ ks, reg st2.data r = reg st.data r) → TermsIn st2.data.dmem q ts → Reaches s0 st2 →
      Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have hS := C.stack
  have hl := ProverAsm.Whir.Open.own_live hb.call (b := (q, 48 * ts.size)) List.mem_cons_self
  have hl2 := hl.2.2.2.1
  simp only at hl2
  have hnd := (List.nodup_cons.mp (ProverAsm.Whir.Open.own_nodup hb.call)).1
  have W := walkG (l := "memcpy") (by decide +kernel) (i := i) (ret := ret) (rsN := []) (regs := [(.rax, .var 19), (r1, .var 20), (r2, .var 21)]) (words := []) (al := []) (os := []) (vs := [gotAddr "memcpy", q, p, BitVec.ofNat 64 (48 * ts.size)])
    C.entry C.placed (by omega) hb hpc rfl (fun _ h ↦ absurd h List.not_mem_nil) .nil ⟨rv eax, rv e1, rv e2, trivial⟩ trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  refine W.go hok hs fun lf st1 hlf hl1 hs1 ↦ ?_
  simp only [flGLf, Bool.and_eq_true] at hlf
  obtain ⟨⟨⟨l1, l2⟩, l3⟩, l4⟩ := hlf
  obtain ⟨p1, p2, b1, t1, r1'⟩ := W.calls hl1 l1 (by decide)
  refine b1.memcpy (n := 48 * ts.size) (x := (q, 48 * ts.size)) (y := (p, 48 * N)) hL.cpy C.entry (by omega) p1 List.mem_cons_self (List.mem_cons_of_mem _ hp) (fun e ↦ hnd (e ▸ hp)) ((regIs_eval hl1 l2).trans var_eval) ((regIs_eval hl1 l3).trans var_eval)
    (by rw [(regIs_eval hl1 l4).trans var_eval]; exact nat64 (by omega)) (by omega) (Nat.le_refl _) (by simp only; omega) hs1 fun st2 p3 b2 t2 r2' mv s2 ↦ ?_
  have t1' : Stay c [] ((balancePs c.m0, 288) :: (q, 48 * ts.size) :: own) st.data st1.data := ⟨t1.fr.mono (by decide), t1.own⟩
  have e1' : Eqs st.data.dmem st1.data.dmem p (48 * N) := t1'.held (.inr ⟨(p, 48 * N), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp), rfl, Nat.le_refl _⟩)
  exact cont st2 (p3.trans p2) b2 (Stay.more ⟨t1'.fr, t1'.own.sub (sub_cons [_] _)⟩ (t2 own fun b hx ↦ ⟨List.mem_cons_of_mem _ hx, fun e ↦ hnd (e ▸ hx)⟩) (fun _ h ↦ h) (by decide))
    (fun r hr ↦ (r2' r (List.all_eq_true.mp hks r hr)).trans (r1' r hr)) ((ht.move (Eqs.moved (e1'.mono (by omega)))).move mv) s2

end

#guard_axioms copy_terms
#guard_axioms lbBlocks_push

end

end ProverAsm.Bus.X64.Balance.CutState
