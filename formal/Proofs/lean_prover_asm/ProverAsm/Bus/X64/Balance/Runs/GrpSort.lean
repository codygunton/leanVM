module

public import ProverAsm.Bus.X64.Balance.Runs.GrpPtrs
public import ProverAsm.Model.Bus.Leaves.Tasks
public import ProverAsm.Model.Sort.Order
import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.Balance.Call
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# A group's blocks in `leaf::prove_balance`: their pointers sorted (directives 1877 to 1884)

`BlockSorts`: what the two stable sorts of pointers to `LeafBlock`s give. `ptrs_sorted`: from all pointers in the buffer (1877) to the sorted ones (1884), whose blocks are the model's `sortedOf`.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Rows ProverAsm.Contract.Sort
open ProverAsm.Statement.RawVec
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Bus.Leaves (LeafBlock sortedOf)
open ProverAsm.Model.Sort (stableSort)

/-- The values at the ghosts of a walk. -/
local macro "ev" l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Sym.eval, env_vars, pG_18, pG_19, pG_20, pG_21, pG_22, pG_23, pG_24, pG_25, pG_26, pG_27, pG_28, pG_29, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq, ProverAsm.Bus.X64.LayoutOf.DyingNext.mul_eq] $(l)?)

@[expose] public section

/-- **The two stable sorts of pointers to `LeafBlock`s return**, for at most `201` pointers. -/
structure BlockSorts [Host] (rt : Runtime) (Sr : Nat) : Prop where
  few : ∀ ps key, ps.length ≤ 201 → SortReturns insertionBlocksLabel rt Sr UsizeAt 8 2 (fun σ m ↦ OffsetsAt σ Sr m (reg m .rdi) ps key) (· = stableSort key ps) ps
  many : ∀ ps key, ps.length ≤ 201 → SortReturns driftsortBlocksLabel rt Sr UsizeAt 8 21 (fun σ m ↦ OffsetsAt σ Sr m (reg m .rdi) ps key) (· = stableSort key ps) ps

/-- The `offset`s of the blocks `bs`, in their buffer. -/
def Offs (d : DataMem) (p : BitVec 64) (bs : List LeafBlock) : Prop := ∀ j (h : j < bs.length), UsizeAt d (off (off p (88 * j)) 32) bs[j].offset

/-- **The sorted pointers** `js` (directive 1884): the capacity at `96`, the address at `160`, the number at `608`. -/
structure Sorted1 [Kraken.Labels] (c : Call) (bs : List LeafBlock) (buf : BitVec 64 × Nat) (own1 : List (BitVec 64 × Nat)) (lines : Nat → BitVec 64 × Nat) (d1 : MachineData) (sh : Nat × Nat) (js : List Nat) (ps : BitVec 64 × Nat) (m : MachineData) : Prop where
  at_ : PtrBuf c own1 lines d1 (js.map (ptrTo buf)) ps m
  range : ∀ j ∈ js, j < bs.length
  nodup : js.Nodup
  sorted : js.map (bs.getD · default) = sortedOf bs sh
  cap : FW c m 96 ps.2
  ptr : FW c m 160 ps.1.toNat
  count : FW c m 608 js.length

end

public section

/-- The blocks of the shape, by their places. -/
theorem refTo_map (bs : List LeafBlock) (sh : Nat × Nat) : (refTo bs sh bs.length).map (bs.getD · default) = bs.filter fun b ↦ (b.kappa, b.rows) = sh := by
  have e : bs = (List.range bs.length).map (bs.getD · default) := by
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h1]
  conv => rhs; rw [e]
  rw [List.filter_map]
  rfl

theorem map_stableSort {α β : Type} (f : α → β) (key : β → Nat) (key' : α → Nat) (xs : List α) (h : ∀ x ∈ xs, key (f x) = key' x) : stableSort key (xs.map f) = (stableSort key' xs).map f := by
  unfold stableSort
  exact (List.map_mergeSort fun a ha b hb ↦ by rw [h a ha, h b hb]).symm

/-- The blocks of the pointers sorted by offset are the model's. -/
theorem sorted_refs (bs : List LeafBlock) (sh : Nat × Nat) : (stableSort (fun j ↦ (bs.getD j default).offset) (refTo bs sh bs.length)).map (bs.getD · default) = sortedOf bs sh := by
  rw [← map_stableSort (fun j ↦ bs.getD j default) (fun b ↦ b.offset) _ _ fun _ _ ↦ rfl, refTo_map]
  rfl

section
variable [Host] {k Sr : Nat} {c : Call} {bs : List LeafBlock} {buf ps : BitVec 64 × Nat} {own1 : List (BitVec 64 × Nat)} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat} {d1 m m' : MachineData} {j : Nat} {σ' : RtState} {xs ys : List Nat} {sh : Nat × Nat}
  {R : MachineState → Prop}

theorem ptrTo_nat (C : GrpCtx k Sr c bs buf own1 d1 s0) {own : List (BitVec 64 × Nat)} (hb : Body c σ' lines own 0 m) (ho : ∀ b ∈ own1, b ∈ own) (hj : j < bs.length) : ptrTo buf j = buf.1.toNat + 88 * j ∧ ptrTo buf j < 2 ^ 64 := by
  have hw := C.wrap hb ho
  have e1 : (off buf.1 (88 * j)).toNat = buf.1.toNat + 88 * j := toNat_add_ofNat _ _ (by omega)
  exact ⟨e1, by rw [show ptrTo buf j = _ from e1]; omega⟩

omit [Host] in
theorem refTo_lt {bs : List LeafBlock} {sh : Nat × Nat} : ∀ j ∈ refTo bs sh bs.length, j < bs.length := fun _ h ↦ List.mem_range.mp (List.mem_filter.mp h).1

/-- **A part of a held block**, for a callee. -/
theorem Body.seen_part {n : Nat} {own : List (BitVec 64 × Nat)} (hE : AtEntry c) (hb : Body c σ' lines own 8 m) (hn : n + 2464 ≤ c.S) {b : BitVec 64 × Nat} (hm : b ∈ own) {o k : Nat} (hk : 0 < k) (ho : o + k ≤ b.2) : Fit σ' m n (off b.1 o, k) := by
  have f := hb.seen_own hE hn hm (k := b.2) (by omega) (Nat.le_refl _)
  have hw : NoWrap b.1 b.2 := f.off.1
  have hw' := hw
  unfold NoWrap at hw'
  have e1 : (off b.1 o).toNat = b.1.toNat + o := toNat_add_ofNat _ _ (by omega)
  have w2 : NoWrap (off b.1 o) k := by unfold NoWrap; omega
  have sub : ∀ q, InRange (off b.1 o) k q → InRange b.1 b.2 q := fun q hq ↦ by
    have := (NativeRustcX64.Sym.inRange_iff w2).mp hq
    exact (NativeRustcX64.Sym.inRange_iff hw).mpr (by omega)
  refine ⟨hk, ⟨w2, ProverAsm.Runtime.Fragment.apart_of_disjoint hk (by omega) w2 (hb.stack_wrap hE hn) fun q hq hx ↦ not_inRange_of_apart f.off.2 f.off.1 (hb.stack_wrap hE hn) hx (sub q hq)⟩, fun q hq ↦ f.own q (sub q hq),
    fun l hl i hi hx ↦ f.got l hl i hi (sub _ hx), fun i hi ↦ ?_⟩
  have := f.map (o + i) (by simp only at hi ⊢; omega)
  simp only at this ⊢
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact this

/-- **What the sort of the pointers asks** of the blocks that they lead to. -/
theorem offsets_at (C : GrpCtx k Sr c bs buf own1 d1 s0) (hoff : Offs d1.dmem buf.1 bs) (h : PtrBuf c own1 lines d1 ((refTo bs sh bs.length).map (ptrTo buf)) ps m) (hb : Body c σ' lines (vb 8 ps ++ own1) 0 m) {m' : MachineData} (hb' : Body c σ' lines (vb 8 ps ++ own1) 8 m')
    (hs : Stay c [] ((balancePs c.m0, 288) :: (vb 8 ps ++ own1)) m m') {key : Nat → Nat} (hkey : ∀ j < bs.length, key (ptrTo buf j) = (bs.getD j default).offset) (hdi : reg m' .rdi = ps.1) :
    OffsetsAt σ' Sr m' (reg m' .rdi) ((refTo bs sh bs.length).map (ptrTo buf)) key := by
  have hS := C.stack
  have hl := h.len
  have hsz := C.size
  refine ⟨List.pairwise_map.mpr ((List.pairwise_lt_range.filter _).imp_of_mem fun {a b} ha hb0 hab ↦ ?_), fun q hq ↦ ?_⟩
  · rw [(ptrTo_nat C hb (fun _ h ↦ List.mem_append_right _ h) (refTo_lt a ha)).1, (ptrTo_nat C hb (fun _ h ↦ List.mem_append_right _ h) (refTo_lt b hb0)).1]
    omega
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    have hj := refTo_lt j hj
    have e1 : BitVec.ofNat 64 (ptrTo buf j) = off buf.1 (88 * j) := by rw [ptrTo, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have e2 : (off buf.1 (88 * j)) = off buf.1 (88 * j) := rfl
    rw [e1, hdi, hkey j hj, List.getD_eq_getElem _ _ hj]
    have hm : (buf.1, 88 * buf.2) ∈ vb 8 ps ++ own1 := List.mem_append_right _ C.mem
    have hh : Eqs d1.dmem m.dmem buf.1 (88 * buf.2) := h.stay.held (.inr ⟨_, List.mem_cons_of_mem _ C.mem, rfl, Nat.le_refl _⟩)
    have hh' : Eqs m.dmem m'.dmem buf.1 (88 * buf.2) := hs.held (.inr ⟨_, List.mem_cons_of_mem _ hm, rfl, Nat.le_refl _⟩)
    have f1 := hb'.seen_own (n := Sr) C.entry (by omega) h.fits (k := 8 * ((refTo bs sh bs.length).map (ptrTo buf)).length) (by omega) (by simp only; omega)
    have f2 := hb'.seen_part (n := Sr) C.entry (by omega) hm (o := 88 * j + 32) (k := 8) (by decide) (by simp only; omega)
    rw [off_add]
    have hv := hoff j hj
    rw [off_add] at hv
    refine ⟨(hh'.sub (by omega)).usize ((hh.sub (by omega)).usize hv), fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨f1.off, fun j hj ↦ f1.own _ (inRange_lt' hj), f1.got⟩
      · obtain rfl := List.mem_singleton.mp hr
        exact ⟨f2.off, fun j hj ↦ f2.own _ (inRange_lt' hj), f2.got⟩
    · obtain rfl := List.mem_singleton.mp hr
      have w1 : NoWrap ps.1 (8 * ((refTo bs sh bs.length).map (ptrTo buf)).length) := by have : ps.1.toNat + 8 * ps.2 < 2 ^ 64 := (ProverAsm.Whir.Open.own_live hb.call h.fits).2.2.2.2.2; unfold NoWrap; omega
      have w3 := (ProverAsm.Whir.Open.own_live hb.call hm).2.1
      have w3' : buf.1.toNat + 88 * buf.2 ≤ 2 ^ 64 := w3
      have e3 : (off buf.1 (88 * j + 32)).toNat = buf.1.toNat + (88 * j + 32) := toNat_add_ofNat _ _ (by omega)
      have w2 : NoWrap (off buf.1 (88 * j + 32)) 8 := by unfold NoWrap; omega
      refine ProverAsm.Runtime.Fragment.apart_of_disjoint (by simp only; omega) (Nat.zero_lt_succ 7) w1 w2 fun q hq hq' ↦ ?_
      have hne := (h.others _ C.mem).2
      refine hne (ProverAsm.Whir.Open.own_eq hb.call hm h.fits (q := q) ?_ (Nat.lt_of_lt_of_le hq (by simp only; omega)))
      have := (NativeRustcX64.Sym.inRange_iff w2).mp hq'
      exact (NativeRustcX64.Sym.inRange_iff w3).mpr (by simp only; omega)

/-- A call of a sort of the pointers, and its return. -/
theorem ptrs_call (C : GrpCtx k Sr c bs buf own1 d1 s0) (hoff : Offs d1.dmem buf.1 bs) {l : Label} {i n0 : Nat} (hsort : ∀ ps key, ps.length ≤ 201 → SortReturns l c.rt Sr UsizeAt 8 n0 (fun σ m ↦ OffsetsAt σ Sr m (reg m .rdi) ps key) (· = stableSort key ps) ps)
    (h : PtrBuf c own1 lines d1 ((refTo bs sh bs.length).map (ptrTo buf)) ps m) (w1 : FW c m 96 ps.2) (w2 : FW c m 160 ps.1.toNat) (w3 : FW c m 608 (refTo bs sh bs.length).length) (hb0 : Body c σ' lines (vb 8 ps ++ own1) 0 m) (hb : Body c σ' lines (vb 8 ps ++ own1) 8 st.data)
    (t1 : Stay c [] ((balancePs c.m0, 288) :: (vb 8 ps ++ own1)) m st.data) (hpc : st.pc = Kraken.label! l) (hret : retOf st.data = Host.addrOf (k + i)) (hdi : reg st.data .rdi = ps.1) (hsi : (reg st.data .rsi).toNat = (refTo bs sh bs.length).length) (h0 : n0 ≤ (refTo bs sh bs.length).length)
    (hs : Reaches s0 st) (cont : ∀ js st2, Sorted1 c bs buf own1 lines d1 sh js ps st2.data → st2.pc = Host.addrOf (k + i) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have hS := C.stack
  have hlen := h.len
  have hle : ((refTo bs sh bs.length).map (ptrTo buf)).length ≤ 201 := by rw [List.length_map]; exact (refTo_le _ _ _).trans C.few
  have hkey : ∀ j < bs.length, (fun q ↦ (bs.getD ((q - buf.1.toNat) / 88) default).offset) (ptrTo buf j) = (bs.getD j default).offset := fun j hj ↦ by
    simp only [(ptrTo_nat C hb0 (fun _ h ↦ List.mem_append_right _ h) hj).1]
    congr 2
    omega
  have hx : ElemsAt UsizeAt 8 st.data.dmem ps.1 ((refTo bs sh bs.length).map (ptrTo buf)) := fun i hi ↦ ((t1.held (.inr ⟨_, List.mem_cons_of_mem _ h.fits, rfl, Nat.le_refl _⟩) : Eqs _ _ ps.1 (8 * ps.2)).sub (by omega)).usize (h.ptrs i hi)
  have hX := offsets_at (key := fun q ↦ (bs.getD ((q - buf.1.toNat) / 88) default).offset) C hoff h hb0 hb t1 hkey hdi
  refine hb.sorts (b := (ps.1, 8 * ps.2)) (hsort _ _ hle) hX C.entry (by omega) hpc h.fits hdi (by rw [hsi, List.length_map]) hx (by rw [List.length_map]; exact h0) (by omega) (by simp only; omega) hs fun σ2 st2 ys p1 b2 t2 r2 e2 q1 q2 s2 ↦ ?_
  rw [map_stableSort (ptrTo buf) _ (fun j ↦ (bs.getD j default).offset) _ fun j hj ↦ hkey j (refTo_lt j hj)] at q2
  have hst := h.stay.more t1 (sub_cons _ _) (by decide)
  have t2 := t2 own1 h.others
  have hl : (stableSort (fun j ↦ (bs.getD j default).offset) (refTo bs sh bs.length)).length = (refTo bs sh bs.length).length := List.length_mergeSort _
  refine cont (stableSort (fun j ↦ (bs.getD j default).offset) (refTo bs sh bs.length)) st2 ⟨⟨⟨_, b2⟩, hst.more t2 (fun _ h ↦ h) (by decide), ?_, h.buf, by rw [← q2]; exact e2⟩, fun j hj ↦ refTo_lt j (List.mem_mergeSort.mp hj), (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_range.filter _), sorted_refs bs sh, t2.fw (t1.fw w1 (by decide) (by decide)) (by decide) (by decide), t2.fw (t1.fw w2 (by decide) (by decide)) (by decide) (by decide), ?_⟩
    (p1.trans hret) s2
  · rw [List.length_map, hl]
    rw [List.length_map] at hlen
    exact hlen
  · rw [hl]
    exact t2.fw (t1.fw w3 (by decide) (by decide)) (by decide) (by decide)

/-- **The pointers sorted** (1877 to 1884). -/
theorem ptrs_sorted (C : GrpCtx k Sr c bs buf own1 d1 s0) (hoff : Offs d1.dmem buf.1 bs) (hsorts : BlockSorts c.rt Sr) (h : CollEnd c bs buf own1 lines d1 sh ps st.data) (hpc : st.pc = Host.addrOf (k + 1877)) (hs : Reaches s0 st)
    (cont : ∀ js st2, Sorted1 c bs buf own1 lines d1 sh js ps st2.data → st2.pc = Host.addrOf (k + 1884) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  obtain ⟨σ1, hb⟩ := h.at_.body
  have hlen := h.at_.len
  rw [List.length_map] at hlen
  have hle : (refTo bs sh bs.length).length ≤ 201 := (refTo_le _ _ _).trans C.few
  have nx : (BitVec.ofNat 64 (refTo bs sh bs.length).length).toNat = (refTo bs sh bs.length).length := by rw [BitVec.toNat_ofNat]; omega
  have W := walkL (i := 1877) (ret := 0) (regs := []) (words := [Whir.Rec.Kit.fw 272 (.var 18), Whir.Rec.Kit.fw 280 (.var 19), Whir.Rec.Kit.fw 608 (.var 20)]) (vs := [BitVec.ofNat 64 ps.2, ps.1, BitVec.ofNat 64 (refTo bs sh bs.length).length]) hE C.placed (by omega) hb hpc trivial
    ⟨⟨rfl, by decide, Nat.zero_le _, wv (wn h.cap)⟩, ⟨rfl, by decide, Nat.zero_le _, wv h.ptr⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn h.count)⟩, trivial⟩
  refine W.go grL_walk hs fun lf st1 hlf hl hs1 ↦ ?_
  simp only [grLLf, Bool.and_eq_true] at hlf
  obtain ⟨⟨⟨l1, w1⟩, w2⟩, hlf⟩ := hlf
  obtain ⟨b1, t1, -⟩ := W.still hl l1 (by decide)
  have w1 := W.word hl w1 (by decide) (Nat.zero_le _)
  have w2 := W.word hl w2 (by decide) (Nat.zero_le _)
  ev at w1 w2
  rw [word_nat h.cap] at w1
  have w3 := t1.fw h.count (by decide) (by decide)
  have at1 := h.at_.keep b1 t1 (by decide)
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hlf
  rcases hlf with ⟨m1, m2⟩ | ⟨m1, m2⟩
  · have h2 := ge_true (has_eval m2 hl.2.1)
    ev at h2
    rw [nx] at h2
    have h2 : ¬ (refTo bs sh bs.length).length < 2 := h2
    have W1 := walkL (i := 2244) (ret := 2250) (regs := []) (words := [Whir.Rec.Kit.fw 160 (.var 18), Whir.Rec.Kit.fw 608 (.var 19)]) (vs := [ps.1, BitVec.ofNat 64 (refTo bs sh bs.length).length]) hE C.placed (by omega) b1 (at_pc hl (beq_iff_eq.mp m1)) trivial
      ⟨⟨rfl, by decide, Nat.zero_le _, wv w2⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn w3)⟩, trivial⟩
    -- The jump back to 1884 after each sort.
    refine W1.go grM_walk hs1 fun lf2 st2 hlf2 hl2 hs2 ↦ ?_
    simp only [grMLf, grSLf, atStill, Bool.or_eq_true, Bool.and_eq_true] at hlf2
    rcases hlf2 with ⟨⟨q1, q2⟩, q3⟩ | ⟨⟨⟨q1, q2⟩, q3⟩, q4⟩
    · have h3 := ge_true (has_eval q3 hl2.2.1)
      ev at h3
      rw [nx] at h3
      have h3 : ¬ (refTo bs sh bs.length).length < 21 := h3
      obtain ⟨b2, t2, -⟩ := W1.still hl2 q2 (by decide)
      have w1 := t2.fw w1 (by decide) (by decide)
      have w2 := t2.fw w2 (by decide) (by decide)
      have w3 := t2.fw w3 (by decide) (by decide)
      have W2 := walkL (i := 2251) (ret := 2255) (regs := []) (words := [Whir.Rec.Kit.fw 160 (.var 18), Whir.Rec.Kit.fw 608 (.var 19)]) (vs := [ps.1, BitVec.ofNat 64 (refTo bs sh bs.length).length]) hE C.placed (by omega) b2 (at_pc hl2 (beq_iff_eq.mp q1)) trivial
        ⟨⟨rfl, by decide, Nat.zero_le _, wv w2⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn w3)⟩, trivial⟩
      refine W2.go grM2_walk hs2 fun lf3 st3 hlf3 hl3 hs3 ↦ ?_
      simp only [grSLf, Bool.and_eq_true] at hlf3
      obtain ⟨⟨u1, u2⟩, u3⟩ := hlf3
      obtain ⟨p1, p2, b3, t3, -⟩ := W2.calls hl3 u1 (by decide)
      refine ptrs_call C hoff hsorts.many (at1.keep b2 t2 (by decide)) w1 w2 w3 b2 b3 ⟨t3.fr.mono (by decide), t3.own⟩ p1 p2 (by rw [regIs_eval hl3 u3]; ev) (by rw [regIs_eval hl3 u2]; ev; exact nx) (by omega) hs3 fun js st4 h4 p4 s4 ↦ ?_
      obtain ⟨_, b4⟩ := h4.at_.body
      have W4 := walkL (i := 2255) (ret := 0) (regs := []) (words := []) (vs := []) hE C.placed (by omega) b4 p4 trivial trivial
      refine W4.go grN2_walk s4 fun lf5 st5 hlf5 hl5 hs5 ↦ ?_
      simp only [grNLf, atStill, Bool.and_eq_true] at hlf5
      obtain ⟨b5, t5, -⟩ := W4.still hl5 hlf5.2 (by decide)
      exact cont js st5 ⟨h4.at_.keep b5 t5 (by decide), h4.range, h4.nodup, h4.sorted, t5.fw h4.cap (by decide) (by decide), t5.fw h4.ptr (by decide) (by decide), t5.fw h4.count (by decide) (by decide)⟩ (at_pc hl5 (beq_iff_eq.mp hlf5.1)) hs5
    · obtain ⟨p1, p2, b3, t3, -⟩ := W1.calls hl2 q1 (by decide)
      refine ptrs_call C hoff hsorts.few at1 w1 w2 w3 b1 b3 ⟨t3.fr.mono (by decide), t3.own⟩ p1 p2 (by rw [regIs_eval hl2 q3]; ev) (by rw [regIs_eval hl2 q2]; ev; exact nx) (by omega) hs2 fun js st4 h4 p4 s4 ↦ ?_
      obtain ⟨_, b4⟩ := h4.at_.body
      have W4 := walkL (i := 2250) (ret := 0) (regs := []) (words := []) (vs := []) hE C.placed (by omega) b4 p4 trivial trivial
      refine W4.go grN_walk s4 fun lf5 st5 hlf5 hl5 hs5 ↦ ?_
      simp only [grNLf, atStill, Bool.and_eq_true] at hlf5
      obtain ⟨b5, t5, -⟩ := W4.still hl5 hlf5.2 (by decide)
      exact cont js st5 ⟨h4.at_.keep b5 t5 (by decide), h4.range, h4.nodup, h4.sorted, t5.fw h4.cap (by decide) (by decide), t5.fw h4.ptr (by decide) (by decide), t5.fw h4.count (by decide) (by decide)⟩ (at_pc hl5 (beq_iff_eq.mp hlf5.1)) hs5
  · -- One pointer.
    have h2 := ge_false (has_eval m2 hl.2.1)
    ev at h2
    rw [nx] at h2
    have h2 : (refTo bs sh bs.length).length < 2 := h2
    obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp (show (refTo bs sh bs.length).length = 1 by omega)
    have hsrt := sorted_refs bs sh
    rw [hj] at hsrt at1 w3
    exact cont [j] st1 ⟨at1, fun i hi ↦ refTo_lt (sh := sh) i (by rw [hj]; exact hi), List.nodup_singleton _, by rw [← hsrt, show stableSort _ [j] = [j] from List.mergeSort_singleton _], w1, w2, w3⟩ (at_pc hl (beq_iff_eq.mp m1)) hs1

end

#guard_axioms ptrs_sorted

end

end ProverAsm.Bus.X64.Balance.CutState
