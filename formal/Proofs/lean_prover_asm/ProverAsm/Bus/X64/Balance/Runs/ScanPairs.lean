module

public import ProverAsm.Bus.X64.Balance.Runs.ShapeTmpl
public import ProverAsm.Bus.X64.Balance.Runs.HeapCalls
public import ProverAsm.Bus.X64.Balance.Runs.TaskFacts
import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
import ProverAsm.Bus.X64.Balance.Runs.Levels
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The scan for the shapes in `leaf::prove_balance` (directives 1584 to 1637)

`GrpCtx` is what the groups' stretch has all along. `Scan j`: the first `j` blocks have fewer than 16 rows. `Pairs j ts`: the (height, rows) of the blocks of 16 rows or more among the first `j` are in the buffer `ts`.

- `scan_first`: from 1584 to the first pair in the buffer, by the blocks left. `pairs_all`: the other blocks, to 1637, by the blocks left.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Rows ProverAsm.Contract.Sort
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Statement.RawVec
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Bus.Leaves (LeafBlock)
open ProverAsm.Model.Sort (LexLe)

/-- The values at the ghosts of a walk. -/
local macro "ev" l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Sym.eval, env_vars, pG_18, pG_19, pG_20, pG_21, pG_22, pG_23, pG_24, pG_25, pG_26, pG_27, pG_28, pG_29, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq, ProverAsm.Bus.X64.LayoutOf.DyingNext.mul_eq] $(l)?)

@[expose] public section

/-- The heights and the real rows of the blocks `bs`, in their buffer. -/
def Heads (d : DataMem) (p : BitVec 64) (bs : List LeafBlock) : Prop := ∀ j (h : j < bs.length), UsizeAt d (off (off p (88 * j)) 40) bs[j].kappa ∧ UsizeAt d (off (off p (88 * j)) 48) bs[j].rows

/-- **What the groups' stretch has all along**: `bs` the sides' blocks, in the buffer `buf`; `own0` the blocks held at its start, whose memory is `d0`. -/
structure GrpCtx [Host] (k Sr : Nat) (c : Call) (bs : List LeafBlock) (buf : BitVec 64 × Nat) (own0 : List (BitVec 64 × Nat)) (d0 : MachineData) (s0 : MachineState) : Prop where
  entry : AtEntry c
  placed : Placed balanceCode k
  jobs : ∃ calls, leafJobAllocs calls
  core : ∃ k', Placed ProverX64V3Clmul.Runtime.ReserveCore.code k'
  grow : ∃ k', Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code k'
  malloc : MallocSpec c.rt Sr
  realloc : ReallocSpec c.rt Sr
  sortFew : ∀ xs, xs.length ≤ 201 → SortReturns insertionUULabel c.rt Sr PairAt 16 2 (fun _ _ ↦ True) (List.Pairwise LexLe) xs
  sortMany : ∀ xs, xs.length ≤ 201 → SortReturns ipnsortUULabel c.rt Sr PairAt 16 21 (fun _ _ ↦ True) (List.Pairwise LexLe) xs
  stack : Sr + 2592 ≤ c.S
  mem : (buf.1, 88 * buf.2) ∈ own0
  size : bs.length ≤ buf.2
  few : bs.length ≤ 201
  some16 : ∃ b ∈ bs, 4 ≤ b.kappa
  heads : Heads d0.dmem buf.1 bs

/-- What the stretch up to 1654 writes of the frame. -/
def scL : List (Nat × Nat) := [(112, 120), (184, 192), (272, 296), (640, 648), (672, 680)]

/-- **No block yet** of 16 rows or more among the first `j` (directive 1584). -/
structure Scan [Kraken.Labels] (c : Call) (bs : List LeafBlock) (buf : BitVec 64 × Nat) (own0 : List (BitVec 64 × Nat)) (lines : Nat → BitVec 64 × Nat) (d0 : MachineData) (j : Nat) (m : MachineData) : Prop where
  body : ∃ σ'', Body c σ'' lines own0 0 m
  stay : Stay c scL ((balancePs c.m0, 288) :: own0) d0 m
  range : j ≤ bs.length
  none16 : ∀ b ∈ bs.take j, b.kappa < 4
  r12 : reg m .r12 = off buf.1 (88 * j)
  r13 : reg m .r13 = off buf.1 (88 * bs.length)
  rax : (reg m .rax).toNat = 88 * (bs.length - j)

/-- The (height, rows) of the blocks of 16 rows or more. -/
def pairsOf (bs : List LeafBlock) : List (Nat × Nat) := (bs.filter fun b ↦ 4 ≤ b.kappa).map fun b ↦ (b.kappa, b.rows)

/-- **The pairs `xs` are in the buffer `ts`**, whose `Vec`'s capacity is at `272` and address at `280`. -/
structure PairBuf [Kraken.Labels] (c : Call) (own0 : List (BitVec 64 × Nat)) (lines : Nat → BitVec 64 × Nat) (d0 : MachineData) (xs : List (Nat × Nat)) (ts : BitVec 64 × Nat) (m : MachineData) : Prop where
  body : ∃ σ'', Body c σ'' lines (vb 16 ts ++ own0) 0 m
  stay : Stay c scL ((balancePs c.m0, 288) :: own0) d0 m
  len : 0 < xs.length ∧ xs.length ≤ ts.2
  buf : ts.1 ≠ 0 ∧ ts.1.toNat % 8 = 0 ∧ 16 * ts.2 < 2 ^ 63
  pairs : ElemsAt PairAt 16 m.dmem ts.1 xs
  cap : FW c m 272 ts.2
  ptr : FW c m 280 ts.1.toNat

/-- **The pairs of the first `j` blocks are collected** (directive 1605). R14 is two less than their number. -/
structure Pairs [Kraken.Labels] (c : Call) (bs : List LeafBlock) (buf : BitVec 64 × Nat) (own0 : List (BitVec 64 × Nat)) (lines : Nat → BitVec 64 × Nat) (d0 : MachineData) (j : Nat) (ts : BitVec 64 × Nat) (m : MachineData) : Prop where
  at_ : PairBuf c own0 lines d0 (pairsOf (bs.take j)) ts m
  range : j ≤ bs.length
  r12 : reg m .r12 = off buf.1 (88 * j)
  r13 : reg m .r13 = off buf.1 (88 * bs.length)
  rbx : reg m .rbx = BitVec.ofNat 64 (pairsOf (bs.take j)).length
  r14 : reg m .r14 = BitVec.ofNat 64 (pairsOf (bs.take j)).length - 2#64
  rax : reg m .rax = ts.1

end

public section

theorem pairsOf_step {bs : List LeafBlock} {j : Nat} (h : j < bs.length) : pairsOf (bs.take (j + 1)) = pairsOf (bs.take j) ++ if 4 ≤ bs[j].kappa then [(bs[j].kappa, bs[j].rows)] else [] := by
  unfold pairsOf
  rw [List.take_succ_eq_append_getElem h, List.filter_append, List.map_append]
  congr 1
  by_cases h4 : 4 ≤ bs[j].kappa <;> simp [h4]

theorem pairsOf_le (bs : List LeafBlock) : (pairsOf bs).length ≤ bs.length := by
  rw [pairsOf, List.length_map]
  exact List.length_filter_le _ _

theorem pairsOf_nil {bs : List LeafBlock} (h : ∀ b ∈ bs, b.kappa < 4) : pairsOf bs = [] := by
  unfold pairsOf
  rw [List.filter_eq_nil_iff.mpr fun b hb ↦ by have := h b hb; simp; omega]
  rfl

theorem off_add (a : BitVec 64) (x y : Nat) : off (off a x) y = off a (x + y) := by rw [off, off, off, BitVec.add_assoc, BitVec.ofNat_add]

theorem off_zero (a : BitVec 64) : off a 0 = a := BitVec.add_zero _

theorem pair_same {d d' : DataMem} {a : BitVec 64} {x : Nat × Nat} (h : PairAt d a x) (he : Eqs d d' a 16) : PairAt d' a x := ⟨(he.mono (by decide)).usize h.1, (he.sub (by decide)).usize h.2⟩

/-- A register of a ghost. -/
theorem rv [Kraken.Labels] {env : Env} {d : MachineData} {r : Reg64} {i : Nat} (h : reg d r = env.vars i) : reg d r = (Sym.var i).eval env := h.trans var_eval.symm

/-- A step more. -/
theorem Stay.more {c : Call} {L L' : List (Nat × Nat)} {B B' : List (BitVec 64 × Nat)} {d0 m m' : MachineData} (h : Stay c L B d0 m) (h' : Stay c L' B' m m') (ho : ∀ b ∈ B, b ∈ B')
    (hL : (L'.all fun r ↦ Nat.ble r.2 r.1 || L.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true) : Stay c L B d0 m' :=
  ⟨(h.fr.trans h'.fr).mono (by
    rw [List.all_append, hL, Bool.and_true]
    exact List.all_eq_true.mpr fun r hr ↦ Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨r, hr, by simp⟩))), h.own.trans (h'.own.sub ho)⟩

theorem eqC_eval [Kraken.Labels] {env : Env} {a b : Sym} : (eqC a b).eval env = decide (a.eval env = b.eval env) := by
  simp only [eqC, SBool.eval, ProverAsm.Bus.X64.LayoutOf.DyingNext.cmp_eq]
  exact Bool.beq_eq_decide_eq _ _

theorem ltC_eval [Kraken.Labels] {env : Env} {a b : Sym} : (ltC a b).eval env = decide ((a.eval env).toNat < (b.eval env).toNat) := by
  simp only [ltC, SBool.eval, ProverAsm.Bus.X64.LayoutOf.DyingNext.cmp_ult]

section
variable [Kraken.Labels] {env : Env} {a b : Sym}

theorem eq_true (h : (eqC a b).eval env = true) : a.eval env = b.eval env := of_decide_eq_true (eqC_eval ▸ h)
theorem eq_false (h : (eqC a b).eval env = false) : a.eval env ≠ b.eval env := of_decide_eq_false (eqC_eval ▸ h)
theorem not_eval {c : SBool} {x : Bool} (h : (SBool.not c).eval env = x) : c.eval env = !x := by
  simp only [SBool.eval] at h
  rw [← h, Bool.not_not]
theorem ne_true (h : (SBool.not (eqC a b)).eval env = true) : a.eval env ≠ b.eval env := eq_false (not_eval h)
theorem ne_false (h : (SBool.not (eqC a b)).eval env = false) : a.eval env = b.eval env := eq_true (not_eval h)
theorem lt_true (h : (ltC a b).eval env = true) : (a.eval env).toNat < (b.eval env).toNat := of_decide_eq_true (ltC_eval ▸ h)
theorem lt_false (h : (ltC a b).eval env = false) : ¬ (a.eval env).toNat < (b.eval env).toNat := of_decide_eq_false (ltC_eval ▸ h)
theorem ge_true (h : (SBool.not (ltC a b)).eval env = true) : ¬ (a.eval env).toNat < (b.eval env).toNat := lt_false (not_eval h)
theorem ge_false (h : (SBool.not (ltC a b)).eval env = false) : (a.eval env).toNat < (b.eval env).toNat := lt_true (not_eval h)

end

/-- `16 n`, as the code computes it. -/
theorem shl4 (n : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  have h : shiftCount .W64 (BitVec.ofNat 64 4) = 4 := by decide
  simp only [BinOp.apply, h]
  simp [low, ext, Width.bits, Nat.shiftLeft_eq]
  omega

/-- One element more. -/
theorem elems_push {α : Type} {At : DataMem → BitVec 64 → α → Prop} {sz N : Nat} {d d' : DataMem} {p : BitVec 64} {xs : List α} {x : α} (h : ElemsAt At sz d p xs) (hsame : ∀ a x, At d a x → Eqs d d' a sz → At d' a x)
    (ho : ∀ i, i < N → (i < sz * xs.length ∨ sz * xs.length + sz ≤ i) → d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) (hN : sz * xs.length + sz ≤ N) (hx : At d' (off p (sz * xs.length)) x) : ElemsAt At sz d' p (xs ++ [x]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases he : i = xs.length
  · subst he
    rw [List.getElem_append_right (Nat.le_refl _)]
    simpa using hx
  · have hi' : i < xs.length := by omega
    rw [List.getElem_append_left hi']
    refine hsame _ _ (h i hi') fun j hj ↦ ?_
    have h1 : sz * i + sz ≤ sz * xs.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi'
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ho _ (by omega) (.inl (by omega))

theorem add1_eval [Kraken.Labels] {env : Env} {a : Sym} : (add1 a).eval env = a.eval env + 1#64 := by
  simp only [add1, Sym.eval, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq]

section
variable [Host] {k Sr : Nat} {c : Call} {bs : List LeafBlock} {buf ts : BitVec 64 × Nat} {own0 : List (BitVec 64 × Nat)} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat} {d0 m m' : MachineData} {j : Nat} {σ' : RtState} {xs : List (Nat × Nat)}
  {R : MachineState → Prop}

/-- The pairs' buffer is held. -/
theorem PairBuf.fits (h : PairBuf c own0 lines d0 xs ts m) : (ts.1, 16 * ts.2) ∈ vb 16 ts ++ own0 := by
  have := h.len
  rw [vb, ite_eq_right (by omega)]
  exact List.mem_append_left _ (List.mem_singleton_self _)

/-- A step that leaves the other blocks, the pairs and the `Vec`. -/
theorem PairBuf.keep (h : PairBuf c own0 lines d0 xs ts m) {σ'' : RtState} {L : List (Nat × Nat)} (hb : Body c σ'' lines (vb 16 ts ++ own0) 0 m') (hs : Stay c L ((balancePs c.m0, 288) :: (vb 16 ts ++ own0)) m m') (hc : clear L 272 16 = true)
    (hL : (L.all fun r ↦ Nat.ble r.2 r.1 || scL.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true) : PairBuf c own0 lines d0 xs ts m' where
  body := ⟨_, hb⟩
  stay := h.stay.more hs (fun b hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hx)) hL
  len := h.len
  buf := h.buf
  pairs i hi := pair_same (h.pairs i hi) ((hs.held (.inr ⟨_, List.mem_cons_of_mem _ h.fits, rfl, Nat.le_refl _⟩) : Eqs _ _ ts.1 (16 * ts.2)).sub (by have := h.len; omega))
  cap := hs.fw h.cap (clear_sub hc (by decide) (by decide)) (by decide)
  ptr := hs.fw h.ptr (clear_sub hc (by decide) (by decide)) (by decide)

/-- The blocks' heads stay. -/
theorem GrpCtx.head (C : GrpCtx k Sr c bs buf own0 d0 s0) {L : List (Nat × Nat)} (hs : Stay c L ((balancePs c.m0, 288) :: own0) d0 m) (h : j < bs.length) :
    UsizeAt m.dmem (off (off buf.1 (88 * j)) 40) bs[j].kappa ∧ UsizeAt m.dmem (off (off buf.1 (88 * j)) 48) bs[j].rows := by
  obtain ⟨h1, h2⟩ := C.heads j h
  have he : Eqs d0.dmem m.dmem buf.1 (88 * buf.2) := hs.held (.inr ⟨_, List.mem_cons_of_mem _ C.mem, rfl, Nat.le_refl _⟩)
  have hs := C.size
  rw [off_add] at h1 h2 ⊢
  rw [off_add]
  exact ⟨(he.sub (by omega)).usize h1, (he.sub (by omega)).usize h2⟩

theorem GrpCtx.block (C : GrpCtx k Sr c bs buf own0 d0 s0) (h : j < bs.length) {own : List (BitVec 64 × Nat)} (ho : ∀ b ∈ own0, b ∈ own) : PartOf own (off buf.1 (88 * j), 88) :=
  partOf_elem (b := (buf.1, 88 * buf.2)) (ho _ C.mem) (by decide) (by have := C.size; simp only; omega)

theorem GrpCtx.wrap (C : GrpCtx k Sr c bs buf own0 d0 s0) {own : List (BitVec 64 × Nat)} (hb : Body c σ' lines own 0 m) (ho : ∀ b ∈ own0, b ∈ own) : buf.1.toNat + 88 * bs.length < 2 ^ 64 := by
  have := (ProverAsm.Whir.Open.own_live hb.call (ho _ C.mem)).2.2.2.2.2
  have hs := C.size
  simp only at this
  omega

omit [Host] in
theorem malloc_sym : "malloc" ∈ runtimeSyms := by decide +kernel
omit [Host] in
theorem malloc1595 : (1595, some "malloc@GOTPCREL") ∈ callsIn balanceCode 0 balanceCode.length := by decide +kernel

/-- **From 1584 to the first pair in the buffer** (1605), by the blocks left. -/
theorem scan_first (C : GrpCtx k Sr c bs buf own0 d0 s0) (hR : ∀ st', BalanceRefused k s0 st' → R st') (cont : ∀ j ts st', Pairs c bs buf own0 lines d0 j ts st'.data → st'.pc = Host.addrOf (k + 1605) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ n j st, n = bs.length - j → Scan c bs buf own0 lines d0 j st.data → st.pc = Host.addrOf (k + 1584) → Reaches s0 st → Eventually (step1 Host.exe) R st
  | n, j, st, hn, h, hpc, hs => by
    have hE := C.entry
    have hS := C.stack
    obtain ⟨σ1, hb⟩ := h.body
    have hw := C.wrap hb fun _ h ↦ h
    have hj : j < bs.length := by
      rcases Nat.lt_or_ge j bs.length with h1 | h1
      · exact h1
      · obtain ⟨b, hb1, hb2⟩ := C.some16
        rw [← List.take_of_length_le h1] at hb1
        have := h.none16 b hb1
        omega
    obtain ⟨w1, w2⟩ := C.head h.stay hj
    have hP := C.block hj (own := own0) fun _ h ↦ h
    have hrax := h.rax
    have W := walkG (l := "malloc") malloc_sym (i := 1584) (ret := 1596) (rsN := [(19, 88)]) (regs := [(.r12, .ptr 2 0), (.rax, .var 20)]) (words := [⟨2, 40, 8, .var 21⟩, ⟨2, 48, 8, .var 22⟩])
      (al := []) (os := []) (vs := [gotAddr "malloc", off buf.1 (88 * j), reg st.data .rax, BitVec.ofNat 64 bs[j].kappa, BitVec.ofNat 64 bs[j].rows]) hE C.placed (by omega) hb hpc rfl
      (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact hP) (List.pairwise_singleton _ _)
      ⟨h.r12.trans (BitVec.add_zero _).symm, rv rfl, trivial⟩ ⟨⟨rfl, by decide, Nat.le_refl _, wv (un w1)⟩, ⟨rfl, by decide, Nat.le_refl _, wv (un w2)⟩, trivial⟩ (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    have v21' := word_nat (ProverAsm.Bus.X64.wordAt_of_usizeAt w1)
    have v22' := word_nat (ProverAsm.Bus.X64.wordAt_of_usizeAt w2)
    have r12' : off (off buf.1 (88 * j)) 88 = off buf.1 (88 * (j + 1)) := off_add _ _ _
    refine W.go shA_walk hs fun lf st1 hlf hl hs1 ↦ ?_
    simp only [shALf, Bool.or_eq_true, Bool.and_eq_true] at hlf
    rcases hlf with (⟨-, l1⟩ | ⟨⟨⟨l1, l2⟩, l3⟩, l4⟩) | ⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩, l6⟩
    · have h0 := tested_eval l1 hl.2.1
      ev at h0
      have h0 : reg st.data .rax = 0 := Decidable.of_not_not (of_decide_eq_false h0)
      rw [h0] at hrax
      simp at hrax
      omega
    · -- The next block.
      have h4 := has_eval l2 hl.2.1
      rw [ltC_eval, decide_eq_true_eq] at h4
      ev at h4
      rw [v21'] at h4
      have h4 : bs[j].kappa < 4 := h4
      simp only [atStill, Bool.and_eq_true] at l1
      obtain ⟨b1, t1, r1⟩ := W.still hl l1.2 (by decide)
      refine scan_first C hR cont (bs.length - (j + 1)) (j + 1) st1 rfl ?_ (at_pc hl (beq_iff_eq.mp l1.1)) hs1
      exact {
        body := ⟨σ1, b1⟩
        stay := ⟨(h.stay.fr.trans t1.fr).mono (by decide), h.stay.own.trans t1.own⟩
        range := hj
        none16 := fun b hb ↦ by
          rw [List.take_succ_eq_append_getElem hj, List.mem_append] at hb
          rcases hb with hb | hb
          · exact h.none16 b hb
          · rw [List.mem_singleton.mp hb]; exact h4
        r12 := (regIs_eval hl l3).trans ((W.ptr (i := 1) (o := 88)).trans r12')
        r13 := (r1 _ (by simp)).trans h.r13
        rax := by
          rw [regIs_eval hl l4]
          ev
          rw [BitVec.toNat_add, hrax, BitVec.toNat_ofNat]
          omega }
    · -- The first block of 16 rows or more.
      have h4 := has_eval l2 hl.2.1
      rw [ltC_eval, decide_eq_false_iff_not] at h4
      ev at h4
      rw [v21'] at h4
      have h4 : ¬ bs[j].kappa < 4 := h4
      obtain ⟨p1, p2, b1, t1, r1⟩ := W.calls hl l1 (by decide)
      have hdi : (reg st1.data .rdi).toNat = 64 := by rw [regIs_eval hl l3]; rfl
      refine b1.malloc C.jobs C.malloc hE (by omega) p1 p2 malloc1595 hdi (by decide) hs1 fun σ2 st2 p3 b2 t2 r2 s2 g2 ↦ ?_
      refine alloc_test (σ2 := σ2) shB_walk hE C.placed (by omega) b2 g2 p3 s2 hR fun st3 p4 g3 g4 b3 t3 r3 x3 s3 ↦ ?_
      have hr : ∀ r ∈ [Reg64.r12, .r13, .r14, .rbx], reg st3.data r = reg st1.data r := fun r hr ↦ (r3 r hr).trans (r2 r (by revert r; decide))
      generalize hq : reg st2.data .rax = q at *
      -- The pair goes to the buffer.
      have W3 := walkR (i := 1598) (ret := 0) (rsN := [(18, 16)]) (regs := [(.rax, .ptr 1 0), (.rbx, .var 19), (.r14, .var 20)]) (words := []) (al := []) (os := [])
        (vs := [q, reg st3.data .rbx, reg st3.data .r14]) hE C.placed (by omega) b3 p4 (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact partOf_head List.mem_cons_self (by decide) (by decide)) (List.pairwise_singleton _ _)
        ⟨x3.trans (BitVec.add_zero _).symm, rv rfl, rv rfl, trivial⟩ trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      refine W3.go shC_walk s3 fun lf st4 hlf hl4 hs4 ↦ ?_
      simp only [shCLf, atStill, Bool.and_eq_true] at hlf
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, m5⟩, m6⟩, m7⟩, m8⟩, m9⟩ := hlf
      obtain ⟨b4, t4, -, r4⟩ := W3.wrote (p := q) (N := 64) (x := q) (n := 16) (j := 0) hl4 m2 (by decide) rfl List.mem_cons_self (by decide) (off_zero _).symm (by decide)
      have hnd := ProverAsm.Whir.Open.own_nodup b3.call
      have t4 := t4 own0 fun b hb ↦ ⟨List.mem_cons_of_mem _ hb, fun e ↦ (List.nodup_cons.mp hnd).1 (e ▸ hb)⟩
      have ep : pairsOf (bs.take (j + 1)) = [(bs[j].kappa, bs[j].rows)] := by
        rw [pairsOf_step hj, pairsOf_nil h.none16, ite_eq_left (by omega)]
        rfl
      have ebx : reg st3.data .rbx = BitVec.ofNat 64 bs[j].kappa := (hr _ (by simp)).trans ((regIs_eval hl l4).trans var_eval)
      have e14 : reg st3.data .r14 = BitVec.ofNat 64 bs[j].rows := (hr _ (by simp)).trans ((regIs_eval hl l5).trans var_eval)
      have u1 : UsizeAt st4.data.dmem q bs[j].kappa := by
        have := W3.word hl4 m8 (by decide) (Nat.le_refl _)
        ev at this
        rw [show reg st3.data .rbx = _ from ebx, v21'] at this
        rw [← off_zero q]
        exact wordU this
      have u2 : UsizeAt st4.data.dmem (off q 8) bs[j].rows := by
        have := W3.word hl4 m9 (by decide) (Nat.le_refl _)
        ev at this
        rw [show reg st3.data .r14 = _ from e14, v22'] at this
        exact wordU this
      have hst : Stay c scL ((balancePs c.m0, 288) :: own0) d0 st4.data := (((h.stay.more t1 (fun _ h ↦ h) (by decide)).more t2 (fun _ h ↦ h) (by decide)).more t3
        (fun b hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) (by decide)).more t4 (fun _ h ↦ h) (by decide)
      refine cont (j + 1) (q, 4) st4 ?_ (at_pc hl4 (beq_iff_eq.mp m1)) hs4
      exact {
        at_ := {
          body := ⟨σ2, b4⟩
          stay := hst
          len := by rw [ep]; exact ⟨Nat.zero_lt_one, show 1 ≤ 4 by decide⟩
          buf := ⟨g3, g4, show 16 * 4 < 2 ^ 63 by decide⟩
          pairs := by
            rw [ep]
            intro i hi
            obtain rfl : i = 0 := by simpa using hi
            show PairAt _ (off q 0) _
            rw [off_zero]
            exact ⟨u1, u2⟩
          cap := by
            have := W3.word hl4 m6 (by decide) (Nat.zero_le _)
            simp only [Sym.eval] at this
            exact this
          ptr := by
            have := W3.word hl4 m7 (by decide) (Nat.zero_le _)
            rw [W3.ptr0 (i := 0)] at this
            exact this }
        range := hj
        r12 := (r4 _ (by simp)).trans ((hr _ (by simp)).trans ((regIs_eval hl l6).trans ((W.ptr (i := 1) (o := 88)).trans r12')))
        r13 := (r4 _ (by simp)).trans ((hr _ (by simp)).trans ((r1 _ (by simp)).trans h.r13))
        rbx := by rw [ep, regIs_eval hl4 m4]; simp only [Sym.eval]; rfl
        r14 := by rw [ep, regIs_eval hl4 m5]; simp only [Sym.eval]; show _ = BitVec.ofNat 64 1 - 2#64; decide
        rax := (regIs_eval hl4 m3).trans (W3.ptr0 (i := 0)) }
termination_by n => n

/-- The state at 1622: there is room for the pair of block `j`, which RBP and R15 have. -/
structure PairRoom (c : Call) (bs : List LeafBlock) (buf : BitVec 64 × Nat) (own0 : List (BitVec 64 × Nat)) (lines : Nat → BitVec 64 × Nat) (d0 : MachineData) (j : Nat) (xs : List (Nat × Nat)) (x : Nat × Nat) (ts : BitVec 64 × Nat) (m : MachineData) : Prop where
  at_ : PairBuf c own0 lines d0 xs ts m
  room : xs.length < ts.2
  r12 : reg m .r12 = off buf.1 (88 * (j + 1))
  r13 : reg m .r13 = off buf.1 (88 * bs.length)
  rbx : reg m .rbx = BitVec.ofNat 64 xs.length
  r14 : reg m .r14 = BitVec.ofNat 64 xs.length - 2#64
  rax : reg m .rax = ts.1
  rbp : reg m .rbp = BitVec.ofNat 64 x.1
  r15 : reg m .r15 = BitVec.ofNat 64 x.2

/-- **The pair goes to the buffer** (1622 to 1605). -/
theorem pair_push (C : GrpCtx k Sr c bs buf own0 d0 s0) (hj : j < bs.length) (h4 : 4 ≤ bs[j].kappa) (hw : bs[j].kappa < 2 ^ 64 ∧ bs[j].rows < 2 ^ 64) (h : PairRoom c bs buf own0 lines d0 j (pairsOf (bs.take j)) (bs[j].kappa, bs[j].rows) ts st.data)
    (hpc : st.pc = Host.addrOf (k + 1622)) (hs : Reaches s0 st) (cont : ∀ st2, Pairs c bs buf own0 lines d0 (j + 1) ts st2.data → st2.pc = Host.addrOf (k + 1605) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  have ep : pairsOf (bs.take (j + 1)) = pairsOf (bs.take j) ++ [(bs[j].kappa, bs[j].rows)] := by rw [pairsOf_step hj, ite_eq_left h4]
  generalize hxs : pairsOf (bs.take j) = xs at h ep
  obtain ⟨σ1, hb⟩ := h.at_.body
  have hroom := h.room
  have W := walkL (i := 1622) (ret := 0) (regs := [(.rbx, .var 18)]) (words := []) (vs := [reg st.data .rbx]) hE C.placed (by omega) hb hpc ⟨rv rfl, trivial⟩ trivial
  refine W.go shH_walk hs fun lf st1 hlf hl hs1 ↦ ?_
  simp only [shHLf, atStill, Bool.and_eq_true] at hlf
  obtain ⟨⟨⟨l1, l2⟩, l3⟩, l4⟩ := hlf
  obtain ⟨b1, t1, r1⟩ := W.still hl l2 (by decide)
  have at1 := h.at_.keep b1 t1 (by decide) (by decide)
  have ebx : reg st1.data .rbx = BitVec.ofNat 64 xs.length := (regIs_eval hl l3).trans (var_eval.trans h.rbx)
  have ecx : reg st1.data .rcx = BitVec.ofNat 64 (16 * xs.length) := by
    rw [regIs_eval hl l4]
    ev
    rw [h.rbx, shl4]
  have hP : PartOf (vb 16 ts ++ own0) (off ts.1 (16 * xs.length), 16) := partOf_elem (b := (ts.1, 16 * ts.2)) h.at_.fits (by decide) (by simp only; omega)
  have W1 := walkR (i := 1625) (ret := 0) (rsN := [(18, 16)]) (regs := [(.rax, .var 19), (.rcx, .var 20), (.rbx, .var 21), (.rbp, .var 22), (.r15, .var 23), (.r14, .var 24)]) (words := []) (al := [(.bin .add .W64 (.var 19) (.var 20), 1, 0)]) (os := [])
    (vs := [off ts.1 (16 * xs.length), ts.1, BitVec.ofNat 64 (16 * xs.length), BitVec.ofNat 64 xs.length, BitVec.ofNat 64 bs[j].kappa, BitVec.ofNat 64 bs[j].rows, reg st1.data .r14]) hE C.placed (by omega) b1 (at_pc hl (beq_iff_eq.mp l1))
    (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact hP) (List.pairwise_singleton _ _)
    ⟨rv ((r1 _ (by simp)).trans h.rax), rv ecx, rv ebx, rv ((r1 _ (by simp [shKeep])).trans h.rbp), rv ((r1 _ (by simp [shKeep])).trans h.r15), rv rfl, trivial⟩ trivial
    (fun p hp ↦ by
      obtain rfl := List.mem_singleton.mp hp
      ev
      exact (BitVec.add_zero _).symm) (fun _ h ↦ absurd h List.not_mem_nil)
  refine W1.go shI_walk hs1 fun lf2 st2 hlf2 hl2 hs2 ↦ ?_
  simp only [shILf, atStill, Bool.and_eq_true] at hlf2
  obtain ⟨⟨⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, m5⟩, m6⟩, m7⟩ := hlf2
  obtain ⟨b2, t2, o2, r2⟩ := W1.wrote (p := ts.1) (N := 16 * ts.2) (x := off ts.1 (16 * xs.length)) (n := 16) (j := 0) hl2 m2 (by decide) rfl h.at_.fits (by decide) rfl (by omega)
  have hnd := ProverAsm.Whir.Open.own_nodup b1.call
  have t2 := t2 own0 fun b hb ↦ ⟨List.mem_append_right _ hb, fun e ↦ by
    rw [vb, ite_eq_right (by omega)] at hnd
    exact (List.nodup_cons.mp hnd).1 (e ▸ hb)⟩
  have u1 : UsizeAt st2.data.dmem (off ts.1 (16 * xs.length)) bs[j].kappa := by
    have := W1.word hl2 m6 (by decide) (Nat.le_refl _)
    ev at this
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw.1] at this
    rw [← off_zero (off ts.1 _)]
    exact wordU this
  have u2 : UsizeAt st2.data.dmem (off (off ts.1 (16 * xs.length)) 8) bs[j].rows := by
    have := W1.word hl2 m7 (by decide) (Nat.le_refl _)
    ev at this
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw.2] at this
    exact wordU this
  refine cont st2 ?_ (at_pc hl2 (beq_iff_eq.mp m1)) hs2
  have el : (xs ++ [(bs[j].kappa, bs[j].rows)]).length = xs.length + 1 := by simp
  exact {
    at_ := by
      rw [ep]
      exact {
        body := ⟨σ1, b2⟩
        stay := at1.stay.more t2 (fun _ h ↦ h) (by decide)
        len := by rw [el]; omega
        buf := h.at_.buf
        pairs := elems_push at1.pairs (fun _ _ ↦ pair_same) o2 (by omega) ⟨u1, u2⟩
        cap := t2.fw at1.cap (by decide) (by decide)
        ptr := t2.fw at1.ptr (by decide) (by decide) }
    range := hj
    r12 := (r2 _ (by simp)).trans ((r1 _ (by simp [shKeep])).trans h.r12)
    r13 := (r2 _ (by simp)).trans ((r1 _ (by simp [shKeep])).trans h.r13)
    rbx := by
      rw [ep, el, regIs_eval hl2 m4, add1_eval]
      ev
      rw [BitVec.ofNat_add]
    r14 := by
      rw [ep, el, regIs_eval hl2 m5, add1_eval]
      ev
      rw [show reg st1.data .r14 = _ from (r1 _ (by simp [shKeep])).trans h.r14, BitVec.ofNat_add]
      generalize BitVec.ofNat 64 xs.length = y
      bv_omega
    rax := by
      rw [regIs_eval hl2 m3]
      ev }

/-- **The other blocks** (1605 to 1637), by the blocks left. -/
theorem pairs_all (C : GrpCtx k Sr c bs buf own0 d0 s0) (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (cont : ∀ ts st', PairBuf c own0 lines d0 (pairsOf bs) ts st'.data → reg st'.data .rbx = BitVec.ofNat 64 (pairsOf bs).length → reg st'.data .r14 = BitVec.ofNat 64 (pairsOf bs).length - 2#64 → st'.pc = Host.addrOf (k + 1637) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') :
    ∀ n j ts st, n = bs.length - j → Pairs c bs buf own0 lines d0 j ts st.data → st.pc = Host.addrOf (k + 1605) → Reaches s0 st → Eventually (step1 Host.exe) R st
  | n, j, ts, st, hn, h, hpc, hs => by
    have hE := C.entry
    have hS := C.stack
    obtain ⟨σ1, hb⟩ := h.at_.body
    have hw := C.wrap hb fun _ h ↦ List.mem_append_right _ h
    rcases Nat.lt_or_ge j bs.length with hj | hj
    swap
    · -- No block is left.
      obtain rfl : j = bs.length := Nat.le_antisymm h.range hj
      have e : bs.take bs.length = bs := List.take_length
      have W := walkL (i := 1605) (ret := 0) (regs := [(.r12, .var 18), (.r13, .var 18)]) (words := []) (vs := [off buf.1 (88 * bs.length)]) hE C.placed (by omega) hb hpc ⟨rv h.r12, rv h.r13, trivial⟩ trivial
      refine W.go shD_walk hs fun lf st1 hlf hl hs1 ↦ ?_
      simp only [shDLf, atStill, Bool.or_eq_true, Bool.and_eq_true] at hlf
      rcases hlf with ⟨l1, l2⟩ | ⟨-, l2⟩
      · obtain ⟨b1, t1, r1⟩ := W.still hl l2 (by decide)
        have h1 := h.at_
        have h2 := h.rbx
        have h3 := h.r14
        rw [e] at h1 h2 h3
        exact cont ts st1 (h1.keep b1 t1 (by decide) (by decide)) ((r1 _ (by simp)).trans h2) ((r1 _ (by simp)).trans h3) (at_pc hl (beq_iff_eq.mp l1)) hs1
      · have := has_eval l2 hl.2.1
        rw [eqC_eval] at this
        simp at this
    obtain ⟨w1, w2⟩ := C.head h.at_.stay hj
    have v1 := word_nat (ProverAsm.Bus.X64.wordAt_of_usizeAt w1)
    have v2 := word_nat (ProverAsm.Bus.X64.wordAt_of_usizeAt w2)
    have hP := C.block hj (own := vb 16 ts ++ own0) fun _ h ↦ List.mem_append_right _ h
    have hlen := h.at_.len
    have hle : (pairsOf (bs.take j)).length ≤ 201 := (pairsOf_le _).trans (by rw [List.length_take]; have := C.few; omega)
    have W := walkR (i := 1605) (ret := 0) (rsN := [(18, 88)]) (regs := [(.r12, .ptr 1 0), (.r13, .var 19), (.rbx, .var 20)]) (words := [⟨1, 40, 8, .var 21⟩, ⟨1, 48, 8, .var 22⟩, Whir.Rec.Kit.fw 272 (.var 23)]) (al := []) (os := [])
      (vs := [off buf.1 (88 * j), reg st.data .r13, reg st.data .rbx, BitVec.ofNat 64 bs[j].kappa, BitVec.ofNat 64 bs[j].rows, BitVec.ofNat 64 ts.2]) hE C.placed (by omega) hb hpc
      (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact hP) (List.pairwise_singleton _ _) ⟨h.r12.trans (BitVec.add_zero _).symm, rv rfl, rv rfl, trivial⟩
      ⟨⟨rfl, by decide, Nat.le_refl _, wv (un w1)⟩, ⟨rfl, by decide, Nat.le_refl _, wv (un w2)⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn h.at_.cap)⟩, trivial⟩ (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    have r12' : off (off buf.1 (88 * j)) 88 = off buf.1 (88 * (j + 1)) := off_add _ _ _
    refine W.go shE_walk hs fun lf st1 hlf hl hs1 ↦ ?_
    simp only [shELf, Bool.or_eq_true, Bool.and_eq_true] at hlf
    rcases hlf with l1 | ⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩
    · exfalso
      have := has_eval l1 hl.2.1
      rw [eqC_eval, W.ptr0 (i := 0), decide_eq_true_eq] at this
      ev at this
      have e : off buf.1 (88 * j) = off buf.1 (88 * bs.length) := this.trans h.r13
      have e1 : (off buf.1 (88 * j)).toNat = buf.1.toNat + 88 * j := toNat_add_ofNat _ _ (by omega)
      have e2 : (off buf.1 (88 * bs.length)).toNat = buf.1.toNat + 88 * bs.length := toNat_add_ofNat _ _ (by omega)
      rw [e, e2] at e1
      omega
    obtain ⟨b1, t1, r1⟩ := W.still hl l1 (by decide)
    have at1 := h.at_.keep b1 t1 (by decide) (by decide)
    have ebx : reg st1.data .rbx = BitVec.ofNat 64 (pairsOf (bs.take j)).length := (regIs_eval hl l2).trans (var_eval.trans h.rbx)
    have e12 : reg st1.data .r12 = off buf.1 (88 * (j + 1)) := (regIs_eval hl l3).trans ((W.ptr (i := 0) (o := 88)).trans r12')
    have e13 : reg st1.data .r13 = off buf.1 (88 * bs.length) := (regIs_eval hl l4).trans (var_eval.trans h.r13)
    rcases l5 with ⟨m1, m2⟩ | ⟨⟨⟨m2, m3⟩, m4⟩, m5⟩
    · -- A small block.
      have h4 := has_eval m2 hl.2.1
      rw [ltC_eval, decide_eq_true_eq] at h4
      ev at h4
      rw [v1] at h4
      have h4 : bs[j].kappa < 4 := h4
      have ep : pairsOf (bs.take (j + 1)) = pairsOf (bs.take j) := by rw [pairsOf_step hj, ite_eq_right (by omega), List.append_nil]
      refine pairs_all C hR cont (bs.length - (j + 1)) (j + 1) ts st1 rfl ?_ (at_pc hl (beq_iff_eq.mp m1)) hs1
      exact ⟨by rw [ep]; exact at1, hj, e12, e13, by rw [ep]; exact ebx, by rw [ep]; exact (r1 _ (by simp [shERegs])).trans h.r14, (r1 _ (by simp [shERegs])).trans h.rax⟩
    have h4 := has_eval m2 hl.2.1
    rw [ltC_eval, decide_eq_false_iff_not] at h4
    ev at h4
    rw [v1] at h4
    have h4 : ¬ bs[j].kappa < 4 := h4
    have ebp : reg st1.data .rbp = BitVec.ofNat 64 bs[j].kappa := (regIs_eval hl m3).trans var_eval
    have e15 : reg st1.data .r15 = BitVec.ofNat 64 bs[j].rows := (regIs_eval hl m4).trans var_eval
    have push : ∀ {ts' : BitVec 64 × Nat} {st2 : MachineState}, PairRoom c bs buf own0 lines d0 j (pairsOf (bs.take j)) (bs[j].kappa, bs[j].rows) ts' st2.data → st2.pc = Host.addrOf (k + 1622) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2 :=
      fun {ts' st2} hh p2 s2 ↦ pair_push C hj (by omega) ⟨w1.1, w2.1⟩ hh p2 s2 fun st3 h3 p3 s3 ↦ pairs_all C hR cont (bs.length - (j + 1)) (j + 1) ts' st3 rfl h3 p3 s3
    have e0 : reg st.data .rbx = BitVec.ofNat 64 ts.2 ↔ (pairsOf (bs.take j)).length = ts.2 := by
      rw [h.rbx]
      have hc := word_nat h.at_.cap
      constructor
      · intro e
        have := congrArg BitVec.toNat e
        rw [hc, BitVec.toNat_ofNat] at this
        omega
      · intro e; rw [e]
    rcases m5 with ⟨m5, m6⟩ | ⟨m5, m6⟩
    · have h5 := ne_true (has_eval m6 hl.2.1)
      ev at h5
      have h5 : ¬ (pairsOf (bs.take j)).length = ts.2 := fun e ↦ h5 (e0.mpr e)
      exact push ⟨at1, by omega, e12, e13, ebx, (r1 _ (by simp [shERegs])).trans h.r14, (r1 _ (by simp [shERegs])).trans h.rax, ebp, e15⟩ (at_pc hl (beq_iff_eq.mp m5)) hs1
    · have h5 := ne_false (has_eval m6 hl.2.1)
      ev at h5
      have h5 : (pairsOf (bs.take j)).length = ts.2 := e0.mp h5
      -- The buffer grows.
      have W1 := walkL (i := 1615) (ret := 1621) (regs := [(.rbx, .var 18)]) (words := []) (vs := [reg st1.data .rbx]) hE C.placed (by omega) b1 (at_pc hl (beq_iff_eq.mp m5)) ⟨rv rfl, trivial⟩ trivial
      refine W1.go shF_walk hs1 fun lf2 st2 hlf2 hl2 hs2 ↦ ?_
      simp only [shFLf, Bool.and_eq_true] at hlf2
      obtain ⟨⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, q7⟩ := hlf2
      obtain ⟨p1, p2, b2, t2, r2⟩ := W1.calls hl2 q1 (by decide)
      refine b2.growFull C.jobs C.core C.grow C.malloc C.realloc hE hS p1 ((regIs_eval hl2 q3).trans (W1.frP _)) (by rw [regIs_eval hl2 q4]; ev; rw [ebx, h5]; exact word_nat h.at_.cap) (by rw [regIs_eval hl2 q5]; rfl) (by rw [regIs_eval hl2 q6]; rfl)
        (by rw [regIs_eval hl2 q7]; rfl) (by decide) (t2.fw at1.cap (by decide) (by decide)) (t2.fw at1.ptr (by decide) (by decide)) (by omega) (by omega) hs2 hR fun σ3 ts' st3 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 ↦ ?_
      have W3 := walkL (i := 1621) (ret := 0) (regs := []) (words := [Whir.Rec.Kit.fw 280 (.var 18)]) (vs := [ts'.1]) hE C.placed (by omega) u2 (u1.trans p2) trivial ⟨⟨rfl, by decide, Nat.zero_le _, wv u6⟩, trivial⟩
      refine W3.go shG_walk u12 fun lf4 st4 hlf4 hl4 hs4 ↦ ?_
      simp only [shGLf, atStill, Bool.and_eq_true] at hlf4
      obtain ⟨⟨y1, y2⟩, y3⟩ := hlf4
      obtain ⟨b4, t4, r4⟩ := W3.still hl4 y2 (by decide)
      have hmem : (ts'.1, 16 * ts'.2) ∈ vb 16 ts' ++ own0 := by rw [vb, ite_eq_right (by omega)]; exact List.mem_append_left _ (List.mem_singleton_self _)
      have hr : ∀ r ∈ shKeep, reg st4.data r = reg st1.data r := fun r hx ↦ (r4 r (List.mem_cons_of_mem _ hx)).trans ((u4 r (by revert r; decide)).trans (r2 r hx))
      have hmv : Moved st1.data.dmem st4.data.dmem ts.1 ts'.1 (16 * ts.2) := fun i hi ↦ by
        rw [show st4.data.dmem.get? _ = _ from t4.own _ (List.mem_cons_of_mem _ hmem) _ (inRange_lt' (by omega)), u11 i hi]
        exact t2.own (ts.1, 16 * ts.2) (List.mem_cons_of_mem _ at1.fits) _ (inRange_lt' hi)
      have sub : ∀ (B : List (BitVec 64 × Nat)), ∀ b ∈ (balancePs c.m0, 288) :: own0, b ∈ (balancePs c.m0, 288) :: (B ++ own0) := fun B b hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hx)
      refine push (ts' := ts') ?_ (at_pc hl4 (beq_iff_eq.mp y1)) hs4
      exact {
        at_ := {
          body := ⟨σ3, b4⟩
          stay := ((at1.stay.more t2 (sub _) (by decide)).more u3 (fun _ h ↦ h) (by decide)).more t4 (sub _) (by decide)
          len := ⟨hlen.1, by omega⟩
          buf := ⟨u9, u10, u8⟩
          pairs := fun i hi ↦ by
            obtain ⟨d1, d2⟩ := at1.pairs i hi
            have hm := hmv.sub (o := 16 * i) (k := 16) (by omega)
            exact ⟨(hm.zero (by decide)).usize d1, (hm.sub (by decide)).usize d2⟩
          cap := t4.fw u5 (by decide) (by decide)
          ptr := t4.fw u6 (by decide) (by decide) }
        room := by omega
        r12 := (hr _ (by simp [shKeep])).trans e12
        r13 := (hr _ (by simp [shKeep])).trans e13
        rbx := (r4 _ (by simp)).trans ((u4 _ (by decide)).trans ((regIs_eval hl2 q2).trans (var_eval.trans ebx)))
        r14 := (hr _ (by simp [shKeep])).trans ((r1 _ (by simp [shERegs])).trans h.r14)
        rax := (regIs_eval hl4 y3).trans var_eval
        rbp := (hr _ (by simp [shKeep])).trans ebp
        r15 := (hr _ (by simp [shKeep])).trans e15 }
termination_by n => n

end

#guard_axioms scan_first
#guard_axioms pairs_all

end

end ProverAsm.Bus.X64.Balance.CutState
