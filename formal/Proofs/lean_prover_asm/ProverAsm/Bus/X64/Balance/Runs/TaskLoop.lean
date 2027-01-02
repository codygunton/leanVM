module

public import ProverAsm.Bus.X64.Balance.Runs.TaskKit
import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The loop that collects the tasks in `leaf::prove_balance` (directives 2380 to 2431)

`LoopCtx` is what does not change: the callees, the numbers, the two blocks that the iterator reads. `Col i` is the state with `i` tasks in the buffer `ts`, and `ItAt a i` the iterator at `a` with the tasks from `i` on left.

- `col_next`: the call of `next` (2380 to 2385). `col_test`: whether there is a task, and room for it (2385 to 2426, 2372 or 2390).
- `col_grow`: the buffer grows (2390 to 2372). `col_push`: the task goes to the buffer (2372 to 2380). `col_end`: the `Vec` goes to its place (2426 to 2431).
- `loop_all`: from the loop's head with one task or more to its end.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Rows
open ProverAsm.Contract.Bus.BalanceCallees
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Statement.RawVec
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Bus.Leaves (LeafBlock)
open ProverAsm.Bus.X64.BalanceCallees.TasksNext (Gives Bad)

@[expose] public section

/-- A task at `a`: its group, its first row, the row after its last. -/
def TaskAt (d : DataMem) (a : BitVec 64) (t : Nat × Nat × Nat) : Prop := UsizeAt d a t.1 ∧ UsizeAt d (off a 8) t.2.1 ∧ UsizeAt d (off a 16) t.2.2

/-- **What the loop has all along**: `shs`, `gs` the shapes and the groups, `bs`, `bg` the blocks with them, `xs` the tasks, `own0` the blocks held at the start `st0`. -/
structure LoopCtx [Host] (k Sr : Nat) (c : Call) (shs : List (Nat × Nat)) (gs : List (List LeafBlock)) (xs : List (Nat × Nat × Nat)) (own0 : List (BitVec 64 × Nat)) (bs bg : BitVec 64 × Nat) (s0 : MachineState) : Prop where
  entry : AtEntry c
  placed : Placed balanceCode k
  jobs : ∃ calls, leafJobAllocs calls
  next : ∃ k', Placed ProverX64V3Clmul.Bus.LeafLeafBlockNext.code k'
  core : ∃ k', Placed ProverX64V3Clmul.Runtime.ReserveCore.code k'
  grow : ∃ k', Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code k'
  malloc : MallocSpec c.rt Sr
  realloc : ReallocSpec c.rt Sr
  alloc : RustAllocSpec c.rt (Sr + 16)
  stack : Sr + 2592 ≤ c.S
  kappa : ∀ sh ∈ shs, sh.1 < 64
  fine : ¬ Bad shs gs
  pos : 0 < shs.length
  few : xs.length < 2 ^ 40
  memS : bs ∈ own0
  memG : bg ∈ own0
  ne : bs ≠ bg
  sizeS : 16 * shs.length ≤ bs.2
  sizeG : 24 * gs.length ≤ bg.2

/-- The iterator at `a` in the frame has the tasks from `i` on left. -/
def ItAt (c : Call) (shs : List (Nat × Nat)) (gs : List (List LeafBlock)) (xs : List (Nat × Nat × Nat)) (bs bg : BitVec 64 × Nat) (a i : Nat) (m : MachineData) : Prop :=
  ∃ it : TasksIt, it.sp = bs.1 ∧ it.gp = bg.1 ∧ TasksItAt m.dmem (bf c.m0 a) shs gs it ∧ it.rest shs gs = xs.drop i

/-- What the stretch writes of the frame: `next`'s results, the two iterators, the `Vec` at `248` and its place at `848`, a hint that is not used. -/
def tkL : List (Nat × Nat) := [(1136, 1168), (1392, 1544), (272, 424), (2080, 2112), (248, 272), (848, 872), (2400, 2408)]

/-- **`i` tasks are in the buffer `ts`**, whose `Vec` is at `248`. -/
structure Col [Kraken.Labels] (c : Call) (xs : List (Nat × Nat × Nat)) (own0 : List (BitVec 64 × Nat)) (lines : Nat → BitVec 64 × Nat) (d0 : MachineData) (i : Nat) (ts : BitVec 64 × Nat) (m : MachineData) : Prop where
  body : ∃ σ'', Body c σ'' lines (vb 24 ts ++ own0) 0 m
  stay : Stay c tkL ((balancePs c.m0, 288) :: own0) d0 m
  len : 0 < i ∧ i ≤ ts.2 ∧ i ≤ xs.length
  buf : ts.1 ≠ 0 ∧ ts.1.toNat % 8 = 0 ∧ 24 * ts.2 < 2 ^ 63
  done : ∀ j t, j < i → xs[j]? = some t → TaskAt m.dmem (off ts.1 (24 * j)) t
  cap : FW c m 248 ts.2
  ptr : FW c m 256 ts.1.toNat
  count : FW c m 264 i
  rbp : (reg m .rbp).toNat = 24 * (i - 1)
  r12 : reg m .r12 = bf c.m0 272
  r13 : reg m .r13 = bf c.m0 2088
  r14 : (reg m .r14).toNat = i + 1
  r15 : reg m .r15 = bf c.m0 2080

end

public section

theorem drop_cons {α : Type} {xs rest : List α} {t : α} {i : Nat} (h : xs.drop i = t :: rest) : xs[i]? = some t ∧ rest = xs.drop (i + 1) := by
  constructor
  · have := congrArg (·[0]?) h
    simpa using this
  · have := congrArg List.tail h
    simpa using this.symm

section
variable [Host] {k Sr : Nat} {c : Call} {shs : List (Nat × Nat)} {gs : List (List LeafBlock)} {xs : List (Nat × Nat × Nat)} {own0 : List (BitVec 64 × Nat)} {bs bg ts : BitVec 64 × Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {d0 m m' : MachineData} {i : Nat} {σ' σ'' : RtState} {R : MachineState → Prop}

/-- The iterator stays, over a step that leaves its words and the blocks that it reads. -/
theorem ItAt.keep (C : LoopCtx k Sr c shs gs xs own0 bs bg s0) {L : List (Nat × Nat)} {own : List (BitVec 64 × Nat)} {a : Nat} (h : ItAt c shs gs xs bs bg a i m) (hs : Stay c L own m m') (ho : ∀ b ∈ own0, b ∈ own)
    (hc : clear L a 152 = true) (ha : a + 152 ≤ 2528) : ItAt c shs gs xs bs bg a i m' := by
  obtain ⟨it, h1, h2, h3, h4⟩ := h
  refine ⟨it, h1, h2, TasksItAt.move h3 (hs.eqs hc ha) ?_ ?_, h4⟩
  · rw [h1]; exact hs.held (.inr ⟨bs, ho _ C.memS, rfl, C.sizeS⟩)
  · rw [h2]; exact hs.held (.inr ⟨bg, ho _ C.memG, rfl, C.sizeG⟩)

omit [Host] in
theorem TaskAt.keep {d d' : DataMem} {a : BitVec 64} {t : Nat × Nat × Nat} (h : TaskAt d a t) (he : Eqs d d' a 24) : TaskAt d' a t :=
  ⟨(he.mono (by decide)).usize h.1, (he.sub (by decide)).usize h.2.1, (he.sub (by decide)).usize h.2.2⟩

theorem Col.fits (h : Col c xs own0 lines d0 i ts m) : (ts.1, 24 * ts.2) ∈ vb 24 ts ++ own0 := by
  have := h.len
  rw [vb, ite_eq_right (by omega)]
  exact List.mem_append_left _ (List.mem_singleton_self _)

/-- **The state over a step** that leaves the held blocks, the `Vec`'s words and the loop's registers. -/
theorem Col.keep (h : Col c xs own0 lines d0 i ts m) {L : List (Nat × Nat)} (hb : Body c σ'' lines (vb 24 ts ++ own0) 0 m') (hs : Stay c L ((balancePs c.m0, 288) :: (vb 24 ts ++ own0)) m m') (hc : clear L 248 24 = true)
    (hL : ((tkL ++ L).all fun r ↦ Nat.ble r.2 r.1 || tkL.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true) (hr : ∀ r ∈ loopRegs, reg m' r = reg m r) : Col c xs own0 lines d0 i ts m' := by
  have he : Eqs m.dmem m'.dmem ts.1 (24 * ts.2) := hs.held (.inr ⟨_, List.mem_cons_of_mem _ h.fits, rfl, Nat.le_refl _⟩)
  have hl := h.len
  exact {
    body := ⟨_, hb⟩
    stay := ⟨(h.stay.fr.trans hs.fr).mono hL, h.stay.own.trans (hs.own.sub fun b hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hx))⟩
    len := hl
    buf := h.buf
    done := fun j t hj ht ↦ (h.done j t hj ht).keep (he.sub (by omega))
    cap := hs.fw h.cap (clear_sub hc (by decide) (by decide)) (by decide)
    ptr := hs.fw h.ptr (clear_sub hc (by decide) (by decide)) (by decide)
    count := hs.fw h.count (clear_sub hc (by decide) (by decide)) (by decide)
    rbp := by rw [hr _ (by simp [loopRegs])]; exact h.rbp
    r12 := by rw [hr _ (by simp [loopRegs])]; exact h.r12
    r13 := by rw [hr _ (by simp [loopRegs])]; exact h.r13
    r14 := by rw [hr _ (by simp [loopRegs])]; exact h.r14
    r15 := by rw [hr _ (by simp [loopRegs])]; exact h.r15 }

/-- What `next` gave, at `r`: no task, or task `i`. -/
@[expose] def GaveAt (c : Call) (shs : List (Nat × Nat)) (gs : List (List LeafBlock)) (xs : List (Nat × Nat × Nat)) (bs bg : BitVec 64 × Nat) (r a i : Nat) (m : MachineData) : Prop :=
  (i = xs.length ∧ FW c m r 0) ∨ ∃ t, xs[i]? = some t ∧ FW c m r 1 ∧ TaskAt m.dmem (bf c.m0 (r + 8)) t ∧ ItAt c shs gs xs bs bg a (i + 1) m

omit [Host] in
theorem gave_of {it : TasksIt} {r a : Nat} (hi : i ≤ xs.length) (h1 : it.sp = bs.1) (h2 : it.gp = bg.1) (h3 : it.rest shs gs = xs.drop i) (h : Gives shs gs it m.dmem (bf c.m0 r) (bf c.m0 a)) :
    GaveAt c shs gs xs bs bg r a i m := by
  obtain ⟨it', ⟨e1, e2⟩, h4, h5⟩ := h
  rw [h3] at h5
  split at h5
  · rename_i hn
    have := List.drop_eq_nil_iff.mp hn
    exact .inl ⟨by omega, ProverAsm.Bus.X64.wordAt_of_usizeAt h5.1⟩
  · rename_i g z z' rest hn
    obtain ⟨g1, g2⟩ := drop_cons hn
    obtain ⟨k1, k2, k3, k4, k5⟩ := h5
    refine .inr ⟨_, g1, ProverAsm.Bus.X64.wordAt_of_usizeAt k1, ⟨?_, ?_, ?_⟩, it', e1.trans h1, e2.trans h2, h4, k5.trans g2⟩
    · rw [← bf_off]; exact k2
    · rw [bf_off]; rw [bf_off] at k3; exact k3
    · rw [bf_off]; rw [bf_off] at k4; exact k4

/-- **The call of `next`** at the loop's head (2380 to 2385). -/
theorem col_next (C : LoopCtx k Sr c shs gs xs own0 bs bg s0) (h : Col c xs own0 lines d0 i ts st.data) (hi : ItAt c shs gs xs bs bg 272 i st.data) (hpc : st.pc = Host.addrOf (k + 2380)) (hs : Reaches s0 st)
    (cont : ∀ st2, st2.pc = Host.addrOf (k + 2385) → Col c xs own0 lines d0 i ts st2.data → reg st2.data .rbx = reg st.data .rbx → GaveAt c shs gs xs bs bg 2080 272 i st2.data → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  obtain ⟨σ1, hb⟩ := h.body
  obtain ⟨k', hk'⟩ := C.next
  obtain ⟨it, i1, i2, i3, i4⟩ := hi
  have oA : OneRegion tkF 2456 64 := one_of (by decide +kernel)
  let g := itG c.m0 st.data.dmem 0 []
  have hH : Here k c g tkF st := here_mk oA rfl hb hpc rfl (fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [frP_eval oA rfl]; exact h.r15
    · rw [frP_eval oA rfl]; exact h.r12) fun _ hw ↦ absurd hw List.not_mem_nil
  refine tk_walk tkF_walk oA rfl hH hE hb (by omega) C.placed hs fun lf st1 hlf hl hs1 ↦ ?_
  simp only [tkFLf, Bool.and_eq_true] at hlf
  obtain ⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩ := hlf
  obtain ⟨p1, p2, b1, t1, r1⟩ := calls_leaf oA rfl hE hb (by omega) hl l1 (by decide)
  have q1 := (regIs_eval hl l2).trans (frP_eval oA rfl _)
  have q2 := (regIs_eval hl l3).trans (frP_eval oA rfl _)
  have q3 := (regIs_eval hl l4).trans (frP_eval oA rfl _)
  have q4 := (regIs_eval hl l5).trans (frP_eval oA rfl _)
  have hi1 : ItAt c shs gs xs bs bg 272 i st1.data := ItAt.keep C ⟨it, i1, i2, i3, i4⟩ t1 (fun b hx ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hx)) (by decide) (by decide)
  obtain ⟨it1, j1, j2, j3, j4⟩ := hi1
  refine b1.next (b := bs) (b' := bg) hk' hE (by omega) p1 q1 q2 (by decide) (by decide) (.inr (by decide)) j3 C.kappa C.fine C.pos (List.mem_append_right _ C.memS) (List.mem_append_right _ C.memG) C.ne j1.symm j2.symm C.sizeS C.sizeG hs1
    fun σ2 st2 u1 u2 u3 u4 u5 u6 ↦ ?_
  have hr : ∀ r ∈ .rbx :: loopRegs, reg st2.data r = reg st.data r := fun r hr ↦ by
    have hc : calleeSaved r = true := by revert r; decide
    rw [u4 r hc]
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact r1 _ (by simp)
    · exact r1 _ (by simp)
    · exact q3.trans h.r12.symm
    · exact r1 _ (by simp)
    · exact r1 _ (by simp)
    · exact q4.trans h.r15.symm
  have hst : Stay c (frOf [(0, 0, 8)] ++ [(2080, 2080 + 32), (272, 272 + 152)]) ((balancePs c.m0, 288) :: (vb 24 ts ++ own0)) st.data st2.data := ⟨t1.fr.trans u3.fr, t1.own.trans u3.own⟩
  exact cont st2 (u1.trans p2) (h.keep u2 hst (by decide) (by decide) fun r hx ↦ hr r (List.mem_cons_of_mem _ hx)) (hr _ List.mem_cons_self) (gave_of h.len.2.2 j1 j2 j4 u5) u6

omit [Host] in
theorem word_nat {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : (BitVec.ofNat 64 v).toNat = v := by
  have : v < 2 ^ 64 := h.2 ▸ wordOf_lt_pow _ _ 8
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]

/-- **Whether there is a task, and room for it** (2385 to 2426, 2372 or 2390). -/
theorem col_test (C : LoopCtx k Sr c shs gs xs own0 bs bg s0) (h : Col c xs own0 lines d0 i ts st.data) (hg : GaveAt c shs gs xs bs bg 2080 272 i st.data) (hpc : st.pc = Host.addrOf (k + 2385)) (hs : Reaches s0 st)
    (cont : ∀ st2, Col c xs own0 lines d0 i ts st2.data → reg st2.data .rbx = reg st.data .rbx → Reaches s0 st2 →
      (st2.pc = Host.addrOf (k + 2426) ∧ i = xs.length) ∨ (∃ t, xs[i]? = some t ∧ TaskAt st2.data.dmem (bf c.m0 2088) t ∧ ItAt c shs gs xs bs bg 272 (i + 1) st2.data ∧
        ((st2.pc = Host.addrOf (k + 2372) ∧ i < ts.2) ∨ (st2.pc = Host.addrOf (k + 2390) ∧ i = ts.2 ∧ (reg st2.data .rsi).toNat = i))) → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  have hlen := h.len
  have hfew := C.few
  obtain ⟨σ1, hb⟩ := h.body
  have oA : OneRegion tkG 2456 64 := one_of (by decide +kernel)
  let tag : Bool := decide (i ≠ xs.length)
  have hi' : ∀ {t}, xs[i]? = some t → i < xs.length := fun ht ↦ (List.getElem?_eq_some_iff.mp ht).1
  have htag : FW c st.data 2080 (if tag then 1 else 0) := by
    rcases hg with ⟨e, hw⟩ | ⟨t, ht, hw, -⟩
    · rw [show tag = false by simp [tag, e]]; exact hw
    · rw [show tag = true by have := hi' ht; simp [tag]; omega]; exact hw
  let g := itG c.m0 st.data.dmem 0 [if tag then 1 else 0, reg st.data .r14, BitVec.ofNat 64 ts.2]
  have hH : Here k c g tkG st := here_mk oA rfl hb hpc rfl (fun p hp ↦ by
    obtain rfl := List.mem_singleton.mp hp
    simp only [Sym.eval]
    rfl) fun w hw ↦ by
    simp only [tkG, levTmpl, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · simp only [Sym.eval]
      show WordAt _ (bf c.m0 2080) 8 (if tag then (1 : BitVec 64) else 0).toNat
      rw [show (if tag then (1 : BitVec 64) else 0).toNat = if tag then 1 else 0 by split <;> rfl]
      exact htag
    · simp only [Sym.eval]
      show WordAt _ (bf c.m0 248) 8 (BitVec.ofNat 64 ts.2).toNat
      rw [word_nat h.cap]
      exact h.cap
  refine tk_walk tkG_walk oA rfl hH hE hb (by omega) C.placed hs fun lf st2 hlf hl hs2 ↦ ?_
  simp only [tkGLf, Bool.and_eq_true, Bool.or_eq_true] at hlf
  obtain ⟨⟨l1, l2⟩, l3⟩ := hlf
  obtain ⟨b1, t1, r1⟩ := still_leaf oA rfl hE hb (by omega) hl l1 (by decide)
  have hcol : Col c xs own0 lines d0 i ts st2.data := h.keep b1 t1 (by decide) (by decide) fun r hr ↦ by
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact r1 _ (by simp)
    · exact r1 _ (by simp)
    · exact r1 _ (by simp)
    · refine (regIs_eval hl l2).trans ?_
      simp only [Sym.eval]
      rfl
    · exact r1 _ (by simp)
  refine cont st2 hcol (r1 _ (by simp)) hs2 ?_
  have hn := none_eval (env := tkG.envAt k g st.data) (b := tag) rfl
  have task : has noneC false lf = true → ∃ t, xs[i]? = some t ∧ TaskAt st2.data.dmem (bf c.m0 2088) t ∧ ItAt c shs gs xs bs bg 272 (i + 1) st2.data := fun hx ↦ by
    have := has_eval hx hl.2.1
    rw [hn] at this
    rcases hg with ⟨e, -⟩ | ⟨t, ht, -, h4, h5⟩
    · simp [tag, e] at this
    · exact ⟨t, ht, h4.keep (t1.eqs (o := 2088) (n := 24) (by decide) (by decide)), h5.keep C t1 (fun b hx ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hx)) (by decide) (by decide)⟩
  have hroom := room_eval (env := tkG.envAt k g st.data)
  have hr14 : (reg st.data .r14 + BitVec.ofNat 64 18446744073709551615).toNat = i := by
    rw [BitVec.toNat_add, h.r14, BitVec.toNat_ofNat]
    omega
  have hroom : roomC.eval (tkG.envAt k g st.data) = decide (i ≠ ts.2) := by
    rw [hroom]
    have e1 : (tkG.envAt k g st.data).vars 19 = reg st.data .r14 := rfl
    have e2 : (tkG.envAt k g st.data).vars 20 = BitVec.ofNat 64 ts.2 := rfl
    rw [e1, e2, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    have e3 := word_nat h.cap
    constructor
    · intro hx he
      exact hx (BitVec.eq_of_toNat_eq (by rw [hr14, e3]; exact he))
    · intro hx he
      have := congrArg BitVec.toNat he
      rw [hr14, e3] at this
      exact hx this
  rcases l3 with (⟨k1, k2⟩ | ⟨⟨k1, k2⟩, k3⟩) | ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩
  · have := has_eval k2 hl.2.1
    rw [hn] at this
    exact .inl ⟨at_pc hl (beq_iff_eq.mp k1), by simpa [tag] using this⟩
  · obtain ⟨t, t1, t2, t3⟩ := task k2
    have := has_eval k3 hl.2.1
    rw [hroom, decide_eq_true_eq] at this
    exact .inr ⟨t, t1, t2, t3, .inl ⟨at_pc hl (beq_iff_eq.mp k1), by omega⟩⟩
  · obtain ⟨t, t1, t2, t3⟩ := task k2
    have := has_eval k3 hl.2.1
    rw [hroom, decide_eq_false_iff_not, not_not] at this
    refine .inr ⟨t, t1, t2, t3, .inr ⟨at_pc hl (beq_iff_eq.mp k1), this, ?_⟩⟩
    rw [regIs_eval hl k4]
    simp only [Sym.eval, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq]
    exact hr14

/-- **The buffer grows** (2390 to 2372): RBX is its address then. -/
theorem col_grow (C : LoopCtx k Sr c shs gs xs own0 bs bg s0) (h : Col c xs own0 lines d0 i ts st.data) (hi : ItAt c shs gs xs bs bg 272 (i + 1) st.data) {t : Nat × Nat × Nat} (ht : TaskAt st.data.dmem (bf c.m0 2088) t)
    (hf : i = ts.2) (hsi : (reg st.data .rsi).toNat = i) (hpc : st.pc = Host.addrOf (k + 2390)) (hs : Reaches s0 st) (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (cont : ∀ ts' st2, st2.pc = Host.addrOf (k + 2372) → Col c xs own0 lines d0 i ts' st2.data → i < ts'.2 → reg st2.data .rbx = ts'.1 → ItAt c shs gs xs bs bg 272 (i + 1) st2.data → TaskAt st2.data.dmem (bf c.m0 2088) t → Reaches s0 st2 →
      Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  have hlen := h.len
  have hfew := C.few
  obtain ⟨σ1, hb⟩ := h.body
  obtain ⟨it, i1, i2, i3, i4⟩ := hi
  have oA : OneRegion tkH 2456 64 := one_of (by decide +kernel)
  let g := itG c.m0 st.data.dmem 272 [reg st.data .rsi]
  have hH : Here k c g tkH st := here_mk oA rfl hb hpc rfl (fun p hp ↦ by
    obtain rfl := List.mem_singleton.mp hp
    simp only [Sym.eval]
    rfl) fun w hw ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    have hj := List.mem_range.mp hj
    simp only [Sym.eval]
    show WordAt _ (bf c.m0 (272 + 8 * j)) 8 (itG _ _ _ _ (30 + j)).toNat
    rw [itG_word]
    exact hb.word hE (by omega) (by omega)
  have hw := it_words i3 (w := fun j ↦ wordOf st.data.dmem (bf c.m0 (272 + 8 * j)) 8) fun j hj ↦ by rw [bf_off]; exact hb.word hE (by omega) (by omega)
  have v : ∀ j, ((tkH.envAt k g st.data).vars (30 + j)).toNat = wordOf st.data.dmem (bf c.m0 (272 + 8 * j)) 8 := fun j ↦ itG_word
  have hk0 : steps0 it < 2 ^ 40 := by
    have := steps0_le shs gs it
    rw [i4, List.length_drop] at this
    omega
  refine tk_walk tkH_walk oA rfl hH hE hb (by omega) C.placed hs fun lf st1 hlf hl hs1 ↦ ?_
  simp only [tkHLf, Bool.and_eq_true, Bool.or_eq_true] at hlf
  obtain ⟨l1, l2⟩ := hlf
  obtain ⟨p1, p2, b1, t1, r1⟩ := calls_leaf oA rfl hE hb (by omega) hl l1 (by decide)
  rcases l2 with l2 | l2
  · have := has_eval l2 hl.2.1
    rw [back_eval', v 18, hw.1] at this
    cases this
  obtain ⟨⟨⟨⟨l2, l3⟩, l4⟩, l5⟩, l6⟩ := l2
  have q1 := (regIs_eval hl l2).trans (frP_eval oA rfl _)
  have q2 : reg st1.data .rsi = reg st.data .rsi := (regIs_eval hl l3).trans (by simp only [Sym.eval]; rfl)
  have q3 : (reg st1.data .rcx).toNat = 8 := by rw [regIs_eval hl l4]; rfl
  have q4 : (reg st1.data .r8).toNat = 24 := by rw [regIs_eval hl l5]; rfl
  have q5 : (reg st1.data .rdx).toNat = steps0 it + 1 := by
    rcases l6 with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · have := has_eval k1 hl.2.1
      rw [front_eval, v 12, decide_eq_true_eq] at this
      rw [regIs_eval hl k2, hw.2.1 this]
      rfl
    · have := has_eval k1 hl.2.1
      rw [front_eval, v 12, decide_eq_false_iff_not] at this
      have h40 := (v 10).trans (hw.2.2 this)
      rw [regIs_eval hl k2, more_eval (by rw [h40]; exact hk0), h40]
  -- The call.
  let H : VecHdr := ⟨BitVec.ofNat 64 ts.2, ts.1⟩
  have hcap : H.cap.toNat = ts.2 := word_nat h.cap
  have hvb : vb 24 ts = H.block 24 := by
    have := vb_hdr 24 H
    rw [hcap] at this
    exact this
  have hcol1 : ∀ {o v : Nat}, FW c st.data o v → clear (frOf tkHLim) o = true → o + 8 ≤ 2528 → FW c st1.data o v := fun h1 h2 h3 ↦ t1.fw h1 h2 h3
  have hv : RawVecAt st1.data.dmem (bf c.m0 248) H := by
    refine ⟨by rw [hcap]; exact hcol1 h.cap (by decide) (by decide), ?_⟩
    have := hcol1 h.ptr (by decide) (by decide)
    rw [show bf c.m0 248 + 8#64 = bf c.m0 256 from bf_off c.m0 248 8]
    exact this
  rw [hvb] at b1 t1
  obtain ⟨kr, hkr⟩ := C.core
  obtain ⟨kf, hkf⟩ := C.grow
  have hsmall : 24 * (2 * ts.2 + (steps0 it + 1) + 4) + 8 ≤ 2 ^ 63 := by omega
  refine b1.reserve (h := H) (k := k) C.jobs hkr hkf C.malloc C.realloc hE (by omega) p1 (by decide) q1 (BitVec.eq_of_toNat_eq (by rw [q2, hsi, hcap]; exact hf)) q5 q3 q4 hv (by decide) (by rw [hcap]; exact hsmall) hs1 hR
    fun σ2 h' st2 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 ↦ ?_
  rw [hcap] at u6 u9
  have hr2 : ∀ r ∈ loopRegs, reg st2.data r = reg st.data r := fun r hr ↦ by
    have hc : calleeSaved r = true := by revert r; decide
    rw [u4 r hc]
    exact r1 r hr
  -- RBX is read from its word.
  have oI : OneRegion tkI 2456 64 := one_of (by decide +kernel)
  let g2 := itG c.m0 st2.data.dmem 0 [h'.ptr]
  have w256 : FW c st2.data 256 h'.ptr.toNat := by
    have := u5.2
    rw [show bf c.m0 248 + 8#64 = bf c.m0 256 from bf_off c.m0 248 8] at this
    exact this
  have hH2 : Here k c g2 tkI st2 := here_mk oI rfl u2 (u1.trans p2) rfl (fun _ hp ↦ absurd hp List.not_mem_nil) fun w hw ↦ by
    obtain rfl := List.mem_singleton.mp hw
    simp only [Sym.eval]
    exact w256
  refine tk_walk tkI_walk oI rfl hH2 hE u2 (by omega) C.placed u10 fun lf3 st3 hlf3 hl3 hs3 ↦ ?_
  simp only [tkILf, Bool.and_eq_true] at hlf3
  obtain ⟨⟨m1, m2⟩, m3⟩ := hlf3
  obtain ⟨b3, t3, r3⟩ := still_leaf oI rfl hE u2 (by omega) hl3 m2 (by decide)
  have hvb' : vb 24 (h'.ptr, h'.cap.toNat) = h'.block 24 := vb_hdr 24 h'
  have t13 : Stay c (frOf tkHLim ++ ([(248, 248 + 16)] ++ frOf [])) ((balancePs c.m0, 288) :: own0) st.data st3.data := by
    refine ⟨t1.fr.trans (u3.fr.trans t3.fr), (t1.own.sub ?_).trans (u3.own.trans (t3.own.sub ?_))⟩ <;>
      exact fun b hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hx)
  have hcap' : i < h'.cap.toNat := by omega
  -- The tasks of the old buffer are in the new one.
  have hmem1 := h.fits
  have hmap : Mapped st.data.dmem ts.1 (24 * ts.2) := (ProverAsm.Whir.Open.own_live hb.call hmem1).1
  have hblk : (h'.ptr, 24 * h'.cap.toNat) ∈ h'.block 24 ++ own0 := by
    rw [← hvb', vb, ite_eq_right (by simp only; omega)]
    exact List.mem_append_left _ (List.mem_singleton_self _)
  have hmoved : Moved st.data.dmem st3.data.dmem ts.1 h'.ptr (24 * i) := fun j hj ↦ by
    have e2 : ∀ x < 24 * ts.2, st1.data.dmem.get? (ts.1 + BitVec.ofNat 64 x) = st.data.dmem.get? (ts.1 + BitVec.ofNat 64 x) := fun x hx ↦
      t1.own (ts.1, 24 * ts.2) (List.mem_cons_of_mem _ (by rw [← hvb]; exact hmem1)) _ (inRange_lt' hx)
    have e1 := moved_bytesOf u9 (fun x hx ↦ by rw [show H.ptr = ts.1 from rfl, e2 x hx]; exact hmap x hx) j (by omega)
    have e3 : st3.data.dmem.get? (h'.ptr + BitVec.ofNat 64 j) = st2.data.dmem.get? (h'.ptr + BitVec.ofNat 64 j) := t3.own (h'.ptr, 24 * h'.cap.toNat) (List.mem_cons_of_mem _ hblk) _ (inRange_lt' (by omega))
    rw [e3, e1]
    exact e2 j (by omega)
  refine cont (h'.ptr, h'.cap.toNat) st3 (at_pc hl3 (beq_iff_eq.mp m1)) ?_ hcap' ((regIs_eval hl3 m3).trans (by simp only [Sym.eval]; rfl))
    (ItAt.keep C ⟨it, i1, i2, i3, i4⟩ t13 (fun b hx ↦ List.mem_cons_of_mem _ hx) (by decide) (by decide)) (ht.keep (t13.eqs (o := 2088) (n := 24) (by decide) (by decide))) hs3
  have hr : ∀ r ∈ loopRegs, reg st3.data r = reg st.data r := fun r hx ↦ (r3 r hx).trans (hr2 r hx)
  exact {
    body := ⟨σ2, by rw [hvb']; exact b3⟩
    stay := ⟨(h.stay.fr.trans t13.fr).mono (by decide), h.stay.own.trans t13.own⟩
    len := ⟨hlen.1, by simp only; omega, hlen.2.2⟩
    buf := ⟨(ProverAsm.Whir.Open.own_live b3.call hblk).2.2.1, u8, u7⟩
    done := fun j t hj hx ↦ by
      obtain ⟨d1, d2, d3⟩ := h.done j t hj hx
      have hm := hmoved.sub (o := 24 * j) (k := 24) (by omega)
      exact ⟨(hm.zero (by decide)).usize d1, (hm.sub (by decide)).usize d2, (hm.sub (by decide)).usize d3⟩
    cap := t3.fw u5.1 (by decide) (by decide)
    ptr := t3.fw w256 (by decide) (by decide)
    count := t13.fw h.count (by decide) (by decide)
    rbp := by rw [hr _ (by simp [loopRegs])]; exact h.rbp
    r12 := by rw [hr _ (by simp [loopRegs])]; exact h.r12
    r13 := by rw [hr _ (by simp [loopRegs])]; exact h.r13
    r14 := by rw [hr _ (by simp [loopRegs])]; exact h.r14
    r15 := by rw [hr _ (by simp [loopRegs])]; exact h.r15 }

/-- **The task goes to the buffer** (2372 to 2380). -/
theorem col_push (C : LoopCtx k Sr c shs gs xs own0 bs bg s0) (h : Col c xs own0 lines d0 i ts st.data) (hi : ItAt c shs gs xs bs bg 272 (i + 1) st.data) {t : Nat × Nat × Nat} (ht : TaskAt st.data.dmem (bf c.m0 2088) t) (hx : xs[i]? = some t)
    (hf : i < ts.2) (hbx : reg st.data .rbx = ts.1) (hpc : st.pc = Host.addrOf (k + 2372)) (hs : Reaches s0 st)
    (cont : ∀ st2, st2.pc = Host.addrOf (k + 2380) → Col c xs own0 lines d0 (i + 1) ts st2.data → reg st2.data .rbx = ts.1 → ItAt c shs gs xs bs bg 272 (i + 1) st2.data → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  have hlen := h.len
  have hfew := C.few
  have hi' : i < xs.length := (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨σ1, hb⟩ := h.body
  have hmem := h.fits
  have hwrap := (ProverAsm.Whir.Open.own_live hb.call hmem).2.1
  unfold NoWrap at hwrap
  simp only at hwrap
  have oA : SlotRegion tkJ := ⟨rfl, rfl, rfl, rfl, by decide⟩
  let g := itG c.m0 st.data.dmem 0 [off ts.1 (24 * i), reg st.data .rbp, ts.1, reg st.data .r14, BitVec.ofNat 64 t.1, BitVec.ofNat 64 t.2.1, BitVec.ofNat 64 t.2.2]
  have tw : ∀ {o v : Nat}, UsizeAt st.data.dmem (bf c.m0 o) v → WordAt st.data.dmem (bf c.m0 o) 8 (BitVec.ofNat 64 v).toNat := fun h ↦ by
    have := ProverAsm.Bus.X64.wordAt_of_usizeAt h
    rw [word_nat this]
    exact this
  have ht2 := ht.2.1
  have ht3 := ht.2.2
  rw [bf_off] at ht2 ht3
  have hbase : (off ts.1 (24 * i)).toNat = ts.1.toNat + 24 * i := toNat_add_ofNat _ _ (by omega)
  have hrbp := h.rbp
  have h0 : (tkJ.envAt k g st.data).base 0 = rspOf c.m0 - BitVec.ofNat 64 (2456 + 8) := rfl
  refine slot_walk (g := g) (b := (ts.1, 24 * ts.2)) (i := i) tkJ_walk oA rfl hE hb (by omega) C.placed hs hmem (by simp only; omega) rfl hpc rfl (fun p hp ↦ ?_) (fun w hw ↦ ?_) (fun p hp ↦ ?_) fun lf st2 hlf hl hs2 K1 K2 K3 ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · simp only [Sym.eval]; rfl
    · simp only [Sym.eval]; exact hbx
    · simp only [Sym.eval]; rfl
    · refine h.r13.trans ?_
      show _ = (tkJ.envAt k g st.data).base 0 + BitVec.ofInt 64 ((2088 + 8 : Nat) : Int)
      rw [h0, BitVec.ofInt_natCast]
      exact (ProverAsm.Whir.Open.frame_slot (n := 64) 2088).symm
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    have hj := List.mem_range.mp hj
    simp only [Sym.eval]
    match j, hj with
    | 0, _ => exact tw ht.1
    | 1, _ => exact tw ht2
    | 2, _ => exact tw ht3
  · obtain rfl := List.mem_singleton.mp hp
    simp only [Sym.eval, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq]
    show reg st.data .rbp + ts.1 = off ts.1 (24 * i) + BitVec.ofInt 64 (-24)
    apply BitVec.eq_of_toNat_eq
    have e : (BitVec.ofInt 64 (-24)).toNat = 2 ^ 64 - 24 := by decide
    rw [BitVec.toNat_add, BitVec.toNat_add, hrbp, hbase, e]
    omega
  simp only [tkJLf, Bool.and_eq_true] at hlf
  obtain ⟨⟨⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩, l6⟩, l7⟩, l8⟩ := hlf
  obtain ⟨b1, f1, o1, r1⟩ := K1 _ _ l2 (by decide)
  simp only [wordsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at l7 l8
  have hslot : ∀ q, InRange (off ts.1 (24 * i)) 24 q → InRange ts.1 (24 * ts.2) q := fun q hq ↦ by
    have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
    exact (NativeRustcX64.Sym.inRange_iff (by omega)).mpr (by omega)
  -- The other blocks.
  have hnd := ProverAsm.Whir.Open.own_nodup hb.call
  have t1 : Stay c (frOf tkJLim) ((balancePs c.m0, 288) :: own0) st.data st2.data := by
    refine ⟨f1, fun b hx q hq ↦ o1 q (fun hst ↦ ?_) fun hsl ↦ ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hE.home.stk_blocks hst ⟨_, List.mem_cons_self, hq⟩
      · exact hb.call.own_stk hE.home (List.mem_append_right _ hx) hq hst
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hb.call.own_ps hE.home hmem (hslot q hsl) hq
      · have e := ProverAsm.Whir.Open.own_eq hb.call (List.mem_append_right _ hx) hmem hq (hslot q hsl)
        rw [vb, ite_eq_right (by omega)] at hnd
        exact (List.nodup_append.mp hnd).2.2 _ (List.mem_singleton_self _) b hx e.symm
  have same : ∀ j < i, Eqs st.data.dmem st2.data.dmem (off ts.1 (24 * j)) 24 := fun j hj x hx ↦ by
    have hin : InRange ts.1 (24 * ts.2) (off ts.1 (24 * j) + BitVec.ofNat 64 x) := by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_lt' (by omega)
    refine o1 _ (hb.call.own_stk hE.home hmem hin) fun hq ↦ ?_
    have hq : InRange (off ts.1 (24 * i)) 24 (off ts.1 (24 * j) + BitVec.ofNat 64 x) := hq
    have h1 := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
    have h2 : (off ts.1 (24 * j) + BitVec.ofNat 64 x).toNat = ts.1.toNat + 24 * j + x := by
      have : (off ts.1 (24 * j)).toNat = ts.1.toNat + 24 * j := toNat_add_ofNat _ _ (by omega)
      rw [toNat_add_ofNat _ _ (by omega), this]
    omega
  have us : ∀ {o v : Nat} {s : Sym}, hasWord tkJ lf.S 1 o s = true → s.eval (tkJ.envAt k g st.data) = BitVec.ofNat 64 v → v < 2 ^ 64 → UsizeAt st2.data.dmem (off (off ts.1 (24 * i)) o) v := fun h1 h2 h3 ↦ by
    have := K3 _ _ h1
    rw [h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h3] at this
    exact ProverAsm.Bus.X64.usizeAt_of_wordAt this h3
  have hnew : TaskAt st2.data.dmem (off ts.1 (24 * i)) t := by
    refine ⟨?_, us l8.2.1 (by simp only [Sym.eval]; rfl) ht.2.1.1, us l8.2.2 (by simp only [Sym.eval]; rfl) ht.2.2.1⟩
    have := us l8.1 (v := t.1) (by simp only [Sym.eval]; rfl) ht.1.1
    rwa [show off (off ts.1 (24 * i)) 0 = off ts.1 (24 * i) from BitVec.add_zero _] at this
  have r14 : (reg st2.data .r14).toNat = i + 1 + 1 := by
    rw [regIs_eval hl l6]
    simp only [Sym.eval, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq]
    show (reg st.data .r14 + BitVec.ofNat 64 1).toNat = _
    rw [BitVec.toNat_add, h.r14, BitVec.toNat_ofNat]
    omega
  refine cont st2 (at_pc hl (beq_iff_eq.mp l1)) ?_ ((regIs_eval hl l3).trans (by simp only [Sym.eval]; rfl)) (ItAt.keep C hi t1 (fun b hx ↦ List.mem_cons_of_mem _ hx) (by decide) (by decide)) hs2
  exact {
    body := ⟨σ1, b1⟩
    stay := ⟨(h.stay.fr.trans t1.fr).mono (by decide), h.stay.own.trans t1.own⟩
    len := ⟨by omega, by omega, by omega⟩
    buf := h.buf
    done := fun j t' hj hx' ↦ by
      by_cases he : j = i
      · subst he
        rw [hx] at hx'
        obtain rfl := Option.some.inj hx'
        exact hnew
      · exact (h.done j t' (by omega) hx').keep (same j (by omega))
    cap := t1.fw h.cap (by decide) (by decide)
    ptr := t1.fw h.ptr (by decide) (by decide)
    count := by
      have := K2 264 (.var 21) l7
      simp only [Sym.eval] at this
      have e : ((tkJ.envAt k g st.data).vars 21).toNat = i + 1 := h.r14
      rw [e] at this
      exact this
    rbp := by
      rw [regIs_eval hl l4]
      simp only [Sym.eval, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq]
      show (BitVec.ofNat 64 24 + reg st.data .rbp).toNat = _
      rw [BitVec.toNat_add, hrbp, BitVec.toNat_ofNat]
      omega
    r12 := by rw [r1 _ (by simp)]; exact h.r12
    r13 := by
      refine (regIs_eval hl l5).trans ?_
      show (tkJ.envAt k g st.data).base 0 + BitVec.ofInt 64 ((2088 + 8 : Nat) : Int) = _
      rw [h0, BitVec.ofInt_natCast]
      exact ProverAsm.Whir.Open.frame_slot (n := 64) 2088
    r14 := r14
    r15 := by rw [r1 _ (by simp)]; exact h.r15 }

/-- What the loop leaves at directive 2431: all tasks in the buffer, its `Vec` at `848`. -/
@[expose] def Collected (c : Call) (xs : List (Nat × Nat × Nat)) (own0 : List (BitVec 64 × Nat)) (lines : Nat → BitVec 64 × Nat) (d0 : MachineData) (ts : BitVec 64 × Nat) (m : MachineData) : Prop :=
  (∃ σ'', Body c σ'' lines (vb 24 ts ++ own0) 0 m) ∧ Stay c tkL ((balancePs c.m0, 288) :: own0) d0 m ∧ TasksOk c ts xs m ∧ (reg m .r12).toNat = xs.length

/-- **The `Vec` goes to its place** (2426 to 2431). -/
theorem col_end (C : LoopCtx k Sr c shs gs xs own0 bs bg s0) (h : Col c xs own0 lines d0 i ts st.data) (hf : i = xs.length) (hpc : st.pc = Host.addrOf (k + 2426)) (hs : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st2 ↦ st2.pc = Host.addrOf (k + 2431) ∧ Collected c xs own0 lines d0 ts st2.data ∧ Reaches s0 st2) st := by
  have hE := C.entry
  have hS := C.stack
  have hlen := h.len
  obtain ⟨σ1, hb⟩ := h.body
  have hwrap := (ProverAsm.Whir.Open.own_live hb.call h.fits).2.1
  have oA : OneRegion tkK 2456 64 := ⟨rfl, rfl, rfl, ⟨[848], rfl, by decide⟩, rfl, rfl, by decide⟩
  let g := itG c.m0 st.data.dmem 0 [BitVec.ofNat 64 ts.2, ts.1, BitVec.ofNat 64 i]
  have hH : Here k c g tkK st := here_mk oA rfl hb hpc rfl (fun _ hp ↦ absurd hp List.not_mem_nil) fun w hw ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    have hj := List.mem_range.mp hj
    simp only [Sym.eval]
    match j, hj with
    | 0, _ =>
      show WordAt _ (bf c.m0 248) 8 (BitVec.ofNat 64 ts.2).toNat
      rw [word_nat h.cap]
      exact h.cap
    | 1, _ => exact h.ptr
    | 2, _ =>
      show WordAt _ (bf c.m0 264) 8 (BitVec.ofNat 64 i).toNat
      rw [word_nat h.count]
      exact h.count
  refine tk_walk tkK_walk oA rfl hH hE hb (by omega) C.placed hs fun lf st2 hlf hl hs2 ↦ ?_
  simp only [tkKLf, Bool.and_eq_true] at hlf
  obtain ⟨⟨⟨l1, l2⟩, l3⟩, l4⟩ := hlf
  simp only [wordsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at l4
  obtain ⟨b1, t1, -⟩ := still_leaf oA rfl hE hb (by omega) hl l2 (by decide)
  have w1 : FW c st2.data 848 ts.2 := by
    have := leaf_fr oA rfl hl l4.1
    simp only [Sym.eval] at this
    rw [← word_nat h.cap]
    exact this
  have w2 : FW c st2.data 856 ts.1.toNat := by
    have := leaf_fr oA rfl hl l4.2.1
    simp only [Sym.eval] at this
    exact this
  have w3 : FW c st2.data 864 i := by
    have := leaf_fr oA rfl hl l4.2.2
    simp only [Sym.eval] at this
    rw [← word_nat h.count]
    exact this
  have us : ∀ {o v : Nat}, FW c st2.data o v → UsizeAt st2.data.dmem (bf c.m0 o) v := fun h ↦ ProverAsm.Bus.X64.usizeAt_of_wordAt h (h.2 ▸ wordOf_lt_pow _ _ 8)
  have he : Eqs st.data.dmem st2.data.dmem ts.1 (24 * ts.2) := t1.held (.inr ⟨_, List.mem_cons_of_mem _ h.fits, rfl, Nat.le_refl _⟩)
  have hbuf := h.buf
  refine .done _ ⟨at_pc hl (beq_iff_eq.mp l1), ⟨⟨σ1, b1⟩, ⟨(h.stay.fr.trans t1.fr).mono (by decide), h.stay.own.trans (t1.own.sub fun b hx ↦ ?_)⟩, ⟨⟨⟨ts.2, us w1, ?_, ?_, by omega, by omega, hbuf.1, hbuf.2.1⟩, us w1⟩, hwrap, fun j hj ↦ ?_⟩, ?_⟩, hs2⟩
  · exact (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hx)
  · rw [bf_off]; exact us w2
  · rw [bf_off, ← hf]; exact us w3
  · have := (h.done j xs[j] (by omega) (List.getElem?_eq_getElem hj)).keep (he.sub (by omega))
    obtain ⟨a1, a2, a3⟩ := this
    have oo : ∀ x, off (off ts.1 (24 * j)) x = off ts.1 (24 * j + x) := fun x ↦ by rw [off, off, off, BitVec.add_assoc, BitVec.ofNat_add]
    rw [oo] at a2 a3
    exact ⟨a1, a2, a3⟩
  · rw [regIs_eval hl l3]
    simp only [Sym.eval]
    show (BitVec.ofNat 64 i).toNat = _
    rw [word_nat h.count]
    exact hf

/-- **The loop**, from its head with `i` tasks in the buffer. -/
theorem loop_all (C : LoopCtx k Sr c shs gs xs own0 bs bg s0) : ∀ n i ts st, n = xs.length - i → Col c xs own0 lines d0 i ts st.data → reg st.data .rbx = ts.1 → ItAt c shs gs xs bs bg 272 i st.data → st.pc = Host.addrOf (k + 2380) → Reaches s0 st →
    Eventually (step1 Host.exe) (fun st2 ↦ (st2.pc = Host.addrOf (k + 2431) ∧ (∃ ts, Collected c xs own0 lines d0 ts st2.data) ∧ Reaches s0 st2) ∨ BalanceRefused k s0 st2) st
  | n, i, ts, st, hn, h, hbx, hi, hpc, hs => by
    refine col_next C h hi hpc hs fun st1 p1 h1 x1 g1 s1 ↦ ?_
    refine col_test C h1 g1 p1 s1 fun st2 h2 x2 s2 hx ↦ ?_
    have push : ∀ {t ts'} {st3 : MachineState}, xs[i]? = some t → Col c xs own0 lines d0 i ts' st3.data → ItAt c shs gs xs bs bg 272 (i + 1) st3.data → TaskAt st3.data.dmem (bf c.m0 2088) t → i < ts'.2 → reg st3.data .rbx = ts'.1 →
        st3.pc = Host.addrOf (k + 2372) → Reaches s0 st3 → Eventually (step1 Host.exe) (fun st2 ↦ (st2.pc = Host.addrOf (k + 2431) ∧ (∃ ts, Collected c xs own0 lines d0 ts st2.data) ∧ Reaches s0 st2) ∨ BalanceRefused k s0 st2) st3 :=
      fun {t ts' st3} ht h3 i3 t3 f3 x3 p3 s3 ↦ by
        have hlt := (List.getElem?_eq_some_iff.mp ht).1
        exact col_push C h3 i3 t3 ht f3 x3 p3 s3 fun st4 p4 h4 x4 i4 s4 ↦ loop_all C (xs.length - (i + 1)) (i + 1) ts' st4 rfl h4 x4 i4 p4 s4
    rcases hx with ⟨p2, e⟩ | ⟨t, ht, t2, i2, ⟨p2, hf⟩ | ⟨p2, hf, hsi⟩⟩
    · exact (col_end C h2 e p2 s2).mono fun st3 ⟨a1, a2, a3⟩ ↦ .inl ⟨a1, ⟨ts, a2⟩, a3⟩
    · exact push ht h2 i2 t2 hf (x2.trans (x1.trans hbx)) p2 s2
    · exact col_grow C h2 i2 t2 hf hsi p2 s2 (fun _ hx ↦ .inr hx) fun ts' st3 p3 h3 f3 x3 i3 t3 s3 ↦ push ht h3 i3 t3 f3 x3 p3 s3
termination_by n => n

end

#guard_axioms loop_all

end

end ProverAsm.Bus.X64.Balance.CutState
