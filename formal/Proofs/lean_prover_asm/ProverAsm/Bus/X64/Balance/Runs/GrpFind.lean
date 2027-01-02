module

public import ProverAsm.Bus.X64.Balance.Runs.GrpTmpl
public import ProverAsm.Bus.X64.Balance.Runs.ShapeSort
import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# A group's blocks in `leaf::prove_balance`: the pointers to them (directives 1827 to 1877)

- `refTo bs sh j`: which of the first `j` blocks are of the shape `sh`. `PtrBuf`: pointers in a buffer of their own.
- `find_first`: from 1827 to the first block of the shape in the buffer, by the blocks left. `collect_ptrs`: the others, to 1877, by the blocks left.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Rows ProverAsm.Contract.Sort
open ProverAsm.Statement.RawVec
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Bus.Leaves (LeafBlock)

/-- The values at the ghosts of a walk. -/
local macro "ev" l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Sym.eval, env_vars, pG_18, pG_19, pG_20, pG_21, pG_22, pG_23, pG_24, pG_25, pG_26, pG_27, pG_28, pG_29, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq, ProverAsm.Bus.X64.LayoutOf.DyingNext.mul_eq] $(l)?)

@[expose] public section

/-- What the making of one group writes of the frame. -/
def gcL : List (Nat × Nat) := [(8, 48), (64, 112), (160, 168), (192, 200), (232, 240), (272, 296), (608, 616), (1392, 1416), (2080, 2104)]

/-- The block `i` is of the shape `sh`. -/
def ofShape (bs : List LeafBlock) (sh : Nat × Nat) (i : Nat) : Bool := decide (((bs.getD i default).kappa, (bs.getD i default).rows) = sh)

/-- Which of the first `j` blocks are of the shape `sh`. -/
def refTo (bs : List LeafBlock) (sh : Nat × Nat) (j : Nat) : List Nat := (List.range j).filter (ofShape bs sh)

/-- The address of block `i`. -/
def ptrTo (buf : BitVec 64 × Nat) (i : Nat) : Nat := (off buf.1 (88 * i)).toNat

/-- **The pointers `xs` in the buffer `ps`.** -/
structure PtrBuf [Kraken.Labels] (c : Call) (own1 : List (BitVec 64 × Nat)) (lines : Nat → BitVec 64 × Nat) (d1 : MachineData) (xs : List Nat) (ps : BitVec 64 × Nat) (m : MachineData) : Prop where
  body : ∃ σ'', Body c σ'' lines (vb 8 ps ++ own1) 0 m
  stay : Stay c gcL ((balancePs c.m0, 288) :: own1) d1 m
  len : 0 < xs.length ∧ xs.length ≤ ps.2
  buf : ps.1 ≠ 0 ∧ ps.1.toNat % 8 = 0 ∧ 8 * ps.2 < 2 ^ 63
  ptrs : ElemsAt UsizeAt 8 m.dmem ps.1 xs

/-- **No block of the shape yet** among the first `j` (directive 1827). -/
structure Find [Kraken.Labels] (c : Call) (bs : List LeafBlock) (buf : BitVec 64 × Nat) (own1 : List (BitVec 64 × Nat)) (lines : Nat → BitVec 64 × Nat) (d1 : MachineData) (sh : Nat × Nat) (j : Nat) (m : MachineData) : Prop where
  body : ∃ σ'', Body c σ'' lines own1 0 m
  stay : Stay c gcL ((balancePs c.m0, 288) :: own1) d1 m
  range : j < bs.length
  none_ : refTo bs sh j = []
  r15 : reg m .r15 = off buf.1 (88 * j)
  rax : (reg m .rax).toNat = 88 * (bs.length - j)
  rbx : reg m .rbx = BitVec.ofNat 64 sh.1
  r14 : reg m .r14 = BitVec.ofNat 64 sh.2
  r12 : reg m .r12 = off buf.1 (88 * bs.length)

/-- **The blocks of the shape among the first `j`** have their pointers in the buffer `ps` (directive 1853). -/
structure Coll [Kraken.Labels] (c : Call) (bs : List LeafBlock) (buf : BitVec 64 × Nat) (own1 : List (BitVec 64 × Nat)) (lines : Nat → BitVec 64 × Nat) (d1 : MachineData) (sh : Nat × Nat) (j : Nat) (ps : BitVec 64 × Nat) (m : MachineData) : Prop where
  at_ : PtrBuf c own1 lines d1 ((refTo bs sh j).map (ptrTo buf)) ps m
  range : j < bs.length
  cap : FW c m 272 ps.2
  ptr : FW c m 280 ps.1.toNat
  count : FW c m 608 (refTo bs sh j).length
  r15 : reg m .r15 = off buf.1 (88 * j)
  rax : reg m .rax = ps.1
  rbx : reg m .rbx = BitVec.ofNat 64 sh.1
  r14 : reg m .r14 = BitVec.ofNat 64 sh.2
  r12 : reg m .r12 = off buf.1 (88 * bs.length)

/-- **All blocks of the shape have their pointers in the buffer** (directive 1877). -/
structure CollEnd [Kraken.Labels] (c : Call) (bs : List LeafBlock) (buf : BitVec 64 × Nat) (own1 : List (BitVec 64 × Nat)) (lines : Nat → BitVec 64 × Nat) (d1 : MachineData) (sh : Nat × Nat) (ps : BitVec 64 × Nat) (m : MachineData) : Prop where
  at_ : PtrBuf c own1 lines d1 ((refTo bs sh bs.length).map (ptrTo buf)) ps m
  cap : FW c m 272 ps.2
  ptr : FW c m 280 ps.1.toNat
  count : FW c m 608 (refTo bs sh bs.length).length

/-- **The first block of the shape is the last block** `j` (directive 1893). -/
structure CollOne [Kraken.Labels] (c : Call) (bs : List LeafBlock) (buf : BitVec 64 × Nat) (own1 : List (BitVec 64 × Nat)) (lines : Nat → BitVec 64 × Nat) (d1 : MachineData) (sh : Nat × Nat) (j : Nat) (ps : BitVec 64 × Nat) (m : MachineData) : Prop where
  at_ : PtrBuf c own1 lines d1 ((refTo bs sh bs.length).map (ptrTo buf)) ps m
  one : refTo bs sh bs.length = [j]
  range : j < bs.length
  cap : ps.2 = 4
  r15 : reg m .r15 = off buf.1 (88 * j)
  rax : reg m .rax = ps.1

end

public section

theorem refTo_succ {bs : List LeafBlock} {sh : Nat × Nat} {j : Nat} : refTo bs sh (j + 1) = refTo bs sh j ++ if ofShape bs sh j then [j] else [] := by
  unfold refTo
  rw [List.range_succ, List.filter_append]
  congr 1
  by_cases h : ofShape bs sh j = true <;> simp [h]

theorem refTo_le (bs : List LeafBlock) (sh : Nat × Nat) (j : Nat) : (refTo bs sh j).length ≤ j := (List.length_filter_le _ _).trans (by rw [List.length_range])

theorem ofShape_of {bs : List LeafBlock} {sh : Nat × Nat} {j : Nat} (h : j < bs.length) : ofShape bs sh j = decide ((bs[j].kappa, bs[j].rows) = sh) := by
  unfold ofShape
  rw [List.getD_eq_getElem _ _ h]

/-- A block of the shape is found. -/
theorem refTo_pos {bs : List LeafBlock} {sh : Nat × Nat} (h : ∃ b ∈ bs, (b.kappa, b.rows) = sh) : refTo bs sh bs.length ≠ [] := fun e ↦ by
  obtain ⟨b, hb, h2⟩ := h
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have hm : j ∈ refTo bs sh bs.length := List.mem_filter.mpr ⟨List.mem_range.mpr hj, by rw [ofShape_of hj]; exact decide_eq_true h2⟩
  rw [e] at hm
  exact absurd hm List.not_mem_nil

section
variable [Host] {k Sr : Nat} {c : Call} {bs : List LeafBlock} {buf ps : BitVec 64 × Nat} {own1 : List (BitVec 64 × Nat)} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat} {d1 m m' : MachineData} {j : Nat} {σ' : RtState} {xs : List Nat} {sh : Nat × Nat}
  {R : MachineState → Prop}

/-- **The test of an allocation's answer**, which is the ghost 18 of the template `A`: a refusal ends the run, a block goes on with the walk. -/
theorem alloc_walk {own : List (BitVec 64 × Nat)} {σ2 : RtState} {n ret : Nat} {rs : List (BitVec 64 × Nat)} {A : Cut2} {g : Nat → BitVec 64} {cs : List Nat} {q : Leaf → Bool} (hok : walkOk cs A (fun lf ↦ refLf ret lf || (tested (.var 18) true lf && q lf)) = true)
    (mk : ∀ own', (∀ b ∈ own, b ∈ own') → Body c σ2 lines own' 0 st.data → Walk k c own' σ2 lines rs A g st) (e18 : g 18 = reg st.data .rax) (hb : Body c σ2 lines own 0 st.data ∨ reg st.data .rax ≠ 0) (hg : GotBlock k c lines own n s0 σ2 st) (hs : Reaches s0 st) (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (cont : reg st.data .rax ≠ 0 → (reg st.data .rax).toNat % 8 = 0 → Walk k c ((reg st.data .rax, n) :: own) σ2 lines rs A g st → ∀ lf st2, q lf = true → lf.Holds (A.envAt k g st.data) k st2 → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st := by
  have e18 : (Sym.var 18).eval (A.envAt k g st.data) = reg st.data .rax := var_eval.trans e18
  rcases hg with ⟨g1, g2⟩ | ⟨g1, g2, g3⟩
  · refine (mk _ (fun _ h ↦ h) (hb.resolve_right fun h ↦ h g1)).go hok (.refl _) fun lf st2 hlf hl hs2 ↦ ?_
    simp only [refLf, Bool.or_eq_true, Bool.and_eq_true] at hlf
    rcases hlf with ⟨-, ⟨m1, m3⟩ | m1⟩ | ⟨m1, -⟩
    · exact .done _ (hR st2 (g2 st2 hs2 (.inl ⟨(call_pc hl (beq_iff_eq.mp m1)).1, by rw [regIs_eval hl m3]; simp only [Sym.eval]; decide⟩)))
    · exact .done _ (hR st2 (g2 st2 hs2 (.inr (call_pc hl (beq_iff_eq.mp m1)).1)))
    · have h0 := tested_eval m1 hl.2.1
      rw [e18, g1] at h0
      exact absurd h0 (by decide)
  · have W := mk _ (fun _ h ↦ List.mem_cons_of_mem _ h) g3
    refine W.go hok hs fun lf st2 hlf hl hs2 ↦ ?_
    simp only [refLf, Bool.or_eq_true, Bool.and_eq_true] at hlf
    rcases hlf with ⟨m1, -⟩ | ⟨-, m1⟩
    · have h0 := tested_eval m1 hl.2.1
      rw [e18] at h0
      exact absurd (by simpa using h0) g1
    · exact cont g1 g2 W lf st2 m1 hl hs2

/-- The same stretch from a later state, with more blocks. -/
theorem GrpCtx.later {own0 : List (BitVec 64 × Nat)} {d0 : MachineData} {L : List (Nat × Nat)} (C : GrpCtx k Sr c bs buf own0 d0 s0) (ho : ∀ b ∈ own0, b ∈ own1) (hs : Stay c L ((balancePs c.m0, 288) :: own0) d0 d1) : GrpCtx k Sr c bs buf own1 d1 s0 :=
  { C with mem := ho _ C.mem, heads := fun _ h ↦ C.head hs h }

theorem PtrBuf.fits (h : PtrBuf c own1 lines d1 xs ps m) : (ps.1, 8 * ps.2) ∈ vb 8 ps ++ own1 := by
  have := h.len
  rw [vb, ite_eq_right (by omega)]
  exact List.mem_append_left _ (List.mem_singleton_self _)

/-- The other blocks are not the pointers' buffer. -/
theorem PtrBuf.others (h : PtrBuf c own1 lines d1 xs ps m) : ∀ b' ∈ own1, b' ∈ vb 8 ps ++ own1 ∧ b' ≠ (ps.1, 8 * ps.2) := fun b hb ↦ ⟨List.mem_append_right _ hb, fun e ↦ by
  obtain ⟨_, h1⟩ := h.body
  have hnd := ProverAsm.Whir.Open.own_nodup h1.call
  have := h.len
  rw [vb, ite_eq_right (by omega)] at hnd
  exact (List.nodup_cons.mp hnd).1 (e ▸ hb)⟩

omit [Host] in
theorem sub_cons (B : List (BitVec 64 × Nat)) (x : BitVec 64 × Nat) : ∀ b ∈ x :: own1, b ∈ x :: (B ++ own1) := fun _ hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hx)

/-- A step that leaves the other blocks and the pointers. -/
theorem PtrBuf.keep (h : PtrBuf c own1 lines d1 xs ps m) {σ'' : RtState} {L : List (Nat × Nat)} (hb : Body c σ'' lines (vb 8 ps ++ own1) 0 m') (hs : Stay c L ((balancePs c.m0, 288) :: (vb 8 ps ++ own1)) m m')
    (hL : (L.all fun r ↦ Nat.ble r.2 r.1 || gcL.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true) : PtrBuf c own1 lines d1 xs ps m' where
  body := ⟨_, hb⟩
  stay := h.stay.more hs (sub_cons _ _) hL
  len := h.len
  buf := h.buf
  ptrs i hi := ((hs.held (.inr ⟨_, List.mem_cons_of_mem _ h.fits, rfl, Nat.le_refl _⟩) : Eqs _ _ ps.1 (8 * ps.2)).sub (by have := h.len; omega)).usize (h.ptrs i hi)

/-- The head of block `j`, as the loop reads it. -/
theorem GrpCtx.words (C : GrpCtx k Sr c bs buf own1 d1 s0) {L : List (Nat × Nat)} (hs : Stay c L ((balancePs c.m0, 288) :: own1) d1 m) (h : j < bs.length) (hsh : sh.1 < 2 ^ 64 ∧ sh.2 < 2 ^ 64) :
    (BitVec.ofNat 64 bs[j].kappa = BitVec.ofNat 64 sh.1 ∧ BitVec.ofNat 64 bs[j].rows = BitVec.ofNat 64 sh.2) ↔ ofShape bs sh j = true := by
  obtain ⟨h1, h2⟩ := C.head hs h
  rw [ofShape_of h, decide_eq_true_eq]
  exact ⟨fun ⟨a, b⟩ ↦ pair_ext (x := (bs[j].kappa, bs[j].rows)) ⟨h1.1, h2.1⟩ hsh a b, fun e ↦ by rw [← e]; exact ⟨rfl, rfl⟩⟩

theorem mis_eval {A : Cut2} {g : Nat → BitVec 64} {lf : Leaf} {st2 : MachineState} (hl : lf.Holds (A.envAt k g st.data) k st2) {a b x y : Sym} (h : misLf a b x y lf = true) : ¬ (a.eval (A.envAt k g st.data) = x.eval (A.envAt k g st.data) ∧ b.eval (A.envAt k g st.data) = y.eval (A.envAt k g st.data)) := by
  simp only [misLf, Bool.or_eq_true] at h
  exact fun ⟨h1, h2⟩ ↦ h.elim (fun h ↦ ne_true (has_eval h hl.2.1) h1) fun h ↦ ne_true (has_eval h hl.2.1) h2

theorem eqs_eval {A : Cut2} {g : Nat → BitVec 64} {lf : Leaf} {st2 : MachineState} (hl : lf.Holds (A.envAt k g st.data) k st2) {a b x y : Sym} (h : eqLf a b x y lf = true) : a.eval (A.envAt k g st.data) = x.eval (A.envAt k g st.data) ∧ b.eval (A.envAt k g st.data) = y.eval (A.envAt k g st.data) := by
  simp only [eqLf, Bool.and_eq_true] at h
  exact ⟨ne_false (has_eval h.1 hl.2.1), ne_false (has_eval h.2 hl.2.1)⟩

theorem GrpCtx.end_eq (C : GrpCtx k Sr c bs buf own1 d1 s0) {own : List (BitVec 64 × Nat)} (hb : Body c σ' lines own 0 m) (ho : ∀ b ∈ own1, b ∈ own) (hj : j < bs.length) : off buf.1 (88 * (j + 1)) = off buf.1 (88 * bs.length) ↔ j + 1 = bs.length := by
  have hw := C.wrap hb ho
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have e1 : (off buf.1 (88 * (j + 1))).toNat = buf.1.toNat + 88 * (j + 1) := toNat_add_ofNat _ _ (by omega)
  have e2 : (off buf.1 (88 * bs.length)).toNat = buf.1.toNat + 88 * bs.length := toNat_add_ofNat _ _ (by omega)
  rw [h, e2] at e1
  omega

omit [Host] in
theorem malloc1835 : (1835, some "malloc@GOTPCREL") ∈ callsIn balanceCode 0 balanceCode.length := by decide +kernel

/-- The first pointer goes to its buffer (1838). -/
theorem first_ptr (C : GrpCtx k Sr c bs buf own1 d1 s0) {p : BitVec 64} (hst : Stay c gcL ((balancePs c.m0, 288) :: own1) d1 st.data) (hj : j < bs.length) (hn : refTo bs sh j = []) (hm : ofShape bs sh j = true) (h0 : p ≠ 0) (h8 : p.toNat % 8 = 0)
    (hb : Body c σ' lines ((p, 32) :: own1) 0 st.data) (eax : reg st.data .rax = p) (e15 : reg st.data .r15 = off buf.1 (88 * j)) (e12 : reg st.data .r12 = off buf.1 (88 * bs.length)) (e13 : reg st.data .r13 = off buf.1 (88 * (j + 1)))
    (ebx : reg st.data .rbx = BitVec.ofNat 64 sh.1) (e14 : reg st.data .r14 = BitVec.ofNat 64 sh.2) (hpc : st.pc = Host.addrOf (k + 1838)) (hs : Reaches s0 st)
    (one : ∀ st', CollOne c bs buf own1 lines d1 sh j (p, 4) st'.data → st'.pc = Host.addrOf (k + 1893) → Reaches s0 st' → Eventually (step1 Host.exe) R st')
    (more : ∀ st', Coll c bs buf own1 lines d1 sh (j + 1) (p, 4) st'.data → st'.pc = Host.addrOf (k + 1853) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hS := C.stack
  have hr : refTo bs sh (j + 1) = [j] := by rw [refTo_succ, hn, ite_eq_left hm]; rfl
  have W := walkR (i := 1838) (ret := 0) (rsN := [(18, 32)]) (regs := [(.rax, .ptr 1 0), (.r15, .var 19), (.r12, .var 20), (.r13, .var 21)]) (words := []) (al := []) (os := []) (vs := [p, off buf.1 (88 * j), off buf.1 (88 * bs.length), off buf.1 (88 * (j + 1))])
    C.entry C.placed (by omega) hb hpc (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact partOf_head List.mem_cons_self (by decide) (Nat.le_refl _)) (List.pairwise_singleton _ _)
    ⟨eax.trans (BitVec.add_zero _).symm, rv e15, rv e12, rv e13, trivial⟩ trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  refine W.go grF_walk hs fun lf st1 hlf hl hs1 ↦ ?_
  simp only [grFLf, Bool.and_eq_true] at hlf
  obtain ⟨⟨⟨⟨⟨⟨w1, w2⟩, -⟩, w4⟩, x1⟩, x2⟩, hlf⟩ := hlf
  have w1 := W.word hl w1 (by decide) (Nat.zero_le _)
  have w2 := W.word hl w2 (by decide) (Nat.zero_le _)
  have w4 := W.word hl w4 (by decide) (Nat.le_refl _)
  simp only [Sym.eval] at w1
  rw [W.ptr0 (i := 0)] at w2
  ev at w4
  have u4 : UsizeAt st1.data.dmem p (ptrTo buf j) := by
    rw [← off_zero p]
    exact wordU w4
  have hax : reg st1.data .rax = p := (regIs_eval hl x1).trans (W.ptr0 (i := 0))
  have h12 : reg st1.data .r12 = off buf.1 (88 * bs.length) := (regIs_eval hl x2).trans var_eval
  have heq := C.end_eq hb (fun _ h ↦ List.mem_cons_of_mem _ h) hj
  have hne : ∀ b' ∈ own1, b' ∈ (p, 32) :: own1 ∧ b' ≠ (p, 32) := fun b hx ↦ ⟨List.mem_cons_of_mem _ hx, fun e ↦ (List.nodup_cons.mp (ProverAsm.Whir.Open.own_nodup hb.call)).1 (e ▸ hx)⟩
  have mk : ∀ {L : List (Nat × Nat)}, Body c σ' lines ((p, 32) :: own1) 0 st1.data → Stay c L ((balancePs c.m0, 288) :: own1) st.data st1.data → (L.all fun r ↦ Nat.ble r.2 r.1 || gcL.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true →
      PtrBuf c own1 lines d1 [ptrTo buf j] (p, 4) st1.data := fun b1 t1 hL ↦
    ⟨⟨_, b1⟩, hst.more t1 (fun _ h ↦ h) hL, ⟨Nat.zero_lt_one, show 1 ≤ 4 by decide⟩, ⟨h0, h8, show 8 * 4 < 2 ^ 63 by decide⟩, fun i hi ↦ by
      obtain rfl : i = 0 := by simpa using hi
      show UsizeAt _ (off p 0) _
      rw [off_zero]
      exact u4⟩
  simp only [atStill, Bool.or_eq_true, Bool.and_eq_true] at hlf
  rcases hlf with ⟨⟨⟨m1, m2⟩, m3⟩, m4⟩ | ⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, m5⟩
  · obtain ⟨b1, t1, -, -⟩ := W.wrote (p := p) (N := 32) (x := p) (n := 32) (j := 0) hl m2 (by decide) rfl List.mem_cons_self (by decide) (off_zero _).symm (by decide)
    have h1 := eq_true (has_eval m4 hl.2.1)
    ev at h1
    have h1 := heq.mp h1
    rw [h1] at hr
    exact one st1 ⟨by rw [hr]; exact mk b1 (t1 own1 hne) (by decide), hr, hj, rfl, (regIs_eval hl m3).trans var_eval, hax⟩ (at_pc hl (beq_iff_eq.mp m1)) hs1
  · obtain ⟨b1, t1, -, r1⟩ := W.wrote (p := p) (N := 32) (x := p) (n := 32) (j := 0) hl m2 (by decide) rfl List.mem_cons_self (by decide) (off_zero _).symm (by decide)
    have h1 := eq_false (has_eval m3 hl.2.1)
    ev at h1
    have h1 : j + 1 ≠ bs.length := fun e ↦ h1 (heq.mpr e)
    have w5 := W.word hl m5 (by decide) (Nat.zero_le _)
    simp only [Sym.eval] at w5
    exact more st1 ⟨by rw [hr]; exact mk b1 (t1 own1 hne) (by decide), by omega, w1, w2, by rw [hr]; exact w5, (regIs_eval hl m4).trans var_eval, hax, (r1 _ (by simp)).trans ebx, (r1 _ (by simp)).trans e14, h12⟩ (at_pc hl (beq_iff_eq.mp m1)) hs1

/-- **From 1827 to the first block of the shape in the buffer**, by the blocks left. -/
theorem find_first (C : GrpCtx k Sr c bs buf own1 d1 s0) (hsh : sh.1 < 2 ^ 64 ∧ sh.2 < 2 ^ 64) (hex : ∃ b ∈ bs, (b.kappa, b.rows) = sh) (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (one : ∀ j ps st', CollOne c bs buf own1 lines d1 sh j ps st'.data → st'.pc = Host.addrOf (k + 1893) → Reaches s0 st' → Eventually (step1 Host.exe) R st')
    (more : ∀ j ps st', Coll c bs buf own1 lines d1 sh j ps st'.data → st'.pc = Host.addrOf (k + 1853) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ n j st, n = bs.length - j → Find c bs buf own1 lines d1 sh j st.data → st.pc = Host.addrOf (k + 1827) → Reaches s0 st → Eventually (step1 Host.exe) R st
  | n, j, st, hn, h, hpc, hs => by
    have hE := C.entry
    have hS := C.stack
    obtain ⟨σ1, hb⟩ := h.body
    have hj := h.range
    have hfew := C.few
    obtain ⟨w1, w2⟩ := C.head h.stay hj
    have hiff := C.words h.stay hj hsh
    have hrax := h.rax
    have W := walkG (l := "malloc") malloc_sym (i := 1827) (ret := 1836) (rsN := [(19, 88)]) (regs := [(.r15, .ptr 2 0), (.rax, .var 20), (.rbx, .var 21), (.r14, .var 22)]) (words := [⟨2, 40, 8, .var 23⟩, ⟨2, 48, 8, .var 24⟩])
      (al := []) (os := []) (vs := [gotAddr "malloc", off buf.1 (88 * j), reg st.data .rax, BitVec.ofNat 64 sh.1, BitVec.ofNat 64 sh.2, BitVec.ofNat 64 bs[j].kappa, BitVec.ofNat 64 bs[j].rows]) hE C.placed (by omega) hb hpc rfl
      (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact C.block hj fun _ h ↦ h) (List.pairwise_singleton _ _)
      ⟨h.r15.trans (BitVec.add_zero _).symm, rv rfl, rv h.rbx, rv h.r14, trivial⟩ ⟨⟨rfl, by decide, Nat.le_refl _, wv (un w1)⟩, ⟨rfl, by decide, Nat.le_refl _, wv (un w2)⟩, trivial⟩ (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    have e88 : off (off buf.1 (88 * j)) 88 = off buf.1 (88 * (j + 1)) := off_add _ _ _
    refine W.go grD_walk hs fun lf st1 hlf hl hs1 ↦ ?_
    simp only [grDLf, atStill, Bool.or_eq_true, Bool.and_eq_true] at hlf
    rcases hlf with ⟨l1, hlf⟩ | ⟨⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩, l6⟩, l7⟩
    · have hno := mis_eval hl l1
      ev at hno
      have hno : ofShape bs sh j = false := Bool.eq_false_iff.mpr fun e ↦ hno (hiff.mpr e)
      have hr : refTo bs sh (j + 1) = [] := by rw [refTo_succ, h.none_, hno]; rfl
      have hj1 : j + 1 < bs.length := by
        refine Nat.lt_of_le_of_ne hj fun e ↦ refTo_pos hex ?_
        rw [← e]
        exact hr
      have esub : (reg st.data .rax + BitVec.ofNat 64 18446744073709551528).toNat = 88 * (bs.length - (j + 1)) := by
        rw [BitVec.toNat_add, hrax, BitVec.toNat_ofNat]
        omega
      rcases hlf with l2 | ⟨⟨⟨⟨⟨⟨l2, l3⟩, l4⟩, l5⟩, l6⟩, l7⟩, l8⟩
      · have h0 := eq_true (has_eval l2 hl.2.1)
        simp only [sub88] at h0
        ev at h0
        rw [BitVec.add_comm] at h0
        have h0 := congrArg BitVec.toNat h0
        rw [esub] at h0
        have : 88 * (bs.length - (j + 1)) = 0 := h0
        omega
      · obtain ⟨b1, t1, r1⟩ := W.still hl l3 (by decide)
        refine find_first C hsh hex hR one more (bs.length - (j + 1)) (j + 1) st1 rfl ?_ (at_pc hl (beq_iff_eq.mp l2)) hs1
        exact ⟨⟨σ1, b1⟩, h.stay.more t1 (fun _ h ↦ h) (by decide), hj1, hr, (regIs_eval hl l8).trans ((W.ptr (i := 1) (o := 88)).trans e88), by
          rw [regIs_eval hl l7]
          simp only [sub88]
          ev
          rw [BitVec.add_comm]
          exact esub, (regIs_eval hl l4).trans var_eval, (regIs_eval hl l5).trans var_eval, (r1 _ (by simp)).trans h.r12⟩
    · have hyes := eqs_eval hl l1
      ev at hyes
      have hyes := hiff.mp hyes
      obtain ⟨p1, p2, b1, t1, r1⟩ := W.calls hl l2 (by decide)
      have hdi : (reg st1.data .rdi).toNat = 32 := by rw [regIs_eval hl l5]; rfl
      refine b1.malloc C.jobs C.malloc hE (by omega) p1 p2 malloc1835 hdi (by decide) hs1 fun σ2 st2 p3 b2 t2 r2 s2 g2 ↦ ?_
      refine alloc_walk (σ2 := σ2) grE_walk (fun own' _ hb' ↦ walkL (i := 1836) (ret := 4493) (regs := [(.rax, .var 18)]) (words := []) (vs := [reg st2.data .rax]) hE C.placed (by omega) hb' p3 ⟨rv rfl, trivial⟩ trivial) rfl b2 g2 s2 hR
        fun g3 g4 W3 lf3 st3 hlf3 hl3 hs3 ↦ ?_
      simp only [grEq, atStill, Bool.and_eq_true] at hlf3
      obtain ⟨⟨q1, q2⟩, q3⟩ := hlf3
      obtain ⟨b3, t3, r3⟩ := W3.still hl3 q2 (by decide)
      have hr : ∀ r ∈ [Reg64.rbx, .r14, .r12, .r13, .r15], reg st3.data r = reg st1.data r := fun r hr ↦ (r3 r hr).trans (r2 r (by revert r; decide))
      refine first_ptr C (((h.stay.more t1 (fun _ h ↦ h) (by decide)).more t2 (fun _ h ↦ h) (by decide)).more t3 (sub_cons [_] _) (by decide)) hj h.none_ hyes g3 g4 b3 ((regIs_eval hl3 q3).trans var_eval)
        ((hr _ (by simp)).trans ((regIs_eval hl l7).trans (W.ptr0 (i := 1)))) ((hr _ (by simp)).trans ((r1 _ (by simp)).trans h.r12)) ((hr _ (by simp)).trans ((regIs_eval hl l6).trans ((W.ptr (i := 1) (o := 88)).trans e88)))
        ((hr _ (by simp)).trans ((regIs_eval hl l3).trans var_eval)) ((hr _ (by simp)).trans ((regIs_eval hl l4).trans var_eval)) (at_pc hl3 (beq_iff_eq.mp q1)) hs3 (one j _) (more (j + 1) _)
termination_by n => n

end

#guard_axioms find_first

end

end ProverAsm.Bus.X64.Balance.CutState
