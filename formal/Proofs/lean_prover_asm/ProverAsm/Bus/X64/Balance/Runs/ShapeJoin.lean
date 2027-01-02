module

public import ProverAsm.Bus.X64.Balance.Runs.ShapeSort
import ProverAsm.Bus.X64.Balance.Steps.Sorted
import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The shapes of `leaf::prove_balance`, from 1584 to 1654

- `uniq_loop`: the search for two equal neighbours (1719), by the pairs left: none, and the pairs are the shapes (1750), or the first two, and the loop that drops the repeated pairs goes on (`Drop`).
- `pairs_sorted`: from the pairs in their buffer (1637) through the sort to the shapes. `shapes_all`: the whole stretch.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Rows ProverAsm.Contract.Sort
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Bus.Leaves (LeafBlock dedupAdj)
open ProverAsm.Model.Sort (LexLe)

/-- The values at the ghosts of a walk. -/
local macro "ev" l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Sym.eval, env_vars, pG_18, pG_19, pG_20, pG_21, pG_22, pG_23, pG_24, pG_25, pG_26, pG_27, pG_28, pG_29, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq, ProverAsm.Bus.X64.LayoutOf.DyingNext.mul_eq] $(l)?)

public section

section
variable [Host] {k Sr : Nat} {c : Call} {bs : List LeafBlock} {buf ts : BitVec 64 × Nat} {own0 : List (BitVec 64 × Nat)} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat} {d0 m m' : MachineData} {σ' : RtState} {xs ys zs : List (Nat × Nat)}
  {R : MachineState → Prop}

/-- **The first `e + 1` pairs are pairwise different** (1719); the pairs `e` and `e + 1` are compared next. -/
structure Uniq [Kraken.Labels] (c : Call) (own0 : List (BitVec 64 × Nat)) (lines : Nat → BitVec 64 × Nat) (d0 : MachineData) (ys : List (Nat × Nat)) (ts : BitVec 64 × Nat) (e : Nat) (m : MachineData) : Prop where
  buf : ShBuf c own0 lines d0 ys ts m
  range : e + 2 ≤ ys.length ∧ ys.length ≤ 201
  same : dedupAdj (ys.take (e + 1)) = ys.take (e + 1)
  count : FW c m 112 (e + 1)
  rax : reg m .rax = off ts.1 (16 * e + 32)
  rbx : reg m .rbx = BitVec.ofNat 64 ys.length
  r14 : reg m .r14 = BitVec.ofNat 64 (ys.length - 2 - e)

omit [Host] in
/-- One pair more. -/
theorem dedup_next {ys : List (Nat × Nat)} {e : Nat} (h : e + 2 ≤ ys.length) (hs : dedupAdj (ys.take (e + 1)) = ys.take (e + 1)) :
    dedupAdj (ys.take (e + 2)) = if ys[e]'(by omega) = ys[e + 1]'(by omega) then ys.take (e + 1) else ys.take (e + 2) := by
  obtain ⟨-, -, h3⟩ := dedupAdj_take (r := e + 1) (by omega) (by omega) hs
  rw [h3]
  by_cases h4 : ys[e]'(by omega) = ys[e + 1]'(by omega)
  · rw [ite_eq_left (by simpa using h4), ite_eq_left h4]
  · rw [ite_eq_right (by simpa using h4), ite_eq_right h4]
    exact (List.take_succ_eq_append_getElem (by omega)).symm

/-- The ghosts of the walk over two neighbours. -/
@[expose] def uqV (p : BitVec 64) (e n left cnt : Nat) (x y : Nat × Nat) : List (BitVec 64) :=
  [off p (16 * e), BitVec.ofNat 64 n, BitVec.ofNat 64 left, BitVec.ofNat 64 cnt, p, BitVec.ofNat 64 x.1, BitVec.ofNat 64 x.2, BitVec.ofNat 64 y.1, BitVec.ofNat 64 y.2]

/-- The start of the walk over two neighbours `x`, `y` (1719). -/
theorem uniq_start (C : GrpCtx k Sr c bs buf own0 d0 s0) {p : BitVec 64} {N e cnt n left : Nat} {x y : Nat × Nat} {own : List (BitVec 64 × Nat)} (hb : Body c σ' lines own 0 st.data) (hfit : (p, 16 * N) ∈ own) (he : 16 * e + 32 ≤ 16 * N)
    (h1 : FW c st.data 112 cnt) (h2 : FW c st.data 672 p.toNat) (hx : PairAt st.data.dmem (off p (16 * e)) x) (hy : PairAt st.data.dmem (off p (16 * (e + 1))) y) (eax : reg st.data .rax = off p (16 * e + 32)) (ebx : reg st.data .rbx = BitVec.ofNat 64 n)
    (e14 : reg st.data .r14 = BitVec.ofNat 64 left) (hpc : st.pc = Host.addrOf (k + 1719)) :
    Walk k c own σ' lines [(off p (16 * e), 32)] shM (pG c.m0 (uqV p e n left cnt x y)) st := by
  have hS := C.stack
  obtain ⟨x1, x2⟩ := hx
  obtain ⟨y1, y2⟩ := hy
  have al : off p (16 * (e + 1)) = off (off p (16 * e)) 16 := by rw [off_add]; rfl
  have y1' : UsizeAt st.data.dmem (off (off p (16 * e)) 16) y.1 := by rw [← al]; exact y1
  have y2' : UsizeAt st.data.dmem (off (off p (16 * e)) 24) y.2 := by
    rw [show off (off p (16 * e)) 24 = off (off p (16 * (e + 1))) 8 by rw [al]; exact (off_add _ 16 8).symm]
    exact y2
  exact walkR (i := 1719) (ret := 0) (rsN := [(18, 32)]) (regs := [(.rax, .ptr 1 32), (.rbx, .var 19), (.r14, .var 20)])
    (words := [Whir.Rec.Kit.fw 112 (.var 21), Whir.Rec.Kit.fw 672 (.var 22), ⟨1, 0, 8, .var 23⟩, ⟨1, 8, 8, .var 24⟩, ⟨1, 16, 8, .var 25⟩, ⟨1, 24, 8, .var 26⟩]) (al := []) (os := [])
    (vs := uqV p e n left cnt x y)
    C.entry C.placed (by omega) hb hpc (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact ⟨Nat.zero_lt_succ 31, _, hfit, 16 * e, rfl, he⟩) (List.pairwise_singleton _ _)
    ⟨eax.trans (off_add _ _ _).symm, rv ebx, rv e14, trivial⟩
    ⟨⟨rfl, by decide, Nat.zero_le _, wv (wn h1)⟩, ⟨rfl, by decide, Nat.zero_le _, wv h2⟩, ⟨rfl, by decide, Nat.le_refl _, wv (un (by rw [show adr c _ 1 0 = off p (16 * e) from off_zero _]; exact x1))⟩, ⟨rfl, by decide, Nat.le_refl _, wv (un x2)⟩,
      ⟨rfl, by decide, Nat.le_refl _, wv (un y1')⟩, ⟨rfl, by decide, Nat.le_refl _, wv (un y2')⟩, trivial⟩
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)

/-- **The leaves of the walk over two neighbours** `x`, `y`, `cnt` the pairs before `y`, `n` the pairs, `left` those after `y`. -/
theorem uniq_leaf {p : BitVec 64} {e cnt n left : Nat} {x y : Nat × Nat} {own : List (BitVec 64 × Nat)} {lf : Leaf} {st2 : MachineState} (W : Walk k c own σ' lines [(off p (16 * e), 32)] shM (pG c.m0 (uqV p e n left cnt x y)) st)
    (bx : x.1 < 2 ^ 64 ∧ x.2 < 2 ^ 64) (by' : y.1 < 2 ^ 64 ∧ y.2 < 2 ^ 64) (hn : n ≤ 201) (hcnt : cnt ≤ 201) (hleft : left ≤ 201) (hl : lf.Holds (shM.envAt k (pG c.m0 (uqV p e n left cnt x y)) st.data) k st2)
    (hlf : shMNe lf = true ∧ (lf.stop == Stop.at 1750 && has shMEnd true lf && frIs shM 112 (.var 19) lf || lf.stop == .at 1719 && has shMEnd false lf && frIs shM 112 (add1 (.var 21)) lf && regIs lf .rax (.ptr 1 48) && regIs lf .rbx (.var 19) && regIs lf .r14 (.bin .add .W64 (.lit 18446744073709551615) (.var 20))) = true ∨
      (shMEq lf && frIs shM 112 (.var 21) lf) = true ∧ (lf.stop == .at 1750 && has (.not (ltC (add1 (.var 21)) (.var 19))) true lf || lf.stop == .at 1736 && has (.not (ltC (add1 (.var 21)) (.var 19))) false lf && regIs lf .rax (.ptr 1 32) && regIs lf .rdx (.var 22) && regIs lf .r14 (.var 20)) = true) :
      ((x ≠ y ∧ left = 0 ∧ st2.pc = Host.addrOf (k + 1750) ∧ FW c st2.data 112 n) ∨
        (x ≠ y ∧ left ≠ 0 ∧ st2.pc = Host.addrOf (k + 1719) ∧ FW c st2.data 112 (cnt + 1) ∧ reg st2.data .rax = off p (16 * e + 48) ∧ reg st2.data .rbx = BitVec.ofNat 64 n ∧ reg st2.data .r14 = BitVec.ofNat 64 (left - 1)) ∨
        (x = y ∧ n ≤ cnt + 1 ∧ st2.pc = Host.addrOf (k + 1750) ∧ FW c st2.data 112 cnt) ∨
        (x = y ∧ cnt + 1 < n ∧ st2.pc = Host.addrOf (k + 1736) ∧ FW c st2.data 112 cnt ∧ reg st2.data .rax = off p (16 * e + 32) ∧ reg st2.data .rdx = p ∧ reg st2.data .r14 = BitVec.ofNat 64 left)) := by
  unfold uqV at *
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hlf
  have w112 : ∀ v : Sym, frIs shM 112 v lf = true → WordAt st2.data.dmem (bf c.m0 112) 8 (v.eval (shM.envAt k (pG c.m0 [off p (16 * e), BitVec.ofNat 64 n, BitVec.ofNat 64 left, BitVec.ofNat 64 cnt, p, BitVec.ofNat 64 x.1, BitVec.ofNat 64 x.2, BitVec.ofNat 64 y.1, BitVec.ofNat 64 y.2]) st.data)).toNat :=
    fun v h ↦ W.word (r := 0) (o := 112 + 8) (v := v) hl h (by decide) (Nat.zero_le _)
  have nt : ∀ {n : Nat}, n ≤ 202 → (BitVec.ofNat 64 n).toNat = n := fun h ↦ by rw [BitVec.toNat_ofNat]; omega
  have hend : ∀ {b : Bool}, has shMEnd b lf = true → (left = 0 ↔ b = true) := fun {b} h ↦ by
    have h0 := has_eval h hl.2.1
    cases b
    · have := ProverAsm.Bus.X64.Balance.Steps.c_dec_f h0
      ev at this
      simp only [Bool.false_eq_true, iff_false]
      exact fun e ↦ this (by rw [e]; rfl)
    · have := ProverAsm.Bus.X64.Balance.Steps.c_dec_t h0
      ev at this
      simp only [iff_true]
      have := congrArg BitVec.toNat this
      rw [nt (by omega)] at this
      exact this
  rcases hlf with ⟨hne, hlf⟩ | ⟨⟨heq, hcw⟩, hlf⟩
  · have hxy : x ≠ y := fun e ↦ by
      simp only [shMNe, Bool.or_eq_true] at hne
      rcases hne with h | h
      · have := ne_true (has_eval h hl.2.1)
        ev at this
        exact this (by rw [e])
      · have := ne_true (has_eval h hl.2.1)
        ev at this
        exact this (by rw [e])
    rcases hlf with ⟨⟨m1, m2⟩, m3⟩ | ⟨⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, m5⟩, m6⟩
    · refine .inl ⟨hxy, (hend m2).mpr rfl, at_pc hl (beq_iff_eq.mp m1), ?_⟩
      have := w112 _ m3
      ev at this
      rwa [nt (by omega)] at this
    · have h0 : left ≠ 0 := fun e ↦ Bool.false_ne_true ((hend m2).mp e)
      refine .inr (.inl ⟨hxy, h0, at_pc hl (beq_iff_eq.mp m1), ?_, (regIs_eval hl m4).trans ((W.ptr (i := 0) (o := 48)).trans (off_add _ _ _)), ?_, ?_⟩)
      · have := w112 _ m3
        rw [add1_eval] at this
        ev at this
        rwa [← BitVec.ofNat_add, nt (by omega)] at this
      · rw [regIs_eval hl m5]
        ev
      · rw [regIs_eval hl m6]
        ev
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
  · have hxy : x = y := by
      simp only [shMEq, Bool.and_eq_true] at heq
      have h1 := ne_false (has_eval heq.1 hl.2.1)
      have h2 := ne_false (has_eval heq.2 hl.2.1)
      ev at h1 h2
      exact pair_ext bx by' h1.symm h2.symm
    have hc := w112 _ hcw
    ev at hc
    rw [nt (by omega)] at hc
    have hlt : ∀ {b : Bool}, has (.not (ltC (add1 (.var 21)) (.var 19))) b lf = true → (b = true ↔ n ≤ cnt + 1) := fun {b} h ↦ by
      have h0 := not_eval (has_eval h hl.2.1)
      cases b
      · have h1 := lt_true h0
        rw [add1_eval] at h1
        ev at h1
        rw [← BitVec.ofNat_add, nt (by omega), nt (by omega)] at h1
        simp only [Bool.false_eq_true, false_iff]; omega
      · have h1 := lt_false h0
        rw [add1_eval] at h1
        ev at h1
        rw [← BitVec.ofNat_add, nt (by omega), nt (by omega)] at h1
        simp only [true_iff]; omega
    rcases hlf with ⟨m1, m2⟩ | ⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, m5⟩
    · exact .inr (.inr (.inl ⟨hxy, (hlt m2).mp rfl, at_pc hl (beq_iff_eq.mp m1), hc⟩))
    · refine .inr (.inr (.inr ⟨hxy, ?_, at_pc hl (beq_iff_eq.mp m1), hc, (regIs_eval hl m3).trans ((W.ptr (i := 0) (o := 32)).trans (off_add _ _ _)), ?_, ?_⟩))
      · have := (hlt m2).mpr.mt (by decide)
        omega
      · rw [regIs_eval hl m4]
        ev
      · rw [regIs_eval hl m5]
        ev

/-- **The search for two equal neighbours** (1719 to 1750, and the loop at 1736), by the pairs left. -/
theorem uniq_loop (C : GrpCtx k Sr c bs buf own0 d0 s0) (cont : ∀ st', ShBuf c own0 lines d0 (dedupAdj ys) ts st'.data → FW c st'.data 112 (dedupAdj ys).length → st'.pc = Host.addrOf (k + 1750) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ n e st, n = ys.length - e → Uniq c own0 lines d0 ys ts e st.data → st.pc = Host.addrOf (k + 1719) → Reaches s0 st → Eventually (step1 Host.exe) R st
  | n, e, st, hn, h, hpc, hs => by
    obtain ⟨σ1, hb⟩ := h.buf.at_.body
    obtain ⟨g1, g2⟩ := h.range
    have hfit := h.buf.at_.fits
    have hlen := h.buf.at_.len
    have hnext := dedup_next g1 h.same
    have px := h.buf.at_.pairs e (by omega)
    have py := h.buf.at_.pairs (e + 1) (by omega)
    have W := uniq_start C (N := ts.2) (e := e) (cnt := e + 1) (n := ys.length) (left := ys.length - 2 - e) hb hfit (by omega) h.count h.buf.ptr px py h.rax h.rbx h.r14 hpc
    refine W.go shM_walk hs fun lf st2 hlf hl s2 ↦ ?_
    simp only [shMLf] at hlf
    obtain ⟨hst, hlf⟩ := Bool.and_eq_true_iff.mp hlf
    obtain ⟨b2, t2, -⟩ := W.still hl hst (by decide)
    have hk := uniq_leaf W ⟨px.1.1, px.2.1⟩ ⟨py.1.1, py.2.1⟩ g2 (by omega) (by omega) hl (by simpa only [Bool.or_eq_true, Bool.and_eq_true] using hlf)
    have hbuf := h.buf.keep b2 t2 (by decide) (by decide)
    have short : ys.length ≤ e + 2 → ys.take (e + 2) = ys := fun hl ↦ List.take_of_length_le hl
    rcases hk with ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4, k5, k6, k7⟩ | ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4, k5, k6, k7⟩
    · rw [ite_eq_right k1, short (by omega)] at hnext
      exact cont st2 (by rw [hnext]; exact hbuf) (by rw [hnext]; exact k4) k3 s2
    · rw [ite_eq_right k1] at hnext
      refine uniq_loop C cont (ys.length - (e + 1)) (e + 1) st2 rfl ⟨hbuf, by omega, hnext, k4, k5.trans (by congr 1), k6, k7.trans (by congr 1)⟩ k3 s2
    · rw [ite_eq_left k1, short (by omega)] at hnext
      have hl : (ys.take (e + 1)).length = e + 1 := by rw [List.length_take]; omega
      refine cont st2 (by
        rw [hnext]
        exact ⟨⟨hbuf.at_.body, hbuf.at_.stay, by omega, hbuf.at_.buf, fun i hi ↦ by
          rw [List.getElem_take]
          exact hbuf.at_.pairs i (by omega), hbuf.at_.cap, hbuf.at_.ptr⟩, hbuf.cap, hbuf.ptr⟩) (by rw [hnext, hl]; exact k4) k3 s2
    · rw [ite_eq_left k1] at hnext
      have hl : (ys.take (e + 1)).length = e + 1 := by rw [List.length_take]; omega
      refine drop_loop C cont (ys.length - (e + 2)) (e + 2) st2 rfl ?_ k3 s2
      exact {
        buf := by
          rw [hnext]
          exact ⟨⟨hbuf.at_.body, hbuf.at_.stay, by omega, hbuf.at_.buf, fun i hi ↦ by
            rw [List.getElem_take]
            exact hbuf.at_.pairs i (by omega), hbuf.at_.cap, hbuf.at_.ptr⟩, hbuf.cap, hbuf.ptr⟩
        range := by rw [hnext, hl]; omega
        rest := fun i hi _ ↦ hbuf.at_.pairs i hi
        count := by rw [hnext, hl]; exact k4
        rax := k5
        rdx := k6
        r14 := k7.trans (by congr 1; omega) }
termination_by n => n

/-- **From the sorted pairs to the shapes** (1708 to 1750). -/
theorem sorted_uniq (C : GrpCtx k Sr c bs buf own0 d0 s0) (h : ShBuf c own0 lines d0 ys ts st.data) (h2 : 2 ≤ ys.length ∧ ys.length ≤ 201) (ebx : reg st.data .rbx = BitVec.ofNat 64 ys.length) (e14 : reg st.data .r14 = BitVec.ofNat 64 ys.length - 2#64)
    (hpc : st.pc = Host.addrOf (k + 1708)) (hs : Reaches s0 st) (cont : ∀ st', ShBuf c own0 lines d0 (dedupAdj ys) ts st'.data → FW c st'.data 112 (dedupAdj ys).length → st'.pc = Host.addrOf (k + 1750) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hS := C.stack
  obtain ⟨σ1, hb⟩ := h.at_.body
  have W := walkL (i := 1708) (ret := 0) (regs := []) (words := [Whir.Rec.Kit.fw 672 (.var 18)]) (vs := [ts.1]) C.entry C.placed (by omega) hb hpc trivial ⟨⟨rfl, by decide, Nat.zero_le _, wv h.ptr⟩, trivial⟩
  refine W.go shL_walk hs fun lf st1 hlf hl hs1 ↦ ?_
  simp only [shLLf, atStill, Bool.and_eq_true] at hlf
  obtain ⟨⟨⟨l1, l2⟩, l3⟩, l4⟩ := hlf
  obtain ⟨b1, t1, r1⟩ := W.still hl l2 (by decide)
  refine uniq_loop C cont _ 0 st1 rfl ⟨h.keep b1 t1 (by decide) (by decide), by omega, ?_, ?_, ?_, (r1 _ (by simp)).trans ebx, ((r1 _ (by simp)).trans e14).trans ?_⟩ (at_pc hl (beq_iff_eq.mp l1)) hs1
  · match ys, h2 with
    | y :: l, _ => simp [dedupAdj]
  · have := W.word hl l4 (by decide) (Nat.zero_le _)
    simp only [Sym.eval] at this
    exact this
  · rw [regIs_eval hl l3]
    ev
    exact BitVec.add_comm _ _
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

/-- The state at a call of a sort of the pairs, and its return to 1708. -/
theorem sort_call (C : GrpCtx k Sr c bs buf own0 d0 s0) {l : Label} {i n0 : Nat} {L : List (Nat × Nat)} (hsort : SortReturns l c.rt Sr PairAt 16 n0 (fun _ _ ↦ True) (List.Pairwise LexLe) xs) (h : ShBuf c own0 lines d0 xs ts m) (hb : Body c σ' lines (vb 16 ts ++ own0) 8 st.data)
    (t1 : Stay c L ((balancePs c.m0, 288) :: (vb 16 ts ++ own0)) m st.data) (hc : (clear L 272 16 && clear L 640 && clear L 672) = true)
    (hL : (L.all fun r ↦ Nat.ble r.2 r.1 || scL.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true) (hpc : st.pc = Kraken.label! l) (hret : retOf st.data = Host.addrOf (k + i)) (hdi : reg st.data .rdi = ts.1) (hsi : (reg st.data .rsi).toNat = xs.length) (h0 : n0 ≤ xs.length) (hs : Reaches s0 st)
    (cont : ∀ ys st2, ShBuf c own0 lines d0 ys ts st2.data → ys.Perm xs → ys.Pairwise LexLe → (∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) → st2.pc = Host.addrOf (k + i) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st := by
  have hlen := h.at_.len
  have hp : ElemsAt PairAt 16 st.data.dmem ts.1 xs := fun i hi ↦ pair_same (h.at_.pairs i hi) ((t1.held (.inr ⟨_, List.mem_cons_of_mem _ h.at_.fits, rfl, Nat.le_refl _⟩) : Eqs _ _ ts.1 (16 * ts.2)).sub (by omega))
  refine hb.sorts (b := (ts.1, 16 * ts.2)) hsort trivial C.entry (by have := C.stack; omega) hpc h.at_.fits hdi hsi hp h0 (by omega) (by simp only; omega) hs fun σ2 st2 ys p1 b2 t2 r2 e2 q1 q2 s2 ↦ ?_
  have ht : Stay c L ((balancePs c.m0, 288) :: own0) m st2.data := ⟨(t1.fr.trans (t2 _ h.at_.others).fr).mono (by rw [List.append_nil]; exact List.all_eq_true.mpr fun r hr ↦ Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨r, hr, by simp⟩))),
    (t1.own.sub fun b hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hx)).trans (t2 _ h.at_.others).own⟩
  exact cont ys st2 (h.change b2 ht hc hL (by rw [q1.length_eq]; exact hlen) e2) q1 q2 r2 (p1.trans hret) s2

/-- **From the pairs in their buffer to the shapes** (1637 to 1654). -/
theorem pairs_sorted (C : GrpCtx k Sr c bs buf own0 d0 s0) (h : PairBuf c own0 lines d0 (pairsOf bs) ts st.data) (ebx : reg st.data .rbx = BitVec.ofNat 64 (pairsOf bs).length) (e14 : reg st.data .r14 = BitVec.ofNat 64 (pairsOf bs).length - 2#64)
    (hpc : st.pc = Host.addrOf (k + 1637)) (hs : Reaches s0 st)
    (cont : ∀ st', AtShapes c own0 lines d0 (ProverAsm.Model.Bus.Leaves.shapes bs) ts st'.data → st'.pc = Host.addrOf (k + 1654) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  have hle : (pairsOf bs).length ≤ 201 := (pairsOf_le _).trans C.few
  have hpos := h.len.1
  -- From the sorted pairs on.
  have fin : ∀ {ys : List (Nat × Nat)} {st1 : MachineState}, ShBuf c own0 lines d0 ys ts st1.data → ys.Perm (pairsOf bs) → ys.Pairwise LexLe → 2 ≤ (pairsOf bs).length → reg st1.data .rbx = BitVec.ofNat 64 (pairsOf bs).length →
      reg st1.data .r14 = BitVec.ofNat 64 (pairsOf bs).length - 2#64 → st1.pc = Host.addrOf (k + 1708) → Reaches s0 st1 → Eventually (step1 Host.exe) R st1 := fun {ys st1} hbuf hp ho h2 e1 e2 p1 s1 ↦ by
    have hl := hp.length_eq
    rw [← hl] at e1 e2
    refine sorted_uniq C hbuf (by omega) e1 e2 p1 s1 fun st2 b2 w2 p2 s2 ↦ ?_
    rw [shapes_of_sorted hp ho] at b2 w2
    exact shapes_count C b2 w2 ((ProverAsm.Bus.X64.Balance.CutState.shapes_length _).trans C.few) p2 s2 cont
  generalize hxs : pairsOf bs = xs at *
  obtain ⟨σ1, hb⟩ := h.body
  have hw := h.wrap
  have W := walkL (i := 1637) (ret := 0) (regs := [(.rbx, .var 18)]) (words := [Whir.Rec.Kit.fw 272 (.var 19), Whir.Rec.Kit.fw 280 (.var 20)]) (vs := [BitVec.ofNat 64 xs.length, BitVec.ofNat 64 ts.2, ts.1]) hE C.placed (by omega) hb hpc ⟨rv ebx, trivial⟩
    ⟨⟨rfl, by decide, Nat.zero_le _, wv (wn h.cap)⟩, ⟨rfl, by decide, Nat.zero_le _, wv h.ptr⟩, trivial⟩
  have nx : (BitVec.ofNat 64 xs.length).toNat = xs.length := by rw [BitVec.toNat_ofNat]; omega
  refine W.go shJ_walk hs fun lf st1 hlf hl hs1 ↦ ?_
  have e18 : ((Sym.var 18).eval ((levTmpl 1637 [(.rbx, .var 18)] [Whir.Rec.Kit.fw 272 (.var 19), Whir.Rec.Kit.fw 280 (.var 20)] 0).envAt k (pG c.m0 [BitVec.ofNat 64 xs.length, BitVec.ofNat 64 ts.2, ts.1]) st.data)).toNat = xs.length := by ev; exact nx
  have mk : ∀ {L : List (Nat × Nat)}, Body c σ1 lines (vb 16 ts ++ own0) 0 st1.data → Stay c L ((balancePs c.m0, 288) :: (vb 16 ts ++ own0)) st.data st1.data → clear L 272 16 = true → (L.all fun r ↦ Nat.ble r.2 r.1 || scL.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true →
      frIs shJ 640 (.var 19) lf = true → frIs shJ 672 (.var 20) lf = true → ShBuf c own0 lines d0 xs ts st1.data := fun b1 t1 c1 c2 w1 w2 ↦ by
    have w1 := W.word hl w1 (by decide) (Nat.zero_le _)
    have w2 := W.word hl w2 (by decide) (Nat.zero_le _)
    ev at w1 w2
    rw [word_nat h.cap] at w1
    exact ⟨h.keep b1 t1 c1 c2, w1, w2⟩
  simp only [shJLf, atStill, Bool.or_eq_true, Bool.and_eq_true] at hlf
  rcases hlf with (⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩, l6⟩ | ⟨-, l2⟩) | ⟨⟨⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩, l6⟩, l7⟩, l8⟩
  · -- Two pairs or more.
    obtain ⟨b1, t1, r1⟩ := W.still hl l1 (by decide)
    have hbuf := mk b1 t1 (by decide) (by decide) l5 l6
    have h2 := ge_true (has_eval l3 hl.2.1)
    rw [e18] at h2
    have h2 : ¬ xs.length < 2 := h2
    have ebx1 : reg st1.data .rbx = BitVec.ofNat 64 xs.length := by rw [regIs_eval hl l4]; ev
    have e141 := (r1 .r14 (by simp)).trans e14
    have W1 := walkL (i := 1702) (ret := 0) (regs := [(.rbx, .var 18)]) (words := []) (vs := [BitVec.ofNat 64 xs.length]) hE C.placed (by omega) b1 (at_pc hl (beq_iff_eq.mp l2)) ⟨rv ebx1, trivial⟩ trivial
    refine W1.go shK_walk hs1 fun lf2 st2 hlf2 hl2 hs2 ↦ ?_
    simp only [shKLf, Bool.or_eq_true, Bool.and_eq_true] at hlf2
    obtain ⟨⟨q1, q2⟩, q3⟩ := hlf2
    obtain ⟨b2, t2, r2⟩ := W1.still hl2 q1 (by decide)
    have hbuf2 := hbuf.keep b2 t2 (by decide) (by decide)
    have ebx2 : reg st2.data .rbx = BitVec.ofNat 64 xs.length := by rw [regIs_eval hl2 q2]; ev
    have e142 := (r2 .r14 (by simp)).trans e141
    rcases q3 with ⟨q3, q4⟩ | q3
    · have h3 := ge_true (has_eval q4 hl2.2.1)
      ev at h3
      rw [nx] at h3
      have h3 : ¬ xs.length < 21 := h3
      have W2 := walkL (i := 1773) (ret := 1777) (regs := [(.rbx, .var 18)]) (words := [Whir.Rec.Kit.fw 672 (.var 19)]) (vs := [BitVec.ofNat 64 xs.length, ts.1]) hE C.placed (by omega) b2 (at_pc hl2 (beq_iff_eq.mp q3)) ⟨rv ebx2, trivial⟩ ⟨⟨rfl, by decide, Nat.zero_le _, wv hbuf2.ptr⟩, trivial⟩
      refine W2.go shK2_walk hs2 fun lf3 st3 hlf3 hl3 hs3 ↦ ?_
      simp only [shSLf, Bool.and_eq_true] at hlf3
      obtain ⟨⟨⟨u1, u2⟩, u3⟩, u4⟩ := hlf3
      obtain ⟨p1, p2, b3, t3, r3⟩ := W2.calls hl3 u1 (by decide)
      refine sort_call C (C.sortMany xs hle) hbuf2 b3 t3 (by decide) (by decide) p1 p2 (by rw [regIs_eval hl3 u4]; ev) (by rw [regIs_eval hl3 u3]; ev; exact nx) (by omega) hs3 fun ys st4 c1 c2 c3 c4 c5 c6 ↦ ?_
      obtain ⟨_, b4⟩ := c1.at_.body
      have W3 := walkL (i := 1777) (ret := 0) (regs := []) (words := []) (vs := []) hE C.placed (by omega) b4 c5 trivial trivial
      refine W3.go shK3_walk c6 fun lf5 st5 hlf5 hl5 hs5 ↦ ?_
      simp only [shK3Lf, atStill, Bool.and_eq_true] at hlf5
      obtain ⟨b5, t5, r5⟩ := W3.still hl5 hlf5.2 (by decide)
      exact fin (c1.keep b5 t5 (by decide) (by decide)) c2 c3 (by omega) ((r5 _ (by simp)).trans ((c4 _ rfl).trans (by rw [regIs_eval hl3 u2]; ev))) ((r5 _ (by simp)).trans ((c4 _ rfl).trans ((r3 _ (by simp)).trans e142))) (at_pc hl5 (beq_iff_eq.mp hlf5.1)) hs5
    · have W2 := walkL (i := 1705) (ret := 1708) (regs := [(.rbx, .var 18)]) (words := [Whir.Rec.Kit.fw 672 (.var 19)]) (vs := [BitVec.ofNat 64 xs.length, ts.1]) hE C.placed (by omega) b2 (at_pc hl2 (beq_iff_eq.mp q3)) ⟨rv ebx2, trivial⟩ ⟨⟨rfl, by decide, Nat.zero_le _, wv hbuf2.ptr⟩, trivial⟩
      refine W2.go shK1_walk hs2 fun lf3 st3 hlf3 hl3 hs3 ↦ ?_
      simp only [shSLf, Bool.and_eq_true] at hlf3
      obtain ⟨⟨⟨u1, u2⟩, u3⟩, u4⟩ := hlf3
      obtain ⟨p1, p2, b3, t3, r3⟩ := W2.calls hl3 u1 (by decide)
      refine sort_call C (C.sortFew xs hle) hbuf2 b3 t3 (by decide) (by decide) p1 p2 (by rw [regIs_eval hl3 u4]; ev) (by rw [regIs_eval hl3 u3]; ev; exact nx) (by omega) hs3 fun ys st4 c1 c2 c3 c4 c5 c6 ↦ ?_
      exact fin c1 c2 c3 (by omega) ((c4 _ rfl).trans (by rw [regIs_eval hl3 u2]; ev)) ((c4 _ rfl).trans ((r3 _ (by simp)).trans e142)) c5 c6
  · have h0 := of_decide_eq_false (tested_eval l2 hl.2.1)
    refine absurd (fun e ↦ ?_) h0
    have := x24_eval e18 hle
    rw [show (x24 (.var 18)).eval _ = 0 from e] at this
    have : 0 = 24 * xs.length := this
    omega
  · -- One pair.
    obtain ⟨b1, t1, -⟩ := W.still hl l2 (by decide)
    have h2 := ge_false (has_eval l3 hl.2.1)
    rw [e18] at h2
    have h2 : xs.length < 2 := h2
    have hbuf := mk b1 t1 (by decide) (by decide) l4 l5
    have hd : ProverAsm.Model.Bus.Leaves.shapes bs = xs := by
      have h1 : xs.length = 1 := by omega
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp h1
      have := shapes_of_sorted (bs := bs) (ys := [x]) (by rw [hxs]) (List.pairwise_singleton _ _)
      rw [← this]
      rfl
    rw [hd] at cont
    refine cont st1 ⟨hbuf, ?_, ?_, (congrArg BitVec.toNat (regIs_eval hl l8)).trans (x24_eval e18 hle)⟩ (at_pc hl (beq_iff_eq.mp l1)) hs1
    · have := W.word hl l6 (by decide) (Nat.zero_le _)
      rw [e18] at this
      exact this
    · have := W.word hl l7 (by decide) (Nat.zero_le _)
      simp only [endP] at this
      ev at this
      rw [shl4, BitVec.toNat_add, BitVec.toNat_ofNat] at this
      have hl' := h.len
      rw [show ts.1.toNat + 16 * xs.length = (ts.1.toNat + 16 * xs.length % 2 ^ 64) % 2 ^ 64 by omega]
      exact this

/-- **The shapes** (1584 to 1654), or a refused allocation. -/
theorem shapes_all (C : GrpCtx k Sr c bs buf own0 d0 s0) (hb : Body c σ' lines own0 0 d0) (h12 : reg st.data .r12 = buf.1) (h13 : reg st.data .r13 = off buf.1 (88 * bs.length)) (hax : (reg st.data .rax).toNat = 88 * bs.length) (hd : st.data = d0)
    (hpc : st.pc = Host.addrOf (k + 1584)) (hs : Reaches s0 st) (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (cont : ∀ ts st', AtShapes c own0 lines d0 (ProverAsm.Model.Bus.Leaves.shapes bs) ts st'.data → st'.pc = Host.addrOf (k + 1654) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  refine scan_first (lines := lines) C hR (fun j ts st1 h1 p1 s1 ↦ pairs_all C hR (fun ts st2 h2 e1 e2 p2 s2 ↦ pairs_sorted C h2 e1 e2 p2 s2 (cont ts)) _ j ts st1 rfl h1 p1 s1) _ 0 st rfl ?_ hpc hs
  exact ⟨⟨_, by rw [hd]; exact hb⟩, by rw [hd]; exact ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩, Nat.zero_le _, fun _ h ↦ absurd h List.not_mem_nil, by rw [Nat.mul_zero, off_zero]; exact h12, h13, hax⟩

end

#guard_axioms shapes_all

end

end ProverAsm.Bus.X64.Balance.CutState
