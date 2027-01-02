module

public import ProverAsm.Bus.X64.Balance.Runs.GrpFind
import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# A group's blocks in `leaf::prove_balance`: the other pointers (directives 1853 to 1877)

`collect_ptrs`: from the first block of the shape in the buffer to all of them, by the blocks left; the buffer may grow (`ptrs_grow`).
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

public section

variable [Host] {k Sr : Nat} {c : Call} {bs : List LeafBlock} {buf ps : BitVec 64 × Nat} {own1 : List (BitVec 64 × Nat)} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat} {d1 m m' : MachineData} {j : Nat} {σ' : RtState} {xs : List Nat} {sh : Nat × Nat}
  {R : MachineState → Prop}

/-- Block `j` is of the shape: its pointer, which R15 has, goes to the buffer. R13 is the next block. The pointers so far are `xs`. -/
structure PtrPush (c : Call) (bs : List LeafBlock) (buf : BitVec 64 × Nat) (own1 : List (BitVec 64 × Nat)) (lines : Nat → BitVec 64 × Nat) (d1 : MachineData) (sh : Nat × Nat) (j : Nat) (xs : List Nat) (ps : BitVec 64 × Nat) (m : MachineData) : Prop where
  at_ : PtrBuf c own1 lines d1 xs ps m
  cap : FW c m 272 ps.2
  ptr : FW c m 280 ps.1.toNat
  count : FW c m 608 xs.length
  r15 : reg m .r15 = off buf.1 (88 * j)
  r13 : reg m .r13 = off buf.1 (88 * (j + 1))
  rbx : reg m .rbx = BitVec.ofNat 64 sh.1
  r14 : reg m .r14 = BitVec.ofNat 64 sh.2
  r12 : reg m .r12 = off buf.1 (88 * bs.length)

omit [Host] in
theorem mul8_eq (n : Nat) : BitVec.ofNat 64 n * BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * n) := by rw [← BitVec.ofNat_mul, Nat.mul_comm]

/-- **The pointer goes to the buffer** (1869). -/
theorem ptr_push (C : GrpCtx k Sr c bs buf own1 d1 s0) (hj : j < bs.length) (h : PtrPush c bs buf own1 lines d1 sh j xs ps st.data) (hroom : xs.length < ps.2) (hlen : xs.length ≤ 201) (eax : reg st.data .rax = ps.1) (hpc : st.pc = Host.addrOf (k + 1869)) (hs : Reaches s0 st)
    (cont : ∀ st', PtrBuf c own1 lines d1 (xs ++ [ptrTo buf j]) ps st'.data → FW c st'.data 272 ps.2 → FW c st'.data 280 ps.1.toNat → FW c st'.data 608 (xs.length + 1) → Reaches s0 st' →
      ((j + 1 = bs.length ∧ st'.pc = Host.addrOf (k + 1877)) ∨
        (j + 1 ≠ bs.length ∧ st'.pc = Host.addrOf (k + 1853) ∧ reg st'.data .r15 = off buf.1 (88 * (j + 1)) ∧ reg st'.data .rax = ps.1 ∧ reg st'.data .rbx = BitVec.ofNat 64 sh.1 ∧ reg st'.data .r14 = BitVec.ofNat 64 sh.2 ∧ reg st'.data .r12 = off buf.1 (88 * bs.length))) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hS := C.stack
  obtain ⟨σ1, hb⟩ := h.at_.body
  have hP : PartOf (vb 8 ps ++ own1) (off ps.1 (8 * xs.length), 8) := partOf_elem (b := (ps.1, 8 * ps.2)) h.at_.fits (by decide) (by simp only; omega)
  have W := walkR (i := 1869) (ret := 0) (rsN := [(18, 8)]) (regs := [(.rax, .var 19), (.r15, .var 20), (.r12, .var 21), (.r13, .var 22)]) (words := [Whir.Rec.Kit.fw 608 (.var 23)]) (al := [(.bin .add .W64 (.var 19) (.bin .mul .W64 (.var 23) (.lit 8)), 1, 0)]) (os := [])
    (vs := [off ps.1 (8 * xs.length), ps.1, off buf.1 (88 * j), off buf.1 (88 * bs.length), off buf.1 (88 * (j + 1)), BitVec.ofNat 64 xs.length]) C.entry C.placed (by omega) hb hpc
    (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact hP) (List.pairwise_singleton _ _) ⟨rv eax, rv h.r15, rv h.r12, rv h.r13, trivial⟩ ⟨⟨rfl, by decide, Nat.zero_le _, wv (wn h.count)⟩, trivial⟩
    (fun p hp ↦ by
      obtain rfl := List.mem_singleton.mp hp
      ev
      rw [mul8_eq]
      exact (BitVec.add_zero _).symm) (fun _ h ↦ absurd h List.not_mem_nil)
  refine W.go grK_walk hs fun lf st1 hlf hl hs1 ↦ ?_
  simp only [grKLf, Bool.and_eq_true] at hlf
  obtain ⟨⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, -⟩, l5⟩, l6⟩, hlf⟩ := hlf
  obtain ⟨b1, t1, o1, r1⟩ := W.wrote (p := ps.1) (N := 8 * ps.2) (x := off ps.1 (8 * xs.length)) (n := 8) (j := 0) hl l1 (by decide) rfl h.at_.fits (by decide) rfl (by omega)
  have t1 := t1 own1 h.at_.others
  have w3 := W.word hl l3 (by decide) (Nat.zero_le _)
  have w5 := W.word hl l5 (by decide) (Nat.le_refl _)
  rw [add1_eval] at w3
  ev at w3 w5
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at w3
  have u5 : UsizeAt st1.data.dmem (off ps.1 (8 * xs.length)) (ptrTo buf j) := by
    rw [← off_zero (off ps.1 _)]
    exact wordU w5
  have el : (xs ++ [ptrTo buf j]).length = xs.length + 1 := by simp
  have heq := C.end_eq hb (fun _ h ↦ List.mem_append_right _ h) hj
  refine cont st1 ⟨⟨_, b1⟩, h.at_.stay.more t1 (fun _ h ↦ h) (by decide), by rw [el]; omega, h.at_.buf, elems_push h.at_.ptrs (fun _ _ hx he ↦ he.usize hx) o1 (by omega) u5⟩ (t1.fw h.cap (by decide) (by decide)) (t1.fw h.ptr (by decide) (by decide)) w3 hs1 ?_
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hlf
  rcases hlf with ⟨⟨m1, m2⟩, m3⟩ | ⟨m1, m2⟩
  · have h1 := ne_true (has_eval m2 hl.2.1)
    ev at h1
    exact .inr ⟨fun e ↦ h1 (heq.mpr e), at_pc hl (beq_iff_eq.mp m1), (regIs_eval hl m3).trans var_eval, (regIs_eval hl l6).trans var_eval, (r1 _ (by simp)).trans h.rbx, (r1 _ (by simp)).trans h.r14, (regIs_eval hl l2).trans var_eval⟩
  · have h1 := ne_false (has_eval m2 hl.2.1)
    ev at h1
    exact .inl ⟨heq.mp h1, at_pc hl (beq_iff_eq.mp m1)⟩

/-- **The buffer grows** (1862 to 1869). -/
theorem ptrs_grow (C : GrpCtx k Sr c bs buf own1 d1 s0) (h : PtrPush c bs buf own1 lines d1 sh j xs ps st.data) (hfull : xs.length = ps.2) (hlen : xs.length ≤ 201) (hpc : st.pc = Host.addrOf (k + 1862)) (hs : Reaches s0 st) (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (cont : ∀ ps' st', PtrPush c bs buf own1 lines d1 sh j xs ps' st'.data → xs.length < ps'.2 → reg st'.data .rax = ps'.1 → st'.pc = Host.addrOf (k + 1869) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  obtain ⟨σ1, hb⟩ := h.at_.body
  have hl0 := h.at_.len
  have nx : (BitVec.ofNat 64 xs.length).toNat = ps.2 := by rw [BitVec.toNat_ofNat]; omega
  have W1 := walkL (i := 1862) (ret := 1868) (regs := []) (words := [Whir.Rec.Kit.fw 608 (.var 18)]) (vs := [BitVec.ofNat 64 xs.length]) hE C.placed (by omega) hb hpc trivial ⟨⟨rfl, by decide, Nat.zero_le _, wv (wn h.count)⟩, trivial⟩
  refine W1.go grI_walk hs fun lf2 st2 hlf2 hl2 hs2 ↦ ?_
  simp only [grILf, Bool.and_eq_true] at hlf2
  obtain ⟨⟨⟨⟨⟨q1, q3⟩, q4⟩, q5⟩, q6⟩, q7⟩ := hlf2
  obtain ⟨p1, p2, b2, t2, r2⟩ := W1.calls hl2 q1 (by decide)
  refine b2.growFull C.jobs C.core C.grow C.malloc C.realloc hE hS p1 ((regIs_eval hl2 q3).trans (W1.frP _)) (by rw [regIs_eval hl2 q4]; ev; exact nx) (by rw [regIs_eval hl2 q5]; rfl) (by rw [regIs_eval hl2 q6]; rfl)
    (by rw [regIs_eval hl2 q7]; rfl) (by decide) (t2.fw h.cap (by decide) (by decide)) (t2.fw h.ptr (by decide) (by decide)) (by omega) (by omega) hs2 hR fun σ3 ps' st3 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 ↦ ?_
  have W3 := walkL (i := 1868) (ret := 0) (regs := []) (words := [Whir.Rec.Kit.fw 280 (.var 18)]) (vs := [ps'.1]) hE C.placed (by omega) u2 (u1.trans p2) trivial ⟨⟨rfl, by decide, Nat.zero_le _, wv u6⟩, trivial⟩
  refine W3.go grJ_walk u12 fun lf4 st4 hlf4 hl4 hs4 ↦ ?_
  simp only [grJLf, atStill, Bool.and_eq_true] at hlf4
  obtain ⟨⟨y1, y2⟩, y3⟩ := hlf4
  obtain ⟨b4, t4, r4⟩ := W3.still hl4 y2 (by decide)
  have hmem : (ps'.1, 8 * ps'.2) ∈ vb 8 ps' ++ own1 := by rw [vb, ite_eq_right (by omega)]; exact List.mem_append_left _ (List.mem_singleton_self _)
  have hr : ∀ r ∈ grKeep, reg st4.data r = reg st.data r := fun r hx ↦ (r4 r hx).trans ((u4 r (by revert r; decide)).trans (r2 r hx))
  have hmv : Moved st.data.dmem st4.data.dmem ps.1 ps'.1 (8 * ps.2) := fun i hi ↦ by
    rw [show st4.data.dmem.get? _ = _ from t4.own _ (List.mem_cons_of_mem _ hmem) _ (inRange_lt' (by omega)), u11 i hi]
    exact t2.own (ps.1, 8 * ps.2) (List.mem_cons_of_mem _ h.at_.fits) _ (inRange_lt' hi)
  have hst := ((h.at_.stay.more t2 (sub_cons _ _) (by decide)).more u3 (fun _ h ↦ h) (by decide)).more t4 (sub_cons _ _) (by decide)
  have hc : FW c st4.data 608 xs.length := t4.fw (u3.fw (t2.fw h.count (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)
  exact cont ps' st4 ⟨⟨⟨σ3, b4⟩, hst, ⟨hl0.1, by omega⟩, ⟨u9, u10, u8⟩, fun i hi ↦ (hmv.sub (o := 8 * i) (k := 8) (by omega)).usize (h.at_.ptrs i hi)⟩, t4.fw u5 (by decide) (by decide), t4.fw u6 (by decide) (by decide), hc,
    (hr _ (by simp [grKeep])).trans h.r15, (hr _ (by simp [grKeep])).trans h.r13, (hr _ (by simp [grKeep])).trans h.rbx, (hr _ (by simp [grKeep])).trans h.r14, (hr _ (by simp [grKeep])).trans h.r12⟩ (by omega) ((regIs_eval hl4 y3).trans var_eval) (at_pc hl4 (beq_iff_eq.mp y1)) hs4

/-- **The other blocks of the shape** (1853 to 1877), by the blocks left. -/
theorem collect_ptrs (C : GrpCtx k Sr c bs buf own1 d1 s0) (hsh : sh.1 < 2 ^ 64 ∧ sh.2 < 2 ^ 64) (hR : ∀ st', BalanceRefused k s0 st' → R st') (cont : ∀ ps st', CollEnd c bs buf own1 lines d1 sh ps st'.data → st'.pc = Host.addrOf (k + 1877) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ n j ps st, n = bs.length - j → Coll c bs buf own1 lines d1 sh j ps st.data → st.pc = Host.addrOf (k + 1853) → Reaches s0 st → Eventually (step1 Host.exe) R st
  | n, j, ps, st, hn, h, hpc, hs => by
    have hE := C.entry
    have hS := C.stack
    have hj := h.range
    have hfew := C.few
    obtain ⟨σ1, hb⟩ := h.at_.body
    obtain ⟨w1, w2⟩ := C.head h.at_.stay hj
    have hiff := C.words h.at_.stay hj hsh
    have heq := C.end_eq hb (fun _ h ↦ List.mem_append_right _ h) hj
    have hlen := h.at_.len
    have hle := refTo_le bs sh j
    rw [List.length_map] at hlen
    have hcap := word_nat h.cap
    have e88 : off (off buf.1 (88 * j)) 88 = off buf.1 (88 * (j + 1)) := off_add _ _ _
    have W := walkR (i := 1853) (ret := 0) (rsN := [(18, 88)]) (regs := [(.r15, .ptr 1 0), (.rbx, .var 19), (.r14, .var 20), (.r12, .var 21)]) (words := [Whir.Rec.Kit.fw 608 (.var 22), Whir.Rec.Kit.fw 272 (.var 23), ⟨1, 40, 8, .var 24⟩, ⟨1, 48, 8, .var 25⟩]) (al := []) (os := [])
      (vs := [off buf.1 (88 * j), BitVec.ofNat 64 sh.1, BitVec.ofNat 64 sh.2, off buf.1 (88 * bs.length), BitVec.ofNat 64 (refTo bs sh j).length, BitVec.ofNat 64 ps.2, BitVec.ofNat 64 bs[j].kappa, BitVec.ofNat 64 bs[j].rows]) hE C.placed (by omega) hb hpc
      (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact C.block hj fun _ h ↦ List.mem_append_right _ h) (List.pairwise_singleton _ _) ⟨h.r15.trans (BitVec.add_zero _).symm, rv h.rbx, rv h.r14, rv h.r12, trivial⟩
      ⟨⟨rfl, by decide, Nat.zero_le _, wv (wn h.count)⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn h.cap)⟩, ⟨rfl, by decide, Nat.le_refl _, wv (un w1)⟩, ⟨rfl, by decide, Nat.le_refl _, wv (un w2)⟩, trivial⟩ (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    refine W.go grH_walk hs fun lf st1 hlf hl hs1 ↦ ?_
    simp only [grHLf, Bool.and_eq_true] at hlf
    obtain ⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩, hlf⟩ := hlf
    obtain ⟨b1, t1, r1⟩ := W.still hl l1 (by decide)
    have at1 := h.at_.keep b1 t1 (by decide)
    have c1 := t1.fw h.cap (by decide) (by decide)
    have c2 := t1.fw h.ptr (by decide) (by decide)
    have c3 := t1.fw h.count (by decide) (by decide)
    have eax := (r1 .rax (by simp)).trans h.rax
    have ebx := (regIs_eval hl l2).trans var_eval
    have e14 := (regIs_eval hl l3).trans var_eval
    have e12 := (regIs_eval hl l4).trans var_eval
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hlf
    rcases hlf with ⟨m1, hlf⟩ | ⟨⟨m1, m2⟩, hlf⟩
    · -- Another shape's block.
      have hno := mis_eval hl m1
      ev at hno
      have hno : ofShape bs sh j = false := Bool.eq_false_iff.mpr fun e ↦ hno (hiff.mpr e)
      have hr : refTo bs sh (j + 1) = refTo bs sh j := by rw [refTo_succ, hno]; exact List.append_nil _
      rcases hlf with ⟨q1, q2⟩ | ⟨⟨q1, q2⟩, q3⟩
      · have h1 := eq_true (has_eval q2 hl.2.1)
        have h1 := heq.mp (e88.symm.trans ((W.ptr (i := 0) (o := 88)).symm.trans (h1.trans var_eval)))
        rw [h1] at hr
        exact cont ps st1 ⟨by rw [hr]; exact at1, c1, c2, by rw [hr]; exact c3⟩ (at_pc hl (beq_iff_eq.mp q1)) hs1
      · have h1 := eq_false (has_eval q2 hl.2.1)
        have h1 : j + 1 ≠ bs.length := fun e ↦ h1 (by
          refine (W.ptr (i := 0) (o := 88)).trans ((e88.trans (heq.mpr e)).trans ?_)
          ev)
        exact collect_ptrs C hsh hR cont (bs.length - (j + 1)) (j + 1) ps st1 rfl ⟨by rw [hr]; exact at1, by omega, c1, c2, by rw [hr]; exact c3, (regIs_eval hl q3).trans ((W.ptr (i := 0) (o := 88)).trans e88), eax, ebx, e14, e12⟩ (at_pc hl (beq_iff_eq.mp q1)) hs1
    · -- One more of the shape.
      have hyes := eqs_eval hl m1
      ev at hyes
      have hyes := hiff.mp hyes
      have hr : (refTo bs sh (j + 1)).map (ptrTo buf) = (refTo bs sh j).map (ptrTo buf) ++ [ptrTo buf j] := by rw [refTo_succ, ite_eq_left hyes, List.map_append]; rfl
      have hrl : (refTo bs sh (j + 1)).length = (refTo bs sh j).length + 1 := by rw [refTo_succ, ite_eq_left hyes, List.length_append]; rfl
      have hP : PtrPush c bs buf own1 lines d1 sh j ((refTo bs sh j).map (ptrTo buf)) ps st1.data := ⟨at1, c1, c2, by rw [List.length_map]; exact c3, (regIs_eval hl m2).trans (W.ptr0 (i := 0)), (regIs_eval hl l5).trans ((W.ptr (i := 0) (o := 88)).trans e88), ebx, e14, e12⟩
      have push : ∀ {ps' : BitVec 64 × Nat} {st2 : MachineState}, PtrPush c bs buf own1 lines d1 sh j ((refTo bs sh j).map (ptrTo buf)) ps' st2.data → ((refTo bs sh j).map (ptrTo buf)).length < ps'.2 → reg st2.data .rax = ps'.1 → st2.pc = Host.addrOf (k + 1869) → Reaches s0 st2 →
          Eventually (step1 Host.exe) R st2 := fun {ps' st2} h2 hroom x2 p2 s2 ↦ ptr_push C hj h2 hroom (by rw [List.length_map]; omega) x2 p2 s2 fun st3 a1 a2 a3 a4 s3 hk ↦ by
        rw [← hr] at a1
        rw [List.length_map, ← hrl] at a4
        rcases hk with ⟨k1, k2⟩ | ⟨k1, k2, k3, k4, k5, k6, k7⟩
        · rw [k1] at a1 a4
          exact cont ps' st3 ⟨a1, a2, a3, a4⟩ k2 s3
        · exact collect_ptrs C hsh hR cont (bs.length - (j + 1)) (j + 1) ps' st3 rfl ⟨a1, by omega, a2, a3, a4, k3, k4, k5, k6, k7⟩ k2 s3
      have e0 : BitVec.ofNat 64 (refTo bs sh j).length = BitVec.ofNat 64 ps.2 ↔ (refTo bs sh j).length = ps.2 := by
        constructor
        · intro e
          have := congrArg BitVec.toNat e
          rw [hcap, BitVec.toNat_ofNat] at this
          omega
        · intro e; rw [e]
      rcases hlf with ⟨q1, q2⟩ | ⟨q1, q2⟩
      · have h1 := ne_true (has_eval q2 hl.2.1)
        ev at h1
        exact push hP (by rw [List.length_map]; exact Nat.lt_of_le_of_ne hlen.2 fun e ↦ h1 (e0.mpr e)) eax (at_pc hl (beq_iff_eq.mp q1)) hs1
      · have h1 := ne_false (has_eval q2 hl.2.1)
        ev at h1
        have h1 := e0.mp h1
        exact ptrs_grow C hP (by rw [List.length_map]; exact h1) (by rw [List.length_map]; omega) (at_pc hl (beq_iff_eq.mp q1)) hs1 hR fun ps' st2 h2 g2 x2 p2 s2 ↦ push h2 g2 x2 p2 s2
termination_by n => n

#guard_axioms collect_ptrs

end

end ProverAsm.Bus.X64.Balance.CutState
