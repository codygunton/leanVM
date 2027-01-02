module

public import ProverAsm.Bus.X64.Balance.Trees.Ins
import ProverAsm.Heavy

/-!
# The shift of the insertion sort of a side's ranges (x86-64)

`shift_step`: a range moves one place up, and the free place goes down; at the second place the range `w` goes to the first at once. `fill_step`: `w` goes to its place. `ins_run`: from the sort's head all ranges are sorted (3278).
-/

namespace ProverAsm.Bus.X64.Balance.Trees

open LeanVM.Parameters LeanVM.Prover
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance.CutState ProverAsm.Bus.X64.Balance.Leaves ProverAsm.Bus.X64.Balance.Serial ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Model.Bus.Stages (BusState)
open LeanVM.Protocol.Compile (Sponge)
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

set_option Elab.async false

public section

section
variable [Host] {c : Call} {F : Fix} {B : Blk} {V : Lev} {G : Grp} {ts : BitVec 64 × Nat} {s : BusState} {sp : Sponge} {σ' σ'' : RtState} {lines : Nat → BitVec 64 × Nat} {O : Nat → BitVec 64 × Nat} {s0 st : MachineState} {k l j i q : Nat} {b : BitVec 64 × Nat}
  {rs rs' ys zs : List (Nat × Nat)} {w : Nat × Nat} {m m' : MachineData}

omit [Host] in
/-- A word of a walk as a word of the buffer. -/
theorem uz {d : DataMem} {p : BitVec 64} {a o t x : Nat} (hx : x < 2 ^ 64) (h : WordAt d (off (off p a) o) 8 (N x).toNat) (e : a + o = t) : UsizeAt d (off p t) x := by
  rw [off_off, e, ofNat_nat hx] at h
  exact ProverAsm.Bus.X64.usizeAt_of_wordAt h hx

omit [Host] in
theorem uw {d : DataMem} {p : BitVec 64} {a o t x : Nat} (h : UsizeAt d (off p t) x) (e : a + o = t) : WordAt d (off (off p a) o) 8 (N x).toNat := by
  rw [off_off, e, ofNat_nat h.1]
  exact ProverAsm.Bus.X64.wordAt_of_usizeAt h

theorem Rng.own (h : Rng c F B V G ts s sp lines O l rs b m) : (b.1, 16 * b.2) ∈ ownT c F B V G ts s O l ++ vb 16 b := List.mem_append_right _ h.held

/-- What the sort's head is after a range went to its place. -/
theorem to_ins (hR : Rng c F B V G ts s sp lines O l (zs.set q w) b st.data) (hH : Hole (acc c.a s l (lbsOf c.a s).length) zs i q w) (hw : q = 0 ∨ (el zs (q - 1)).1 ≤ w.1) (h1 : 1 ≤ i) (hne : i + 1 ≠ zs.length) (hpc : st.pc = Host.addrOf (k + 3334))
    (r1 : reg st.data .rdi = off b.1 (16 * i)) (r2 : reg st.data .rsi = off b.1 (16 * (i + 1))) (r3 : reg st.data .rax = off b.1 (16 * zs.length)) (r4 : reg st.data .rcx = N (16 * (i + 1))) (r5 : reg st.data .r14 = N b.2) (r6 : reg st.data .r12 = N (3 * l))
    (w16 : FW c st.data 16 b.1.toNat) : AtIns k c F B V G ts s sp lines O l b (i + 1) (zs.set q w) st := by
  obtain ⟨g1, g2⟩ := hole_fill hH hw
  have := hH.lt.2
  exact ⟨hR, g1, g2, ⟨by omega, by rw [List.length_set]; omega⟩, hpc, r1, r2, by rw [List.length_set]; exact r3, r4, r5, r6, w16⟩

theorem to_sorted (hR : Rng c F B V G ts s sp lines O l (zs.set q w) b st.data) (hH : Hole (acc c.a s l (lbsOf c.a s).length) zs i q w) (hw : q = 0 ∨ (el zs (q - 1)).1 ≤ w.1) (he : i + 1 = zs.length) (hpc : st.pc = Host.addrOf (k + 3278))
    (r5 : reg st.data .r14 = N b.2) (r6 : reg st.data .r12 = N (3 * l)) (w16 : FW c st.data 16 b.1.toNat) : AtSorted k c F B V G ts s sp lines O l b st := by
  obtain ⟨g1, g2⟩ := hole_fill hH hw
  exact sorted_ones hR g1 (by rw [List.length_set, ← he]; exact g2) hpc r5 r6 w16

/-- **The range goes to its place** (3352). -/
theorem fill_step (hp : Placed code k) (hE : AtEntry c) (hS : 2464 ≤ c.S) (h : AtHole 3352 k c F B V G ts s sp lines O l b i q w zs st) (hl : l < 3) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (AtSorted k c F B V G ts s sp lines O l b st' ∨ AtIns k c F B V G ts s sp lines O l b (i + 1) (zs.set q w) st') ∧ Reaches s0 st') st := by
  obtain ⟨hR, hH, ⟨hw1, hw2⟩, hi1, hpc, r1, r2, r3, r4, r5, r6, r7, w16, -, h8⟩ := h
  obtain ⟨r8, hpl⟩ := h8 rfl
  obtain ⟨σ', h⟩ := hR.tr
  have bd := h.body
  obtain ⟨S0, S1, hw, n1, n2⟩ := u5_ok
  simp only [Bool.and_eq_true] at n1 n2
  obtain ⟨⟨n1, n1a⟩, n1b⟩ := n1
  obtain ⟨⟨n2, n2a⟩, n2b⟩ := n2
  have hlen := hR.len.2
  have hwr := hR.wrap
  obtain ⟨hq, hi⟩ := hH.lt
  let vs : List (BitVec 64) := [N (16 * q), N w.1, N w.2, off b.1 (16 * i), N (16 * i), off b.1 (16 * zs.length), b.1]
  let rw' : List (BitVec 64 × Nat) := [(off b.1 (16 * q), 16)]
  have tend : ∀ {r}, CmpOp.eq.apply .W64 (BinOp.apply .add .W64 (off b.1 (16 * i)) (BitVec.ofNat 64 16)) (off b.1 (16 * zs.length)) = r → r = decide (i + 1 = zs.length) := fun h ↦ end_dec (by omega) (by omega) (add16 b.1 i ▸ h)
  have hput : ∀ {m'}, Kp c σ' lines (ownT c F B V G ts s O l ++ vb 16 b) rw' [(1, 0, 16)] 0 st.data m' → WordAt m'.dmem (off (off b.1 (16 * q)) 0) 8 (N w.1).toNat → WordAt m'.dmem (off (off b.1 (16 * q)) 8) 8 (N w.2).toNat →
      Rng c F B V G ts s sp lines O l (zs.set q w) b m' ∧ ∀ {o v}, FW c st.data o v → o + 8 ≤ 2528 → FW c m' o v := fun {m'} K h1 h2 ↦ by
    refine hR.put hE hl bd (by omega) K rfl List.length_set fun j hj ↦ ?_
    rw [el_set (show q < zs.length by omega)]
    by_cases e : j = q
    · subst e
      rw [ite_eq_left rfl]
      exact .inr ⟨uz hw1 h1 rfl, uz hw2 h2 rfl⟩
    · rw [ite_eq_right e]
      exact .inl ⟨by omega, rfl⟩
  refine tm_walkG hE bd hS hp rw' [] vs hw hpc rfl rfl (Nat.le_of_ble_eq_true rfl) (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact ⟨_, hR.own, 16 * q, rfl, show 16 * q + 16 ≤ 16 * b.2 by omega, show 0 < 16 by decide⟩) (List.pairwise_singleton _ _)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) (fun y hy ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, trivial, trivial⟩
    ⟨fun st1 hl1 hr1 hk1 ↦ .done _ ⟨.inl ?_, hr.trans hr1⟩, fun st1 hl1 hr1 hk1 ↦ .done _ ⟨.inr ?_, hr.trans hr1⟩, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact r8
    · exact r2
    · exact r1
    · exact r5
    · exact r4
    · exact r3
  · obtain rfl := List.mem_singleton.mp hy
    exact ⟨rfl, fw_in w16 rfl⟩
  · obtain rfl := List.mem_singleton.mp hy
    show BinOp.apply .add .W64 b.1 (N (16 * q)) = off b.1 (16 * q) + BitVec.ofInt 64 0
    exact (add_off _ _).trans (add_zero0 _).symm
  · obtain ⟨K, ⟨g1, g2, -⟩, -⟩ := lf_out (rw := rw') (rr := []) (vs := vs) hl1 hk1 n1
    have m1 := lf_word (rw := rw') (rr := []) (vs := vs) (j := 0) hl1 n1a rfl
    have m2 := lf_word (rw := rw') (rr := []) (vs := vs) (j := 0) hl1 n1b rfl
    obtain ⟨t1, t2⟩ := hput K m1 m2
    exact to_sorted t1 hH hpl (of_decide_eq_true (tend hl1.2.1.1).symm) hl1.2.2 (g1.trans r6) (g2.trans r7) (t2 w16 (by omega))
  · obtain ⟨K, ⟨g1, g2, g3, g4, g5, g6, -⟩, -⟩ := lf_out (rw := rw') (rr := []) (vs := vs) hl1 hk1 n2
    have m1 := lf_word (rw := rw') (rr := []) (vs := vs) (j := 0) hl1 n2a rfl
    have m2 := lf_word (rw := rw') (rr := []) (vs := vs) (j := 0) hl1 n2b rfl
    obtain ⟨t1, t2⟩ := hput K m1 m2
    exact to_ins t1 hH hpl hi1 (of_decide_eq_false (tend hl1.2.1.1).symm) hl1.2.2 g1 (g2.trans (add16 b.1 i)) g3 (g4.trans (cx16 i)) (g5.trans r6) (g6.trans r7) (t2 w16 (by omega))

/-- **The free place is the second** (3341): the first range moves there, and `w` is the first. -/
theorem first_shift (hp : Placed code k) (hE : AtEntry c) (hS : 2464 ≤ c.S) (h : AtHole 3341 k c F B V G ts s sp lines O l b i 1 w zs st) (hl : l < 3) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (AtSorted k c F B V G ts s sp lines O l b st' ∨ ∃ ys, AtIns k c F B V G ts s sp lines O l b (i + 1) ys st') ∧ Reaches s0 st') st := by
  obtain ⟨hR, hH, ⟨hw1, hw2⟩, hi1, hpc, r1, r2, r3, r4, r5, r6, r7, w16, h9, -⟩ := h
  obtain ⟨-, r9, hlt⟩ := h9 rfl
  obtain ⟨σ', h⟩ := hR.tr
  have bd := h.body
  obtain ⟨S0, S1, hw, n1, n2⟩ := u3_ok
  simp only [Bool.and_eq_true] at n1 n2
  obtain ⟨⟨⟨⟨n1, n1a⟩, n1b⟩, n1c⟩, n1d⟩ := n1
  obtain ⟨⟨⟨⟨n2, n2a⟩, n2b⟩, n2c⟩, n2d⟩ := n2
  have hlen := hR.len.2
  have hwr := hR.wrap
  obtain ⟨hq, hi⟩ := hH.lt
  have hH' := hole_move hH (Nat.le_refl 1) hlt
  have hl0 : (zs.set 1 (el zs 0)).length = zs.length := List.length_set
  obtain ⟨a1, a2⟩ := ranges_el hR.ranges (show 0 < zs.length by omega)
  let vs : List (BitVec 64) := [N w.1, N w.2, off b.1 (16 * i), N (16 * i), off b.1 (16 * zs.length), N (el zs 0).1, N (el zs 0).2]
  let rw' : List (BitVec 64 × Nat) := [(off b.1 0, 32)]
  have tend : ∀ {r}, CmpOp.eq.apply .W64 (BinOp.apply .add .W64 (off b.1 (16 * i)) (BitVec.ofNat 64 16)) (off b.1 (16 * zs.length)) = r → r = decide (i + 1 = zs.length) := fun h ↦ end_dec (by omega) (by omega) (add16 b.1 i ▸ h)
  have hput : ∀ {m'}, Kp c σ' lines (ownT c F B V G ts s O l ++ vb 16 b) rw' [(1, 0, 32)] 0 st.data m' → WordAt m'.dmem (off (off b.1 0) 0) 8 (N w.1).toNat → WordAt m'.dmem (off (off b.1 0) 8) 8 (N w.2).toNat → WordAt m'.dmem (off (off b.1 0) 16) 8 (N (el zs 0).1).toNat →
      WordAt m'.dmem (off (off b.1 0) 24) 8 (N (el zs 0).2).toNat → Rng c F B V G ts s sp lines O l ((zs.set 1 (el zs 0)).set 0 w) b m' ∧ ∀ {o v}, FW c st.data o v → o + 8 ≤ 2528 → FW c m' o v := fun {m'} K h1 h2 h3 h4 ↦ by
    refine hR.put hE hl bd (by omega) K rfl (by rw [List.length_set, List.length_set]) fun j hj ↦ ?_
    rw [el_set (show 0 < (zs.set 1 (el zs 0)).length by omega), el_set (show 1 < zs.length by omega)]
    rcases j with _ | _ | j
    · exact .inr ⟨uz hw1 h1 rfl, uz hw2 h2 rfl⟩
    · exact .inr ⟨uz a1.1 h3 rfl, uz a2.1 h4 rfl⟩
    · exact .inl ⟨by omega, by rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩
  refine tm_walk hE bd hS hp rw' [] vs hw hpc rfl rfl (Nat.le_of_ble_eq_true rfl) (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact ⟨_, hR.own, 0, rfl, show 0 + 32 ≤ 16 * b.2 by omega, show 0 < 32 by decide⟩) (List.pairwise_singleton _ _)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, trivial, trivial⟩
    ⟨fun st1 hl1 hr1 hk1 ↦ .done _ ⟨.inl ?_, hr.trans hr1⟩, fun st1 hl1 hr1 hk1 ↦ .done _ ⟨.inr ⟨(zs.set 1 (el zs 0)).set 0 w, ?_⟩, hr.trans hr1⟩, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact r9
    · exact r2
    · exact r1
    · exact r5
    · exact r4
    · exact r3
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · refine ⟨rfl, fw_in w16 ?_⟩
      show (off b.1 0 + BitVec.ofInt 64 0).toNat = b.1.toNat
      rw [add_zero0]
      exact congrArg BitVec.toNat (add_zero0 b.1)
    · exact ⟨rfl, uw a1 rfl⟩
    · exact ⟨rfl, uw a2 rfl⟩
  · obtain ⟨K, ⟨g1, g2, -⟩, -⟩ := lf_out (rw := rw') (rr := []) (vs := vs) hl1 hk1 n1
    have m1 := lf_word (rw := rw') (rr := []) (vs := vs) (j := 0) hl1 n1a rfl
    have m2 := lf_word (rw := rw') (rr := []) (vs := vs) (j := 0) hl1 n1b rfl
    have m3 := lf_word (rw := rw') (rr := []) (vs := vs) (j := 0) hl1 n1c rfl
    have m4 := lf_word (rw := rw') (rr := []) (vs := vs) (j := 0) hl1 n1d rfl
    obtain ⟨t1, t2⟩ := hput K m1 m2 m3 m4
    exact to_sorted t1 hH' (.inl rfl) (by rw [hl0]; exact of_decide_eq_true (tend hl1.2.1.1).symm) hl1.2.2 (g1.trans r6) (g2.trans r7) (t2 w16 (by omega))
  · obtain ⟨K, ⟨g1, g2, g3, g4, g5, g6, -⟩, -⟩ := lf_out (rw := rw') (rr := []) (vs := vs) hl1 hk1 n2
    have m1 := lf_word (rw := rw') (rr := []) (vs := vs) (j := 0) hl1 n2a rfl
    have m2 := lf_word (rw := rw') (rr := []) (vs := vs) (j := 0) hl1 n2b rfl
    have m3 := lf_word (rw := rw') (rr := []) (vs := vs) (j := 0) hl1 n2c rfl
    have m4 := lf_word (rw := rw') (rr := []) (vs := vs) (j := 0) hl1 n2d rfl
    obtain ⟨t1, t2⟩ := hput K m1 m2 m3 m4
    exact to_ins t1 hH' (.inl rfl) hi1 (by rw [hl0]; exact of_decide_eq_false (tend hl1.2.1.1).symm) hl1.2.2 g1 (g2.trans (add16 b.1 i)) (by rw [hl0]; exact g3) (g4.trans (cx16 i)) (g5.trans r6) (g6.trans r7) (t2 w16 (by omega))

/-- **A range moves one place up** (3341). -/
theorem shift_step (hp : Placed code k) (hE : AtEntry c) (hS : 2464 ≤ c.S) (h : AtHole 3341 k c F B V G ts s sp lines O l b i q w zs st) (h2 : 2 ≤ q) (hl : l < 3) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (AtHole 3341 k c F B V G ts s sp lines O l b i (q - 1) w (zs.set q (el zs (q - 1))) st' ∨ AtHole 3352 k c F B V G ts s sp lines O l b i (q - 1) w (zs.set q (el zs (q - 1))) st') ∧ Reaches s0 st') st := by
  obtain ⟨hR, hH, ⟨hw1, hw2⟩, hi1, hpc, r1, r2, r3, r4, r5, r6, r7, w16, h9, -⟩ := h
  obtain ⟨-, r9, hlt⟩ := h9 rfl
  obtain ⟨σ', h⟩ := hR.tr
  have bd := h.body
  obtain ⟨S0, S1, S2, hw, n1, n2⟩ := u4_ok
  simp only [holeW, Bool.and_eq_true] at n1 n2
  obtain ⟨⟨⟨⟨⟨⟨n1, n1a⟩, n1b⟩, n1c⟩, n1d⟩, n1e⟩, n1f⟩ := n1
  obtain ⟨⟨⟨⟨⟨⟨n2, n2a⟩, n2b⟩, n2c⟩, n2d⟩, n2e⟩, n2f⟩ := n2
  have hlen := hR.len.2
  have hwr := hR.wrap
  obtain ⟨hq, hi⟩ := hH.lt
  have hH' := hole_move hH (by omega) hlt
  have hl0 : (zs.set q (el zs (q - 1))).length = zs.length := List.length_set
  obtain ⟨a1, a2⟩ := ranges_el hR.ranges (show q - 2 < zs.length by omega)
  obtain ⟨a3, a4⟩ := ranges_el hR.ranges (show q - 1 < zs.length by omega)
  let vs : List (BitVec 64) := [N (16 * q), N w.1, b.1, N (el zs (q - 2)).1, N (el zs (q - 1)).1, N (el zs (q - 1)).2, N (el zs (q - 2)).2]
  let rw' : List (BitVec 64 × Nat) := [(off b.1 (16 * (q - 2)), 48)]
  let E := s4.envAt k (gh c.m0 (rw' ++ []) vs) st.data
  have tl : ∀ {r}, CmpOp.ult.apply .W64 (N w.1) (N (el zs (q - 2)).1) = r → r = decide (w.1 < (el (zs.set q (el zs (q - 1))) (q - 1 - 1)).1) := fun h ↦ by
    rw [el_set (show q < zs.length by omega), ite_eq_right (show ¬ q - 1 - 1 = q by omega), show q - 1 - 1 = q - 2 by omega]
    exact lt_dec hw1 a1.1 h
  have hput : ∀ {m'}, Kp c σ' lines (ownT c F B V G ts s O l ++ vb 16 b) rw' [(1, 32, 48)] 0 st.data m' → WordAt m'.dmem (off (off b.1 (16 * (q - 2))) 0) 8 (N (el zs (q - 2)).1).toNat → WordAt m'.dmem (off (off b.1 (16 * (q - 2))) 8) 8 (N (el zs (q - 2)).2).toNat →
      WordAt m'.dmem (off (off b.1 (16 * (q - 2))) 16) 8 (N (el zs (q - 1)).1).toNat → WordAt m'.dmem (off (off b.1 (16 * (q - 2))) 24) 8 (N (el zs (q - 1)).2).toNat → WordAt m'.dmem (off (off b.1 (16 * (q - 2))) 32) 8 (N (el zs (q - 1)).1).toNat →
      WordAt m'.dmem (off (off b.1 (16 * (q - 2))) 40) 8 (N (el zs (q - 1)).2).toNat → Rng c F B V G ts s sp lines O l (zs.set q (el zs (q - 1))) b m' ∧ ∀ {o v}, FW c st.data o v → o + 8 ≤ 2528 → FW c m' o v := fun {m'} K h1 h2 h3 h4 h5 h6 ↦ by
    refine hR.put hE hl bd (by omega) K rfl hl0 fun j hj ↦ ?_
    rw [el_set (show q < zs.length by omega)]
    by_cases e : j = q
    · subst e
      rw [ite_eq_left rfl]
      exact .inr ⟨uz a3.1 h5 (by omega), uz a4.1 h6 (by omega)⟩
    · rw [ite_eq_right e]
      by_cases e1 : j = q - 1
      · subst e1
        exact .inr ⟨uz a3.1 h3 (by omega), uz a4.1 h4 (by omega)⟩
      · by_cases e2 : j = q - 2
        · subst e2
          exact .inr ⟨uz a1.1 h1 (by omega), uz a2.1 h2 (by omega)⟩
        · exact .inl ⟨by omega, rfl⟩
  refine tm_walkG hE bd hS hp rw' [] vs hw hpc rfl rfl (Nat.le_of_ble_eq_true rfl) (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact ⟨_, hR.own, 16 * (q - 2), rfl, show 16 * (q - 2) + 48 ≤ 16 * b.2 by omega, show 0 < 48 by decide⟩) (List.pairwise_singleton _ _)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) (fun y hy ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st1 hl1 _ _ ↦ ?_, fun st1 hl1 hr1 hk1 ↦ .done _ ⟨.inl ?_, hr.trans hr1⟩, fun st1 hl1 hr1 hk1 ↦ .done _ ⟨.inr ?_, hr.trans hr1⟩, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact r9
    · exact r2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, fw_in w16 rfl⟩
    · exact ⟨rfl, uw a1 (show 16 * (q - 2) + 0 = 16 * (q - 2) by omega)⟩
    · exact ⟨rfl, uw a3 (show 16 * (q - 2) + 16 = 16 * (q - 1) by omega)⟩
    · exact ⟨rfl, uw a4 (show 16 * (q - 2) + 24 = 16 * (q - 1) + 8 by omega)⟩
    · exact ⟨rfl, uw a2 (show 16 * (q - 2) + 8 = 16 * (q - 2) + 8 by omega)⟩
  · obtain rfl := List.mem_singleton.mp hy
    show BinOp.apply .add .W64 b.1 (N (16 * q)) = off (off b.1 (16 * (q - 2))) 32
    rw [add_off, off_off]
    exact congrArg (off b.1) (by omega)
  · have e := of_decide_eq_true (eq_dec (show CmpOp.eq.apply .W64 (N (16 * q)) (N 16) = true from hl1.2.1.1)).symm
    have := (N_inj (by omega) (by omega)).mp e
    omega
  · obtain ⟨K, ⟨g1, g2, g3, g4, g5, g6, g7, g8, -⟩, -⟩ := lf_out (rw := rw') (rr := []) (vs := vs) hl1 hk1 n1
    have m1 := lf_word (rw := rw') (rr := []) (vs := vs) (j := 0) hl1 n1a rfl
    have m2 := lf_word (rw := rw') (rr := []) (vs := vs) (j := 0) hl1 n1b rfl
    have m3 := lf_word (rw := rw') (rr := []) (vs := vs) (j := 0) hl1 n1c rfl
    have m4 := lf_word (rw := rw') (rr := []) (vs := vs) (j := 0) hl1 n1d rfl
    have m5 := lf_word (rw := rw') (rr := []) (vs := vs) (j := 0) hl1 n1e rfl
    have m6 := lf_word (rw := rw') (rr := []) (vs := vs) (j := 0) hl1 n1f rfl
    obtain ⟨t1, t2⟩ := hput K m1 m2 m3 m4 m5 m6
    exact ⟨t1, hH', ⟨hw1, hw2⟩, hi1, hl1.2.2, g1.trans r1, g2, by rw [hl0]; exact g3.trans r3, g4.trans r4, g5.trans r5, g6.trans r6, g7.trans r7, t2 w16 (by omega), fun _ ↦ ⟨by omega, g8.trans (sub16 (by omega)), of_decide_eq_true (tl hl1.2.1.1).symm⟩, fun h ↦ absurd h (by decide)⟩
  · obtain ⟨K, ⟨g1, g2, g3, g4, g5, g6, g7, -, g8, -⟩, -⟩ := lf_out (rw := rw') (rr := []) (vs := vs) hl1 hk1 n2
    have m1 := lf_word (rw := rw') (rr := []) (vs := vs) (j := 0) hl1 n2a rfl
    have m2 := lf_word (rw := rw') (rr := []) (vs := vs) (j := 0) hl1 n2b rfl
    have m3 := lf_word (rw := rw') (rr := []) (vs := vs) (j := 0) hl1 n2c rfl
    have m4 := lf_word (rw := rw') (rr := []) (vs := vs) (j := 0) hl1 n2d rfl
    have m5 := lf_word (rw := rw') (rr := []) (vs := vs) (j := 0) hl1 n2e rfl
    have m6 := lf_word (rw := rw') (rr := []) (vs := vs) (j := 0) hl1 n2f rfl
    obtain ⟨t1, t2⟩ := hput K m1 m2 m3 m4 m5 m6
    exact ⟨t1, hH', ⟨hw1, hw2⟩, hi1, hl1.2.2, g1.trans r1, g2, by rw [hl0]; exact g3.trans r3, g4.trans r4, g5.trans r5, g6.trans r6, g7.trans r7, t2 w16 (by omega), fun h ↦ absurd h (by decide), fun _ ↦ ⟨g8.trans (sub16 (by omega)), .inr (Nat.le_of_not_lt (of_decide_eq_false (tl hl1.2.1.1).symm))⟩⟩

section
variable (hp : Placed code k) (hE : AtEntry c) (hS : 2464 ≤ c.S) (hl : l < 3)
include hp hE hS hl

/-- **The shifts end**: the range is in its place. -/
theorem shift_run : ∀ (q : Nat) (zs : List (Nat × Nat)) (st : MachineState), AtHole 3341 k c F B V G ts s sp lines O l b i q w zs st → Reaches s0 st →
    Eventually (step1 Host.exe) (fun st' ↦ (AtSorted k c F B V G ts s sp lines O l b st' ∨ ∃ ys, AtIns k c F B V G ts s sp lines O l b (i + 1) ys st') ∧ Reaches s0 st') st := by
  intro q
  induction q with
  | zero => exact fun zs st h _ ↦ absurd (h.at9 rfl).1 (by omega)
  | succ q ih =>
    intro zs st h hr
    rcases q with _ | q
    · exact first_shift hp hE hS h hl hr
    · exact (shift_step hp hE hS h (by omega) hl hr).bind fun st1 ⟨h, hr⟩ ↦ h.elim (fun h ↦ ih _ st1 h hr) fun h ↦ (fill_step hp hE hS h hl hr).mono fun _ ⟨h, hr⟩ ↦ ⟨h.imp_right fun h ↦ ⟨_, h⟩, hr⟩

/-- **The insertion sort ends**, the ranges sorted. -/
theorem ins_run : ∀ (d i : Nat) (ys : List (Nat × Nat)) (st : MachineState), ys.length - i ≤ d → AtIns k c F B V G ts s sp lines O l b i ys st → Reaches s0 st →
    Eventually (step1 Host.exe) (fun st' ↦ AtSorted k c F B V G ts s sp lines O l b st' ∧ Reaches s0 st') st := by
  intro d
  induction d with
  | zero => exact fun i ys st hd h _ ↦ absurd h.lt.2 (by omega)
  | succ d ih =>
    intro i ys st hd h hr
    have hn := h.perm.length_eq
    have hlt := h.lt.2
    refine (ins_step hp hE hS h hl hr).bind fun st1 ⟨h, hr⟩ ↦ ?_
    rcases h with h | h | h
    · exact .done _ ⟨h, hr⟩
    · exact ih (i + 1) ys st1 (by omega) h hr
    · refine (shift_run hp hE hS hl i ys st1 h hr).bind fun st2 ⟨h, hr⟩ ↦ h.elim (fun h ↦ .done _ ⟨h, hr⟩) fun ⟨zs, h⟩ ↦ ih (i + 1) zs st2 ?_ h hr
      have := h.perm.length_eq
      omega

end

end

#guard_axioms fill_step
#guard_axioms first_shift
#guard_axioms shift_step
#guard_axioms ins_run

end

end ProverAsm.Bus.X64.Balance.Trees
