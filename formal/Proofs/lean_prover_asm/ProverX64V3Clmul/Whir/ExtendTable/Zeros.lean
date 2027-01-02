module

public import ProverX64V3Clmul.Whir.ExtendTable.Steps
import all ProverX64V3Clmul.Whir.ExtendTable.Checks
import ProverAsm.Heavy

/-!
# `stack_open::basis::extend_table`: a factor, and the list grows by zeros

- `s50`: factor `i` is loaded; the list has room, and its table is not empty, so at least one zero comes.
- `s84`, `s107`, `s116`: eight zeros, one, the last one. `zeros`: the list has twice the table.
-/

namespace ProverX64V3Clmul.Whir.ExtendTable

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.Whir.BasisExtendTable (code)
open LeanVM.Parameters

set_option Elab.async false

public section

section
variable [Host] {x : Fx} {v : Cx} {k : Nat} {w : BitVec 64 × Nat} {g : Nat → BitVec 64} {st : MachineState} {i z q c : Nat}

theorem F50.good (hv : Ok' x v) : Good x k c50 (blk w) (F50 v w i) := fun _ _ h hp ↦
  ⟨reg50 hv h.toLp hp (L.cut_shape ..), aliasOk ⟨al0 rfl rfl, al0 rfl rfl, trivial⟩⟩

omit [Host] in
/-- A part of the block. -/
theorem zPart {n m : Nat} (h : g 40 = w.1 + BitVec.ofNat 64 (24 * n)) (hm : 0 < m) (hn : n + m ≤ w.2) : Part (w.1, 24 * w.2) (g 40) (24 * m) := ⟨24 * n, h, by simp only; omega, by omega⟩

theorem F84.good (hv : Ok' x v) : Good x k c84 (blk w) (F84 v w i z q c) := fun _ _ h hp ↦ by
  have := nums hv h.lt; have := h.room; have := h.sum; have := h.q0
  exact ⟨reg2 hv h.toBase hp (L.cut_shape ..) (zPart (m := 8) h.g40 (by decide) (by omega)), aliasOk ⟨al0 rfl rfl, al0 rfl rfl, trivial⟩⟩

theorem F107.good (hv : Ok' x v) : Good x k c107 (blk w) (F107 v w i z c) := fun _ _ h hp ↦ by
  have := nums hv h.lt; have := h.room; have := h.sum
  exact ⟨reg2 hv h.toBase hp (L.cut_shape ..) (zPart (m := 1) h.g40 (by decide) (by omega)), aliasOk ⟨al0 rfl rfl, al0 rfl rfl, trivial⟩⟩

theorem F116.good (hv : Ok' x v) : Good x k c116 (blk w) (F116 v w i) := fun _ _ h hp ↦ by
  have := nums hv h.lt; have := h.room
  exact ⟨reg2 hv h.toBase hp (L.cut_shape ..) (zPart (m := 1) h.g40 (by decide) (by omega)), aliasOk ⟨al0 rfl rfl, al0 rfl rfl, trivial⟩⟩

theorem F120.good (hv : Ok' x v) : Good x k c120 (blk w) (F120 v w i) := fun _ _ h hp ↦ ⟨reg1 hv h.toBase hp (L.cut_shape ..), aliasOk ⟨al0 rfl rfl, trivial⟩⟩

/-- **The factor is loaded.** -/
theorem s50 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c50 (blk w) (F50 v w i) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtV x k w c116 (F116 v w i) st' ∨ (∃ c, AtV x k w c107 (F107 v w i 0 c) st') ∨ ∃ q c, AtV x k w c84 (F84 v w i 0 q c) st') st := by
  have f := h.p
  obtain ⟨n1, n2, n3⟩ := nums hv f.lt
  have hroom := f.room
  have hsz := (h.hp.size (blk_mem w)).2.1
  simp only at hsz
  generalize hP : 2 ^ i = P at n1 n2
  have g24 : (Sym.var 24).eval (c50.envAt k g st.data) = BitVec.ofNat 64 (v.s + P) := hP ▸ gv f.g24
  have g22 : (Sym.var 22).eval (c50.envAt k g st.data) = BitVec.ofNat 64 v.s := gv f.g22
  have e0 : (ad (.var 22) (.bin .mul .W64 (.bin .sub .W64 (.var 24) (.var 22)) (.lit 2))).eval (c50.envAt k g st.data) = BitVec.ofNat 64 (v.s + P + P) :=
    (nv_add g22 (nv_mul (nv_sub g24 g22 (by omega)) 2)).trans (num_eq (by omega))
  have eM : mS.eval (c50.envAt k g st.data) = BitVec.ofNat 64 P := (nv_sub e0 g24 (by omega)).trans (num_eq (by omega))
  have q1 := nv_le e0 g24 (by omega) (by omega)
  have q2 := nv_over' eM (nv_sub (gv (E := c50.envAt k g st.data) f.g20) g24 (by omega)) (by omega) (by omega)
  have q3 := nv_lt eM (nv_lit 2) (by omega) (by decide)
  have eZ : zS.eval (c50.envAt k g st.data) = w.1 + BitVec.ofNat 64 (24 * (v.s + 2 ^ i + 0)) :=
    (gp (E := c50.envAt k g st.data) f.g21 (nv_shl (nv_x3 g24 rfl) (by decide))).trans (by rw [hP]; congr 2; omega)
  have hz : ∀ {d' : MachineData}, Same x (blk w) st.data.dmem d'.dmem (InLim (c50.envAt k g st.data) []) → HasE (v.s + 2 ^ i + 0) (v.D i 0) w.1 d'.dmem := fun hs ↦
    (f.has.stay hs (by omega)).congr fun p hp ↦ D_zero hp
  have q4 : 2 ≤ P → (SBool.cmp .ult .W64 (ad (.var 24) (.var 28)) (.lit 7)).eval (c50.envAt k g st.data) = decide (P - 2 < 7) := fun h2 ↦
    nv_lt ((nv_add g24 (gv f.g28)).trans (num_wrap (b := P - 2) (by omega))) (nv_lit 7) (by omega) (by decide)
  have e27 : (ad (.var 24) (.var 27)).eval (c50.envAt k g st.data) = BitVec.ofNat 64 (P - 1) := (nv_add g24 (gv f.g27)).trans (num_wrap (by omega))
  have eT : tS.eval (c50.envAt k g st.data) = BitVec.ofNat 64 ((P - 1) % 8) := (nv_and (w := .W32) (nv_trunc e27) (by decide) (by decide)).trans
    (num_eq (by rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega))
  refine h.at2.walk hp w50 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ .done _ (.inl ?_), fun st' hl ↦ .done _ (.inr (.inl ?_)), fun st' hl ↦ .done _ (.inr (.inr ?_)), trivial⟩
  · have := isT q1 hl.2.1.1; omega
  · have := isT q2 hl.2.1.1; omega
  · have h1 := isT q3 hl.2.1.1
    obtain rfl : P = 1 := by omega
    exact ⟨_, h.to hv.ok (F116.good hv) hv.F hl e50a fun hp1 hs ↦
      { f.toLp with g24 := f.g24, fac := fac_of hv h.hp f.toLp (env := c50.envAt k g st.data) rfl (Env.base_eq rfl) rfl rfl rfl rfl rfl, has := by rw [hP]; rw [hP] at hz; exact hz hs, g40 := eZ.trans (by rw [hP]), g41 := f.g24.trans (num_eq (by omega)) }⟩
  · have h1 := isF q3 hl.2.1.2.1
    have h2 := isT (q4 (by omega)) hl.2.1.1
    exact ⟨P - 1, _, h.to hv.ok (F107.good hv) hv.F hl e50b fun hp1 hs ↦
      { f.toLp with g24 := f.g24, fac := fac_of hv h.hp f.toLp (env := c50.envAt k g st.data) rfl (Env.base_eq rfl) rfl rfl rfl rfl rfl, has := hz hs, g44 := hP ▸ eM, g40 := eZ, g43 := eT.trans (num_eq (by omega)), c0 := by omega, sum := by omega }⟩
  · have h1 := isF q3 hl.2.1.2.1
    have h2 := isF (q4 (by omega)) hl.2.1.1
    refine ⟨(P - 1) / 8, (P - 1) % 8, _, h.to hv.ok (F84.good hv) hv.F hl e50c fun hp1 hs ↦
      { f.toLp with g24 := f.g24, fac := fac_of hv h.hp f.toLp (env := c50.envAt k g st.data) rfl (Env.base_eq rfl) rfl rfl rfl rfl rfl, has := hz hs, g44 := hP ▸ eM, g40 := eZ, g43 := eT, g42 := ?_, q0 := by omega, c8 := Nat.mod_lt _ (by decide), sum := by omega }⟩
    refine (nv_and (w := .W64) e27 (by decide) (by decide)).trans (num_eq ?_)
    rw [show (2 ^ 64 - 8 : Nat) = 2 ^ 3 * (2 ^ 61 - 1) from rfl, mask_eq (by omega)]
    rfl

/-- **Zeros that are written** after `z` of them. -/
theorem zput (hv : Ok' x v) (hlt : i < v.n) (hroom : v.s + 2 ^ v.n ≤ w.2) {A : Cut2} {S : SState} {st' : MachineState} (hp : Hp x (blk w) st'.data) (hm : Match (A.envAt k g st.data) S st'.data) {m : Nat}
    (hb : (A.regions g)[4]? = some (g 40, 24 * m)) (g40 : g 40 = w.1 + BitVec.ofNat 64 (24 * (v.s + 2 ^ i + z))) (hz : z + m ≤ 2 ^ i) (h : HasE (v.s + 2 ^ i + z) (v.D i 0) w.1 st.data.dmem)
    (hs : Same x (blk w) st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) [(4, 0, 24 * m)])) (hf : ∀ l < 3 * m, ∀ t < 8, findWrite 4 (8 * l + t) S.mem = some (.lit 0, t)) :
    HasE (v.s + 2 ^ i + (z + m)) (v.D i 0) w.1 st'.data.dmem := by
  obtain ⟨n1, n2, n3⟩ := nums hv hlt
  refine h.put hs (by omega) (fun p ↦ v.s + 2 ^ i + z ≤ p ∧ p < v.s + 2 ^ i + z + m) (fun p hp' u hu hW ↦ win_el hp hb g40 (by omega) hp' hu hW) fun p hp' ↦ ?_
  by_cases h1 : p < v.s + 2 ^ i + z
  · exact .inr ⟨by omega, h1, rfl⟩
  · refine .inl ⟨by omega, fun u hu ↦ ?_⟩
    have := wr_el hm hb (m := 3 * m) (by omega) (f := fun _ ↦ .lit 0) hf (u := 24 * (p - (v.s + 2 ^ i + z)) + u) (by omega)
    rw [g40, shift_add, show 24 * (v.s + 2 ^ i + z) + (24 * (p - (v.s + 2 ^ i + z)) + u) = 24 * p + u by omega, show (24 * (p - (v.s + 2 ^ i + z)) + u) % 8 = u % 8 by omega] at this
    rw [this, D_new (by omega), ChunkWalk.limb_zero]; rfl

/-- **Eight zeros.** -/
theorem s84 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c84 (blk w) (F84 v w i z q c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (1 < q ∧ AtV x k w c84 (F84 v w i (z + 8) (q - 1) c) st') ∨ AtV x k w c116 (F116 v w i) st' ∨ AtV x k w c107 (F107 v w i (z + 8) c) st') st := by
  have f := h.p
  obtain ⟨n1, n2, n3⟩ := nums hv f.lt
  have hsum := f.sum; have hq0 := f.q0; have hc8 := f.c8
  have e42 : (ad (.lit (2 ^ 64 - 8)) (.var 42)).eval (c84.envAt k g st.data) = BitVec.ofNat 64 (8 * (q - 1)) := (nv_add (nv_lit _) (gv f.g42)).trans (num_wrap (by omega))
  have q1 := nv_not (nv_eq e42 (nv_lit 0) (by omega) (by decide))
  have q2 := nv_zero (E := c84.envAt k g st.data) (gv f.g43) (by omega)
  have e40 : (ad (.lit 192) (.var 40)).eval (c84.envAt k g st.data) = w.1 + BitVec.ofNat 64 (24 * (v.s + 2 ^ i + (z + 8))) := (gq' (n := 192) f.g40).trans (by congr 2; omega)
  have hz := fun {S : SState} {st' : MachineState} (hp1 : Hp x (blk w) st'.data) (hm : Match (c84.envAt k g st.data) S st'.data) hs hf ↦
    zput hv f.lt f.room hp1 hm (m := 8) rfl f.g40 (by omega) f.has hs hf
  refine h.at2.walk hp w84 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ (.inl ?_), fun st' hl ↦ .done _ (.inr (.inl ?_)), fun st' hl ↦ .done _ (.inr (.inr ?_)), trivial⟩
  · have h1 := isT q1 hl.2.1.1
    exact ⟨by omega, _, h.to hv.ok (F84.good hv) hv.F hl e84a fun hp1 hs ↦
      { f.toLp with g24 := f.g24, fac := f.fac, has := hz hp1 hl.1 hs (f84 _ (by simp)), g44 := f.g44, g40 := e40, g42 := e42, g43 := f.g43, q0 := by omega, c8 := f.c8, sum := by omega }⟩
  · have h1 := isF q1 hl.2.1.2.1
    have h2 := isT q2 hl.2.1.1
    have e : z + 8 = 2 ^ i - 1 := by omega
    exact ⟨_, h.to hv.ok (F116.good hv) hv.F hl e84b fun hp1 hs ↦
      { f.toLp with g24 := f.g24, fac := f.fac, has := e ▸ hz hp1 hl.1 hs (f84 _ (by simp)), g40 := e ▸ e40
                    g41 := (nv_sub (nv_add (gv (E := c84.envAt k g st.data) f.g44) (gv f.g24)) (nv_lit 1) (by omega)).trans (num_eq (by omega)) }⟩
  · have h1 := isF q1 hl.2.1.2.1
    have h2 := isF q2 hl.2.1.1
    exact ⟨_, h.to hv.ok (F107.good hv) hv.F hl e84c fun hp1 hs ↦
      { f.toLp with g24 := f.g24, fac := f.fac, has := hz hp1 hl.1 hs (f84 _ (by simp)), g44 := f.g44, g40 := e40, g43 := f.g43, c0 := by omega, sum := by omega }⟩

/-- **One zero.** -/
theorem s107 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c107 (blk w) (F107 v w i z c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (1 < c ∧ AtV x k w c107 (F107 v w i (z + 1) (c - 1)) st') ∨ AtV x k w c116 (F116 v w i) st') st := by
  have f := h.p
  obtain ⟨n1, n2, n3⟩ := nums hv f.lt
  have hsum := f.sum; have hc0 := f.c0
  have e43 : (Sym.bin .sub .W64 (.var 43) (.lit 1)).eval (c107.envAt k g st.data) = BitVec.ofNat 64 (c - 1) := nv_sub (gv f.g43) (nv_lit 1) hc0
  have q1 := nv_not (nv_eq e43 (nv_lit 0) (by omega) (by decide))
  have e40 : (ad (.lit 24) (.var 40)).eval (c107.envAt k g st.data) = w.1 + BitVec.ofNat 64 (24 * (v.s + 2 ^ i + (z + 1))) := (gq' (n := 24) f.g40).trans (by congr 2; omega)
  have hz := fun {S : SState} {st' : MachineState} (hp1 : Hp x (blk w) st'.data) (hm : Match (c107.envAt k g st.data) S st'.data) hs hf ↦
    zput hv f.lt f.room hp1 hm (m := 1) rfl f.g40 (by omega) f.has hs hf
  refine h.at2.walk hp w107 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ (.inl ?_), fun st' hl ↦ .done _ (.inr ?_), trivial⟩
  · have h1 := isT q1 hl.2.1.1
    exact ⟨by omega, _, h.to hv.ok (F107.good hv) hv.F hl e107a fun hp1 hs ↦
      { f.toLp with g24 := f.g24, fac := f.fac, has := hz hp1 hl.1 hs (f107 _ (by simp)), g44 := f.g44, g40 := e40, g43 := e43, c0 := by omega, sum := by omega }⟩
  · have h1 := isF q1 hl.2.1.1
    have e : z + 1 = 2 ^ i - 1 := by omega
    exact ⟨_, h.to hv.ok (F116.good hv) hv.F hl e107b fun hp1 hs ↦
      { f.toLp with g24 := f.g24, fac := f.fac, has := e ▸ hz hp1 hl.1 hs (f107 _ (by simp)), g40 := e ▸ e40
                    g41 := (nv_sub (nv_add (gv (E := c107.envAt k g st.data) f.g44) (gv f.g24)) (nv_lit 1) (by omega)).trans (num_eq (by omega)) }⟩

/-- **The last zero.** -/
theorem s116 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c116 (blk w) (F116 v w i) g st) : Eventually (step1 Host.exe) (fun st' ↦ AtV x k w c120 (F120 v w i) st') st := by
  have f := h.p
  obtain ⟨n1, n2, n3⟩ := nums hv f.lt
  have e : 2 ^ i - 1 + 1 = 2 ^ i := by omega
  refine h.at2.walk hp w116 ⟨trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ⟨_, h.to hv.ok (F120.good hv) hv.F hl e116 fun hp1 hs ↦ ?_⟩, trivial⟩
  exact { f.toLp with g24 := f.g24, fac := f.fac, has := e ▸ zput hv f.lt f.room hp1 hl.1 (m := 1) rfl f.g40 (by omega) f.has hs (f107 _ (by simp))
                      g41 := (nv_add (gv (E := c116.envAt k g st.data) f.g41) (nv_lit 1)).trans (num_eq (by omega)) }

theorem r107 (hp : Placed code k) (hv : Ok' x v) : ∀ c, ∀ {z : Nat} {st : MachineState}, AtV x k w c107 (F107 v w i z c) st → Eventually (step1 Host.exe) (fun st' ↦ AtV x k w c116 (F116 v w i) st') st
  | 0, _, _, ⟨_, h⟩ => absurd h.p.c0 (Nat.lt_irrefl _)
  | c + 1, _, _, ⟨_, h⟩ => (s107 hp hv h).bind fun _ h1 ↦ h1.elim (fun h1 ↦ r107 hp hv c h1.2) fun h1 ↦ .done _ h1

theorem r84 (hp : Placed code k) (hv : Ok' x v) : ∀ q, ∀ {z : Nat} {st : MachineState}, AtV x k w c84 (F84 v w i z q c) st → Eventually (step1 Host.exe) (fun st' ↦ AtV x k w c116 (F116 v w i) st') st
  | 0, _, _, ⟨_, h⟩ => absurd h.p.q0 (Nat.lt_irrefl _)
  | q + 1, _, _, ⟨_, h⟩ => (s84 hp hv h).bind fun _ h1 ↦ by
    rcases h1 with h1 | h1 | h1
    · exact r84 hp hv q h1.2
    · exact .done _ h1
    · exact r107 hp hv c h1

/-- **The list has twice the table**, the new half zeros. -/
theorem zeros (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c50 (blk w) (F50 v w i) g st) : Eventually (step1 Host.exe) (fun st' ↦ AtV x k w c120 (F120 v w i) st') st :=
  (s50 hp hv h).bind fun _ h1 ↦ by
    have last := fun {st : MachineState} (h : AtV x k w c116 (F116 v w i) st) ↦ s116 hp hv h.choose_spec
    rcases h1 with h1 | ⟨c, h1⟩ | ⟨q, c, h1⟩
    · exact last h1
    · exact (r107 hp hv c h1).bind fun _ h ↦ last h
    · exact (r84 hp hv q h1).bind fun _ h ↦ last h

end

end

end ProverX64V3Clmul.Whir.ExtendTable
