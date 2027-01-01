module

public import ProverX64V3Clmul.Whir.Open.Positions.Facts
public import ProverX64V3Clmul.Whir.Open.Positions.Edges
public import ProverX64V3Clmul.Ntt.Transpose.Contract
import ProverAsm.Heavy

/-!
# `CutTree::group_positions`: the steps

- `s12`, `s17`: the first group. `s61`: the list's block, for the first group's leaves. `s89`: it was refused, or the first leaf is written.
- `s110`: a leaf is done; the next one is known, or all are done. `s114`: the next leaf is written, after the list grew if it was full. `r110`: the loop.
- `s152`: the result is written, and the groups' block is given back.
-/

namespace ProverX64V3Clmul.Whir.Open.Positions

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Commit.CutTreeGroupPositions (code)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.Ntt.Transpose (pcsReserveSym)

set_option Elab.async false

public section

section
variable [Host] {x : Fx} {v : Cx} {k : Nat} {w : Vc} {g : Nat → BitVec 64} {st : MachineState}

/-- At a cut with the list. -/
abbrev AtV (x : Fx) (k : Nat) (v : Cx) (w : Vc) (c : Cut2) (F : (Nat → BitVec 64) → MachineData → Prop) (st : MachineState) : Prop := ∃ g, HAt x k c (w.new v) F g st

omit [Host] in
theorem few_ [Kraken.Labels] (hv : Ok' x v) : v.gs.length < 2 ^ 51 ∧ 2 ^ v.c < 2 ^ 51 ∧ 0 < 2 ^ v.c := by
  have h := hv.few
  have h0 := Nat.two_pow_pos v.c
  unfold Cx.N at h
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ h0) h, Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hv.n0) h, h0⟩

omit [Host] in
/-- The groups after a step that writes no block. -/
theorem keep0 [Kraken.Labels] {env : Env} {new : List (BitVec 64 × Nat)} {m m' : MachineData} (hv : Ok' x v) (hm : v.gb ∈ new) (hs : Same x new m.dmem m'.dmem (InLim env []))
    (h : Has v.gs.length v.G v.gp m) : Has v.gs.length v.G v.gp m' := h.keep hs hm hv.cap fun _ _ ↦ noW

/-- The address of a group, as a number. -/
theorem gp_lt {new : List (BitVec 64 × Nat)} {d : MachineData} (hp : Hp x new d) (hm : v.gb ∈ new) : v.gp.toNat + 8 * v.gcap < 2 ^ 64 := (hp.size hm).2.2.2

/-! ## The first group -/

theorem s17 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c17 [v.gb] (F17 v) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', HAt x k c61 [v.gb] (F61 v) g' st') st := by
  have f := h.p
  have hn := hv.n0
  have hb : v.gb ∈ [v.gb] := List.mem_singleton_self _
  have he := hv.end_ 0 hn
  have h0 := (few_ hv).2.2
  have e1 : (v.G 0 + 1) * 2 ^ v.c = v.G 0 * 2 ^ v.c + 2 ^ v.c := by rw [Nat.add_mul, Nat.one_mul]
  have m0 := readN (A := c17) (k := k) (g := g) (r := 3) rfl (f.g21.trans (at8_zero _)) f.hasG hn
  have l0 : lo.eval (c17.envAt k g st.data) = BitVec.ofNat 64 (v.G 0 * 2 ^ v.c) := nv_shlv m0 (gv f.g19) hv.c
  have l1 : up.eval (c17.envAt k g st.data) = BitVec.ofNat 64 ((v.G 0 + 1) * 2 ^ v.c) := nv_shlv (nv_add m0 (nv_lit 1)) (gv f.g19) hv.c
  have q := nv_not (nv_lt l0 l1 (by omega) (by omega))
  refine h.at2.walk hp w17 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ .done _ ?_, trivial⟩
  · have := isT q hl.2.1.2.1; omega
  · have := isT q hl.2.1.2.1; omega
  · exact ⟨_, h.to hv.ok (F61.good hv) hv.F hl e17 fun hp hs ↦
      { g5 := f.g5, g18 := f.g18, g34 := f.g34, g20 := f.g20, g21 := f.g21, hasG := keep0 hv hb hs f.hasG, g19 := f.g19, g22 := f.g22, g26 := l0, g27 := l1,
        g28 := gp f.g21 (nv_lit 8) }⟩

theorem s12 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c12 [v.gb] (F12 v) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', HAt x k c61 [v.gb] (F61 v) g' st') st := by
  have f := h.p
  have hn := hv.n0
  have hfw := few_ hv
  have hb : v.gb ∈ [v.gb] := List.mem_singleton_self _
  have g22 : (Sym.var 22).eval (c12.envAt k g st.data) = BitVec.ofNat 64 v.gs.length := gv f.g22
  have q := nv_eq ((nv_and2 g22 g22).trans (num_eq (Nat.and_self _))) (nv_lit 0) (by omega) (by decide)
  have g19 : (Sym.bin .and .W32 (.var 4) (.lit 63)).eval (c12.envAt k g st.data) = BitVec.ofNat 64 v.c := by
    refine (nv_and (w := .W32) (m := 63) (gv f.g4) (by decide) (by decide)).trans (num_eq ?_)
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hv.c]
  refine h.at2.walk hp w12 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · have := isT q hl.2.1.1; omega
  · exact s17 hp hv (h.to hv.ok (F17.good hv) hv.F hl e12 fun hp hs ↦
      { g5 := f.g5, g18 := f.g18, g34 := f.g34, g20 := f.g20, g21 := f.g21, hasG := keep0 hv hb hs f.hasG, g19 := g19, g22 := f.g22 })

/-! ## The list's block -/

/-- `seta`'s condition. -/
def over (a : Sym) (n : Nat) : SBool := .and (.not (.cmp .ult .W64 a (.lit n))) (.not (.cmp .eq .W64 a (.lit n)))

omit [Host] in
theorem over_f [Kraken.Labels] {E : Env} {a : Sym} {m n : Nat} (ha : a.eval E = BitVec.ofNat 64 m) (hm : m ≤ n) (hn : n < 2 ^ 64) : (over a n).eval E = false := by
  have h1 := nv_not (nv_lt ha (nv_lit n) (by omega) hn)
  have h2 := nv_not (nv_eq ha (nv_lit n) (by omega) hn)
  show ((SBool.not _).eval E && (SBool.not _).eval E) = false
  rw [h1, h2, ← Bool.decide_and, decide_eq_false_iff_not]
  omega

theorem s61 (hp : Placed code k) (hv : Ok' x v) {S0 : Nat} (hlib : MallocSpec x.rt S0) (hS : S0 + 128 ≤ x.S) (h : HAt x k c61 [v.gb] (F61 v) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ new' g', HAt x k c89 new' (F89 v new') g' st2) ∧ CallAnswered "malloc" st st2 (reg st2.data .rax)) st := by
  have f := h.p
  have hfw := few_ hv
  have he := hv.end_ 0 hv.n0
  have hb : v.gb ∈ [v.gb] := List.mem_singleton_self _
  have e1 : (v.G 0 + 1) * 2 ^ v.c = v.G 0 * 2 ^ v.c + 2 ^ v.c := by rw [Nat.add_mul, Nat.one_mul]
  have n1 : (Sym.bin .add .W64 (.var 26) (.lit 1)).eval (c61.envAt k g st.data) = BitVec.ofNat 64 (v.G 0 * 2 ^ v.c + 1) := nv_add (gv f.g26) (nv_lit 1)
  have n27 : (Sym.var 27).eval (c61.envAt k g st.data) = BitVec.ofNat 64 ((v.G 0 + 1) * 2 ^ v.c) := gv f.g27
  have d1 : dS.eval (c61.envAt k g st.data) = BitVec.ofNat 64 (2 ^ v.c - 1) := by
    refine (nv_ite (nv_lt n27 n1 (by omega) (by omega)) (nv_lit 0) (nv_sub n27 n1 (by omega))).trans (num_eq ?_)
    rw [ite_eq_right (by omega)]; omega
  have m1 : mS.eval (c61.envAt k g st.data) = BitVec.ofNat 64 (cap0 v) := by
    refine (nv_ite (nv_not (nv_lt d1 (nv_lit 4) (by omega) (by decide))) d1 (nv_lit 3)).trans (num_eq ?_)
    unfold cap0
    split <;> omega
  have hc0 : 3 ≤ cap0 v ∧ cap0 v < 2 ^ 51 := by unfold cap0; omega
  have z1 : zS.eval (c61.envAt k g st.data) = BitVec.ofNat 64 (8 * (cap0 v + 1)) := (nv_add (nv_mul m1 8) (nv_lit 8)).trans (num_eq (by omega))
  have qz := nv_eq ((nv_and2 z1 z1).trans (num_eq (Nat.and_self _))) (nv_lit 0) (by omega) (by decide)
  have qo := nv_over (.lit 9223372036854775800) dS (over_f z1 (n := 9223372036854775800) (by omega) (by decide)) (over_f d1 (n := 2305843009213693950) (by omega) (by decide))
  refine At2.walkReach hp h.at2 w61 ⟨trivial, rfl, trivial, trivial⟩ ⟨fun st1 hl _ ↦ ?_, fun st1 hl hr ↦ ?_, fun st1 hl _ ↦ ?_, trivial⟩
  · have := isT qz hl.2.1.1; omega
  · have hrdi : (reg st1.data .rdi).toNat = 8 * (cap0 v + 1) := by
      rw [show reg st1.data .rdi = _ from hl.1.regs .rdi _ r61b, z1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine (h.mallocN hv.ok hl.1 hl.2.2 hlib (by rw [hv.F]; exact hS) r61a r61c hrdi (by omega) rfl (σ := [(33, mS), (35, zS)]) (res := [(.rax, 24)]) (lim := [])
      (P' := fun new' ↦ F89 v new') (hv.F.symm ▸ e61) fun d2 new' hg hp2 hs ↦ ?_).mono fun st2 ⟨⟨new', h2⟩, h3⟩ ↦ ⟨⟨new', _, h2⟩, h3.pre hr⟩
    have hF : F89 v new' (gC [(33, mS), (35, zS)] [(.rax, 24)] [] (c61.envAt k g st.data) d2) d2 :=
      { g5 := f.g5, g18 := f.g18, g34 := f.g34, g20 := f.g20, g21 := f.g21, hasG := keep0 hv hb hs f.hasG, g19 := f.g19, g22 := f.g22, g26 := f.g26, g27 := f.g27, g28 := f.g28, g33 := m1
        got := Or.imp id (fun ⟨a, al, b, c⟩ ↦ ⟨a, al 3 (by decide) (by omega), b, c _ hb⟩) hg }
    exact ⟨(F89.good (k := k) hv _ _ _ hF hp2).1, fun _ h ↦ absurd h List.not_mem_nil, hF⟩
  · exact absurd (qo.symm.trans hl.2.1.1) (by decide)

/-- The first leaf is written. -/
theorem s93 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c93 (w.new v) (F93 v w) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtV x k v { w with len := 1 } c110 (F110 v { w with len := 1 }) st') st := by
  have f := h.p
  have hfw := few_ hv
  have he := hv.end_ 0 hv.n0
  have hc := f.cap
  have hc0 : 3 ≤ cap0 v ∧ cap0 v < 2 ^ 51 := by unfold cap0; omega
  have hU : v.U 0 = v.G 0 * 2 ^ v.c := by unfold Cx.U; rw [Nat.zero_div, Nat.zero_mod]; rfl
  have e1 : (v.G 0 + 1) * 2 ^ v.c = v.G 0 * 2 ^ v.c + 2 ^ v.c := by rw [Nat.add_mul, Nat.one_mul]
  have hnew : Vc.new v { w with len := 1 } = w.new v := rfl
  refine h.at2.walk hp w93 ⟨trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ⟨_, h.to hv.ok (F110.good hv { w with len := 1 }) hv.F hl e93 fun hp1 hs ↦ ?_⟩, trivial⟩
  have hg : v.gb ∈ w.new v := gb_mem v w
  have hvb := vb_mem v w
  have hpt : Part (w.vp, 8 * w.cap) (g 24) 8 := ⟨0, f.g24.trans (BitVec.add_zero _).symm, by show 0 + 8 ≤ 8 * w.cap; omega, by decide⟩
  exact { g5 := f.g5, g18 := f.g18, g34 := f.g34, g20 := f.g20, g21 := f.g21, hasG := f.hasG.keep hs hg hv.cap (offW h.hp hg hvb f.ne (r := 3) rfl hpt (Nat.le_refl _)), g19 := f.g19
          g23 := (nv_add (gv f.g33) (nv_lit 1)).trans (num_eq hc.symm), g24 := f.g24, g25 := rfl, g29 := gp8 f.g21 (gv f.g22), al8 := f.al8, ne := f.ne, le := by show 1 ≤ w.cap; omega
          hasU := Has.push (n := 0) (fun j hj ↦ absurd hj (Nat.not_lt_zero _)) h.hp hvb (by omega) hl.1 (r := 3) rfl (f.g24.trans (at8_zero _)) hs f93
            ((gv f.g26).trans (num_eq hU.symm)) (by omega)
          l0 := Nat.one_pos, lN := Nat.mul_pos hv.n0 hfw.2.2, g26 := (nv_add (gv f.g26) (nv_lit 1)).trans (num_eq (by show _ = v.U 0 + 1; omega))
          g27 := f.g27.trans (num_eq (by show _ = (v.G (0 / 2 ^ v.c) + 1) * 2 ^ v.c; rw [Nat.zero_div]))
          g28 := f.g28.trans (by show _ = at8 v.gp (0 / 2 ^ v.c + 1); rw [Nat.zero_div]) }

theorem s89 (hp : Placed code k) (hv : Ok' x v) {new : List (BitVec 64 × Nat)} (h : HAt x k c89 new (F89 v new) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (reg st.data .rax = 0 ∧ VecExit st' ∧ Reaches st st') ∨ ∃ w : Vc, w.len = 1 ∧ AtV x k v w c110 (F110 v w) st') st := by
  have f := h.p
  have g24 : reg st.data .rax = g 24 := h.at2.m.regs .rax (.var 24) rfl
  have q : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 24) (.var 24)) (.lit 0)).eval (c89.envAt k g st.data) = decide (g 24 = 0) := by
    rw [ChunkWalk.ev_eq, decide_eq_decide]
    show BinOp.apply .and .W64 (g 24) (g 24) = 0#64 ↔ _
    rw [ChunkWalk.and64, BitVec.and_self]
    exact Iff.rfl
  refine At2.walkReach hp h.at2 w89 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl hr ↦ ?_, fun st' hl _ ↦ ?_, trivial⟩
  · have h79 := h.to hv.ok (Base.good79 hv _) hv.F hl e89a fun hp1 hs ↦
      { g5 := f.g5, g18 := f.g18, g34 := f.g34, g20 := f.g20, g21 := f.g21, hasG := f.hasG.keep hs f.mem hv.cap fun _ _ ↦ noW }
    refine At2.walkReach hp h79.at2 w79 ⟨rfl, trivial⟩ ⟨fun st2 hl2 hr2 ↦ .done _ (.inl ⟨g24.trans (isT q hl.2.1.1), ⟨hl2.2.2.1, ?_⟩, hr.trans hr2⟩), trivial⟩
    rw [show reg st2.data .rdi = _ from hl2.1.regs .rdi _ r79]
    show BitVec.ofNat 64 8 ≠ 0
    decide
  · have e : ¬ g 24 = 0 := isF q hl.2.1.1
    obtain ⟨-, hal, hnew, hne⟩ := f.got.resolve_left fun h ↦ e h.1
    obtain rfl : new = Vc.new v ⟨g 24, cap0 v + 1, 0⟩ := hnew
    exact (s93 hp hv (w := ⟨g 24, cap0 v + 1, 0⟩) (h.to hv.ok (F93.good hv _) hv.F hl e89 fun hp1 hs ↦
      { g5 := f.g5, g18 := f.g18, g34 := f.g34, g20 := f.g20, g21 := f.g21, hasG := keep0 hv (gb_mem v _) hs f.hasG, g19 := f.g19, g22 := f.g22, g26 := f.g26, g27 := f.g27, g28 := f.g28,
        g33 := f.g33, g24 := rfl, al8 := hal, cap := rfl, ne := hne })).mono fun _ h ↦ .inr ⟨_, rfl, h⟩

end

end

end ProverX64V3Clmul.Whir.Open.Positions
