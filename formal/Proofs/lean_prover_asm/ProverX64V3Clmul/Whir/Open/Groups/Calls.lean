module

public import ProverX64V3Clmul.Whir.Open.Groups.Run
import all ProverX64V3Clmul.Whir.Open.Groups.Checks
import ProverAsm.Heavy

/-!
# `CutTree::groups`: the entry, the calls and the end

`s0`: the entry to `malloc`. `s17`: a refused block, or the copy. `s79`: the library's sort for 21 numbers or more, else the inlined one. `s110`: the return.
-/

namespace ProverX64V3Clmul.Whir.Open.Groups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverAsm.Commit.X64.Rows (setAt Kept)
open ProverX64V3Clmul.Commit.CutTreeGroups (code)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir

set_option Elab.async false

public section

/-! ## The checks -/

theorem c0a : callC 64 [(20, .bin .mul .W64 (.var 2) (.lit 8))] [(.rax, 19)] c0 c17 w0.S1 [] [] = true := by decide +kernel

/-- The copy's start. -/
def σ17 (lim : Sym) : List (Nat × Sym) := [(21, .lit 0), (23, .bin .and .W32 (.var 4) (.lit 63)), (24, lim), (25, .var 3), (26, .var 19)]

theorem c17a : edgeC 64 ([(20, .bin .and .W64 (.var 20) (.lit 18446744073709551488)), (22, .lit 1152921504606846960)] ++ σ17 (.bin .and .W64 (.var 2) (.lit 1152921504606846960))) c17 c43 w17.S1 = true := by
  decide +kernel
theorem c17b : edgeC 64 (σ17 (.bin .and .W64 (.lit 1152921504606846972) (.var 2))) c17 c70 w17.S2 = true := by decide +kernel
theorem c17c : edgeC 64 (σ17 (.lit 0)) c17 c101 w17.S3 = true := by decide +kernel
theorem c79s : callC 64 [] [] c79 c261 w79.S0 [] [(2, 0, 16)] = true := by decide +kernel
theorem r0a : w0.S1.reg .rdi = some (.bin .mul .W64 (.var 2) (.lit 8)) := by decide +kernel
theorem r0b : w0.S1.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem r17 : w17.S0.reg .rdi = some (.lit 8) := by decide +kernel
theorem r17b : c17.S.reg .rsp = some (.ptr 0 (8 : Nat)) := by decide +kernel
theorem r79a : w79.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem r79b : w79.S0.reg .rdi = some (.var 19) := by decide +kernel
theorem r79c : w79.S0.reg .rsi = some (.var 2) := by decide +kernel
theorem c110a : exitOk 64 c110.toCut w110.S0 (.var 16) [(0, 0, 64), (2, 0, 24)] = true := by decide +kernel

section
variable [Host] {x : Fx} {v : Cx} {k : Nat} {g : Nat → BitVec 64} {st st' : MachineState} {S0 : Nat}

/-- **From the entry to `malloc`'s return**, its answer with its call. -/
theorem s0 (hp : Placed code k) (hx : Ok x) (hF : x.F = 64) (hn0 : 0 < v.n) (hn : 8 * v.n < 2 ^ 64) (hlib : MallocSpec x.rt S0) (hS : S0 + 64 ≤ x.S)
    (hgot : In x.Rd (gotAddr "malloc") 8) (hg2 : g 2 = BitVec.ofNat 64 v.n) (hg3 : g 3 = v.q) (hg4 : g 4 = BitVec.ofNat 64 v.c) (hg5 : g 5 = v.r) (hg18 : g 18 = gotAddr "malloc")
    (h : HAt x k c0 [] (fun _ _ ↦ True) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ new' g', HAt x k c17 new' (fun g _ ↦ F17 v new' g) g' st2) ∧ CallAnswered "malloc" st st2 (reg st2.data .rax)) st := by
  have g2 : (Sym.var 2).eval (c0.envAt k g st.data) = BitVec.ofNat 64 v.n := gv hg2
  have q0 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 2) (.var 2)) (.lit 0)).eval (c0.envAt k g st.data) = decide (v.n = 0) :=
    nv_eq ((nv_and2 g2 g2).trans (num_eq (Nat.and_self _))) (nv_lit 0) (by omega) (by decide)
  refine At2.walkReach hp h.at2 w0 ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl _ ↦ ?_, fun st1 hl hr ↦ ?_, trivial⟩
  · have := isT q0 hl.2.1.1
    omega
  · have h8 : (Sym.bin .mul .W64 (.var 2) (.lit 8)).eval (c0.envAt k g st.data) = BitVec.ofNat 64 (8 * v.n) := (nv_mul g2 8).trans (num_eq (Nat.mul_comm _ _))
    have hrdi : (reg st1.data .rdi).toNat = 8 * v.n := by
      rw [show reg st1.data .rdi = _ from hl.1.regs .rdi _ r0a, h8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine (h.mallocN hx hl.1 hl.2.2 hlib (by rw [hF]; exact hS) r0b r17b hrdi (by omega) rfl (σ := [(20, .bin .mul .W64 (.var 2) (.lit 8))]) (res := [(.rax, 19)]) (lim := [])
      (P' := fun new' g _ ↦ F17 v new' g) (hF.symm ▸ c0a) fun d2 new' hg hp2 _ ↦ ?_).mono fun st2 ⟨⟨new', h2⟩, h3⟩ ↦ ⟨⟨new', _, h2⟩, h3.pre hr⟩
    have h19 : gC [(20, .bin .mul .W64 (.var 2) (.lit 8))] [(.rax, 19)] [] (c0.envAt k g st.data) d2 19 = reg d2 .rax := rfl
    refine ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hF.symm (by decide) hx hp2 ⟨?_, trivial⟩ trivial trivial .nil trivial, fun _ h ↦ absurd h List.not_mem_nil,
      ⟨⟨hg2, hg3, hg5, hg18, rfl⟩, hg4, h8, ?_⟩⟩
    · show In x.Rd (g 18) 8
      rw [hg18]; exact hgot
    · rw [h19]
      exact Or.imp id (fun ⟨a, al, b, _⟩ ↦ ⟨a, al 3 (by decide) (by omega), b⟩) hg

/-- **`malloc`'s answer**: it was refused, and the code comes to the failure's entry; or the copy starts. -/
theorem s17 (hp : Placed code k) (hn0 : 0 < v.n) (hn : 8 * v.n < 2 ^ 64) (hc : v.c < 64) {new : List (BitVec 64 × Nat)}
    (hv : ∀ p, p ≠ 0 → Ok' x { v with p := p }) (h : HAt x k c17 new (fun g _ ↦ F17 v new g) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (reg st.data .rax = 0 ∧ VecExit st' ∧ Reaches st st') ∨ ∃ p, (p ≠ 0 ∧ p.toNat % 8 = 0) ∧ v.n < 2 ^ 60 ∧ Copied x k { v with p := p } st') st := by
  have f := h.p
  have g19 : reg st.data .rax = g 19 := h.at2.m.regs .rax (.var 19) rfl
  have q19 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 19) (.var 19)) (.lit 0)).eval (c17.envAt k g st.data) = decide (g 19 = 0) := by
    rw [ChunkWalk.ev_eq, decide_eq_decide]
    show BinOp.apply .and .W64 (g 19) (g 19) = 0#64 ↔ _
    rw [ChunkWalk.and64, BitVec.and_self]
    exact Iff.rfl
  have g2 : (Sym.var 2).eval (c17.envAt k g st.data) = BitVec.ofNat 64 v.n := gv f.base.g2
  have q16 := nv_not (nv_lt g2 (nv_lit 16) (by omega) (by decide))
  have q4 := nv_not (nv_lt g2 (nv_lit 4) (by omega) (by decide))
  have g23 : (Sym.bin .and .W32 (.var 4) (.lit 63)).eval (c17.envAt k g st.data) = BitVec.ofNat 64 v.c := by
    refine (nv_and (w := .W32) (m := 63) (gv f.g4) (by decide) (by decide)).trans (num_eq ?_)
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hc]
  refine At2.walkReach hp h.at2 w17 ⟨rfl, trivial, trivial, trivial, trivial⟩ ⟨fun st' hl hr ↦ .done _ ?_, fun st' hl _ ↦ ?_, fun st' hl _ ↦ ?_, fun st' hl _ ↦ ?_, trivial⟩
  · have e := isT q19 hl.2.1.1
    refine .inl ⟨g19.trans e, ⟨hl.2.2.1, ?_, (f.got.resolve_right fun h ↦ h.1 e).2.2⟩, hr⟩
    rw [show reg st'.data .rdi = _ from hl.1.regs .rdi _ r17]
    show BitVec.ofNat 64 8 ≠ 0
    decide
  all_goals
    first | have e : ¬ g 19 = 0 := isF q19 hl.2.1.2.2.1 | have e : ¬ g 19 = 0 := isF q19 hl.2.1.2.1
    have hnew : new = Cx.new { v with p := g 19 } := (f.got.resolve_left fun h ↦ e h.1).2.2
    have hal := (f.got.resolve_left fun h ↦ e h.1).2.1
    have hw := hv _ e
    subst hnew
    have hn : v.n < 2 ^ 60 := by have := (pn h.hp).2.1; simp only at this; omega
  · have e1 := isT q16 hl.2.1.1
    refine (r43 hp hw hn _ 0 st' (Nat.le_refl _) ⟨_, h.to hw.ok (F43.good hw 0) hw.F hl c17a fun hp hs ↦
      { f.base with
        i16 := rfl, lt := by show 0 < 16 * (v.n / 16); omega, g21 := rfl, g22 := rfl, g23 := g23, g25 := f.base.g3.trans (at8_zero _), g26 := at8_zero _, has := fun j hj ↦ absurd hj (Nat.not_lt_zero _)
        g20 := (nv_and2 (gv f.g20) (nv_lit _)).trans (num_eq ((mask_eq (k := 7) (j := 57) (by omega)).trans (by show 128 * (8 * v.n / 128) = 128 * (v.n / 16); omega)))
        g24 := (nv_and2 g2 (nv_lit _)).trans (num_eq (mask_eq (k := 4) (j := 56) hn)) }⟩).mono fun _ h ↦ .inr ⟨_, ⟨e, hal⟩, hn, h⟩
  · have e1 := isF q16 hl.2.1.1
    have e4 := isT q4 hl.2.1.2.1
    refine (r70 hp hw hn _ 0 st' (Nat.le_refl _) ⟨_, h.to hw.ok (F70.good hw 0) hw.F hl c17b fun hp hs ↦
      { f.base with
        i4 := rfl, lt := by show 0 < 4 * (v.n / 4); omega, g21 := rfl, g23 := g23, g25 := f.base.g3.trans (at8_zero _), g26 := at8_zero _, has := fun j hj ↦ absurd hj (Nat.not_lt_zero _)
        g24 := (nv_and2 (nv_lit _) g2).trans (num_eq (by rw [Nat.and_comm]; exact mask_eq (k := 2) (j := 58) hn)) }⟩).mono fun _ h ↦ .inr ⟨_, ⟨e, hal⟩, hn, h⟩
  · refine (r101 hp hw hn _ 0 st' rfl ⟨_, h.to hw.ok (F101.good hw 0) hw.F hl c17c fun hp hs ↦
      { f.base with
        lt := hn0, g21 := rfl, g23 := g23, g25 := f.base.g3.trans (at8_zero _), g26 := at8_zero _, has := fun j hj ↦ absurd hj (Nat.not_lt_zero _) }⟩).mono fun _ h ↦ .inr ⟨_, ⟨e, hal⟩, hn, h⟩

/-! ## The sort -/

/-- `dedup`'s scan after the library's sort. -/
theorem s261 (hp : Placed code k) (hv : Ok' x v) {F : Nat → Nat} (h : HAt x k c261 v.new (F261 v F) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtC x k v c139 (F139 v 1 F) st') st := by
  have f := h.p
  have hn := f.n2
  exact h.at2.walk hp w261 ⟨trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ⟨_, h.to hv.ok (F139.good hv _ _) hv.F hl c261a fun hp hs ↦
    { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, srt := f.srt, kept := .one (by omega), has := after0 hs (Nat.le_refl _) f.has, lt := by omega, g21 := rfl,
      g25 := f.g19.trans (at8_zero _) }⟩, trivial⟩

omit [Host] in
/-- **A list that the library sorts.** -/
theorem srt_of {T : Nat → Nat} {n : Nat} {ys : List Nat} (hp : ys.Perm ((List.range n).map T)) (hs : ys.Pairwise (· ≤ ·)) : Srt T n fun i ↦ if i < n then ys.getD i 0 else T i := by
  have hl : ys.length = n := by simpa using hp.length_eq
  refine ⟨?_, fun i j h1 h2 ↦ ?_, fun j hj ↦ ite_eq_right (by omega)⟩
  · have : (List.range n).map (fun i ↦ if i < n then ys.getD i 0 else T i) = ys := by
      refine List.ext_getElem (by simp [hl]) fun i h1 h2 ↦ ?_
      have hi : i < n := by simpa using h1
      simp only [List.getElem_map, List.getElem_range, ite_eq_left hi]
      exact List.getD_eq_getElem _ _ h2
    rw [this]; exact hp
  · simp only [ite_eq_left h2, ite_eq_left (Nat.lt_trans h1 h2)]
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    exact List.pairwise_iff_getElem.mp hs i j (by omega) (by omega) h1

/-- **The sort.** -/
theorem s79 (hp : Placed code k) (hv : Ok' x v) (hn : v.n < 2 ^ 60) (hlib : Sorts.UsizeSpec x.rt S0) (hS : S0 + 64 ≤ x.S) (h : HAt x k c79 v.new (F79 v) g st) :
    Eventually (step1 Host.exe) (Sorted x k v) st := by
  have f := h.p
  have hn2 := f.n2
  have hx := hv.ok
  have h0 : g 19 = at8 v.p 0 := f.g19.trans (at8_zero _)
  have hpl := p_lt h.hp (Nat.le_refl v.n)
  have g2 : (Sym.var 2).eval (c79.envAt k g st.data) = BitVec.ofNat 64 v.n := gv f.g2
  have q21 := nv_not (nv_lt g2 (nv_lit 21) (by omega) (by decide))
  have q2 := nv_eq g2 (nv_lit 2) (by omega) (by decide)
  have q1 := nv_not (nv_odd g2)
  have m0 := read1 (A := c79) (k := k) (g := g) (st := st) (r := 2) (o := 0) rfl h0 (by omega : 8 * 0 + 0 = 8 * 0) f.has (by omega)
  have m8 := read1 (A := c79) (k := k) (g := g) (st := st) (r := 2) (o := 8) rfl h0 (by omega : 8 * 0 + 8 = 8 * 1) f.has (by omega)
  have l0 := has_lt f.has (show 0 < v.n by omega)
  have l1 := has_lt f.has (show 1 < v.n by omega)
  have qs := nv_not (nv_lt m8 m0 l1 l0)
  have gp19 : ∀ n : Nat, (Sym.bin .add .W64 (.var 19) (.lit n)).eval (c79.envAt k g st.data) = v.p + BitVec.ofNat 64 n := fun n ↦ gp f.g19 (nv_lit n)
  have e24 : end79.eval (c79.envAt k g st.data) = at8 v.p v.n := gp8 f.g19 g2
  have s2 : v.T 0 ≤ v.T 1 → Srt v.T 2 v.T := fun e ↦ (Srt.one v.T).stay (by decide) e
  have sw : v.T 1 < v.T 0 → Srt v.T 2 (setAt (setAt v.T 1 (v.T 0)) 0 (v.T 1)) := fun e ↦ ((Srt.one v.T).take.step (by decide) e).put fun h ↦ absurd h (by decide)
  have hsw : ∀ {S : SState} {st' : MachineState}, Match (c79.envAt k g st.data) S st'.data → (∀ t < 8, findWrite 2 (0 + t) S.mem = some (.load 2 8 8, t)) →
      (∀ t < 8, findWrite 2 (8 + t) S.mem = some (.load 2 0 8, t)) → Same x v.new st.data.dmem st'.data.dmem (InLim (c79.envAt k g st.data) [(2, 0, 16)]) →
      Has v.n (setAt (setAt v.T 1 (v.T 0)) 0 (v.T 1)) v.p st'.data := fun {S st'} hm h1 h2 hs ↦ by
    refine after (env := c79.envAt k g st.data) h.hp (r := 2) (lo := 0) (hi := 16) (sz := 16) (j := 0) (w := 0) (m := 2) rfl h0 hs (by omega) (by omega) (by decide) (by omega) (Nat.le_refl _)
      (by decide) (by omega) (fun j hj hn ↦ by rw [setAt_ne _ _ (by omega), setAt_ne _ _ (by omega)]; exact f.has j hj) fun j hj ↦ ?_
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact wrote1 (v := v) (j := 0) (i := 0) hm rfl h0 (by omega) (by decide) h1 m8 l1
    · exact wrote1 (v := v) (j := 0) (i := 1) hm rfl h0 (by omega) (by decide) h2 m0 l0
  have scan : ∀ {st' F cs S}, (⟨cs, S, .at c139.i⟩ : Leaf).Holds (c79.envAt k g st.data) k st' → ∀ {lim}, edgeC 64 σscan c79 c139 S lim = true → Srt v.T v.n F →
      (Same x v.new st.data.dmem st'.data.dmem (InLim (c79.envAt k g st.data) lim) → Has v.n F v.p st'.data) → Sorted x k v st' := fun {st' F cs S} hl {lim} hok hS hH ↦
    ⟨F, _, h.to hx (F139.good hv _ _) hv.F hl hok fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, srt := hS, kept := .one (by omega), has := hH hs, lt := by omega, g21 := rfl, g25 := h0 }⟩
  have from2 : ∀ {st' F cs S}, (⟨cs, S, .at c210.i⟩ : Leaf).Holds (c79.envAt k g st.data) k st' → ∀ {lim}, edgeC 64 σ79b c79 c210 S lim = true → Srt v.T 2 F → v.n % 2 = 0 → v.n ≠ 2 →
      (Same x v.new st.data.dmem st'.data.dmem (InLim (c79.envAt k g st.data) lim) → Has v.n F v.p st'.data) → Eventually (step1 Host.exe) (Sorted x k v) st' :=
    fun {st' F cs S} hl {lim} hok hS h1 h2 hH ↦ r210 hp hv _ 2 F st' (Nat.le_refl _) ⟨_, h.to hx (F210.good hv _ _) hv.F hl hok fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, s0 := by decide, lt := by omega, even := by omega, g21 := gp19 16, g22 := gp19 24, g24 := e24, g25 := gp19 8, srt := hS,
        has := hH hs }⟩
  refine h.at2.walk hp w79 ⟨rfl, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl ↦ ?_, fun st' hl ↦ .done _ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ .done _ ?_, fun st' hl ↦ ?_, fun st' hl ↦ .done _ ?_, trivial⟩
  · -- the library's sort
    have e := isT q21 hl.2.1.1
    obtain ⟨⟨σr, hh⟩, hdf⟩ := (h.leaf hx (lim := []) hl.1 (by rw [hv.F]; decide +kernel) fun _ h ↦ absurd h List.not_mem_nil).1
    have hs1 := (h.leaf hx (lim := []) hl.1 (by rw [hv.F]; decide +kernel) fun _ h ↦ absurd h List.not_mem_nil).2
    have hr := h.rsp hl.1 r79a
    have hS' : S0 + x.F ≤ x.S := by rw [hv.F]; exact hS
    obtain ⟨c1, c2⟩ := hx.callee hr hS' hh hdf
    have hp1 : Hp x v.new st'.data := ⟨⟨σr, hh⟩, hdf⟩
    have hrdi : reg st'.data .rdi = v.p := (hl.1.regs .rdi _ r79b).trans f.g19
    have hrsi : (reg st'.data .rsi).toNat = v.n := by rw [show reg st'.data .rsi = _ from hl.1.regs .rsi _ r79c, g2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hmem : (v.p, 8 * v.n) ∈ v.new := List.mem_singleton_self _
    have hH1 : Has v.n v.T v.p st'.data := after0 hs1 (Nat.le_refl _) f.has
    have hus := hH1.usizes (fun i hi ↦ (hp1.byte hmem (inRange_lt hi)).1) (pn hp1).1
    have hlen : ((List.range v.n).map v.T).length = v.n := by simp
    have hRg : Regions σr st'.data S0 [(v.p, 8 * v.n)] := by
      refine ⟨fun r hr' ↦ ?_, List.pairwise_singleton _ _⟩
      obtain rfl := List.mem_singleton.mp hr'
      refine ⟨⟨(pn hp1).1, ?_⟩, fun i hi ↦ (hh.blk hmem (inRange_lt hi)).2, hh.rtAt.2.2.2.1 _ (hh.mem_live hmem)⟩
      refine ChunkWalk.apart_of (by omega) (by omega) fun i hi j hj e ↦ ?_
      exact (hx.base_off (hp1.byte hmem (inRange_lt (a := v.p) hi)).2).1 (.inl ((hx.low hr hS').2 (by rw [e]; exact inRange_lt hj)))
    refine ((h.call hx hl.1 hl.2.2 (Stp := fun _ ↦ False) (fun m hm ↦ (hlib σr ((List.range v.n).map v.T) m hm).mono fun _ h ↦ .inl h) ?_ rfl (B := c261) (σ := []) (res := []) (lim := [])
      (clim := [(2, 0, 16)]) (hv.F.symm ▸ c79s) (fun _ h ↦ h) h.regs (W := InRange v.p (8 * v.n)) (fun q hq ↦ ?_) (P' := fun new' g d ↦ new' = v.new ∧ ∃ F, F261 v F g d) fun d2 hq ↦ ?_).bind
      fun st2 h2 ↦ ?_)
    · rw [ProverAsm.Contract.Sort.SortPre, hrdi, hlen]
      exact ⟨c1, hus.2, hrsi, Nat.le_of_not_lt e, hpl, (pn hp1).2.1, hRg, hdf, c2.1⟩
    · by_cases h16 : q.toNat < v.p.toNat + 16
      · refine .inl ⟨(2, 0, 16), List.mem_singleton_self _, g 19, 16, rfl, ?_, ?_⟩ <;>
        · rw [inRange_iff (pn h.hp).1] at hq
          rw [f.g19]; simp only; omega
      · have hb := hx.base_off (h.hp.byte hmem hq).2
        refine .inr ⟨fun hf ↦ hb.1 (.inl (hx.fr hf)), hb.2, fun r b n hr0 hb' hq' ↦ ?_⟩
        have hr : r = 1 ∨ r = 2 ∨ 3 ≤ r := by omega
        rcases hr with rfl | rfl | hr
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
          obtain ⟨i, hi, rfl⟩ := exists_off (b := (g 18, 8)) hq'
          exact hb.2 ((f.got hv).2.2 i hi)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
          have hw := (pn h.hp).1
          unfold NoWrap at hw
          rw [f.g19, inRange_iff (by omega)] at hq'
          omega
        · rw [Cut.regions_get, List.getElem?_eq_none (by exact hr)] at hb'; cases hb'
    · obtain ⟨σ', ys, hpost, hlv, hno, hys, hperm, hsrt, hdf'⟩ := hq
      rw [hrdi, hlen] at hpost hno
      rw [hrdi] at hys
      have hE := Eff.inplace hx hr hS' hh hdf hpost hlv hno (fun q hq ↦ .inr ⟨_, hmem, hq⟩) hdf'
      have hl' : ys.length = v.n := by rw [hperm.length_eq, hlen]
      have hF : F261 v (fun i ↦ if i < v.n then ys.getD i 0 else v.T i) (gC [] [] [] (c79.envAt k g st.data) d2) d2 := by
        refine ⟨⟨f.g2, f.g3, f.g5, f.g18, f.g19⟩, hn2, srt_of hperm hsrt, fun j hj ↦ ?_⟩
        simp only [ite_eq_left hj]
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact (ProverAsm.Bus.X64.wordAt_of_usizeAt (hys j (by omega))).2
      exact ⟨v.new, hE, (F261.good (k := k) hv _ _ d2 hF hE.hp).1, fun _ h ↦ absurd h List.not_mem_nil, fun _ ↦ ⟨rfl, _, hF⟩⟩
    · obtain ⟨new', h2⟩ := h2.resolve_right id
      obtain ⟨rfl, F, h3⟩ := h2.p
      exact (s261 hp hv (F := F) { h2 with p := h3 }).mono fun _ h ↦ ⟨F, h⟩
  · have e2 := isT q2 hl.2.1.1
    have e1 := isT q1 hl.2.1.2.1
    omega
  · have e := isF q2 hl.2.1.1
    have e1 := isT q1 hl.2.1.2.1
    exact r210 hp hv _ 1 v.T st' (Nat.le_refl _) ⟨_, h.to hx (F210.good hv _ _) hv.F hl c79b fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, s0 := by decide, lt := by omega, even := by omega, g21 := gp19 8, g22 := gp19 16, g24 := e24, g25 := h0, srt := .one _,
        has := after0 hs (Nat.le_refl _) f.has }⟩
  · have e := isT (nv_not q2) hl.2.1.1
    have e1 := isF q1 hl.2.1.2.2.1
    exact from2 hl c79c (s2 (by have := isT qs hl.2.1.2.1; omega)) (by omega) e fun hs ↦ after0 hs (Nat.le_refl _) f.has
  · have e := not_not.mp (isF (nv_not q2) hl.2.1.1)
    exact scan hl c79d (by rw [e]; exact s2 (by have := isT qs hl.2.1.2.1; omega)) fun hs ↦ after0 hs (Nat.le_refl _) f.has
  · have e := isT (nv_not q2) hl.2.1.1
    have e1 := isF q1 hl.2.1.2.2.1
    exact from2 hl c79e (sw (by have := isF qs hl.2.1.2.1; omega)) (by omega) e fun hs ↦ hsw hl.1 f79a f79b hs
  · have e := not_not.mp (isF (nv_not q2) hl.2.1.1)
    exact scan hl c79f (by rw [e]; exact sw (by have := isF qs hl.2.1.2.1; omega)) fun hs ↦ hsw hl.1 f79c f79d hs

/-! ## The return -/

/-- **The return**, with the result's three words. -/
theorem s110 (hp : Placed code k) (hv : Ok' x v) {w : Nat} {F G : Nat → Nat} (h : HAt x k c110 v.new (F110 v w F G) g st) (hn : v.n < 2 ^ 60) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧ (∀ r, calleeSaved r = true → st'.data.regs.get64 r = x.m0.regs.get64 r) ∧
      Hp x v.new st'.data ∧ SameOutside x.m0.dmem st'.data.dmem (fun q ↦ x.σ0.own q ∨ scratch x.m0 x.S q ∨ x.Wr q ∨ (x.m0.dmem.get? q).isNone ∨ InRegions x.gv q) ∧
      WordAt st'.data.dmem v.r 8 v.n ∧ WordAt st'.data.dmem (v.r + BitVec.ofNat 64 8) 8 v.p.toNat ∧ WordAt st'.data.dmem (v.r + BitVec.ofNat 64 16) 8 w ∧ Has v.n G v.p st'.data) st := by
  have f := h.p
  have hwn := f.kept.le
  refine h.at2.walk hp w110 ⟨trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ?_, trivial⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.leave hv.ok hl.1 (lim := [(2, 0, 24)]) hl.2.2 (hv.F.symm ▸ c110a) (by decide)
  have hg5 : g 5 = v.r := f.g5
  have e2 : ((Sym.var 2).eval (c110.envAt k g st.data)).toNat = v.n := by rw [gv f.g2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e19 : ((Sym.var 19).eval (c110.envAt k g st.data)).toNat = v.p.toNat := congrArg BitVec.toNat f.g19
  have e21 : ((Sym.var 21).eval (c110.envAt k g st.data)).toNat = w := by rw [gv f.g21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have w0 := HAt.wroteW hl.1 (r := 2) (o := 0) (sz := 24) (b := g 5) rfl (by decide) f110a
  have w1 := HAt.wroteW hl.1 (r := 2) (o := 8) (sz := 24) (b := g 5) rfl (by decide) f110b
  have w2 := HAt.wroteW hl.1 (r := 2) (o := 16) (sz := 24) (b := g 5) rfl (by decide) f110c
  rw [e2, hg5] at w0
  rw [e19, hg5] at w1
  rw [e21, hg5] at w2
  refine ⟨h1, h2, h3, h4, h6, by rwa [BitVec.add_zero] at w0, w1, w2, f.has.same fun i hi ↦ ?_⟩
  have hmem : (v.p, 8 * v.n) ∈ v.new := List.mem_singleton_self _
  refine h5 _ (.inr (.inr ⟨_, hmem, inRange_lt hi⟩)) fun hq ↦ ?_
  obtain ⟨j, -, hj, e⟩ := inLim_win (r := 2) (bb := g 5) (sz := 24) hq rfl (hg5 ▸ hv.r.1) (by decide)
  exact (hv.ok.base_off (h.hp.byte hmem (inRange_lt (a := v.p) hi)).2).1 (.inr (by rw [e, hg5]; exact hv.r.2.2 j hj))

end

end

end ProverX64V3Clmul.Whir.Open.Groups
