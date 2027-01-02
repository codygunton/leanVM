module

public import ProverAsm.Whir.Rec.OpenFirst.Order.Run
public import ProverX64V3Clmul.Whir.Open.Groups.Calls
public import ProverX64V3Clmul.Whir.Sorts.Contract
import all ProverAsm.Whir.Rec.OpenFirst.Order.Checks
import ProverAsm.Heavy

/-!
# The opened leaves are sorted and made unique: the library's sort

`s7508`, `s6963`: the library's sort for 21 numbers or more, else the inlined one.
-/

namespace ProverAsm.Whir.Rec.OpenFirst.Order

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.Whir.Open.Groups (Cx F79 F261 F210 FI FIns FPrev FPut F237 FD F139 F158 F177 F186 F189 F110 Base pn bl elt_eval p_lt put1 after after0 wrote1 read1 has_lt AtC)
open ProverX64V3Clmul.Whir.Open
open ProverAsm.Runtime hiding setAt setAt_ne byteOf
open ProverAsm.Commit.X64.Rows (setAt Kept)
open ProverX64V3Clmul.KeccakGkr.RowsSums hiding Cx
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir

public section

section
variable [Host] {x : Fx} {v : Cx} {k : Nat} {g : Nat → BitVec 64} {st st' : MachineState} {S0 : Nat}

/-- The parity of a number, its low byte loaded alone. -/
theorem nv_oddb {E : Env} {a : Sym} {m : Nat} (ha : a.eval E = BitVec.ofNat 64 m) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.un (.bytes 0 1) .W64 a) (.lit 1)) (.lit 0)).eval E = decide (m % 2 = 0) := by
  have h : (Sym.un (.bytes 0 1) .W64 a).eval E = BitVec.ofNat 64 (m % 256) := by
    show UnOp.apply (.bytes 0 1) .W64 (a.eval E) = _
    rw [ha]
    apply BitVec.eq_of_toNat_eq
    simp only [UnOp.apply, Sym.bytesOf]
    simp
  rw [nv_odd h, decide_eq_decide]
  omega

/-- `dedup`'s scan after the library's sort. -/
theorem s7508 (hp : Placed code k) (hv : Here x v) {F : Nat → Nat} (h : HAt x k c7508 v.new (F261 v F) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtC x k v c7069 (F139 v 1 F) st') st := by
  have f := h.p
  have hn := f.n2
  exact h.at2.walk hp w7508 ⟨trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ⟨_, h.to hv.ok (F139.good hv _ _) hv.F hl c7508a fun hp hs ↦
    { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, srt := f.srt, kept := .one (by omega), has := after0 hs (Nat.le_refl _) f.has, lt := by omega, g21 := rfl,
      g25 := f.g19.trans (at8_zero _) }⟩, trivial⟩

/-- **The sort.** -/
theorem s6963 (hp : Placed code k) (hv : Here x v) (hn : v.n < 2 ^ 60) (hlib : ProverX64V3Clmul.Whir.Sorts.UsizeSpec x.rt S0) (hS : S0 + 96 ≤ x.S) (h : HAt x k c6963 v.new (F79 v) g st) :
    Eventually (step1 Host.exe) (Sorted x k v) st := by
  have f := h.p
  have hn2 := f.n2
  have hx := hv.ok
  have h0 : g 19 = at8 v.p 0 := f.g19.trans (at8_zero _)
  have hpl := p_lt h.hp (Nat.le_refl v.n)
  have g2 : (Sym.var 2).eval (c6963.envAt k g st.data) = BitVec.ofNat 64 v.n := gv f.g2
  have q21 := nv_not (nv_lt g2 (nv_lit 21) (by omega) (by decide))
  have q2 := nv_not (nv_eq g2 (nv_lit 2) (by omega) (by decide))
  have q1 := nv_not (nv_oddb g2)
  have m0 := read1 (A := c6963) (k := k) (g := g) (st := st) (r := 2) (o := 0) rfl h0 (by omega : 8 * 0 + 0 = 8 * 0) f.has (by omega)
  have m8 := read1 (A := c6963) (k := k) (g := g) (st := st) (r := 2) (o := 8) rfl h0 (by omega : 8 * 0 + 8 = 8 * 1) f.has (by omega)
  have l0 := has_lt f.has (show 0 < v.n by omega)
  have l1 := has_lt f.has (show 1 < v.n by omega)
  have qs := nv_not (nv_lt m8 m0 l1 l0)
  have gp19 : ∀ n : Nat, (Sym.bin .add .W64 (.var 19) (.lit n)).eval (c6963.envAt k g st.data) = v.p + BitVec.ofNat 64 n := fun n ↦ gp f.g19 (nv_lit n)
  have e24 : end79.eval (c6963.envAt k g st.data) = at8 v.p v.n := gp8 f.g19 g2
  have s2 : v.T 0 ≤ v.T 1 → Srt v.T 2 v.T := fun e ↦ (Srt.one v.T).stay (by decide) e
  have sw : v.T 1 < v.T 0 → Srt v.T 2 (setAt (setAt v.T 1 (v.T 0)) 0 (v.T 1)) := fun e ↦ ((Srt.one v.T).take.step (by decide) e).put fun h ↦ absurd h (by decide)
  have hsw : ∀ {S : SState} {st' : MachineState}, Match (c6963.envAt k g st.data) S st'.data → (∀ t < 8, findWrite 2 (0 + t) S.mem = some (.load 2 8 8, t)) →
      (∀ t < 8, findWrite 2 (8 + t) S.mem = some (.load 2 0 8, t)) → Same x v.new st.data.dmem st'.data.dmem (InLim (c6963.envAt k g st.data) [(2, 0, 16)]) →
      Has v.n (setAt (setAt v.T 1 (v.T 0)) 0 (v.T 1)) v.p st'.data := fun {S st'} hm h1 h2 hs ↦ by
    refine after (env := c6963.envAt k g st.data) h.hp (r := 2) (lo := 0) (hi := 16) (sz := 16) (j := 0) (w := 0) (m := 2) rfl h0 hs (by omega) (by omega) (by decide) (by omega) (Nat.le_refl _)
      (by decide) (by omega) (fun j hj hn ↦ by rw [setAt_ne _ _ (by omega), setAt_ne _ _ (by omega)]; exact f.has j hj) fun j hj ↦ ?_
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact wrote1 (v := v) (j := 0) (i := 0) hm rfl h0 (by omega) (by decide) h1 m8 l1
    · exact wrote1 (v := v) (j := 0) (i := 1) hm rfl h0 (by omega) (by decide) h2 m0 l0
  have scan : ∀ {st' F cs S}, (⟨cs, S, .at c7069.i⟩ : Leaf).Holds (c6963.envAt k g st.data) k st' → ∀ {lim}, edgeC 96 σscan c6963 c7069 S lim = true → Srt v.T v.n F →
      (Same x v.new st.data.dmem st'.data.dmem (InLim (c6963.envAt k g st.data) lim) → Has v.n F v.p st'.data) → Sorted x k v st' := fun {st' F cs S} hl {lim} hok hS hH ↦
    ⟨F, _, h.to hx (F139.good hv _ _) hv.F hl hok fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, srt := hS, kept := .one (by omega), has := hH hs, lt := by omega, g21 := rfl, g25 := h0 }⟩
  have from2 : ∀ {st' F cs S}, (⟨cs, S, .at c7142.i⟩ : Leaf).Holds (c6963.envAt k g st.data) k st' → ∀ {lim}, edgeC 96 σ6963b c6963 c7142 S lim = true → Srt v.T 2 F → v.n % 2 = 0 → v.n ≠ 2 →
      (Same x v.new st.data.dmem st'.data.dmem (InLim (c6963.envAt k g st.data) lim) → Has v.n F v.p st'.data) → Eventually (step1 Host.exe) (Sorted x k v) st' :=
    fun {st' F cs S} hl {lim} hok hS h1 h2 hH ↦ r7142 hp hv _ 2 F st' (Nat.le_refl _) ⟨_, h.to hx (F210.good hv _ _) hv.F hl hok fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, s0 := by decide, lt := by omega, even := by omega, g21 := gp19 16, g22 := gp19 24, g24 := e24, g25 := gp19 8, srt := hS,
        has := hH hs }⟩
  refine h.at2.walk hp w6963 ⟨rfl, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ .done _ ?_, fun st' hl ↦ ?_, fun st' hl ↦ .done _ ?_, fun st' hl ↦ ?_, fun st' hl ↦ .done _ ?_, trivial⟩
  · -- the library's sort
    have e := isT q21 hl.2.1.1
    obtain ⟨⟨σr, hh⟩, hdf⟩ := (h.leaf hx (lim := []) hl.1 (by rw [hv.F]; exact l6963) fun _ h ↦ absurd h List.not_mem_nil).1
    have hs1 := (h.leaf hx (lim := []) hl.1 (by rw [hv.F]; exact l6963) fun _ h ↦ absurd h List.not_mem_nil).2
    have hr := h.rsp hl.1 r6963a
    have hS' : S0 + x.F ≤ x.S := by rw [hv.F]; exact hS
    obtain ⟨c1, c2⟩ := hx.callee hr hS' hh hdf
    have hp1 : Hp x v.new st'.data := ⟨⟨σr, hh⟩, hdf⟩
    have hrdi : reg st'.data .rdi = v.p := (hl.1.regs .rdi _ r6963b).trans f.g19
    have hrsi : (reg st'.data .rsi).toNat = v.n := by rw [show reg st'.data .rsi = _ from hl.1.regs .rsi _ r6963c, g2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hmem : (v.p, 8 * v.n) ∈ v.new := List.mem_singleton_self _
    have hH1 : Has v.n v.T v.p st'.data := after0 hs1 (Nat.le_refl _) f.has
    have hus := hH1.usizes (fun i hi ↦ (hp1.byte hmem (inRange_lt hi)).1) (pn hp1).1
    have hlen : ((List.range v.n).map v.T).length = v.n := by simp
    have hRg : Regions σr st'.data S0 [(v.p, 8 * v.n)] := by
      refine ⟨fun r hr' ↦ ?_, List.pairwise_singleton _ _⟩
      obtain rfl := List.mem_singleton.mp hr'
      refine ⟨⟨(pn hp1).1, ?_⟩, fun i hi ↦ (hh.blk hmem (inRange_lt hi)).2, hh.rtAt.2.2.2.1 _ (hh.mem_live hmem)⟩
      refine ProverX64V3Clmul.Whir.ChunkWalk.apart_of (by omega) (by omega) fun i hi j hj e ↦ ?_
      exact (hx.base_off (hp1.byte hmem (inRange_lt (a := v.p) hi)).2).1 (.inl ((hx.low hr hS').2 (by rw [e]; exact inRange_lt hj)))
    refine ((h.call hx hl.1 hl.2.2 (Stp := fun _ ↦ False) (fun m hm ↦ (hlib σr ((List.range v.n).map v.T) m hm).mono fun _ h ↦ .inl h) ?_ rfl (B := c7508) (σ := []) (res := []) (lim := [])
      (clim := [(2, 0, 16)]) (hv.F.symm ▸ c6963s) (fun _ h ↦ h) h.regs (W := InRange v.p (8 * v.n)) (fun q hq ↦ ?_) (P' := fun new' g d ↦ new' = v.new ∧ ∃ F, F261 v F g d) fun d2 hq ↦ ?_).bind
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
          exact hb.2 ((f.slot hv).2.2 i hi)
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
      have hF : F261 v (fun i ↦ if i < v.n then ys.getD i 0 else v.T i) (gC [] [] [] (c6963.envAt k g st.data) d2) d2 := by
        refine ⟨⟨f.g2, f.g3, f.g5, f.g18, f.g19⟩, hn2, ProverX64V3Clmul.Whir.Open.Groups.srt_of hperm hsrt, fun j hj ↦ ?_⟩
        simp only [ite_eq_left hj]
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact (ProverAsm.Bus.X64.wordAt_of_usizeAt (hys j (by omega))).2
      exact ⟨v.new, hE, (F261.good (k := k) hv _ _ d2 hF hE.hp).1, fun _ h ↦ absurd h List.not_mem_nil, fun _ ↦ ⟨rfl, _, hF⟩⟩
    · obtain ⟨new', h2⟩ := h2.resolve_right id
      obtain ⟨rfl, F, h3⟩ := h2.p
      exact (s7508 hp hv (F := F) { h2 with p := h3 }).mono fun _ h ↦ ⟨F, h⟩
  · have e := isT q2 hl.2.1.1
    have e1 := isT q1 hl.2.1.2.1
    exact r7142 hp hv _ 1 v.T st' (Nat.le_refl _) ⟨_, h.to hx (F210.good hv _ _) hv.F hl c6963b fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, s0 := by decide, lt := by omega, even := by omega, g21 := gp19 8, g22 := gp19 16, g24 := e24, g25 := h0, srt := .one _,
        has := after0 hs (Nat.le_refl _) f.has }⟩
  · have e2 := not_not.mp (isF q2 hl.2.1.1)
    have e1 := isT q1 hl.2.1.2.1
    omega
  · have e := isT (q2) hl.2.1.1
    have e1 := isF q1 hl.2.1.2.2.1
    exact from2 hl c6963c (s2 (by have := isT qs hl.2.1.2.1; omega)) (by omega) e fun hs ↦ after0 hs (Nat.le_refl _) f.has
  · have e := not_not.mp (isF (q2) hl.2.1.1)
    exact scan hl c6963d (by rw [e]; exact s2 (by have := isT qs hl.2.1.2.1; omega)) fun hs ↦ after0 hs (Nat.le_refl _) f.has
  · have e := isT (q2) hl.2.1.1
    have e1 := isF q1 hl.2.1.2.2.1
    exact from2 hl c6963e (sw (by have := isF qs hl.2.1.2.1; omega)) (by omega) e fun hs ↦ hsw hl.1 f6963a f6963b hs
  · have e := not_not.mp (isF (q2) hl.2.1.1)
    exact scan hl c6963f (by rw [e]; exact sw (by have := isF qs hl.2.1.2.1; omega)) fun hs ↦ hsw hl.1 f6963c f6963d hs


end

end

end ProverAsm.Whir.Rec.OpenFirst.Order
