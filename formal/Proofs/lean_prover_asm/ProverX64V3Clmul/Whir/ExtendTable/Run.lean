module

public import ProverX64V3Clmul.Whir.ExtendTable.Elems
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Grow
import all ProverX64V3Clmul.Whir.ExtendTable.Checks
import ProverAsm.Heavy

/-!
# `stack_open::basis::extend_table`: the run

- `s0`: the entry; the list has room, or `do_reserve_and_handle` gives it, or the allocation is refused. `s287`: after it.
- `s20`: the element one. `s46`: the next factor. `loop`: all factors. `s271`: the return.
-/

namespace ProverX64V3Clmul.Whir.ExtendTable

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.Whir.BasisExtendTable (code)
open ProverX64V3Clmul.Ntt.Transpose (pcsReserveSym)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- **The entry**: the `Vec`'s words are in ghosts. -/
structure F0 (x : Fx) (v : Cx) (hd : VecHdr) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  g3 : g 3 = BitVec.ofNat 64 v.n
  g4 : g 4 = v.f
  g5 : g 5 = v.v
  g18 : g 18 = v.t1
  g34 : g 34 = v.t2
  g20 : g 20 = hd.cap
  g21 : g 21 = hd.ptr
  g22 : g 22 = BitVec.ofNat 64 v.s
  m0 : d = x.m0

/-- **The `Vec` at the entry.** -/
structure Hd [Host] (x : Fx) (v : Cx) (hd : VecHdr) : Prop where
  gv : x.gv = hd.block 24
  w0 : WordAt x.m0.dmem v.v 8 hd.cap.toNat
  w1 : WordAt x.m0.dmem (v.v + BitVec.ofNat 64 8) 8 hd.ptr.toNat
  le : v.s ≤ hd.cap.toNat
  al8 : hd.ptr.toNat % 8 = 0
  has : HasE v.s (v.out.getD · 0) hd.ptr x.m0.dmem

end

public section

section
variable [Host] {x : Fx} {v : Cx} {hd : VecHdr} {k : Nat} {w : BitVec 64 × Nat} {g : Nat → BitVec 64} {st : MachineState} {i : Nat}

theorem F287.good (hv : Ok' x v) : Good x k c287 (blk w) (F287 v w) := fun _ _ h hp ↦ ⟨reg1 hv h.toBase hp (L.cut_shape ..), aliasOk ⟨al0 rfl rfl, trivial⟩⟩

theorem place_eval {E : Env} (hE : E.vars = g) (h : Base v w g) : (place 22).eval E = w.1 + BitVec.ofNat 64 (24 * v.s) := by
  have h22 : (Sym.var 22).eval E = BitVec.ofNat 64 v.s := gv h.g22 hE
  exact (gp h.g21 (nv_mul (nv_x3 h22 rfl) 8) hE).trans (by congr 2; omega)

theorem F20.good (hv : Ok' x v) : Good x k c20 (blk w) (F20 v w) := fun g d h hp ↦ by
  have := h.room; have := Nat.two_pow_pos v.n
  refine ⟨reg2 hv h.toBase hp (L.cut_shape ..) (zPart (m := 1) h.g40 (by decide) (by omega)), aliasOk ⟨al0 rfl rfl, ?_, trivial⟩⟩
  exact al0 (B := c20) (r := 4) rfl ((place_eval (E := c20.envAt k g d) rfl h.toBase).trans h.g40.symm)

theorem F271.good (hv : Ok' x v) : Good x k c271 (blk w) (F271 v w) := fun _ _ h hp ↦ ⟨reg1 hv h.toBase hp (L.cut_shape ..), aliasOk trivial⟩

/-- **After the reservation**: there is room. -/
theorem s287 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c287 (blk w) (F287 v w) g st) : Eventually (step1 Host.exe) (fun st' ↦ AtV x k w c20 (F20 v w) st') st := by
  have f := h.p
  have := f.room; have := Nat.two_pow_pos v.n; have := hv.few
  have hsz := (h.hp.size (blk_mem w)).2.1
  simp only at hsz
  have q := nv_not (nv_eq (E := c287.envAt k g st.data) (gv f.g22) (gv f.g20) (by omega) (by omega))
  refine h.at2.walk hp w287 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ?_, fun st' hl ↦ ?_, trivial⟩
  · exact ⟨_, h.to hv.ok (F20.good hv) hv.F hl e287 fun hp1 hs ↦ { f.toBase with g3 := f.g3, g4 := f.g4, has := f.has.stay hs (by omega), g40 := place_eval rfl f.toBase }⟩
  · have := isF q hl.2.1.1; omega

/-- **The element one**: the table of no factor. -/
theorem s20 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c20 (blk w) (F20 v w) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (v.n = 0 ∧ AtV x k w c271 (F271 v w) st') ∨ AtV x k w c50 (F50 v w 0) st') st := by
  have f := h.p
  have hroom := f.room; have h2 := Nat.two_pow_pos v.n; have hfew := hv.few; have hn := hv.n64
  have hsz := (h.hp.size (blk_mem w)).2.1
  simp only at hsz
  have g22 : (Sym.var 22).eval (c20.envAt k g st.data) = BitVec.ofNat 64 v.s := gv f.g22
  have g3 : (Sym.var 3).eval (c20.envAt k g st.data) = BitVec.ofNat 64 v.n := gv f.g3
  have q := nv_zero g3 (by omega)
  have hA : At2 k x.m0 x.F x.Out ProverX64V3Clmul.Whir.Open.HeapWalk.noH c20' (fun _ _ ↦ True) g st (some x.Out) := by
    refine up_at h (ws := c20.words) (bs := [alignFact 1 16]) h.at2.m.known fun q hq ↦ ?_
    obtain rfl := List.mem_singleton.mp hq
    show (((c20.envAt k g st.data).base 1 + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 15).toNat < 1
    have := hv.al
    rw [show (c20.envAt k g st.data).base 1 = g 18 from Env.base_eq rfl, f.g18, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_and,
      show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hh : ∀ {S : SState} {st' : MachineState}, S ∈ [w20.S0, w20.S1] → Match (c20.envAt k g st.data) S st'.data → Hp x (blk w) st'.data →
      Same x (blk w) st.data.dmem st'.data.dmem (InLim (c20.envAt k g st.data) [(3, 16, 24), (4, 0, 24)]) → HasE (v.s + 2 ^ 0) (v.C 0) w.1 st'.data.dmem := fun {S st'} hS hm hp1 hs ↦ by
    refine f.has.put hs (by omega) (· = v.s) (fun p hp' u hu hW ↦ ?_) fun p hp' ↦ ?_
    · rcases inLim_append.mp (show InLim (c20.envAt k g st.data) ([(3, 16, 24)] ++ [(4, 0, 24)]) _ from hW) with hW | hW
      · exact absurd hW (offWr hv.ok hp1 (blk_mem w) (show (c20.envAt k g st.data).regions[3]? = some (g 5, 24) from rfl) (by rw [f.g5]; exact hv.rv) (Nat.le_refl _) _
          (inRange_lt (by show _ < 24 * w.2; omega)))
      · have := win_el (c := 1) hp1 (show (c20.envAt k g st.data).regions[4]? = some (g 40, 24 * 1) from rfl) f.g40 (by omega) hp' hu hW; omega
    · by_cases h1 : p = v.s
      · refine .inl ⟨h1, fun u hu ↦ ?_⟩
        have e := wr_el hm (r := 4) (m := 3) rfl (Nat.le_refl _) (f := fun l ↦ .lit (if l = 0 then 1 else 0)) (f20 S hS) hu
        rw [f.g40, shift_add] at e
        rw [h1, e, show v.C 0 v.s = 1 by unfold Cx.C; rw [ite_eq_right (by omega)]; rfl, limb_one]; rfl
      · exact .inr ⟨h1, by omega, by unfold Cx.C; rw [ite_eq_left (by omega)]⟩
  refine hA.walk hp w20 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ (.inl ?_), fun st' hl ↦ .done _ (.inr ?_), trivial⟩
  · have h1 := isT q hl.2.1.1
    refine ⟨h1, _, h.to hv.ok (F271.good hv) hv.F hl e20a fun hp1 hs ↦ ?_⟩
    exact { f.toBase with g41 := (nv_add g22 (nv_lit 1)).trans (num_eq (by rw [h1, Nat.pow_zero])), has := by rw [h1]; exact hh (by simp) hl.1 hp1 hs }
  · have h1 := isF q hl.2.1.1
    refine ⟨_, h.to hv.ok (F50.good hv) hv.F hl e20b fun hp1 hs ↦ ?_⟩
    exact { f.toBase with
      lt := by omega, g24 := nv_add g22 (nv_lit 1), g25 := nv_x3 (nv_mul g22 8) (by omega), g26 := (gp (E := c20.envAt k g st.data) f.g4 (nv_shl g3 (by decide))).trans (by congr 2; omega)
      g27 := nv_com g22 (by omega), g28 := (nv_sub (nv_lit _) g22 (by omega)), g30 := f.g4.trans (BitVec.add_zero _).symm, has := hh (by simp) hl.1 hp1 hs }

/-- **The next factor**, or the end. -/
theorem s46 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c46 (blk w) (F46 v w i) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtV x k w c271 (F271 v w) st' ∨ (i + 1 < v.n ∧ AtV x k w c50 (F50 v w (i + 1)) st')) st := by
  have f := h.p
  have hi := f.lt; have hroom := f.room
  have hp2 : 2 ^ (i + 1) ≤ 2 ^ v.n := Nat.pow_le_pow_right (by decide) hi
  have hfn := (hv.rf (by omega)).1
  have e30 : (ad (.lit 32) (.var 30)).eval (c46.envAt k g st.data) = v.f + BitVec.ofNat 64 (32 * (i + 1)) := (gq' (n := 32) f.g30).trans (by congr 2; omega)
  have q : (SBool.cmp .eq .W64 (ad (.lit 32) (.var 30)) (.var 26)).eval (c46.envAt k g st.data) = decide (i + 1 = v.n) := by
    rw [ChunkWalk.ev_eq, e30, show (Sym.var 26).eval (c46.envAt k g st.data) = _ from f.g26, decide_eq_decide]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have := congrArg BitVec.toNat h
    unfold NoWrap at hfn
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    omega
  refine h.at2.walk hp w46 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ (.inl ?_), fun st' hl ↦ .done _ (.inr ?_), trivial⟩
  · have h1 := isT q hl.2.1.1
    have e : i + 1 = v.n := by omega
    exact ⟨_, h.to hv.ok (F271.good hv) hv.F hl e46a fun hp1 hs ↦ { f.toBase with g41 := e ▸ f.g41, has := e ▸ f.has.stay hs (by omega) }⟩
  · have h1 := isF q hl.2.1.1
    exact ⟨by omega, _, h.to hv.ok (F50.good hv) hv.F hl e46b fun hp1 hs ↦
      { f.toBase with lt := by omega, g25 := f.g25, g26 := f.g26, g27 := f.g27, g28 := f.g28, g30 := e30, g24 := f.g41, has := f.has.stay hs (by omega) }⟩

/-- **All factors.** -/
theorem loop (hp : Placed code k) (hv : Ok' x v) : ∀ n, ∀ {i : Nat} {st : MachineState}, v.n = i + n → AtV x k w c50 (F50 v w i) st → Eventually (step1 Host.exe) (fun st' ↦ AtV x k w c271 (F271 v w) st') st
  | 0, _, _, hn, ⟨_, h⟩ => absurd h.p.lt (by omega)
  | n + 1, _, _, hn, ⟨_, h⟩ => (zeros hp hv h).bind fun _ ⟨_, h⟩ ↦ (elems hp hv h).bind fun _ ⟨_, h⟩ ↦ (s46 hp hv h).bind fun _ h ↦ h.elim (fun h ↦ .done _ h) fun h ↦ loop hp hv n (by omega) h.2

/-! ## The entry -/

omit [Host] in
/-- The `Vec`'s block, when there is room. -/
theorem hd_blk (h : hd.cap ≠ 0) : hd.block 24 = blk (hd.ptr, hd.cap.toNat) := ite_eq_right h

/-- **The entry**: there is room, or the reservation returns, or it was refused. -/
theorem s0 (hp : Placed code k) (hv : Ok' x v) (hh : Hd x v hd) {Sr : Nat} (hres : Runtime.ReserveStopFor AllocAbort pcsReserveSym 24 8 x.rt Sr) (hS : Sr + 128 ≤ x.S)
    (h : HAt x k c0 (hd.block 24) (F0 x v hd) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ w, AtV x k w c20 (F20 v w) st' ∨ AtV x k w c287 (F287 v w) st') ∨ SubEnd pcsReserveSym st st') st := by
  have hx := hv.ok
  have f := h.p
  have hm0 : st.data = x.m0 := f.m0
  have hle := hh.le; have hfew := hv.few; have hn := hv.n64; have h2 := Nat.two_pow_pos v.n
  have hcl := hd.cap.isLt
  have hb3 : (c0.regions g)[3]? = some (g 5, 24) := rfl
  have g20 : (Sym.var 20).eval (c0.envAt k g st.data) = BitVec.ofNat 64 hd.cap.toNat := f.g20.trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have g22 : (Sym.var 22).eval (c0.envAt k g st.data) = BitVec.ofNat 64 v.s := gv f.g22
  have eN : (Sym.bin .shl .W64 (.lit 1) (.var 3)).eval (c0.envAt k g st.data) = BitVec.ofNat 64 (2 ^ v.n) := (nv_shlv (nv_lit 1) (gv f.g3) hn).trans (num_eq (Nat.one_mul _))
  have q1 := nv_over' eN (nv_sub g20 g22 hle) (by omega) (by omega)
  have q2 := nv_eq g22 g20 (by omega) hcl
  refine At2.walkReach hp h.at2 w0 ⟨rfl, trivial, trivial, trivial⟩ ⟨fun st1 hl hr ↦ ?_, fun st1 hl _ ↦ ?_, fun st1 hl _ ↦ .done _ (.inl ?_), trivial⟩
  · have hlt := isT q1 hl.2.1.1
    have hrdi : reg st1.data .rdi = v.v := (hl.1.regs .rdi _ r0b).trans f.g5
    have val := fun {n : Nat} {y : Sym} {r : Reg64} (hr : w0.S0.reg r = some y) (e : y.eval (c0.envAt k g st.data) = BitVec.ofNat 64 n) (h : n < 2 ^ 64) ↦
      (show (reg st1.data r).toNat = n by rw [show reg st1.data r = _ from hl.1.regs r _ hr, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h])
    have hrsi := val r0c g22 (by omega)
    have hrdx := val r0d eN (by omega)
    have hrcx := val r0e (nv_lit 8) (by decide)
    have hr8 := val r0f (nv_lit 24) (by decide)
    have hSg : Sr + x.F ≤ x.S := by rw [hv.F]; exact hS
    obtain ⟨hp1, hs1⟩ := h.leaf hx (lim := []) hl.1 (by rw [hv.F]; decide +kernel) fun _ h ↦ absurd h List.not_mem_nil
    have hrsp := h.rsp hl.1 r0a
    have hnw := hv.rv.1
    have hrd : ∀ o n, o + 8 ≤ 24 → WordAt x.m0.dmem (v.v + BitVec.ofNat 64 o) 8 n → WordAt st1.data.dmem (v.v + BitVec.ofNat 64 o) 8 n := fun o n ho hw ↦ by
      have e' : ∀ i < 8, st1.data.dmem.get? (v.v + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = x.m0.dmem.get? (v.v + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ by
        rw [← hm0]; exact hs1 _ (.inr (.inl (by rw [shift_add]; exact hv.rv.2.2 _ (by omega)))) noW
      exact ⟨fun i hi ↦ by rw [e' i hi]; exact hw.1 i hi, (Open.wordOf_congr e').trans hw.2⟩
    have hpc : Stop.Ok (c0.envAt k g st.data) k st1 (.call pcsReserveSym 287) := by rw [l0]; exact hl.2.2
    have H := SubEnd.of hpc.1 (h.grow hx hl.1 hpc (B := c287) (Stp := AllocAbort) (S0 := Sr) (size := 24) (align := 8) (keep := v.s) hSg r0a hrdi
      (by unfold NoWrap at hnw ⊢; omega) (clim := [(3, 0, 16)]) (fun q hq ↦ ?_) (hd := hd)
      ⟨by have := hrd 0 _ (by decide) (by rw [BitVec.add_zero]; exact hh.w0); rwa [BitVec.add_zero] at this, hrd 8 _ (by decide) hh.w1⟩ (C := fun n ↦ v.s + 2 ^ v.n ≤ n)
      (fun σ hpre hla ↦ ?_) hle rfl (fun _ h ↦ h) (kp := []) (fun y ↦ by simp)
      (h.regs.onlyWr fun r b n hr hb ↦ ?_) rfl (σ := []) (res := []) (resM := [(3, 0, 20), (3, 8, 21)]) (lim := []) (hv.F.symm ▸ e0a)
      (P' := fun new' g' d ↦ ∃ w, new' = blk w ∧ F287 v w g' d) fun d2 h' hp2 hrv hC hlt hal _ hby hsm hs0 ↦ ?_)
    · refine H.mono fun st2 h2 ↦ h2.imp (fun ⟨new', h2⟩ ↦ ?_) (.pre hr)
      obtain ⟨w, rfl, f2⟩ := h2.p
      exact ⟨w, .inr ⟨_, HAt.imp h2 fun _ ↦ f2⟩⟩
    · obtain ⟨i, hi, rfl⟩ := exists_off (b := (v.v, 16)) hq
      simp only at hi ⊢
      have hW := hv.rv.2.2 i (by omega)
      refine ⟨.inr hW, fun hs ↦ hx.wr _ hW ((hx.low hrsp hSg).2 hs), (3, 0, 16), List.mem_singleton_self _, g 5, 24, hb3, ?_, ?_⟩ <;>
      · unfold NoWrap at hnw
        rw [f.g5, toNat_add_ofNat _ _ (by omega)]
        simp only; omega
    · obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hpre
      refine (hres σ hd _ ⟨p1, p2, p3, by rw [hrsi]; exact hle, p5, fun _ ↦ ⟨hrcx, hr8⟩, p6, p7, p8⟩ (by rw [hrsi, hrdx]; omega) (by rw [hrsi, hrdx]; omega)).mono fun _ h ↦ h.imp_left fun ⟨h1, h2, h3⟩ ↦
        ⟨h1, h2, .of (by have := h3; unfold ProverAsm.Statement.RawVec.ReservePostFor at this; rwa [hrsi, hrdx] at this) hla (fun c hc ↦ (p5 c hc).1) fun n hn ↦ by omega⟩
    · obtain rfl : r = 3 := by simpa [c0, Lay.cut, L0] using hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb3.symm.trans hb))
      rw [f.g5]; exact hv.rv
    · have hbE : (c0.envAt k g st.data).base 3 = v.v := (Env.base_eq hb3).trans f.g5
      have e20 : gC [] [] [(3, 0, 20), (3, 8, 21)] (c0.envAt k g st.data) d2 20 = h'.cap := by
        show word d2.dmem ((c0.envAt k g st.data).base 3 + BitVec.ofNat 64 0) = _
        rw [hbE, BitVec.add_zero]; exact word_at hrv.1
      have e21 : gC [] [] [(3, 0, 20), (3, 8, 21)] (c0.envAt k g st.data) d2 21 = h'.ptr := by
        show word d2.dmem ((c0.envAt k g st.data).base 3 + BitVec.ofNat 64 8) = _
        rw [hbE]; exact word_at hrv.2
      have hF : F287 v (h'.ptr, h'.cap.toNat) (gC [] [] [(3, 0, 20), (3, 8, 21)] (c0.envAt k g st.data) d2) d2 :=
        { g5 := f.g5, g18 := f.g18, g34 := f.g34, g20 := e20.trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]), g21 := e21, g22 := f.g22, al8 := hal, room := hC, g3 := f.g3, g4 := f.g4
          has := fun i hi u hu ↦ by
            have hc0 : hd.cap ≠ 0 := fun e' ↦ by rw [e'] at hle; have : v.s ≤ 0 := hle; omega
            have hmem : (hd.ptr, 24 * hd.cap.toNat) ∈ hd.block 24 := by rw [hd_blk hc0]; exact List.mem_singleton_self _
            have := (hby (24 * i + u) (by omega)).trans ((hs0 _ (.inr (.inr ⟨_, hmem, inRange_lt (a := hd.ptr) (by show _ < 24 * hd.cap.toNat; omega)⟩)) noW).trans (by rw [hm0]))
            exact this.trans (hh.has i hi u hu) }
      obtain ⟨b1, b2⟩ := F287.good (k := k) hv _ _ hF hp2
      exact ⟨b1, b2, _, rfl, hF⟩
  · have h1 := isT q2 hl.2.1.1
    have h3 := isF q1 hl.2.1.2.1
    omega
  · have h3 := isF q1 hl.2.1.2.1
    have hc0 : hd.cap ≠ 0 := fun e' ↦ by rw [e'] at h3 hle; have : ¬ 0 - v.s < 2 ^ v.n := h3; omega
    rw [hd_blk hc0] at h
    have fb : Base v (hd.ptr, hd.cap.toNat) g := { g5 := f.g5, g18 := f.g18, g34 := f.g34, g20 := g20, g21 := f.g21, g22 := f.g22, al8 := hh.al8, room := by simp only; omega }
    exact ⟨(hd.ptr, hd.cap.toNat), .inl ⟨_, h.to hx (F20.good hv) hv.F hl e0b fun hp1 hs ↦
      { fb with g3 := f.g3, g4 := f.g4, has := (show HasE v.s (v.out.getD · 0) hd.ptr st.data.dmem by rw [hm0]; exact hh.has).stay hs hle, g40 := place_eval rfl fb }⟩⟩

/-- **What a run returns with.** -/
@[expose] def Out (x : Fx) (v : Cx) (w : BitVec 64 × Nat) (st' : MachineState) : Prop :=
  st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧ (∀ r, calleeSaved r = true → st'.data.regs.get64 r = x.m0.regs.get64 r) ∧ Hp x (blk w) st'.data ∧
    SameOutside x.m0.dmem st'.data.dmem (fun q ↦ x.σ0.own q ∨ scratch x.m0 x.S q ∨ x.Wr q ∨ (x.m0.dmem.get? q).isNone ∨ InRegions x.gv q) ∧
    (WordAt st'.data.dmem v.v 8 w.2 ∧ WordAt st'.data.dmem (v.v + BitVec.ofNat 64 8) 8 w.1.toNat ∧ WordAt st'.data.dmem (v.v + BitVec.ofNat 64 16) 8 (v.s + 2 ^ v.n)) ∧
    (v.s + 2 ^ v.n ≤ w.2 ∧ w.1.toNat % 8 = 0) ∧ HasE (v.s + 2 ^ v.n) (v.C v.n) w.1 st'.data.dmem

/-- **The return.** -/
theorem s271 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c271 (blk w) (F271 v w) g st) : Eventually (step1 Host.exe) (Out x v w) st := by
  have f := h.p
  have hroom := f.room; have hfew := hv.few
  have hsz := (h.hp.size (blk_mem w)).2.1
  simp only at hsz
  refine h.at2.walk hp w271 ⟨trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ?_, trivial⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.leave hv.ok hl.1 (lim := []) hl.2.2 (hv.F.symm ▸ e271) (by decide)
  have hb : (c271.regions g)[3]? = some (g 5, 24) := rfl
  have kn := fun (q : Write) (hq : q ∈ c271.words) (h8 : q.n = 8) (hr : q.r = 3) (ho : q.off + 8 ≤ 24) (hf : ∀ t < 8, findWrite q.r (q.off + t) w271.S0.mem = none) ↦
    h.known hl.1 hq h8 (by rw [hr]; exact hb) ho hf
  have k0 := kn ⟨3, 0, 8, .var 20⟩ (by decide) rfl rfl (by decide) (k271a 0 (by decide))
  have k1 := kn ⟨3, 8, 8, .var 21⟩ (by decide) rfl rfl (by decide) (k271a 1 (by decide))
  have k2 := kn ⟨3, 16, 8, .var 41⟩ (by decide) rfl rfl (by decide) (k271a 2 (by decide))
  rw [show ((Sym.var 20).eval (c271.envAt k g st.data)).toNat = w.2 by rw [gv f.g20, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], f.g5] at k0
  rw [show ((Sym.var 21).eval (c271.envAt k g st.data)).toNat = w.1.toNat from congrArg BitVec.toNat f.g21, f.g5] at k1
  rw [show ((Sym.var 41).eval (c271.envAt k g st.data)).toNat = v.s + 2 ^ v.n by rw [gv f.g41, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], f.g5] at k2
  exact ⟨h1, h2, h3, h4, h6, ⟨by have := k0; simp only [BitVec.add_zero] at this; exact this, k1, k2⟩, ⟨hroom, f.al8⟩, f.has.stay h5 hroom⟩

/-- **The run.** -/
theorem run_all (hp : Placed code k) (hv : Ok' x v) (hh : Hd x v hd) {Sr : Nat} (hres : Runtime.ReserveStopFor AllocAbort pcsReserveSym 24 8 x.rt Sr) (hS : Sr + 128 ≤ x.S)
    (h : HAt x k c0 (hd.block 24) (F0 x v hd) g st) : Eventually (step1 Host.exe) (fun st' ↦ (∃ w, Out x v w st') ∨ SubEnd pcsReserveSym st st') st := by
  have fin := fun {w : BitVec 64 × Nat} {st : MachineState} (h : AtV x k w c20 (F20 v w) st) ↦ show Eventually (step1 Host.exe) (fun st' ↦ ∃ w, Out x v w st') st from
    (s20 hp hv h.choose_spec).bind fun _ h ↦ by
      have last := fun {st : MachineState} (h : AtV x k w c271 (F271 v w) st) ↦ (s271 hp hv h.choose_spec).mono fun _ h ↦ (⟨w, h⟩ : ∃ w, Out x v w _)
      rcases h with ⟨-, h⟩ | h
      · exact last h
      · exact (loop hp hv _ (Nat.zero_add _).symm h).bind fun _ h ↦ last h
  refine (s0 hp hv hh hres hS h).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨w, h1 | h1⟩ | h1
  · exact (fin h1).mono fun _ h ↦ .inl h
  · exact ((s287 hp hv h1.choose_spec).bind fun _ h ↦ fin h).mono fun _ h ↦ .inl h
  · exact .done _ (.inr h1)

end

end

end ProverX64V3Clmul.Whir.ExtendTable
