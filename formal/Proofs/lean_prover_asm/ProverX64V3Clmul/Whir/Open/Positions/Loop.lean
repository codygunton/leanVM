module

public import ProverX64V3Clmul.Whir.Open.Positions.Steps
import all ProverX64V3Clmul.Whir.Open.Positions.Checks
import ProverAsm.Heavy

/-!
# `CutTree::group_positions`: the loop over the leaves

- `s110`: a leaf is done; the next one is known, or all are done. `s114`: the next leaf is written, after the list grew if it was full.
- `r110`: the loop. `s152`: the result is written, and the groups' block is given back.
-/

namespace ProverX64V3Clmul.Whir.Open.Positions

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Commit.CutTreeGroupPositions (code)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.Ntt.Transpose (pcsReserveSym)
open ProverAsm.Statement.TranscriptTier (VecHdr)

set_option Elab.async false

public section

section
variable [Host] {x : Fx} {v : Cx} {k : Nat} {w : Vc} {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
/-- The end of leaf `i`'s group. -/
theorem end_lt [Kraken.Labels] (hv : Ok' x v) {i : Nat} (h : i < v.N) : (v.G (i / 2 ^ v.c) + 1) * 2 ^ v.c < 2 ^ 64 := hv.end_ _ (div_lt h)

omit [Host] in
theorem mul_split (a K : Nat) : (a + 1) * K = a * K + K := by rw [Nat.add_mul, Nat.one_mul]

/-- **The next leaf's group is known**: its first leaf. -/
theorem s133 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c133 (w.new v) (F133 v w) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtV x k v w c114 (F114 v w) st') st := by
  have f := h.p
  have hfw := few_ hv
  have he := end_lt hv f.lN
  have e1 := mul_split (v.G (w.len / 2 ^ v.c)) (2 ^ v.c)
  have m0 := readN (A := c133) (k := k) (g := g) (r := 3) rfl f.g30 f.hasG (div_lt f.lN)
  have l0 : lo.eval (c133.envAt k g st.data) = BitVec.ofNat 64 (v.G (w.len / 2 ^ v.c) * 2 ^ v.c) := nv_shlv m0 (gv f.g19) hv.c
  have l1 : up.eval (c133.envAt k g st.data) = BitVec.ofNat 64 ((v.G (w.len / 2 ^ v.c) + 1) * 2 ^ v.c) := nv_shlv (nv_add m0 (nv_lit 1)) (gv f.g19) hv.c
  have q := nv_lt l0 l1 (by omega) (by omega)
  refine h.at2.walk hp w133 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · exact ⟨_, h.to hv.ok (F114.good hv w) hv.F hl e133 fun hp1 hs ↦
      { g5 := f.g5, g18 := f.g18, g34 := f.g34, g20 := f.g20, g21 := f.g21, hasG := keep0 hv (gb_mem v w) hs f.hasG, g19 := f.g19, g23 := f.g23, g24 := f.g24, g25 := f.g25, g29 := f.g29,
        al8 := f.al8, ne := f.ne, le := f.le, hasU := f.hasU.keep hs (vb_mem v w) f.le fun _ _ ↦ noW, lN := f.lN
        g32 := l0.trans (num_eq (by unfold Cx.U; rw [f.m0]; rfl)), g27 := l1
        g28 := (gq' (n := 8) f.g28).trans (congrArg (v.gp + BitVec.ofNat 64 ·) (by omega)) }⟩
  · have := isF q hl.2.1.2.1; omega
  · have := isF q hl.2.1.2.1; omega

/-- **A leaf is done**: the next one is known, or all are done. -/
theorem s110 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c110 (w.new v) (F110 v w) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtV x k v w c152 (F152 v w) st' ∨ AtV x k v w c114 (F114 v w) st') st := by
  have f := h.p
  have hfw := few_ hv
  have h1 := f.l0; have h2 := f.lN; have h3 := hv.cap
  have hj := div_lt (v := v) (i := w.len - 1) (by omega)
  have he := end_lt hv (i := w.len - 1) (by omega)
  have e1 := mul_split (v.G ((w.len - 1) / 2 ^ v.c)) (2 ^ v.c)
  have hU := U_lt v (w.len - 1)
  have hst := div_step hfw.2.2 f.l0
  have hdm := Nat.div_add_mod w.len (2 ^ v.c)
  have hmod := Nat.mod_lt (w.len - 1) hfw.2.2
  have hU' : v.U (w.len - 1) = v.G ((w.len - 1) / 2 ^ v.c) * 2 ^ v.c + (w.len - 1) % 2 ^ v.c := rfl
  have hgp := gp_lt h.hp (gb_mem v w)
  have q1 := nv_not (nv_lt (E := c110.envAt k g st.data) (gv f.g26) (gv f.g27) (by omega) he)
  have q2 := addr_eq (E := c110.envAt k g st.data) (a := .var 28) (b := .var 29) f.g28 f.g29 (by omega) (by omega)
  refine h.at2.walk hp w110 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ?_, fun st' hl ↦ ?_, fun st' hl ↦ .done _ ?_, trivial⟩
  · have c1 := isT q1 hl.2.1.2.1
    have c2 := isT q2 hl.2.1.1
    obtain ⟨d1, d2⟩ := hst.2 (by omega)
    have hN : w.len = v.N := by
      unfold Cx.N
      rw [d1, d2, show (w.len - 1) / 2 ^ v.c + 1 = v.gs.length by omega, Nat.mul_comm] at hdm
      omega
    exact .inl ⟨_, h.to hv.ok (F152.good hv w) hv.F hl e110a fun hp1 hs ↦
      { g5 := f.g5, g18 := f.g18, g34 := f.g34, g20 := f.g20, g21 := f.g21, hasG := keep0 hv (gb_mem v w) hs f.hasG, g19 := f.g19, g23 := f.g23, g24 := f.g24, g25 := f.g25, g29 := f.g29,
        al8 := f.al8, ne := f.ne, le := f.le, hasU := f.hasU.keep hs (vb_mem v w) f.le fun _ _ ↦ noW, lN := hN }⟩
  · have c1 := isT q1 hl.2.1.2.1
    have c2 := isF q2 hl.2.1.1
    obtain ⟨d1, d2⟩ := hst.2 (by omega)
    have hN : w.len < v.N := by
      have h4 : (w.len / 2 ^ v.c + 1) * 2 ^ v.c ≤ v.gs.length * 2 ^ v.c := Nat.mul_le_mul_right _ (by omega)
      unfold Cx.N
      rw [mul_split, Nat.mul_comm (w.len / 2 ^ v.c)] at h4
      omega
    exact (s133 hp hv (h.to hv.ok (F133.good hv w) hv.F hl e110b fun hp1 hs ↦
      { g5 := f.g5, g18 := f.g18, g34 := f.g34, g20 := f.g20, g21 := f.g21, hasG := keep0 hv (gb_mem v w) hs f.hasG, g19 := f.g19, g23 := f.g23, g24 := f.g24, g25 := f.g25, g29 := f.g29,
        al8 := f.al8, ne := f.ne, le := f.le, hasU := f.hasU.keep hs (vb_mem v w) f.le fun _ _ ↦ noW, lN := hN, m0 := d2, g28 := by rw [d1]; exact f.g28, g30 := by rw [d1]; exact f.g28 })).mono
      fun _ h ↦ .inr h
  · have c1 := isF q1 hl.2.1.1
    obtain ⟨d1, d2⟩ := hst.1 (by omega)
    have hN : w.len < v.N := by
      have h4 : (w.len / 2 ^ v.c + 1) * 2 ^ v.c ≤ v.gs.length * 2 ^ v.c := Nat.mul_le_mul_right _ (by omega)
      unfold Cx.N
      rw [mul_split, Nat.mul_comm (w.len / 2 ^ v.c)] at h4
      omega
    exact .inr ⟨_, h.to hv.ok (F114.good hv w) hv.F hl e110c fun hp1 hs ↦
      { g5 := f.g5, g18 := f.g18, g34 := f.g34, g20 := f.g20, g21 := f.g21, hasG := keep0 hv (gb_mem v w) hs f.hasG, g19 := f.g19, g23 := f.g23, g24 := f.g24, g25 := f.g25, g29 := f.g29,
        al8 := f.al8, ne := f.ne, le := f.le, hasU := f.hasU.keep hs (vb_mem v w) f.le fun _ _ ↦ noW, lN := hN
        g32 := (gv (E := c110.envAt k g st.data) f.g26).trans (num_eq (by rw [hU']; unfold Cx.U; rw [d1, d2]; omega)), g27 := by rw [d1]; exact f.g27, g28 := by rw [d1]; exact f.g28 }⟩

/-- **The next leaf is written.** -/
theorem s106 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c106 (w.new v) (F106 v w) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtV x k v { w with len := w.len + 1 } c110 (F110 v { w with len := w.len + 1 }) st') st := by
  have f := h.p
  have hU := U_lt v w.len
  have he := end_lt hv f.lN
  have hlt := f.lt
  have hg := gb_mem v w
  have hvb := vb_mem v w
  refine h.at2.walk hp w106 ⟨trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ⟨_, h.to hv.ok (F110.good hv { w with len := w.len + 1 }) hv.F hl e106 fun hp1 hs ↦ ?_⟩, trivial⟩
  have hpt : Part (w.vp, 8 * w.cap) (g 31) 8 := ⟨8 * w.len, f.g31, by show 8 * w.len + 8 ≤ 8 * w.cap; omega, by decide⟩
  exact { g5 := f.g5, g18 := f.g18, g34 := f.g34, g20 := f.g20, g21 := f.g21, hasG := f.hasG.keep hs hg hv.cap (offW h.hp hg hvb f.ne (r := 3) rfl hpt (Nat.le_refl _)), g19 := f.g19
          g23 := f.g23, g24 := f.g24, g25 := nv_add (gv f.g25) (nv_lit 1), g29 := f.g29, al8 := f.al8, ne := f.ne, le := hlt
          hasU := f.hasU.push h.hp hvb hlt hl.1 (r := 3) rfl f.g31 hs f106 (gv f.g32) (by omega)
          l0 := Nat.succ_pos _, lN := f.lN, g26 := f.g26, g27 := f.g27, g28 := f.g28 }

/-- There is room for the next leaf. -/
theorem s128 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c128 (w.new v) (F128 v w) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtV x k v { w with len := w.len + 1 } c110 (F110 v { w with len := w.len + 1 }) st') st := by
  have f := h.p
  refine h.at2.walk hp w128 ⟨trivial, trivial⟩ ⟨fun st' hl ↦ s106 hp hv (h.to hv.ok (F106.good hv w) hv.F hl e128 fun hp1 hs ↦ ?_), trivial⟩
  exact { g5 := f.g5, g18 := f.g18, g34 := f.g34, g20 := f.g20, g21 := f.g21, hasG := keep0 hv (gb_mem v w) hs f.hasG, g19 := f.g19, g23 := f.g23, g24 := f.g24, g25 := f.g25, g29 := f.g29,
          al8 := f.al8, ne := f.ne, le := f.le, hasU := f.hasU.keep hs (vb_mem v w) f.le fun _ _ ↦ noW, lN := f.lN, g32 := f.g32, g27 := f.g27, g28 := f.g28, lt := f.lt
          g26 := nv_add (gv f.g32) (nv_lit 1), g31 := gp8 f.g24 (gv f.g25) }

/-- **The next leaf goes to the list**, after the list grew if it was full; or the growth was refused. -/
theorem s114 (hp : Placed code k) (hv : Ok' x v) {Sr : Nat} (hres : Runtime.ReserveStopFor Runtime.AllocAbort pcsReserveSym 8 8 x.rt Sr) (hSr : Sr + 128 ≤ x.S) (hl0 : 0 < w.len)
    (h : HAt x k c114 (w.new v) (F114 v w) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ w' : Vc, w'.len = w.len + 1 ∧ AtV x k v w' c110 (F110 v w') st') ∨ SubEnd pcsReserveSym st st') st := by
  have f := h.p
  have hle := f.le
  have hg := gb_mem v w
  have hvb := vb_mem v w
  have hcap := (h.hp.size hvb).2.1
  simp only at hcap
  have hU := U_lt v w.len
  have he := end_lt hv f.lN
  have hfw := few_ hv
  have q := nv_not (nv_eq (E := c114.envAt k g st.data) (gv f.g25) (gv f.g23) (by omega) (by omega))
  have hge := Nat.le_refl w.len
  refine At2.walkReach hp h.at2 w114 ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl _ ↦ ?_, fun st1 hl hr ↦ ?_, trivial⟩
  · have e := isT q hl.2.1.1
    exact (s106 hp hv (h.to hv.ok (F106.good hv w) hv.F hl e114a fun hp1 hs ↦
      { g5 := f.g5, g18 := f.g18, g34 := f.g34, g20 := f.g20, g21 := f.g21, hasG := keep0 hv hg hs f.hasG, g19 := f.g19, g23 := f.g23, g24 := f.g24, g25 := f.g25, g29 := f.g29,
        al8 := f.al8, ne := f.ne, le := f.le, hasU := f.hasU.keep hs hvb f.le fun _ _ ↦ noW, lN := f.lN, g32 := f.g32, g27 := f.g27, g28 := f.g28, lt := by omega
        g26 := nv_add (gv f.g32) (nv_lit 1), g31 := gp8 f.g24 (gv f.g25) })).mono fun _ h ↦ .inl ⟨_, rfl, h⟩
  · have hlc : w.len = w.cap := Decidable.not_not.mp (isF q hl.2.1.1)
    have hx := hv.ok
    have hS : Sr + x.F ≤ x.S := by rw [hv.F]; exact hSr
    have hr' := h.rsp hl.1 r114a
    have hb0 : (c114.regions g)[0]? = some (g 17, 136) := rfl
    have hbE : (c114.envAt k g st.data).base 0 = g 17 := Env.base_eq hb0
    have hrdi : reg st1.data .rdi = g 17 + BitVec.ofNat 64 8 := (hl.1.regs .rdi _ r114b).trans (eval_ptr (env := c114.envAt k g st.data) hb0 8)
    have hrsi : (reg st1.data .rsi).toNat = w.len := by
      rw [show reg st1.data .rsi = _ from hl.1.regs .rsi _ r114c, gv (E := c114.envAt k g st.data) f.g25, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have n1 : nx.eval (c114.envAt k g st.data) = BitVec.ofNat 64 (v.U w.len + 1) := nv_add (gv f.g32) (nv_lit 1)
    have hrdx : (reg st1.data .rdx).toNat = (v.G (w.len / 2 ^ v.c) + 1) * 2 ^ v.c - v.U w.len := by
      have g27 : (Sym.var 27).eval (c114.envAt k g st.data) = _ := gv f.g27
      rw [show reg st1.data .rdx = _ from hl.1.regs .rdx _ r114d, nv_ite (nv_lt g27 n1 he (by omega)) (nv_add (nv_lit 0) (nv_lit 1)) (nv_add (nv_sub g27 n1 (by omega)) (nv_lit 1)),
        ite_eq_right (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have hsum : w.len + ((v.G (w.len / 2 ^ v.c) + 1) * 2 ^ v.c - v.U w.len) ≤ v.N := by
      have h4 : (w.len / 2 ^ v.c + 1) * 2 ^ v.c ≤ v.gs.length * 2 ^ v.c := Nat.mul_le_mul_right _ (div_lt f.lN)
      have hdm := Nat.div_add_mod w.len (2 ^ v.c)
      have hmod := Nat.mod_lt w.len hfw.2.2
      unfold Cx.N Cx.U
      rw [mul_split, Nat.mul_comm (w.len / 2 ^ v.c)] at h4
      rw [mul_split]
      omega
    have hNf := hv.few
    have hc64 : (BitVec.ofNat 64 w.cap).toNat = w.cap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have w23 := h.known hl.1 (w := ⟨0, 8, 8, .var 23⟩) (by decide) rfl hb0 (by decide) k114a
    have w24 := h.known hl.1 (w := ⟨0, 16, 8, .var 24⟩) (by decide) rfl hb0 (by decide) k114b
    rw [gv (E := c114.envAt k g st.data) f.g23] at w23
    rw [show (Sym.var 24).eval (c114.envAt k g st.data) = w.vp from f.g24] at w24
    have w24' : WordAt st1.data.dmem (g 17 + BitVec.ofNat 64 8 + 8#64) 8 w.vp.toNat := by rw [add16]; exact w24
    have hfb := hx.frameB h.at2.fixed (i := 8) (by rw [hv.F]; decide)
    have hfx := hx.fb h.at2.fixed
    have hrs := hx.rsp
    have ha := fun q (hq : InRange (g 17 + BitVec.ofNat 64 8) 16 q) ↦ h.frame_rng hx hr' (Sg := Sr) hS (o := 8) (n := 16) (by decide) (by rw [hv.F]; decide) hq
    have hRk : HeapWalk.Regs x c114 [v.gb] g := h.regs.noblk rfl
    have hkk : ∀ y, y ∈ [v.gb] ↔ y ∈ w.new v ∧ y ≠ (w.vp, 8 * w.cap) := fun y ↦ by
      have := f.ne
      simp only [Vc.new, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro rfl; exact ⟨.inr rfl, this⟩
      · rintro ⟨h | h, h'⟩
        · exact absurd h h'
        · exact h
    have hpc : Stop.Ok (c114.envAt k g st.data) k st1 (.call pcsReserveSym 128) := by rw [l114]; exact hl.2.2
    have H := SubEnd.of hpc.1 (h.reserve hx hl.1 hpc (B := c128) hres hS r114a hrdi (by unfold NoWrap; rw [hfb.2]; have := hv.F; omega) ha
      (hd := ⟨BitVec.ofNat 64 w.cap, w.vp⟩) ⟨w23, w24'⟩
      (fun e ↦ by have := congrArg BitVec.toNat e; rw [hc64] at this; simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.zero_mod] at this; omega)
      (by rw [hrsi, hc64]; omega) (by rw [hrdx]; omega) (by rw [hrsi, hrdx, hc64]; omega) (by rw [hrsi, hrdx]; omega)
      (by rw [show reg st1.data .rcx = _ from hl.1.regs .rcx _ r114e]; rfl) (by rw [show reg st1.data .r8 = _ from hl.1.regs .r8 _ r114f]; rfl)
      (c := (w.vp, 8 * w.cap)) (by rw [hc64]) hvb hkk hRk rfl (σ := []) (res := []) (resM := [(0, 8, 23), (0, 16, 24)]) (lim := []) (hv.F.symm ▸ e114b)
      (P' := fun new' g' d ↦ ∃ w' : Vc, w'.len = w.len ∧ new' = w'.new v ∧ F128 v w' g' d) fun d2 h' hp2 hrv hge' hlt' hal hne hby hsm hs1 ↦ ?_)
    · refine H.bind fun st2 h2 ↦ h2.elim (fun ⟨new', h2⟩ ↦ ?_) fun h2 ↦ .done _ (.inr (h2.pre hr))
      obtain ⟨w', e1, rfl, f2⟩ := h2.p
      exact (s128 hp hv (HAt.imp h2 fun _ ↦ f2)).mono fun _ h ↦ .inl ⟨_, by show w'.len + 1 = _; rw [e1], h⟩
    · rw [hrsi] at hge' hby
      rw [hrdx] at hge'
      have g23 : gC [] [] [(0, 8, 23), (0, 16, 24)] (c114.envAt k g st.data) d2 23 = h'.cap := by
        show word d2.dmem ((c114.envAt k g st.data).base 0 + BitVec.ofNat 64 8) = _
        rw [hbE]; exact word_at hrv.1
      have g24 : gC [] [] [(0, 8, 23), (0, 16, 24)] (c114.envAt k g st.data) d2 24 = h'.ptr := by
        show word d2.dmem ((c114.envAt k g st.data).base 0 + BitVec.ofNat 64 16) = _
        rw [hbE, ← add16]; exact word_at hrv.2
      have hU1 : Has w.len v.U w.vp st1.data := f.hasU.keep hs1 hvb f.le fun _ _ ↦ noW
      have hF : F128 v ⟨h'.ptr, h'.cap.toNat, w.len⟩ (gC [] [] [(0, 8, 23), (0, 16, 24)] (c114.envAt k g st.data) d2) d2 :=
        { g5 := f.g5, g18 := f.g18, g34 := f.g34, g20 := f.g20, g21 := f.g21
          hasG := f.hasG.keep hsm (List.mem_singleton_self _) hv.cap fun q hq hW ↦ by
            rcases hW with hW | hW | hW
            · exact noW hW
            · exact (hx.base_off (h.hp.byte hg hq).2).1 (ha q hW).1
            · exact h.hp.off hg hvb f.ne hq hW
          g19 := f.g19, g23 := g23.trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]), g24 := g24, g25 := f.g25, g29 := f.g29, al8 := hal, ne := hne _ (List.mem_singleton_self _)
          le := by show w.len ≤ h'.cap.toNat; omega
          hasU := fun j hj ↦ (word_moved fun t ht ↦ by rw [shift_add, shift_add]; exact hby _ (by show _ < 8 * w.len; have : j < w.len := hj; omega)).trans (hU1 j hj)
          lN := f.lN, g32 := f.g32, g27 := f.g27, g28 := f.g28, lt := by show w.len < h'.cap.toNat; omega }
      exact ⟨(F128.good (k := k) hv ⟨h'.ptr, h'.cap.toNat, w.len⟩ _ _ hF hp2).1, fun _ h ↦ absurd h List.not_mem_nil, ⟨h'.ptr, h'.cap.toNat, w.len⟩, rfl, rfl, hF⟩

/-- **The loop.** -/
theorem r110 (hp : Placed code k) (hv : Ok' x v) {Sr : Nat} (hres : Runtime.ReserveStopFor Runtime.AllocAbort pcsReserveSym 8 8 x.rt Sr) (hSr : Sr + 128 ≤ x.S) :
    ∀ m (w : Vc) st, v.N - w.len ≤ m → AtV x k v w c110 (F110 v w) st → Eventually (step1 Host.exe) (fun st' ↦ (∃ w : Vc, AtV x k v w c152 (F152 v w) st') ∨ SubEnd pcsReserveSym st st') st :=
  fun m w st hm ⟨g, h⟩ ↦ SubEnd.bind (s110 hp hv h) fun st2 h2 ↦ h2.elim (fun h2 ↦ .done _ (.inl ⟨_, h2⟩)) fun ⟨g2, h2⟩ ↦ by
    have hlt := h2.p.lN
    match m with
    | 0 => omega
    | m + 1 => exact SubEnd.bind2 (s114 hp hv hres hSr h.p.l0 h2) fun st3 ⟨w', e, h3⟩ ↦ r110 hp hv hres hSr m w' st3 (by omega) h3

/-! ## The return -/

/-- **The return**, with the result's three words, and the groups' block given back. -/
theorem s152 (hp : Placed code k) (hv : Ok' x v) {Sf : Nat} (hfree : FreeSpec x.rt Sf) (hSf : Sf ≤ x.S) (h : HAt x k c152 (w.new v) (F152 v w) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧ (∀ r, calleeSaved r = true → st'.data.regs.get64 r = x.m0.regs.get64 r) ∧
      Hp x [(w.vp, 8 * w.cap)] st'.data ∧ SameOutside x.m0.dmem st'.data.dmem (fun q ↦ x.σ0.own q ∨ scratch x.m0 x.S q ∨ x.Wr q ∨ (x.m0.dmem.get? q).isNone ∨
        ProverAsm.Statement.Commit.X64.InRegions x.gv q) ∧
      WordAt st'.data.dmem v.r 8 w.cap ∧ WordAt st'.data.dmem (v.r + BitVec.ofNat 64 8) 8 w.vp.toNat ∧ WordAt st'.data.dmem (v.r + BitVec.ofNat 64 16) 8 v.N ∧
      Has v.N v.U w.vp st'.data) st := by
  have f := h.p
  have hg := gb_mem v w
  have hvb := vb_mem v w
  have hn := hv.n0; have hc := hv.cap
  have hcap := (h.hp.size hvb).2.1
  have hgc := (h.hp.size hg).2.1
  have hle := f.le
  simp only [Cx.gb] at hcap hgc
  have q := nv_not (nv_eq (E := c152.envAt k g st.data) (gv f.g20) (nv_lit 0) (by omega) (by decide))
  refine h.at2.walk hp w152 ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · have hkk : ∀ y, y ∈ [(w.vp, 8 * w.cap)] ↔ y ∈ w.new v ∧ y ≠ v.gb := fun y ↦ by
      have := f.ne
      simp only [Vc.new, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro rfl; exact ⟨.inl rfl, fun e ↦ this e.symm⟩
      · rintro ⟨h | h, h'⟩
        · exact h
        · exact absurd h h'
    refine (h.tailFree hv.ok hl.1 hl.2.2 hfree hSf hg ((hl.1.regs .rdi _ r152).trans f.g21) hkk (lim := [(3, 0, 24)]) (hv.F.symm ▸ e152)).mono fun st2 ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ?_
    have hg5 : g 5 = v.r := f.g5
    have e23 : ((Sym.var 23).eval (c152.envAt k g st.data)).toNat = w.cap := by rw [gv f.g23, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have e24 : ((Sym.var 24).eval (c152.envAt k g st.data)).toNat = w.vp.toNat := congrArg BitVec.toNat f.g24
    have e25 : ((Sym.var 25).eval (c152.envAt k g st.data)).toNat = v.N := by rw [gv f.g25, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), f.lN]
    have w0 := HAt.wroteW hl.1 (r := 3) (o := 0) (sz := 24) (b := g 5) rfl (by decide) f152a
    have w1 := HAt.wroteW hl.1 (r := 3) (o := 8) (sz := 24) (b := g 5) rfl (by decide) f152b
    have w2 := HAt.wroteW hl.1 (r := 3) (o := 16) (sz := 24) (b := g 5) rfl (by decide) f152c
    rw [e23, hg5] at w0
    rw [e24, hg5] at w1
    rw [e25, hg5] at w2
    have tr : ∀ {o n : Nat}, o + 8 ≤ 24 → WordAt st1.data.dmem (v.r + BitVec.ofNat 64 o) 8 n → WordAt st2.data.dmem (v.r + BitVec.ofNat 64 o) 8 n := fun {o n} ho hw ↦ by
      have e : ∀ i < 8, st2.data.dmem.get? (v.r + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = st1.data.dmem.get? (v.r + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦
        h6 _ (.inr (.inl (by rw [shift_add]; exact hv.r.2.2 _ (by omega)))) id
      exact ⟨fun i hi ↦ by rw [e i hi]; exact hw.1 i hi, (wordOf_congr e).trans hw.2⟩
    refine ⟨h1, h2, h3, h4, h7, by have := tr (by decide) w0; rwa [BitVec.add_zero] at this, tr (by decide) w1, tr (by decide) w2, ?_⟩
    rw [← f.lN]
    exact f.hasU.keep h5 (List.mem_singleton_self _) f.le (offWr hv.ok h.hp hvb (r := 3) rfl (hg5 ▸ hv.r) (Nat.le_refl _))
  · have := isF q hl.2.1.1; omega

end

end

end ProverX64V3Clmul.Whir.Open.Positions
