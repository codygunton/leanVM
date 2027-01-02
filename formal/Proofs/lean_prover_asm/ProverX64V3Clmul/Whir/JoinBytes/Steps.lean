module

public import ProverX64V3Clmul.Whir.JoinBytes.Facts
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Grow
import all ProverX64V3Clmul.Whir.JoinBytes.Checks
import ProverAsm.Heavy

/-!
# `Vec<u8>::from_iter` of the opening's tokens: the loop

One turn pushes one byte: `s217` and `s259` make room, `s152` writes it; `s160` frees a token whose bytes are read, and `s175`, `s178` go to the one before. `loop`: from the loop's head to `F194`, when no token is left.
-/

namespace ProverX64V3Clmul.Whir.JoinBytes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Std.SpecFromIterNestedFromIter (code)
open ProverX64V3Clmul.Ntt.Transpose (pcsReserveSym)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverX64V3Clmul.Whir.Open (inLim_win)

set_option Elab.async false

public section

theorem sym217 : ("_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1Q7I9Pn6ABD_14pcs_x86v3clmul" : Label) = pcsReserveSym := by decide +kernel

theorem l217 : w217.S2.reg .rdx = some adS := a217

section
variable [Host] {x : Fx} {v : Cx} {i j c k : Nat} {p : BitVec 64} {xs : List UInt8} {g : Nat → BitVec 64} {st : MachineState}

local notation "Ev" => Eventually (step1 Host.exe)

omit [Host] in
/-- The bytes of a block that a step does not write. -/
theorem blkS [Kraken.Labels] {new : List (BitVec 64 × Nat)} {d d' : DataMem} {W : BitVec 64 → Prop} (hs : Same x new d d' W) {y : BitVec 64 × Nat} (hy : y ∈ new) {q : BitVec 64} (hq : InRange y.1 y.2 q) (hW : ¬ W q) :
    d'.get? q = d.get? q := hs q (.inr (.inr ⟨y, hy, hq⟩)) hW

omit [Host] in
theorem same_all [Kraken.Labels] {new : List (BitVec 64 × Nat)} {d d' : DataMem} {env : Env} (hs : Same x new d d' (InLim env [])) : ∀ y ∈ new, ∀ q, InRange y.1 y.2 q → d'.get? q = d.get? q :=
  fun _ hy _ hq ↦ blkS hs hy hq noW

omit [Host] in
/-- **The regions of a cut, when a block goes** that none of them is a part of. -/
theorem regs_less [Kraken.Labels] {A : Cut2} {new kp : List (BitVec 64 × Nat)} (h : Regs x A new g) (hk : ∀ r b n, r ≠ 0 → r ∈ A.born → (A.regions g)[r]? = some (b, n) → In x.Wr b n ∨ Bl kp b n) : Regs x A kp g :=
  ⟨h.fr, h.lo, h.dirty, h.bound, fun r b n h0 hb ↦ (h.get r b n h0 hb).imp_right fun h1 ↦ ⟨h1.1, hk r b n h0 h1.1 hb⟩, h.sep⟩

theorem s259 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c259 ((p, c) :: old v.a (i + 1)) (F259 x v i j p c xs) g st) :
    Ev (fun st' ↦ ∃ g', HAt x k c152 ((p, c) :: old v.a (i + 1)) (F152 x v i j p c xs) g' st') st := by
  have f := h.p
  refine h.at2.walk hp w259 ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ .done _ ⟨_, h.to hv.ok (F152.good hv) hv.F hl e259 fun _ hs ↦ ?_⟩, trivial⟩
  exact { toCo := f.toCo.keep (fun _ h ↦ h) (same_all hs) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          hi := f.hi, hj := f.hj, g30 := f.g30, g26 := f.g26, g27 := f.g27, g29 := f.g29, g28 := f.g28, g36 := f.g36, lt := f.lt
          g37 := (ChunkWalk.add64 _ _).trans (congrArg₂ (· + ·) f.g23 f.g25) }

/-- **The byte is written.** -/
theorem s152 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c152 ((p, c) :: old v.a (i + 1)) (F152 x v i j p c xs) g st) :
    Ev (fun st' ↦ ∃ g', HAt x k c160 ((p, c) :: old v.a (i + 1)) (F160 x v i (j + 1) p c (xs ++ [(tk v.a i).2.getD j 0])) g' st') st := by
  have f := h.p
  have hm : (p, c) ∈ (p, c) :: old v.a (i + 1) := List.mem_cons_self
  have hsz := (h.hp.size hm).2.2.2
  have hlt := f.lt
  simp only at hsz
  have hb : ((c152.envAt k g st.data).regions)[3]? = some (g 37, 1) := rfl
  have hbl : Part (p, c) (g 37) 1 := ⟨xs.length, f.g37, by show xs.length + 1 ≤ c; omega, by decide⟩
  refine h.at2.walk hp w152 ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ .done _ ⟨_, h.to hv.ok (F160.good hv) hv.F hl e152 fun _ hs ↦ ?_⟩, trivial⟩
  have hk : ∀ y ∈ old v.a (i + 1), ∀ q, InRange y.1 y.2 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun y hy q hq ↦
    blkS hs (List.mem_cons_of_mem _ hy) hq (offW h.hp (List.mem_cons_of_mem _ hy) hm (f.ne y hy) hb hbl (Nat.le_refl _) q hq)
  have hn : (Sym.bin .add .W64 (.var 25) (.lit 1)).eval (c152.envAt k g st.data) = BitVec.ofNat 64 (xs.length + 1) := nv_add (gv f.g25) (nv_lit 1)
  have hw : st1.data.dmem.get? (p + BitVec.ofNat 64 xs.length) = some ((tk v.a i).2.getD j 0) := by
    have := hl.1.mem 3 (g 37) 1 rfl 0 (by decide)
    rw [BitVec.add_zero, memByte, m152, f.g37] at this
    exact this.trans (congrArg some ((trunc_byte _).trans f.g36))
  exact {
    g5 := f.g5, g18 := f.g18, g19 := f.g19, g20 := f.g20, g21 := f.g21, g23 := f.g23, g24 := f.g24, g25 := hn.trans (by rw [List.length_append]; rfl), ne := f.ne
    held := fun y hy q hq ↦ (hk y hy q hq).trans (f.held y hy q hq)
    out := push_bytes f.out (fun t ht ↦ blkS hs hm (inRange_lt (by show t < c; omega)) fun hq ↦ by
      obtain ⟨u, -, hu, e⟩ := inLim_win hq hb (by unfold NoWrap; rw [f.g37, toNat_add_ofNat _ _ (by omega)]; omega) (Nat.le_refl _)
      rw [f.g37, shift_add] at e
      have := (addr_inj (by omega) (by omega)).mp e
      omega) hw
    le := by rw [List.length_append]; exact hlt
    hi := f.hi, hj := f.hj, g30 := f.g30, g26 := f.g26, g27 := f.g27, g29 := f.g29, g28 := f.g28 }

/-- **There is room for the next byte**, or the vector grows. -/
theorem s217 (hp : Placed code k) (hv : Ok' x v) {Sr : Nat} (hres : Runtime.ReserveStopFor Runtime.AllocAbort pcsReserveSym 1 1 x.rt Sr) (hSr : Sr + 256 ≤ x.S) (hj : j < (tk v.a i).2.length)
    (hx : xs = part v.a i j) (h0 : 0 < c) (h : HAt x k c217 ((p, c) :: old v.a (i + 1)) (F160 x v i j p c xs) g st) :
    Ev (fun st' ↦ (∃ p c g', 0 < c ∧ HAt x k c152 ((p, c) :: old v.a (i + 1)) (F152 x v i j p c xs) g' st') ∨ SubEnd pcsReserveSym st st') st := by
  have f := h.p
  have hle := f.le
  have hm : (p, c) ∈ (p, c) :: old v.a (i + 1) := List.mem_cons_self
  have hsz := (h.hp.size hm).2.1
  simp only at hsz
  have hfew := hv.few
  have hpl := part_le f.hi (Nat.le_of_lt hj)
  rw [← hx] at hpl
  have hbd := tk_bound hv h.hp f.hi
  have q := nv_eq (E := c217.envAt k g st.data) (gv f.g25) (gv f.g24) (by omega) (by omega)
  have h27 : (Sym.bin .add .W64 (.var 27) (.lit 1)).eval (c217.envAt k g st.data) = (tk v.a i).1.ptr + BitVec.ofNat 64 (j + 1) := gq f.g27
  have h36 : byteOf ((byS 3).eval (c217.envAt k g st.data)) 0 = (tk v.a i).2.getD j 0 := read_byte (A := c217) (r := 3) (b := g 27) rfl (by rw [f.g27]; exact token_byte hv f.toCo f.hi hj)
  refine At2.walkReach hp h.at2 w217 ⟨trivial, rfl, rfl, trivial⟩ ⟨fun st1 hl _ ↦ .done _ (.inl ⟨p, c, _, h0, h.to hv.ok (F152.good hv) hv.F hl e217 fun _ hs ↦ ?_⟩), fun st1 hl _ ↦ ?_, fun st1 hl hr ↦ ?_, trivial⟩
  · have hc := isT (nv_not q) hl.2.1.1
    exact { toCo := f.toCo.keep (fun _ h ↦ h) (same_all hs) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            hi := f.hi, hj := hj, g30 := f.g30, g26 := f.g26, g27 := h27, g29 := f.g29, g28 := f.g28, g36 := h36, lt := by omega
            g37 := (ChunkWalk.add64 _ _).trans (congrArg₂ (· + ·) f.g23 f.g25) }
  · exact absurd (f.g26.symm.trans (isT (ev0 (.var 26)) hl.2.1.1)) (hv.toks i f.hi).1
  · have hc : xs.length = c := Decidable.not_not.mp (isF (nv_not q) hl.2.1.2.1)
    have hxo := hv.ok
    have hS : Sr + x.F ≤ x.S := by rw [hv.F]; exact hSr
    have hr' := h.rsp hl.1 r217.1
    have hb0 : (c217.regions g)[0]? = some (g 17, 264) := rfl
    have hbE : (c217.envAt k g st.data).base 0 = g 17 := Env.base_eq hb0
    have hrdi : reg st1.data .rdi = g 17 + BitVec.ofNat 64 56 := (hl.1.regs .rdi _ r217.2.1).trans (eval_ptr (env := c217.envAt k g st.data) hb0 56)
    have hrsi : (reg st1.data .rsi).toNat = c := by
      rw [show reg st1.data .rsi = _ from hl.1.regs .rsi _ r217.2.2.1, gv (E := c217.envAt k g st.data) f.g25, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hc]
    have hrdx : (reg st1.data .rdx).toNat = (tk v.a i).2.length - j := by
      have e1 : lfS.eval (c217.envAt k g st.data) = BitVec.ofNat 64 ((tk v.a i).2.length - (j + 1)) := sub_addr (a := .var 29) f.g29 h27 (by omega)
      have e2 : nxS.eval (c217.envAt k g st.data) = BitVec.ofNat 64 ((tk v.a i).2.length - (j + 1) + 1) := by
        show (if (SBool.cmp .addC .W64 (.lit 0) lfS).eval (c217.envAt k g st.data) = true then _ else _) = _
        rw [carry0, ite_eq_right (by decide)]
        exact nv_add e1 (nv_lit 1)
      have e3 : adS.eval (c217.envAt k g st.data) = BitVec.ofNat 64 ((tk v.a i).2.length - j) :=
        (nv_ite (nv_eq e2 (nv_lit 0) (by omega) (by decide)) (nv_lit _) e2).trans (num_eq (by rw [ite_eq_right (by omega)]; omega))
      rw [show reg st1.data .rdx = _ from hl.1.regs .rdx _ l217, e3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hc64 : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have w24 := h.known hl.1 (w := ⟨0, 56, 8, .var 24⟩) (by decide) rfl hb0 (by decide) fun t ht ↦ (k217 t ht).1
    have w23 := h.known hl.1 (w := ⟨0, 64, 8, .var 23⟩) (by decide) rfl hb0 (by decide) fun t ht ↦ (k217 t ht).2
    rw [gv (E := c217.envAt k g st.data) f.g24] at w24
    rw [show (Sym.var 23).eval (c217.envAt k g st.data) = p from f.g23] at w23
    have w23' : WordAt st1.data.dmem (g 17 + BitVec.ofNat 64 56 + 8#64) 8 p.toNat := by rw [show (8#64) = BitVec.ofNat 64 8 from rfl, shift_add]; exact w23
    have hfb := hxo.frameB h.at2.fixed (i := 56) (by rw [hv.F]; decide)
    have hfx := hxo.fb h.at2.fixed
    have hrs := hxo.rsp
    have ha := fun q (hq : InRange (g 17 + BitVec.ofNat 64 56) 16 q) ↦ h.frame_rng hxo hr' (Sg := Sr) hS (o := 56) (n := 16) (by decide) (by rw [hv.F]; decide) hq
    have hkk : ∀ y, y ∈ old v.a (i + 1) ↔ y ∈ (p, c) :: old v.a (i + 1) ∧ y ≠ (p, c) := fun y ↦
      ⟨fun hy ↦ ⟨List.mem_cons_of_mem _ hy, f.ne y hy⟩, fun ⟨h1, h2⟩ ↦ (List.mem_cons.mp h1).resolve_left h2⟩
    have hRk : Regs x c217 (old v.a (i + 1)) g := regs_less h.regs fun r b n _ hr hb ↦ by
      obtain rfl : r = 3 := by simpa [c217, Lay.cut, L] using hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((show (c217.regions g)[3]? = some (g 27, 1) from rfl).symm.trans hb))
      rw [f.g27]
      exact .inr (Bl.part (c := blk (tk v.a i)) (tk_mem f.hi) (by have := (hv.toks i f.hi).2.2.1; show j + 1 ≤ (tk v.a i).1.cap.toNat; omega) (by decide))
    have hpc : Stop.Ok (c217.envAt k g st.data) k st1 (.call pcsReserveSym 259) := by rw [← sym217]; exact hl.2.2
    have H := SubEnd.of hpc.1 (h.reserve hxo hl.1 hpc (B := c259) hres hS r217.1 hrdi (by unfold NoWrap; rw [hfb.2]; have := hv.F; omega) ha
      (hd := ⟨BitVec.ofNat 64 c, p⟩) ⟨w24, w23'⟩
      (fun e ↦ by have := congrArg BitVec.toNat e; rw [hc64] at this; simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.zero_mod] at this; omega)
      (by rw [hrsi, hc64]) (by rw [hrdx]; omega) (by rw [hrsi, hrdx, hc64]; omega) (by rw [hrsi, hrdx]; omega)
      (by rw [show reg st1.data .rcx = _ from hl.1.regs .rcx _ r217.2.2.2.1]; rfl) (by rw [show reg st1.data .r8 = _ from hl.1.regs .r8 _ r217.2.2.2.2]; rfl)
      (c := (p, c)) (by rw [hc64, Nat.one_mul]) hm hkk hRk rfl (σ := s5) (res := []) (resM := [(0, 56, 24), (0, 64, 23)]) (lim := []) (hv.F.symm ▸ f217)
      (P' := fun new' g' d ↦ ∃ p c, 0 < c ∧ new' = (p, c) :: old v.a (i + 1) ∧ F259 x v i j p c xs g' d) fun d2 h' hp2 hrv hge' hlt' hal hne hby hsm hs1 ↦ ?_)
    · refine H.bind fun st2 h2 ↦ h2.elim (fun ⟨new', h2⟩ ↦ ?_) fun h2 ↦ .done _ (.inr (h2.pre hr))
      obtain ⟨p', c', h0', rfl, f2⟩ := h2.p
      exact (s259 hp hv (HAt.imp h2 fun _ ↦ f2)).mono fun _ ⟨g', h⟩ ↦ .inl ⟨p', c', g', h0', h⟩
    · rw [hrsi] at hge' hby
      rw [hrdx] at hge'
      rw [Nat.one_mul] at hp2 hne hby
      have g24 : gC s5 [] [(0, 56, 24), (0, 64, 23)] (c217.envAt k g st.data) d2 24 = h'.cap := by
        show word d2.dmem ((c217.envAt k g st.data).base 0 + BitVec.ofNat 64 56) = _
        rw [hbE]; exact word_at hrv.1
      have g23 : gC s5 [] [(0, 56, 24), (0, 64, 23)] (c217.envAt k g st.data) d2 23 = h'.ptr := by
        show word d2.dmem ((c217.envAt k g st.data).base 0 + BitVec.ofNat 64 64) = _
        rw [hbE, ← shift_add _ 56 8]; exact word_at hrv.2
      have hF : F259 x v i j h'.ptr h'.cap.toNat xs (gC s5 [] [(0, 56, 24), (0, 64, 23)] (c217.envAt k g st.data) d2) d2 :=
        { g5 := f.g5, g18 := f.g18, g19 := f.g19, g20 := f.g20, g21 := f.g21, g23 := g23, g24 := g24.trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]), g25 := f.g25, ne := hne
          held := fun y hy q hq ↦ (blkS hsm hy hq fun hW ↦ by
            rcases hW with hW | hW | hW
            · exact noW hW
            · exact (hxo.base_off (h.hp.byte (List.mem_cons_of_mem _ hy) hq).2).1 (ha q hW).1
            · exact h.hp.off (List.mem_cons_of_mem _ hy) hm (f.ne y hy) hq hW).trans (f.held y hy q hq)
          out := fun t ht ↦ (hby t (by omega)).trans ((blkS hs1 hm (inRange_lt (by show t < c; omega)) noW).trans (f.out t ht))
          le := by omega
          hi := f.hi, hj := hj, g30 := f.g30, g26 := f.g26, g27 := h27, g29 := f.g29, g28 := f.g28, g36 := h36, lt := by omega }
      rw [Nat.one_mul]
      exact ⟨(F259.good (k := k) hv _ _ hF hp2).1, fun _ h ↦ absurd h List.not_mem_nil, h'.ptr, h'.cap.toNat, by omega, rfl, hF⟩

/-- **The loop's head**: a byte of the token is left, or the token's block is freed. -/
theorem s160 (hp : Placed code k) (hv : Ok' x v) {Sr : Nat} (hfree : FreeSpec x.rt Sr) (hSr : Sr + 256 ≤ x.S) (h : HAt x k c160 ((p, c) :: old v.a (i + 1)) (F160 x v i j p c xs) g st) :
    Ev (fun st' ↦ (j < (tk v.a i).2.length ∧ ∃ g', HAt x k c217 ((p, c) :: old v.a (i + 1)) (F160 x v i j p c xs) g' st') ∨ (j = (tk v.a i).2.length ∧ ∃ g', HAt x k c175 ((p, c) :: old v.a i) (F175 x v i p c xs) g' st')) st := by
  have f := h.p
  have ht := hv.toks i f.hi
  have hbd := tk_bound hv h.hp f.hi
  have hj := f.hj
  have q : (SBool.cmp .eq .W64 (.var 27) (.var 29)).eval (c160.envAt k g st.data) = decide (j = (tk v.a i).2.length) := addr_eq f.g27 f.g29 (by omega) (by omega)
  have e30 : (Sym.bin .add .W64 (dn 30) (.lit 24)).eval (c160.envAt k g st.data) = v.hd i := by
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551592) (g 30)) (BitVec.ofNat 64 24) = _
    rw [ChunkWalk.add64, ChunkWalk.add64, f.g30]
    generalize v.hd i = y
    bv_omega
  have e38 : (dn 30).eval (c160.envAt k g st.data) = v.hd i - BitVec.ofNat 64 24 := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551592) (g 30) = _
    rw [ChunkWalk.add64, f.g30]
    generalize v.hd i = y
    bv_omega
  refine h.at2.walk hp w160 ⟨trivial, trivial, trivial, rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ .done _ (.inl ?_), fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · exact absurd (f.g26.symm.trans (isT (ev0 (.var 26)) hl.2.1.1)) ht.1
  · have hlt : j < (tk v.a i).2.length := by have := isT (nv_not q) hl.2.1.1; omega
    exact ⟨hlt, _, h.to hv.ok (F217.good hv hlt) hv.F hl e160 fun _ hs ↦
      { toCo := f.toCo.keep (fun _ h ↦ h) (same_all hs) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        hi := f.hi, hj := f.hj, g30 := e30, g26 := f.g26, g27 := f.g27, g29 := f.g29, g28 := f.g28 }⟩
  · have := congrArg BitVec.toNat (f.g28.symm.trans (isT (ev0 (.var 28)) hl.2.1.1))
    have h0 : (tk v.a i).1.cap.toNat = 0 := this
    omega
  · have hje : j = (tk v.a i).2.length := Decidable.not_not.mp (isF (nv_not q) hl.2.1.2.1)
    have hmt : blk (tk v.a i) ∈ old v.a (i + 1) := tk_mem f.hi
    have hnd : (old v.a (i + 1)).Nodup := by
      refine hv.nd.sublist (.cons_cons _ (.map _ (List.take_sublist_take_left ?_)))
      have := f.hi
      omega
    have hkk : ∀ y, y ∈ (p, c) :: old v.a i ↔ y ∈ (p, c) :: old v.a (i + 1) ∧ y ≠ blk (tk v.a i) := fun y ↦ by
      have h1 := f.ne _ hmt
      rw [old_succ f.hi] at hnd ⊢
      have h2 := (List.nodup_append.mp hnd).2.2
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | hy)
        · exact ⟨.inl rfl, fun e ↦ h1 e.symm⟩
        · exact ⟨.inr (.inl hy), h2 y hy _ (List.mem_singleton_self _)⟩
      · rintro ⟨hy | hy | hy, hn⟩
        · exact .inl hy
        · exact .inr hy
        · exact absurd hy hn
    refine (h.free hv.ok hl.1 hl.2.2 (B := c175) (Stp := fun _ ↦ False) hfree (by rw [hv.F]; exact hSr) r160.1 (c := blk (tk v.a i)) (List.mem_cons_of_mem _ hmt) ((hl.1.regs .rdi _ r160.2).trans f.g26) hkk
      (regs_less h.regs fun r b n h0 hr _ ↦ absurd hr List.not_mem_nil) rfl (σ := s3) (res := []) (lim := []) (hv.F.symm ▸ f160) (P' := F175 x v i p c xs) fun d2 hp2 hs ↦ ?_).mono fun st2 h2 ↦ .inr ⟨hje, _, h2.resolve_right id⟩
    have hF : F175 x v i p c xs (gC s3 [] [] (c160.envAt k g st.data) d2) d2 :=
      { toCo := f.toCo.keep (old_sub (Nat.le_succ i)) (same_all hs) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hi := f.hi, g30 := e30, g38 := e38 }
    exact ⟨(F175.good (k := k) hv _ _ hF hp2).1, fun _ h ↦ absurd h List.not_mem_nil, hF⟩

/-- **A token is freed**: no token is left, or the one before is next. -/
theorem s175 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c175 ((p, c) :: old v.a i) (F175 x v i p c xs) g st) :
    Ev (fun st' ↦ (i = 0 ∧ ∃ g', HAt x k c194 ((p, c) :: old v.a 0) (F194 x v p c xs) g' st') ∨ ∃ i', i = i' + 1 ∧ ∃ g', HAt x k c178 ((p, c) :: old v.a (i' + 1)) (F178 x v i' p c xs) g' st') st := by
  have f := h.p
  have hsz := (h.hp.size (List.mem_cons_of_mem _ (buf_mem (a := v.a) (i := i)))).2.2.2
  have hl' := hv.len
  have hi := f.hi
  simp only at hsz
  have q : (SBool.cmp .eq .W64 (.var 30) (.var 20)).eval (c175.envAt k g st.data) = decide (i = 0) := by
    refine (addr_eq (a := .var 30) (b := .var 20) (p := v.a.buf.ptr) (i := 24 * i) (j := 0) (show (Sym.var 30).eval (c175.envAt k g st.data) = v.a.buf.ptr + BitVec.ofNat 64 (24 * i) from f.g30) (f.g20.trans (BitVec.add_zero _).symm) (by omega) (by omega)).trans ?_
    rw [decide_eq_decide]
    omega
  refine h.at2.walk hp w175 ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ .done _ (.inl ?_), fun st1 hl ↦ .done _ (.inr ?_), trivial⟩
  · obtain rfl := isT q hl.2.1.1
    refine ⟨rfl, _, h.to hv.ok (F194.good hv) hv.F hl e175a fun _ hs ↦ { toCo := f.toCo.keep (fun _ h ↦ h) (same_all hs) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, g30 := ?_ }⟩
    show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 38) = _
    rw [ChunkWalk.add64, f.g38, Cx.hd, Nat.mul_zero]
    generalize v.a.buf.ptr = y
    bv_omega
  · have h0 := isF q hl.2.1.1
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    refine ⟨i, rfl, _, h.to hv.ok (F178.good hv) hv.F hl e175b fun _ hs ↦ { toCo := f.toCo.keep (fun _ h ↦ h) (same_all hs) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hi := by omega, g38 := f.g38.trans ?_ }⟩
    rw [Cx.hd, Cx.hd, show 24 * (i + 1) = 24 * i + 24 by omega, ← shift_add, BitVec.add_sub_cancel]

/-- **The next token's header is read.** -/
theorem s178 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c178 ((p, c) :: old v.a (i + 1)) (F178 x v i p c xs) g st) :
    Ev (fun st' ↦ ∃ g', HAt x k c217 ((p, c) :: old v.a (i + 1)) (F160 x v i 0 p c xs) g' st') st := by
  have f := h.p
  have ht := hv.toks i f.hi
  have hbd := tk_bound hv h.hp f.hi
  obtain ⟨w0, w1, w2⟩ := hv.hdr i f.hi
  have hd := fun {o n : Nat} (ho : o + 8 ≤ 24) ↦ f.toCo.hdr hv buf_mem f.hi (o := o) (n := n) ho
  have e0 : (Sym.load 3 0 8).eval (c178.envAt k g st.data) = (tk v.a i).1.cap := by
    refine (load_reg (A := c178) (b := g 38) (sz := 24) rfl).trans ?_
    rw [f.g38, (hd (by decide) (by rw [BitVec.add_zero]; exact w0)).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e1 : (Sym.load 3 8 8).eval (c178.envAt k g st.data) = (tk v.a i).1.ptr := by
    refine (load_reg (A := c178) (b := g 38) (sz := 24) rfl).trans ?_
    rw [f.g38, (hd (by decide) w1).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e2 : (Sym.load 3 16 8).eval (c178.envAt k g st.data) = BitVec.ofNat 64 (tk v.a i).2.length := by
    refine (load_reg (A := c178) (b := g 38) (sz := 24) rfl).trans ?_
    rw [f.g38, (hd (by decide) w2).2]
  have e3 : (Sym.bin .add .W64 (.load 3 8 8) (.load 3 16 8)).eval (c178.envAt k g st.data) = (tk v.a i).1.ptr + BitVec.ofNat 64 (tk v.a i).2.length := (ChunkWalk.add64 _ _).trans (congrArg₂ (· + ·) e1 e2)
  have q : (SBool.cmp .eq .W64 (.load 3 8 8) (.bin .add .W64 (.load 3 8 8) (.load 3 16 8))).eval (c178.envAt k g st.data) = decide (0 = (tk v.a i).2.length) :=
    addr_eq (e1.trans (BitVec.add_zero _).symm) e3 (by omega) (by omega)
  have q1 : (SBool.cmp .eq .W64 (.load 3 0 8) (.lit 18446744073709551615)).eval (c178.envAt k g st.data) = false := by
    rw [ChunkWalk.ev_eq, e0]
    refine decide_eq_false fun e ↦ ?_
    have h1 : (tk v.a i).1.cap.toNat = 18446744073709551615 := congrArg BitVec.toNat e
    have := ht.2.2.2
    omega
  have bad : ∀ {P : Prop}, (SBool.not (.cmp .eq .W64 (.load 3 8 8) (.bin .add .W64 (.load 3 8 8) (.load 3 16 8)))).eval (c178.envAt k g st.data) = false → P := fun hc ↦ by
    have := Decidable.not_not.mp (isF (nv_not q) hc)
    omega
  refine h.at2.walk hp w178 ⟨trivial, trivial, trivial, rfl, trivial, trivial⟩ ⟨fun st1 hl ↦ absurd (q1.symm.trans hl.2.1.1) (by decide), fun st1 hl ↦ .done _ ?_, fun st1 hl ↦ bad hl.2.1.2.1, fun st1 hl ↦ bad hl.2.1.2.1, fun st1 hl ↦ ?_, trivial⟩
  · refine ⟨_, h.to hv.ok (F217.good hv ht.2.1) hv.F hl e178 fun _ hs ↦
      { toCo := f.toCo.keep (fun _ h ↦ h) (same_all hs) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        hi := f.hi, hj := Nat.zero_le _, g30 := ?_, g26 := e1, g27 := e1.trans (BitVec.add_zero _).symm, g29 := e3, g28 := e0 }⟩
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551592) (g 38)) (BitVec.ofNat 64 24) = _
    rw [ChunkWalk.add64, ChunkWalk.add64, f.g38]
    generalize v.hd i = y
    bv_omega
  · exact absurd (e1.symm.trans (Decidable.not_not.mp (isF (nv_not (ev0 (.load 3 8 8))) hl.2.1.1))) ht.1

/-- The loop's end: no token is left, or a refused allocation inside the growing function. -/
@[expose] def Joined (x : Fx) (v : Cx) (k : Nat) (st st' : MachineState) : Prop :=
  (∃ p c g', 0 < c ∧ HAt x k c194 ((p, c) :: old v.a 0) (F194 x v p c v.a.bytes) g' st') ∨ SubEnd pcsReserveSym st st'

/-- **One turn**, when the turns after it are known. -/
theorem turn (hp : Placed code k) (hv : Ok' x v) {Sr : Nat} (hfree : FreeSpec x.rt Sr) (hres : Runtime.ReserveStopFor Runtime.AllocAbort pcsReserveSym 1 1 x.rt Sr) (hSr : Sr + 256 ≤ x.S) {m : Nat}
    (ih : ∀ i j p c g st, v.a.bytes.length - (part v.a i j).length + 1 ≤ m → 0 < c → HAt x k c160 ((p, c) :: old v.a (i + 1)) (F160 x v i j p c (part v.a i j)) g st → Ev (Joined x v k st) st)
    (hm : v.a.bytes.length - (part v.a i j).length ≤ m) (h0 : 0 < c) (h : HAt x k c160 ((p, c) :: old v.a (i + 1)) (F160 x v i j p c (part v.a i j)) g st) : Ev (Joined x v k st) st := by
  have push : ∀ i j g st, v.a.bytes.length - (part v.a i j).length ≤ m → j < (tk v.a i).2.length → HAt x k c217 ((p, c) :: old v.a (i + 1)) (F160 x v i j p c (part v.a i j)) g st → Ev (Joined x v k st) st := fun i j g st hm hj h ↦ by
    have h1 := part_le h.p.hi (Nat.le_of_lt hj)
    have h2 := congrArg List.length (part_succ hj)
    rw [List.length_append, List.length_singleton] at h2
    refine SubEnd.bind2 (s217 hp hv hres hSr hj rfl h0 h) fun st2 ⟨p', c', g2, h0', h2'⟩ ↦ SubEnd.bind (s152 hp hv h2') fun st3 ⟨g3, h3⟩ ↦ ?_
    rw [← part_succ hj] at h3
    exact ih i (j + 1) p' c' g3 st3 (by omega) h0' h3
  have hi := h.p.hi
  refine SubEnd.bind (s160 hp hv hfree hSr h) fun st1 h1 ↦ ?_
  rcases h1 with ⟨hj, g1, h1⟩ | ⟨rfl, g1, h1⟩
  · exact push i j g1 st1 hm hj h1
  · rw [part_len hi] at h1 hm
    refine SubEnd.bind (s175 hp hv h1) fun st2 h2 ↦ ?_
    rcases h2 with ⟨rfl, g2, h2⟩ | ⟨i, rfl, g2, h2⟩
    · exact .done _ (.inl ⟨p, c, g2, h0, h2⟩)
    · refine SubEnd.bind (s178 hp hv h2) fun st3 ⟨g3, h3⟩ ↦ ?_
      rw [← part_zero (i := i)] at h3 hm
      exact push i 0 g3 st3 hm (hv.toks i h3.p.hi).2.1 h3

/-- **The loop**: all tokens' bytes are in the new vector, and the tokens are gone. -/
theorem loop (hp : Placed code k) (hv : Ok' x v) {Sr : Nat} (hfree : FreeSpec x.rt Sr) (hres : Runtime.ReserveStopFor Runtime.AllocAbort pcsReserveSym 1 1 x.rt Sr) (hSr : Sr + 256 ≤ x.S) :
    ∀ m i j p c g st, v.a.bytes.length - (part v.a i j).length ≤ m → 0 < c → HAt x k c160 ((p, c) :: old v.a (i + 1)) (F160 x v i j p c (part v.a i j)) g st → Ev (Joined x v k st) st
  | 0, _, _, _, _, _, _, hm, h0, h => turn hp hv hfree hres hSr (m := 0) (fun _ _ _ _ _ _ h ↦ absurd h (Nat.not_succ_le_zero _)) hm h0 h
  | m + 1, _, _, _, _, _, _, hm, h0, h => turn hp hv hfree hres hSr (m := m + 1) (fun i j p c g st h' ↦ loop hp hv hfree hres hSr m i j p c g st (Nat.le_of_succ_le_succ h')) hm h0 h

/-- **The tokens' vector is freed.** -/
theorem s194 (hp : Placed code k) (hv : Ok' x v) {Sr : Nat} (hfree : FreeSpec x.rt Sr) (hSr : Sr + 256 ≤ x.S) (h : HAt x k c194 ((p, c) :: old v.a 0) (F194 x v p c xs) g st) :
    Ev (fun st' ↦ ∃ g', HAt x k c421 [(p, c)] (Co x v [] p c xs) g' st') st := by
  have f := h.p
  have q20 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 20) (.var 20)) (.lit 0)).eval (c194.envAt k g st.data) = false := (ev0 (.var 20)).trans (decide_eq_false fun e ↦ hv.buf0 (f.g20.symm.trans e))
  have q21 : (SBool.cmp .eq .W64 (.var 21) (.lit 0)).eval (c194.envAt k g st.data) = false := (ChunkWalk.ev_eq _ _).trans (decide_eq_false fun e ↦ by
    have h1 : v.a.buf.cap.toNat = 0 := congrArg BitVec.toNat (f.g21.symm.trans e)
    have := hv.len; have := hv.n0
    omega)
  have q30 : (SBool.cmp .eq .W64 (.var 30) (.var 20)).eval (c194.envAt k g st.data) = true := (ChunkWalk.ev_eq _ _).trans (decide_eq_true (f.g30.trans f.g20.symm))
  have he : old v.a 0 = [(v.a.buf.ptr, 24 * v.a.buf.cap.toNat)] := by simp [old]
  refine h.at2.walk hp w194 ⟨trivial, trivial, rfl, trivial, trivial⟩ ⟨fun st1 hl ↦ absurd (q20.symm.trans hl.2.1.1) (by decide), fun st1 hl ↦ absurd (q21.symm.trans hl.2.1.1) (by decide), fun st1 hl ↦ ?_,
    fun st1 hl ↦ absurd (q30.symm.trans hl.2.1.1) (by decide), trivial⟩
  have hmb : (v.a.buf.ptr, 24 * v.a.buf.cap.toNat) ∈ old v.a 0 := buf_mem
  refine (h.free hv.ok hl.1 hl.2.2 (B := c421) (Stp := fun _ ↦ False) hfree (by rw [hv.F]; exact hSr) r194.1 (c := (v.a.buf.ptr, 24 * v.a.buf.cap.toNat)) (List.mem_cons_of_mem _ hmb) ((hl.1.regs .rdi _ r194.2).trans f.g20) (new' := [(p, c)])
    (fun y ↦ ?_) (regs_less h.regs fun r b n h0 hr hb ↦ .inl ?_) rfl (σ := []) (res := []) (lim := []) (hv.F.symm ▸ f194) (P' := Co x v [] p c xs) fun d2 hp2 hs ↦ ?_).mono fun st2 h2 ↦ ⟨_, h2.resolve_right id⟩
  · have hne := f.ne _ hmb
    rw [he]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun e ↦ ⟨.inl e, fun e' ↦ hne (e' ▸ e)⟩, fun ⟨h1, h2⟩ ↦ h1.resolve_right h2⟩
  · obtain rfl : r = 3 := by simpa [c194, Lay.cut, L] using hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((show (c194.regions g)[3]? = some (g 5, 24) from rfl).symm.trans hb))
    rw [f.g5]
    exact hv.res
  · have hF : Co x v [] p c xs (gC [] [] [] (c194.envAt k g st.data) d2) d2 := f.toCo.keep (fun _ h ↦ absurd h List.not_mem_nil) (same_all hs) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨r1, r2⟩ := F421.good (k := k) hv _ _ hF hp2
    exact ⟨r1, r2, hF⟩

/-- **The return.** -/
theorem s421 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c421 [(p, c)] (Co x v [] p c xs) g st) :
    Ev (fun st' ↦ st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧ (∀ r, calleeSaved r = true → st'.data.regs.get64 r = x.m0.regs.get64 r) ∧ Hp x [(p, c)] st'.data ∧
      SameOutside x.m0.dmem st'.data.dmem (fun q ↦ x.σ0.own q ∨ scratch x.m0 x.S q ∨ x.Wr q ∨ (x.m0.dmem.get? q).isNone ∨ ProverAsm.Statement.Commit.X64.InRegions x.gv q) ∧
      WordAt st'.data.dmem v.r 8 c ∧ WordAt st'.data.dmem (v.r + BitVec.ofNat 64 8) 8 p.toNat ∧ WordAt st'.data.dmem (v.r + BitVec.ofNat 64 16) 8 xs.length ∧ BytesAt st'.data.dmem p xs) st := by
  have f := h.p
  have hm : (p, c) ∈ [(p, c)] := List.mem_singleton_self _
  have hsz := (h.hp.size hm).2.1
  simp only at hsz
  refine h.at2.walk hp w421 ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ .done _ ?_, trivial⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.leave hv.ok hl.1 (lim := [(3, 0, 24)]) hl.2.2 (hv.F.symm ▸ x421) (by decide)
  have hb : (c421.regions g)[3]? = some (g 5, 24) := rfl
  have w0 := HAt.wroteW hl.1 (r := 3) (o := 0) hb (by decide) fun t ht ↦ (m421 t ht).1
  have w1 := HAt.wroteW hl.1 (r := 3) (o := 8) hb (by decide) fun t ht ↦ (m421 t ht).2.1
  have w2 := HAt.wroteW hl.1 (r := 3) (o := 16) hb (by decide) fun t ht ↦ (m421 t ht).2.2
  have hn : ∀ n, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun n h ↦ by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h
  have hle := f.le
  rw [f.g5] at w0 w1 w2
  rw [gv (E := c421.envAt k g st.data) f.g24, hn c (by omega), BitVec.add_zero] at w0
  rw [show (Sym.var 23).eval (c421.envAt k g st.data) = p from f.g23] at w1
  rw [gv (E := c421.envAt k g st.data) f.g25, hn _ (by omega)] at w2
  exact ⟨h1, h2, h3, h4, h6, w0, w1, w2, fun t ht ↦ (blkS h5 hm (inRange_lt (by show t < c; omega)) (offWr hv.ok h.hp hm (r := 3) hb (by rw [f.g5]; exact hv.res) (Nat.le_refl _) _ (inRange_lt (by show t < c; omega)))).trans (f.out t ht)⟩

end

end

end ProverX64V3Clmul.Whir.JoinBytes
