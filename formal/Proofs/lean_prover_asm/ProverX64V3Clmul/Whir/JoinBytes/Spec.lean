module

public import ProverX64V3Clmul.Whir.JoinBytes.Steps
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Enter
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Give
import all ProverX64V3Clmul.Whir.JoinBytes.Checks
import ProverAsm.Heavy

/-!
# `Vec<u8>::from_iter` of the opening's tokens meets its contract

- `cap_eval`: the first capacity. `start`, `s120`, `s122`: the entry, `malloc`, and the first byte in the new vector.
- `ok_of`, `enter`: the precondition at the first cut. `join_spec`: **the contract**.
-/

namespace ProverX64V3Clmul.Whir.JoinBytes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverAsm.Statement.Commit (UsizeAt)
open ProverAsm.Statement.Commit.X64 (Regions InRegions OffStack)
open ProverX64V3Clmul.Std.SpecFromIterNestedFromIter (code entryLabel)
open ProverX64V3Clmul.Ntt.Transpose (pcsReserveSym)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.Statement.TranscriptTier (VecHdr LiveSwap)
open ProverAsm.Contract.Prove.Cut (RefusedExit)

set_option Elab.async false

@[expose] public section

/-- The first capacity of the new vector. -/
def cap0 (n : Nat) : Nat := if n < 9 then 8 else n

/-- At the entry: the last token's header and its first byte are there to read. -/
structure F0 [Kraken.Labels] (x : Fx) (v : Cx) (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  g4 : g 4 = v.it
  g5 : g 5 = v.r
  g18 : g 18 = gotAddr "malloc"
  g19 : g 19 = gotAddr "free"
  g20 : g 20 = v.a.buf.ptr
  g21 : g 21 = v.a.buf.cap
  g33 : g 33 = v.hd i
  g34 : g 34 = v.a.buf.ptr + BitVec.ofNat 64 (24 * (i + 1))
  g26 : g 26 = (tk v.a i).1.ptr
  g28 : g 28 = (tk v.a i).1.cap
  g35 : g 35 = BitVec.ofNat 64 (tk v.a i).2.length
  held : ∀ y ∈ old v.a (i + 1), ∀ q, InRange y.1 y.2 q → d.dmem.get? q = x.m0.dmem.get? q

/-- After `malloc`. -/
structure F120 [Kraken.Labels] (x : Fx) (v : Cx) (i : Nat) (new : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  g4 : g 4 = v.it
  g5 : g 5 = v.r
  g18 : g 18 = gotAddr "malloc"
  g19 : g 19 = gotAddr "free"
  g20 : g 20 = v.a.buf.ptr
  g21 : g 21 = v.a.buf.cap
  g24 : g 24 = BitVec.ofNat 64 (cap0 (tk v.a i).2.length)
  g30 : g 30 = v.hd i
  g26 : g 26 = (tk v.a i).1.ptr
  g27 : g 27 = (tk v.a i).1.ptr + BitVec.ofNat 64 1
  g29 : g 29 = (tk v.a i).1.ptr + BitVec.ofNat 64 (tk v.a i).2.length
  g28 : g 28 = (tk v.a i).1.cap
  g36 : byteOf (g 36) 0 = (tk v.a i).2.getD 0 0
  held : ∀ y ∈ old v.a (i + 1), ∀ q, InRange y.1 y.2 q → d.dmem.get? q = x.m0.dmem.get? q
  got : Got (old v.a (i + 1)) new (g 23) (cap0 (tk v.a i).2.length)

end

public section

section
variable [Host] {x : Fx} {v : Cx} {i k : Nat} {g : Nat → BitVec 64} {st : MachineState} {new : List (BitVec 64 × Nat)} {p : BitVec 64}

local notation "Ev" => Eventually (step1 Host.exe)

omit [Host] in
theorem cap0_pos (n : Nat) : 0 < cap0 n ∧ n ≤ cap0 n ∧ cap0 n ≤ n + 8 := by
  unfold cap0
  split <;> omega

omit [Host] in
theorem cap_eval [Kraken.Labels] {E : Env} {q : BitVec 64} {n : Nat} (h26 : (Sym.var 26).eval E = q) (h35 : (Sym.var 35).eval E = BitVec.ofNat 64 n) (h0 : 0 < n) (hn : n < 2 ^ 63) :
    capS.eval E = BitVec.ofNat 64 (cap0 n) := by
  have a1 : (Sym.bin .add .W64 (.var 26) (.var 35)).eval E = q + BitVec.ofNat 64 n := (ChunkWalk.add64 _ _).trans (congrArg₂ (· + ·) h26 h35)
  have a2 : (Sym.bin .add .W64 (.var 26) (.lit 1)).eval E = q + BitVec.ofNat 64 1 := (ChunkWalk.add64 _ _).trans (congrArg (· + BitVec.ofNat 64 1) h26)
  have e1 : sbS.eval E = BitVec.ofNat 64 (n - 1) := sub_addr a1 a2 h0
  have e2 : zS.eval E = BitVec.ofNat 64 n := by
    show (if (!(SBool.cmp .addC .W64 (.lit 0) sbS).eval E) = true then _ else _) = _
    rw [carry0, Bool.not_false, ite_eq_left rfl]
    exact (nv_add e1 (nv_lit 1)).trans (num_eq (by omega))
  have e3 : mS.eval E = BitVec.ofNat 64 n := (nv_ite (nv_not (nv_eq e2 (nv_lit 0) (by omega) (by decide))) e2 (nv_lit _)).trans (num_eq (ite_eq_left (by omega)))
  refine (nv_ite (nv_not (nv_lt e3 (nv_lit 9) (by omega) (by decide))) e3 (nv_lit 8)).trans (num_eq ?_)
  unfold cap0
  by_cases h9 : n < 9 <;> simp [h9]

theorem good0 (hv : Ok' x v) (hi : i < v.a.toks.length) (hp : Hp x (old v.a (i + 1)) st.data) (f : F0 x v i g st.data) : Regs x c0 (old v.a (i + 1)) g ∧ AliasOk k c0 g st.data := by
  have ht := hv.toks i hi
  have hl := hv.len
  have b1 : Bl (old v.a (i + 1)) (g 33) 24 := by
    rw [f.g33]
    exact Bl.part (c := (v.a.buf.ptr, 24 * v.a.buf.cap.toNat)) buf_mem (by show 24 * i + 24 ≤ 24 * v.a.buf.cap.toNat; omega) (by decide)
  have b2 : Bl (old v.a (i + 1)) (g 26) 1 := by
    rw [f.g26, ← BitVec.add_zero (tk v.a i).1.ptr]
    exact Bl.part (c := blk (tk v.a i)) (o := 0) (tk_mem hi) (by show 0 + 1 ≤ (tk v.a i).1.cap.toNat; omega) (by decide)
  have b3 : In x.Wr (g 4) 96 := by rw [f.g4]; exact hv.it
  refine ⟨(L0.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨by show In x.Rd (g 18) 8; rw [f.g18]; exact hv.gm, by show In x.Rd (g 19) 8; rw [f.g19]; exact hv.gf, trivial⟩ ⟨b1, b2, trivial⟩ ⟨.inl b3, trivial⟩
    (List.pairwise_singleton _ _) ⟨⟨wr_apart hv.ok hp b3 b1, wr_apart hv.ok hp b3 b2, trivial⟩, trivial⟩, aliasOk ⟨?_, alias0 rfl, alias0 rfl, trivial⟩⟩
  show g 34 = _
  rw [show (c0.envAt k g st.data).base 3 = g 33 from Env.base_eq rfl, f.g33, f.g34, Cx.hd, show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 by decide, shift_add, show 24 * (i + 1) = 24 * i + 24 by omega]

theorem good120 (hv : Ok' x v) {d : MachineData} (hp : Hp x new d) (f : F120 x v i new g d) : Regs x c120 new g ∧ AliasOk k c120 g d :=
  ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨by show In x.Rd (g 18) 8; rw [f.g18]; exact hv.gm, by show In x.Rd (g 19) 8; rw [f.g19]; exact hv.gf, trivial⟩ trivial
    ⟨.inl (by show In x.Wr (g 4) 96; rw [f.g4]; exact hv.it), trivial⟩ (List.pairwise_singleton _ _) ⟨trivial, trivial⟩, aliasOk ⟨alias0 rfl, trivial⟩⟩

/-- **From the entry to `malloc`'s return.** -/
theorem start (hp : Placed code k) (hv : Ok' x v) (hi : i < v.a.toks.length) {Sr : Nat} (hmal : MallocSpec x.rt Sr) (hSr : Sr + 256 ≤ x.S) (h : HAt x k c0 (old v.a (i + 1)) (F0 x v i) g st) :
    Ev (fun st2 ↦ (∃ new' g', HAt x k c120 new' (F120 x v i new') g' st2) ∧ CallAnswered "malloc" st st2 (reg st2.data .rax)) st := by
  have f := h.p
  have ht := hv.toks i hi
  have hl' := hv.len
  have hbd := (h.hp.size (tk_mem hi)).2.2.2
  have hbb := (h.hp.size (buf_mem (a := v.a) (i := i + 1))).2.2.2
  simp only [blk] at hbd hbb
  have hc0 := cap0_pos (tk v.a i).2.length
  have hfw : (tk v.a i).2.length < 2 ^ 51 := by
    have h1 := congrArg List.length (done_succ hi)
    have h2 := done_le (a := v.a) (i := i)
    have h3 := hv.few
    rw [List.length_append] at h1
    omega
  have q20 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 20) (.var 20)) (.lit 0)).eval (c0.envAt k g st.data) = false := (ev0 (.var 20)).trans (decide_eq_false fun e ↦ hv.buf0 (f.g20.symm.trans e))
  have q26 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 26) (.var 26)) (.lit 0)).eval (c0.envAt k g st.data) = false := (ev0 (.var 26)).trans (decide_eq_false fun e ↦ ht.1 (f.g26.symm.trans e))
  have q34 : (SBool.cmp .eq .W64 (.var 34) (.var 20)).eval (c0.envAt k g st.data) = false :=
    (addr_eq (a := .var 34) (b := .var 20) (i := 24 * (i + 1)) (j := 0) (show (Sym.var 34).eval (c0.envAt k g st.data) = v.a.buf.ptr + _ from f.g34) (f.g20.trans (BitVec.add_zero _).symm) (by omega) (by omega)).trans (decide_eq_false (by omega))
  have q28 : (SBool.cmp .eq .W64 (.var 28) (.lit 18446744073709551615)).eval (c0.envAt k g st.data) = false := (ChunkWalk.ev_eq _ _).trans (decide_eq_false fun e ↦ by
    have h1 : (tk v.a i).1.cap.toNat = 18446744073709551615 := congrArg BitVec.toNat (f.g28.symm.trans e)
    have := ht.2.2.2
    omega)
  have e29 : (Sym.bin .add .W64 (.var 26) (.var 35)).eval (c0.envAt k g st.data) = (tk v.a i).1.ptr + BitVec.ofNat 64 (tk v.a i).2.length := (ChunkWalk.add64 _ _).trans (congrArg₂ (· + ·) f.g26 f.g35)
  have q29 : (SBool.cmp .eq .W64 (.var 26) (.bin .add .W64 (.var 26) (.var 35))).eval (c0.envAt k g st.data) = false :=
    (addr_eq (a := .var 26) (i := 0) (show (Sym.var 26).eval (c0.envAt k g st.data) = (tk v.a i).1.ptr + _ from f.g26.trans (BitVec.add_zero _).symm) e29 (by omega) (by omega)).trans (decide_eq_false (by omega))
  have hcap : capS.eval (c0.envAt k g st.data) = BitVec.ofNat 64 (cap0 (tk v.a i).2.length) := cap_eval f.g26 f.g35 ht.2.1 (by omega)
  have hmsb : (SBool.msb .W64 (.bin .and .W64 capS capS)).eval (c0.envAt k g st.data) = false := by
    show SBool.eval _ _ = _
    simp only [SBool.eval, Sym.eval, show Sym.eval (c0.envAt k g st.data) capS = _ from hcap]
    have h1 : (BitVec.ofNat 64 (cap0 (tk v.a i).2.length)).toNat = cap0 (tk v.a i).2.length := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [ChunkWalk.and64, BitVec.and_self, low_W64, BitVec.msb_eq_false_iff_two_mul_lt, h1]
    show 2 * cap0 (tk v.a i).2.length < 2 ^ 64
    omega
  have hrb : byteOf ((byS 4).eval (c0.envAt k g st.data)) 0 = (tk v.a i).2.getD 0 0 := by
    refine read_byte (A := c0) (r := 4) (b := g 26) rfl ?_
    rw [f.g26, f.held _ (tk_mem hi) _ (by rw [← BitVec.add_zero (tk v.a i).1.ptr]; exact inRange_lt (a := (tk v.a i).1.ptr) (by show 0 < (tk v.a i).1.cap.toNat; omega)),
      ← BitVec.add_zero (tk v.a i).1.ptr, hv.data i hi 0 ht.2.1, List.getD_eq_getElem _ _ ht.2.1]
  have mal : ∀ {S : SState} {st1 : MachineState}, Match (c0.envAt k g st.data) S st1.data → Stop.Ok (c0.envAt k g st.data) k st1 (.call "malloc" 120) → Reaches st st1 → S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdi = some capS →
      callC 256 s0 [(.rax, 23)] c0 c120 S [(5, 0, 96)] [] = true →
      Ev (fun st2 ↦ (∃ new' g', HAt x k c120 new' (F120 x v i new') g' st2) ∧ CallAnswered "malloc" st st2 (reg st2.data .rax)) st1 := fun {S st1} hm hst hr hS hok ↦ by
    have hrdi : (reg st1.data .rdi).toNat = cap0 (tk v.a i).2.length := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hS.2, hcap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine (h.mallocN hv.ok hm hst hmal (by rw [hv.F]; exact hSr) hS.1 (by decide +kernel) hrdi hc0.1 rfl (σ := s0) (res := [(.rax, 23)]) (lim := [(5, 0, 96)]) (P' := fun new' ↦ F120 x v i new')
      (hv.F.symm ▸ hok) fun d2 new' hg hp2 hs ↦ ?_).mono fun st2 ⟨⟨new', h2⟩, h3⟩ ↦ ⟨⟨new', _, h2⟩, h3.pre hr⟩
    have hF : F120 x v i new' (gC s0 [(.rax, 23)] [] (c0.envAt k g st.data) d2) d2 :=
      { g4 := f.g4, g5 := f.g5, g18 := f.g18, g19 := f.g19, g20 := f.g20, g21 := f.g21, g24 := hcap, g26 := f.g26, g28 := f.g28, g29 := e29, g36 := hrb, got := hg
        g27 := (ChunkWalk.add64 _ _).trans (congrArg (· + BitVec.ofNat 64 1) f.g26)
        g30 := by
          show BinOp.apply .add .W64 (g 34) (BitVec.ofNat 64 18446744073709551592) = _
          rw [ChunkWalk.add64, f.g34, Cx.hd, show 24 * (i + 1) = 24 * i + 24 by omega, ← shift_add]
          generalize v.a.buf.ptr + BitVec.ofNat 64 (24 * i) = y
          bv_omega
        held := fun y hy q hq ↦ (blkS hs hy hq (offWr hv.ok h.hp hy (r := 5) (b := g 4) (sz := 96) rfl (by rw [f.g4]; exact hv.it) (Nat.le_refl _) q hq)).trans (f.held y hy q hq) }
    obtain ⟨r1, r2⟩ := good120 (k := k) hv hp2 hF
    exact ⟨r1, r2, hF⟩
  have no : ∀ {P : Prop} {b : SBool}, b.eval (c0.envAt k g st.data) = false → b.eval (c0.envAt k g st.data) = true → P := fun h1 h2 ↦ absurd (h1.symm.trans h2) (by decide)
  have yes : ∀ {P : Prop} {b : SBool}, b.eval (c0.envAt k g st.data) = false → (SBool.not b).eval (c0.envAt k g st.data) = false → P := fun {P b} h1 h2 ↦ by
    have : (!b.eval (c0.envAt k g st.data)) = false := h2
    rw [h1] at this
    cases this
  refine At2.walkReach hp h.at2 w0 ⟨trivial, trivial, trivial, rfl, trivial, rfl, trivial, rfl, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st1 hl _ ↦ no q20 hl.2.1.1, fun st1 hl _ ↦ no q34 hl.2.1.1, fun st1 hl _ ↦ no q28 hl.2.1.1, fun st1 hl hr ↦ mal hl.1 hl.2.2 hr (r0 _ (by simp)) e0a, fun st1 hl _ ↦ yes hmsb hl.2.1.1,
      fun st1 hl hr ↦ mal hl.1 hl.2.2 hr (r0 _ (by simp)) e0a, fun st1 hl _ ↦ yes hmsb hl.2.1.1, fun st1 hl hr ↦ mal hl.1 hl.2.2 hr (r0 _ (by simp)) e0b, fun st1 hl _ ↦ yes hmsb hl.2.1.1,
      fun st1 hl _ ↦ yes q29 hl.2.1.1, fun st1 hl _ ↦ yes q26 hl.2.1.2.1, fun st1 hl _ ↦ yes q26 hl.2.1.2.1, trivial⟩

theorem good122 (hv : Ok' x v) (hnew : new = (p, cap0 (tk v.a i).2.length) :: old v.a (i + 1)) : Good x k c122 new (F120 x v i new) := fun g d f hp1 ↦ by
  have hc0 := cap0_pos (tk v.a i).2.length
  have hgp : g 23 = p := by
    rcases f.got with ⟨-, h1⟩ | ⟨-, -, h1, -⟩
    · have := congrArg List.length (hnew.symm.trans h1)
      simp at this
    · exact (Prod.mk.inj (List.cons.inj (h1.symm.trans hnew)).1).1
  have b1 : Bl new (g 23) 1 := by
    have := Bl.part (new := (p, cap0 (tk v.a i).2.length) :: old v.a (i + 1)) (c := (p, cap0 (tk v.a i).2.length)) (o := 0) (n := 1) List.mem_cons_self (by show 0 + 1 ≤ cap0 _; omega) (by decide)
    rw [BitVec.add_zero] at this
    rw [hnew, hgp]
    exact this
  have b2 : In x.Wr (g 4) 96 := by rw [f.g4]; exact hv.it
  have ha := wr_apart hv.ok hp1 b2 b1
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp1 ⟨by show In x.Rd (g 18) 8; rw [f.g18]; exact hv.gm, by show In x.Rd (g 19) 8; rw [f.g19]; exact hv.gf, trivial⟩ trivial
    ⟨.inr b1, .inl b2, trivial⟩ (List.pairwise_pair.mpr (by show Apart (g 23) 1 (g 4) 96; unfold Apart at ha ⊢; omega)) ⟨trivial, trivial, trivial⟩, aliasOk ⟨alias0 rfl, alias0 rfl, trivial⟩⟩

/-- **`malloc`'s answer**: it was refused, and the code comes to the failure's entry; or the block is there. -/
theorem s120 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c120 new (F120 x v i new) g st) :
    Ev (fun st' ↦ (reg st.data .rax = 0 ∧ RefusedExit st' ∧ Reaches st st') ∨ ∃ p g', new = (p, cap0 (tk v.a i).2.length) :: old v.a (i + 1) ∧ g' 23 = p ∧ HAt x k c122 new (F120 x v i new) g' st') st := by
  have f := h.p
  have hrax : reg st.data .rax = g 23 := h.at2.m.regs .rax (.var 23) rfl
  have hc0 := cap0_pos (tk v.a i).2.length
  refine At2.walkReach hp h.at2 w120 ⟨rfl, trivial, trivial⟩ ⟨fun st1 hl hr ↦ .done _ (.inl ⟨hrax.trans (isT (ev0 (.var 23)) hl.2.1.1), .inl ⟨hl.2.2.1, ?_⟩, hr⟩), fun st1 hl _ ↦ .done _ (.inr ?_), trivial⟩
  · rw [show reg st1.data .rdi = _ from hl.1.regs .rdi _ r120]
    show BitVec.ofNat 64 1 ≠ 0
    decide
  · have hne : ¬ g 23 = 0 := isF (ev0 (.var 23)) hl.2.1.1
    have hg := (f.got.resolve_left fun h ↦ hne h.1).2.2.1
    exact ⟨g 23, gOf [] (c120.envAt k g st.data), hg, rfl, h.to hv.ok (good122 hv hg) hv.F hl e120 fun _ hs ↦ { f with held := fun y hy q hq ↦ (blkS hs (f.got.sub y hy) hq noW).trans (f.held y hy q hq) }⟩

/-- **The first byte is in the new vector.** -/
theorem s122 (hp : Placed code k) (hv : Ok' x v) (hi : i + 1 = v.a.toks.length) (hnew : new = (p, cap0 (tk v.a i).2.length) :: old v.a (i + 1)) (hgp : g 23 = p) (h : HAt x k c122 new (F120 x v i new) g st) :
    Ev (fun st' ↦ ∃ g', HAt x k c160 ((p, cap0 (tk v.a i).2.length) :: old v.a (i + 1)) (F160 x v i 1 p (cap0 (tk v.a i).2.length) (part v.a i 1)) g' st') st := by
  subst hnew hgp
  have f := h.p
  have ht := hv.toks i (by omega)
  have hc0 := cap0_pos (tk v.a i).2.length
  have hxs : part v.a i 1 = [(tk v.a i).2.getD 0 0] := by
    rw [part_succ ht.2.1, part_zero, hi]
    simp [done]
  have hm : (g 23, cap0 (tk v.a i).2.length) ∈ (g 23, cap0 (tk v.a i).2.length) :: old v.a (i + 1) := List.mem_cons_self
  have hne : ∀ y ∈ old v.a (i + 1), y ≠ (g 23, cap0 (tk v.a i).2.length) := by
    rcases f.got with ⟨-, h1⟩ | h1
    · have := congrArg List.length h1
      simp at this
    · exact h1.2.2.2
  have q20 : (SBool.cmp .eq .W64 (.var 20) (.lit 0)).eval (c122.envAt k g st.data) = false := (ChunkWalk.ev_eq _ _).trans (decide_eq_false fun e ↦ hv.buf0 (f.g20.symm.trans e))
  refine h.at2.walk hp w122 ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ absurd (q20.symm.trans hl.2.1.1) (by decide), fun st1 hl ↦ .done _ ⟨_, h.to hv.ok (F160.good hv) hv.F hl e122 fun _ hs ↦ ?_⟩, trivial⟩
  have hw : st1.data.dmem.get? (g 23) = some ((tk v.a i).2.getD 0 0) := by
    have := hl.1.mem 3 (g 23) 1 rfl 0 (by decide)
    rw [BitVec.add_zero, memByte, m122] at this
    exact this.trans (congrArg some ((trunc_byte _).trans f.g36))
  rw [hxs]
  exact {
    g5 := f.g5, g18 := f.g18, g19 := f.g19, g20 := f.g20, g21 := f.g21, g23 := rfl, g24 := f.g24, g25 := rfl, ne := hne
    held := fun y hy q hq ↦ (blkS hs (List.mem_cons_of_mem _ hy) hq (offW h.hp (List.mem_cons_of_mem _ hy) hm (hne y hy) (r := 3) (b := g 23) (sz := 1) rfl ⟨0, (BitVec.add_zero _).symm, by show 0 + 1 ≤ cap0 _; omega, by decide⟩
      (Nat.le_refl _) q hq)).trans (f.held y hy q hq)
    out := fun t ht ↦ by
      obtain rfl : t = 0 := by simpa using ht
      rw [BitVec.add_zero]
      exact hw
    le := hc0.1
    hi := by omega, hj := ht.2.1, g30 := f.g30, g26 := f.g26, g27 := f.g27, g29 := f.g29, g28 := f.g28 }

end

/-! ## The contract -/

section
variable [Host] {rt : Runtime} {σ : RtState} {S Sr k : Nat} {a : Args} {m : MachineData}

/-- The call at `m`. -/
@[expose] def fx (rt : Runtime) (σ : RtState) (m : MachineData) (S : Nat) (a : Args) : Fx := { Fx.of rt σ m S 256 ["malloc", "free"] [] [(reg m .rdi, 24), (reg m .rsi, 96)] with gv := old a a.toks.length }

omit [Host] in
theorem blocks_eq (h1 : a.toks.length ≤ a.buf.cap.toNat) (h0 : a.toks ≠ []) (h : ∀ i (h : i < a.toks.length), 0 < (a.toks[i]).1.cap.toNat) : a.blocks = old a a.toks.length := by
  have hc : ∀ h : VecHdr, 0 < h.cap.toNat → h.cap ≠ 0 := fun h h1 e ↦ by rw [e] at h1; exact absurd h1 (Nat.lt_irrefl 0)
  have h2 := List.length_pos_iff.mpr h0
  unfold Args.blocks old
  rw [List.take_length, VecHdr.block, ite_eq_right (hc _ (by omega)), List.singleton_append]
  congr 1
  have : ∀ l : List (VecHdr × List UInt8), (∀ t ∈ l, 0 < t.1.cap.toNat) → l.flatMap (fun t ↦ t.1.block 1) = l.map blk := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons t l ih =>
      intro hl
      rw [List.flatMap_cons, ih fun t ht ↦ hl t (List.mem_cons_of_mem _ ht), VecHdr.block, ite_eq_right (hc _ (hl t List.mem_cons_self)), List.map_cons, blk, Nat.one_mul]
      rfl
  exact this _ fun t ht ↦ by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht; exact h i hi

theorem ok_of (h : JoinPre rt S σ a m) (hS : 256 ≤ S) : Ok' (fx rt σ m S a) ⟨a, reg m .rdi, reg m .rsi⟩ ∧ a.blocks = old a a.toks.length := by
  have hn := List.length_pos_iff.mpr h.some.1
  have htk : ∀ i (hi : i < a.toks.length), 0 < a.toks[i].2.length ∧ a.toks[i].2.length ≤ a.toks[i].1.cap.toNat := fun i hi ↦ ⟨h.some.2 _ (List.getElem_mem _), (h.toks i hi).1.2.2.2⟩
  have hb := blocks_eq h.len h.some.1 fun i hi ↦ by have := htk i hi; omega
  have hrt := h.rt
  have hlive := h.live
  have hR := h.apart
  rw [hb] at hlive hR
  have hmp : ∀ r ∈ [(reg m .rdi, 24), (reg m .rsi, 96)] ++ old a a.toks.length, Mapped m.dmem r.1 r.2 := fun r hr ↦ by
    rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact h.result
      · exact h.iter
    · exact (hrt.2.2.1.2.2 r (hlive r hr)).1
  have hW : Regions σ m S [(reg m .rdi, 24), (reg m .rsi, 96)] := ⟨fun r hr ↦ hR.1 r (List.mem_append_left _ hr), (List.pairwise_append.mp hR.2).1⟩
  have hok := Fx.of_ok (rt := rt) (gots := ["malloc", "free"]) (rds := []) (wrs := [(reg m .rdi, 24), (reg m .rsi, 96)]) hrt h.rule hS (by decide) (by decide) hW fun r hr ↦ hmp r (List.mem_append_left _ hr)
  have wr : ∀ {r : BitVec 64 × Nat}, r ∈ [(reg m .rdi, 24), (reg m .rsi, 96)] → 0 < r.2 → In (InRegions [(reg m .rdi, 24), (reg m .rsi, 96)]) r.1 r.2 := fun hr h0 ↦ in_region hW hr h0
  have hsy : ∀ l ∈ (["malloc", "free"] : List Label), l ∈ runtimeSyms := by decide
  have tl := fun i (hi : i < a.toks.length) ↦ tk_eq (a := a) hi
  refine ⟨{
    ok := hok.give fun q hq ↦ ?_
    F := rfl, gv := rfl, gm := Fx.of_got (F := 256) (rds := []) (wrs := [(reg m .rdi, 24), (reg m .rsi, 96)]) hrt (by decide) (by decide), gf := Fx.of_got (F := 256) (rds := []) (wrs := [(reg m .rdi, 24), (reg m .rsi, 96)]) hrt (by decide) (by decide)
    res := wr List.mem_cons_self (Nat.succ_pos 23), it := wr (List.mem_cons_of_mem _ List.mem_cons_self) (Nat.succ_pos 95)
    n0 := hn, len := h.len, buf0 := h.bufNZ
    toks := fun i hi ↦ by rw [tl i hi]; exact ⟨(h.toks i hi).2.1, (htk i hi).1, (htk i hi).2, (h.toks i hi).2.2.1⟩
    hdr := fun i hi ↦ by rw [tl i hi]; exact ⟨(h.toks i hi).1.1, (h.toks i hi).1.2.1, (h.toks i hi).1.2.2.1⟩
    data := fun i hi ↦ by rw [tl i hi]; exact (h.toks i hi).2.2.2
    nd := ?_, few := h.few }, hb⟩
  · obtain ⟨-, -, h3, h4⟩ := region_off hrt.1 hR hmp (q := q) (by obtain ⟨r, hr, hq⟩ := hq; exact ⟨r, List.mem_append_right _ hr, hq⟩)
    refine ⟨fun hs ↦ hs.elim h3 fun ⟨r, hr, hs⟩ ↦ ?_, fun hs ↦ ?_⟩
    · obtain ⟨y, hy, hq⟩ := hq
      exact apart_not ((List.pairwise_append.mp hR.2).2.2 r hr y hy) (hW.1 r hr).1.1 (hR.1 y (List.mem_append_right _ hy)).1.1 hs hq
    · rcases hs with ⟨l, hl, hs⟩ | ⟨r, hr, -⟩
      · obtain ⟨t, ht, rfl⟩ := exists_off (b := (gotAddr l, 8)) hs
        exact h4 l (hsy l hl) t ht rfl
      · cases hr
  · refine (List.pairwise_append.mp hR.2).2.1.imp_of_mem fun {y y'} hy _ ha e ↦ ?_
    subst e
    have h5 := (hrt.2.2.1.2.2 y (hlive y hy)).2.2.2.2.1
    unfold Apart at ha
    omega

/-- The ghosts of the entry. -/
@[expose] def gE [Kraken.Labels] (a : Args) (i : Nat) : Nat → BitVec 64
  | 18 => gotAddr "malloc" | 19 => gotAddr "free" | 20 => a.buf.ptr | 21 => a.buf.cap | 26 => (tk a i).1.ptr | 28 => (tk a i).1.cap
  | 33 => a.buf.ptr + BitVec.ofNat 64 (24 * i) | 34 => a.buf.ptr + BitVec.ofNat 64 (24 * (i + 1)) | 35 => BitVec.ofNat 64 (tk a i).2.length | _ => 0

/-- **The entry is at the first cut.** -/
theorem enter (h : JoinPre rt S σ a m) (hS : 256 ≤ S) {i : Nat} (hi : i + 1 = a.toks.length) :
    ∃ g, HAt (fx rt σ m S a) k c0 (old a (i + 1)) (F0 (fx rt σ m S a) ⟨a, reg m .rdi, reg m .rsi⟩ i) g ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hv, hb⟩ := ok_of h hS
  have hrt := h.rt
  have hn : i < a.toks.length := by omega
  have hp : Hp (fx rt σ m S a) (old a (i + 1)) m := by
    rw [hi]
    exact Hp.start (x := fx rt σ m S a) ⟨hrt.2.1, hrt.2.2.1, hrt.2.2.2.2.1⟩ (fun y hy ↦ h.live y (hb ▸ hy)) h.rule.2
  have f : F0 (fx rt σ m S a) ⟨a, reg m .rdi, reg m .rsi⟩ i (g0 (fx rt σ m S a) (gE a i)) m :=
    { g4 := rfl, g5 := rfl, g18 := rfl, g19 := rfl, g20 := rfl, g21 := rfl, g33 := rfl, g34 := rfl, g26 := rfl, g28 := rfl, g35 := rfl, held := fun _ _ _ _ ↦ rfl }
  obtain ⟨r1, r2⟩ := good0 (k := k) (st := ⟨m, Host.addrOf k⟩) hv hn hp f
  have hh := hv.hdr i hn
  have hlen : (tk a i).2.length ≤ (tk a i).1.cap.toNat ∧ (tk a i).1.cap.toNat < 2 ^ 63 := (hv.toks i hn).2.2
  have hg : (fx rt σ m S a).gv = old a (i + 1) := by rw [hi]; rfl
  rw [← hg] at hp r1 ⊢
  refine ⟨_, .enter hv.ok hp r1 rfl rfl rfl (fun w hw ↦ ?_) (fun q hq ↦ ?_) r2 f⟩
  · have kw : ∀ {r o sz : Nat} {b u : BitVec 64} {e : Sym}, (c0.regions (g0 (fx rt σ m S a) (gE a i)))[r]? = some (b, sz) → e.eval (c0.envAt k (g0 (fx rt σ m S a) (gE a i)) m) = u → WordAt m.dmem (b + BitVec.ofNat 64 o) 8 u.toNat →
        ∀ t < 8, m.dmem.get? ((c0.envAt k (g0 (fx rt σ m S a) (gE a i)) m).base r + BitVec.ofNat 64 (o + t)) = some (byteOf (e.eval (c0.envAt k (g0 (fx rt σ m S a) (gE a i)) m)) t) := fun {r o sz b u e} hb he hw t ht ↦ by
      rw [show (c0.envAt k (g0 (fx rt σ m S a) (gE a i)) m).base r = b from Env.base_eq hb, he, ← shift_add]
      rw [hw.byte ht]
      unfold byteOf
      rw [Nat.pow_mul]
    have z : ∀ {b u : BitVec 64}, WordAt m.dmem b 8 u.toNat → WordAt m.dmem (b + BitVec.ofNat 64 0) 8 u.toNat := fun h ↦ by rw [BitVec.add_zero]; exact h
    have hl64 : (BitVec.ofNat 64 (tk a i).2.length).toNat = (tk a i).2.length := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    simp only [c0, Lay.cut, L0, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inr (kw (r := 3) (e := .var 28) rfl rfl (z hh.1))
    · exact .inr (kw (r := 3) (e := .var 26) rfl rfl hh.2.1)
    · exact .inr (kw (r := 3) (e := .var 35) (u := BitVec.ofNat 64 (tk a i).2.length) rfl rfl (by rw [hl64]; exact hh.2.2))
    · exact .inr (kw (r := 5) (e := .var 20) rfl rfl (z h.buf))
    · exact .inr (kw (r := 5) (e := .var 20) rfl rfl h.next)
    · exact .inr (kw (r := 5) (e := .var 21) rfl rfl h.cap)
    · exact .inr (kw (r := 5) (e := .var 34) rfl rfl (by have := h.stop; rw [← hi] at this; exact this))
    · exact .inr (kw (r := 5) (e := .lit 0) rfl rfl h.front)
    · exact .inr (kw (r := 5) (e := .lit 0) rfl rfl h.back)
    · exact .inl rfl
    · exact .inr (got_word hrt (by decide) (A := c0) (r := 1) (n := 8) rfl)
    · exact .inr (got_word hrt (by decide) (A := c0) (r := 2) (n := 8) rfl)
  · simp only [c0, Lay.cut, L0, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> exact Env.base_eq rfl

/-- **`Vec<u8>::from_iter` of the opening's tokens meets its contract.** -/
theorem join_spec (hp : Placed code k) (hmal : MallocSpec rt Sr) (hfree : FreeSpec rt Sr) (hres : Runtime.ReserveStopFor Runtime.AllocAbort pcsReserveSym 1 1 rt Sr) (hS : Sr + 256 ≤ S) : JoinSpec k rt S := by
  intro σ a m hpre
  rw [show Kraken.label! entryLabel = Host.addrOf k from hp.label (j := 0) rfl]
  obtain ⟨hv, hb⟩ := ok_of hpre (by omega)
  obtain ⟨i, hi⟩ : ∃ i, i + 1 = a.toks.length := ⟨a.toks.length - 1, by have := hv.n0; have h1 : 0 < a.toks.length := this; omega⟩
  have hn : i < a.toks.length := by omega
  obtain ⟨g, h0⟩ := enter (k := k) hpre (by omega) hi
  have sub : ∀ {s st : MachineState}, Reaches ⟨m, Host.addrOf k⟩ s → SubEnd pcsReserveSym s st → StageStop (joinStage k) ⟨m, Host.addrOf k⟩ st := fun h1 h2 ↦ by
    obtain ⟨c, r1, r2, r3, r4⟩ := h2.pre h1
    have hl : Std.AllocGlobal2.entryLabel = pcsReserveSym := sym217
    exact .sub (d := growSub pcsReserveSym) (by show growSub pcsReserveSym ∈ [growSub Std.AllocGlobal2.entryLabel]; rw [hl]; exact List.mem_singleton_self _) r1 r2 ⟨r3, r4⟩
  refine (eventually_reaches (start hp hv hn hmal hS h0)).bind fun st2 ⟨⟨⟨new', g', h2⟩, hans⟩, hr2⟩ ↦ ?_
  refine (eventually_reaches (s120 hp hv h2)).bind fun st3 ⟨h3, hr3⟩ ↦ ?_
  rcases h3 with ⟨hz, hex, hr⟩ | ⟨p, g3, hnew, hgp, h3⟩
  · rw [hz] at hans
    have ha := hans.answered hr
    rw [h2.at2.pc] at ha
    exact .done _ (.inr (.lib (malloc_mem (i := 119) (by decide +kernel)) hex ha))
  refine (eventually_reaches (s122 hp hv hi hnew hgp h3)).bind fun st4 ⟨⟨g4, h4⟩, hr4⟩ ↦ ?_
  refine (eventually_reaches (loop hp hv hfree hres hS _ i 1 p _ g4 st4 (Nat.le_refl _) (cap0_pos _).1 h4)).bind fun st5 ⟨h5, hr5⟩ ↦ ?_
  have hr04 := (hr2.trans hr3).trans hr4
  rcases h5 with ⟨p, c, g5, hc0, h5⟩ | h5
  swap
  · exact .done _ (.inr (sub hr04 h5))
  refine (s194 hp hv hfree hS h5).bind fun st6 ⟨g6, h6⟩ ↦ (s421 hp hv h6).mono fun st7 ⟨e1, e2, e3, hp7, hs7, w0, w1, w2, hout⟩ ↦ .inl ⟨e1, e2, ?_⟩
  have hm : (p, c) ∈ [(p, c)] := List.mem_singleton_self _
  have hsz := hp7.size hm
  have hle : a.bytes.length ≤ c := h6.p.le
  simp only at hsz
  have hwr : ∀ q, (InRange (reg m .rdi) 24 q ∨ InRange (reg m .rsi) 96 q) ↔ (fx rt σ m S a).Wr q := fun q ↦ by
    show _ ↔ InRegions [(reg m .rdi, 24), (reg m .rsi, 96)] q
    simp [InRegions]
  obtain ⟨σ', hpost, hown, hsl, hbs, -, hdf⟩ := hp7.swapped e3 hs7
  have hG : (fun q ↦ (fx rt σ m S a).Wr q ∨ InRegions (fx rt σ m S a).gv q) = fun q ↦ InRange (reg m .rdi) 24 q ∨ InRange (reg m .rsi) 96 q ∨ InRegions a.blocks q := by
    funext q
    rw [← or_assoc, propext (hwr q), hb]
    rfl
  have hgv : (fx rt σ m S a).gv = a.blocks := hb.symm
  rw [hG, hgv] at hpost
  rw [hgv] at hsl hbs hown
  have us : ∀ {a : BitVec 64} {n : Nat}, WordAt st7.data.dmem a 8 n → n < 2 ^ 64 → UsizeAt st7.data.dmem a n := fun h h' ↦ ProverAsm.Bus.X64.usizeAt_of_wordAt h h'
  refine ⟨σ', p, c, ?_⟩
  rw [ite_eq_right (by omega)]
  refine ⟨hpost, fun q hq ho ↦ ?_, ⟨us w0 (by omega), us w1 p.isLt, us w2 (by omega), hle, hsz.2.1, hsz.2.2.1, ?_, hout⟩, hsl, fun b hb' ↦ ?_, hdf⟩
  · exact (hv.ok.base_off (show HeapBase (fx rt σ m S a).σ0 (fx rt σ m S a).m0 (fx rt σ m S a).gv q by rw [hgv]; exact hown q ho)).1 (.inr ((hwr q).mp hq))
  · unfold NoWrap
    omega
  · obtain rfl := List.mem_singleton.mp hb'
    refine ⟨fun t ht ↦ (hp7.byte hm (inRange_lt (a := p) ht)).1, by unfold NoWrap; show p.toNat + c ≤ _; omega, fun t ht ↦ ⟨hbs _ (inRange_lt ht), hpost.2.2.1.1 _ ((hsl _).mpr (.inr hm)) t ht, fun hs ↦ ?_⟩⟩
    exact (hv.ok.base_off (hp7.byte hm (inRange_lt (a := p) ht)).2).1 (.inl hs)

end

end

#guard_axioms join_spec

end ProverX64V3Clmul.Whir.JoinBytes
