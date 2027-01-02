module

public import ProverX64V3Clmul.Whir.Open.AddOpening.Checks
import all ProverX64V3Clmul.Whir.Open.AddOpening.Checks
public import ProverX64V3Clmul.Whir.Open.GrowVecs.Spec
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Block
public import ProverX64V3Clmul.Whir.Open.Contract
public import ProverX64V3Clmul.Whir.Ends
import ProverAsm.Bus.X64.Coarsen.Vec
import ProverAsm.Transcript.X64Tier.Draw
import ProverAsm.Heavy

/-!
# `ProverState::add_merkle_opening` meets its contract

- `s0`: the entry; the openings' vector grows if it is full. `s11`, `s13`: the opening's three words go to the vector's end, and its length is one more.
- `add_named`: a run returns with the opening added, or an allocation inside the vector's growth was refused. `add_spec`: the same without the call's name.
-/

namespace ProverX64V3Clmul.Whir.Open.AddOpening

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Transcript.ProverStateAddMerkleOpening (code entryLabel)
open ProverX64V3Clmul.Runtime (SpecOrAbort AllocAbort GrowFits)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Statement.TranscriptTier (VecHdr LiveSwap)
open ProverX64V3Clmul.Whir.Open.GrowVecs (GrowVecsSpec)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Protocol.KeccakHash

set_option Elab.async false

/-! ## The checks -/

@[expose] public section

theorem e0a : edgeC 32 [] c0 c11 w0.S0 = true := by decide +kernel
theorem e0b : callC 32 [] [] c0 c11 w0.S1 [] [(2, 0, 16)] [(2, 0, 20), (2, 8, 21)] = true := by decide +kernel
theorem r0a : w0.S1.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem r0b : w0.S1.reg .rdi = some (.bin .add .W64 (.var 5) (.lit 264)) := by decide +kernel
theorem e11 : edgeC 32 [(22, .bin .add .W64 (.var 21) (.bin .mul .W64 (.bin .add .W64 (.var 19) (.bin .mul .W64 (.var 19) (.lit 2))) (.lit 8)))] c11 c13 w11.S0 = true := by decide +kernel
theorem e13 : exitOk 32 c13.toCut w13.S0 (.var 16) [(0, 0, 32), (2, 16, 24), (3, 0, 24)] = true := by decide +kernel
theorem f13a : ∀ j < 3, ∀ t < 8, findWrite 3 (8 * j + t) w13.S0.mem = some (.load 1 (8 * j) 8, t) := by decide +kernel
theorem f13b : ∀ t < 8, findWrite 2 (16 + t) w13.S0.mem = some (.bin .add .W64 (.var 19) (.lit 1), t) := by decide +kernel
theorem k13 : ∀ j < 2, ∀ t < 8, findWrite 2 (8 * j + t) w13.S0.mem = none := by decide +kernel

/-! ## The facts -/

/-- The call: the `ProverState`, the opening's `Vec`, the openings' vector and its length. -/
structure Cx where
  ps : BitVec 64
  a : BitVec 64
  hd : VecHdr
  n : Nat

/-- The openings' vector, in the `ProverState`. -/
def Cx.v (v : Cx) : BitVec 64 := v.ps + BitVec.ofNat 64 264

/-- **What the call finds.** -/
structure Ok' [Kraken.Labels] (x : Fx) (v : Cx) : Prop where
  ok : Ok x
  F : x.F = 32
  gv : x.gv = v.hd.block 24
  ra : In x.Rd v.a 24
  rv : In x.Wr v.v 24
  w0 : WordAt x.m0.dmem v.v 8 v.hd.cap.toNat
  w1 : WordAt x.m0.dmem (v.v + BitVec.ofNat 64 8) 8 v.hd.ptr.toNat
  w2 : WordAt x.m0.dmem (v.v + BitVec.ofNat 64 16) 8 v.n
  le : v.n ≤ v.hd.cap.toNat
  few : v.n < 2 ^ 51
  al8 : v.hd.ptr.toNat % 8 = 0

/-- **There is room** in the vector's buffer of `w.2` elements at `w.1`, which holds the old elements. -/
structure F11 (x : Fx) (v : Cx) (w : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  g4 : g 4 = v.a
  g5 : g 5 = v.ps
  g18 : g 18 = v.v
  g19 : g 19 = BitVec.ofNat 64 v.n
  g20 : g 20 = BitVec.ofNat 64 w.2
  g21 : g 21 = w.1
  lt : v.n < w.2
  al8 : w.1.toNat % 8 = 0
  old : ∀ i < 24 * v.n, d.dmem.get? (w.1 + BitVec.ofNat 64 i) = x.m0.dmem.get? (v.hd.ptr + BitVec.ofNat 64 i)

structure F13 (x : Fx) (v : Cx) (w : BitVec 64 × Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends F11 x v w g d where
  g22 : g 22 = w.1 + BitVec.ofNat 64 (24 * v.n)

/-- The vector's block. -/
def blk (w : BitVec 64 × Nat) : List (BitVec 64 × Nat) := [(w.1, 24 * w.2)]

end

public section

section
variable [Host] {x : Fx} {v : Cx} {k : Nat} {g : Nat → BitVec 64} {st : MachineState} {new : List (BitVec 64 × Nat)} {w : BitVec 64 × Nat}

theorem al5 {B : Cut2} {d : MachineData} (hb : (B.regions g)[2]? = some (g 18, 24)) (g5 : g 5 = v.ps) (g18 : g 18 = v.v) :
    (Sym.var 5).eval (B.envAt k g d) = (B.envAt k g d).base 2 + BitVec.ofInt 64 (-264) := by
  show g 5 = _
  rw [show (B.envAt k g d).base 2 = g 18 from Env.base_eq hb, g18, g5]
  show v.ps = v.ps + BitVec.ofNat 64 264 + BitVec.ofInt 64 (-264)
  rw [BitVec.add_assoc, show BitVec.ofNat 64 264 + BitVec.ofInt 64 (-264) = 0 from by decide]
  exact (BitVec.add_zero _).symm

theorem al4 {B : Cut2} {d : MachineData} (hb : (B.regions g)[1]? = some (g 4, 24)) : (Sym.var 4).eval (B.envAt k g d) = (B.envAt k g d).base 1 + BitVec.ofInt 64 0 := by
  show g 4 = _
  rw [show (B.envAt k g d).base 1 = g 4 from Env.base_eq hb]
  exact (BitVec.add_zero _).symm

theorem good0 (hv : Ok' x v) (g4 : g 4 = v.a) (g5 : g 5 = v.ps) (g18 : g 18 = v.v) {d : MachineData} (hp : Hp x new d) : HeapWalk.Regs x c0 new g ∧ AliasOk k c0 g d :=
  ⟨(L0.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨by show In x.Rd (g 4) 24; rw [g4]; exact hv.ra, trivial⟩ trivial
    ⟨.inl (by show In x.Wr (g 18) 24; rw [g18]; exact hv.rv), trivial⟩ (List.pairwise_singleton _ _) ⟨trivial, trivial⟩, aliasOk ⟨al4 rfl, al5 rfl g5 g18, trivial⟩⟩

theorem F11.good (hv : Ok' x v) : Good x k c11 new (F11 x v w) := fun g _ h hp ↦
  ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨by show In x.Rd (g 4) 24; rw [h.g4]; exact hv.ra, trivial⟩ trivial
    ⟨.inl (by show In x.Wr (g 18) 24; rw [h.g18]; exact hv.rv), trivial⟩ (List.pairwise_singleton _ _) ⟨trivial, trivial⟩, aliasOk ⟨al4 rfl, al5 rfl h.g5 h.g18, trivial⟩⟩

theorem F13.good (hv : Ok' x v) : Good x k c13 (blk w) (F13 x v w) := fun g d h hp ↦ by
  have hlt := h.lt
  have hm : (w.1, 24 * w.2) ∈ blk w := List.mem_singleton_self _
  have hpt : Part (w.1, 24 * w.2) (g 22) 24 := ⟨24 * v.n, h.g22, by show 24 * v.n + 24 ≤ 24 * w.2; omega, by decide⟩
  have hnw := hp.noWrap hm
  refine ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨by show In x.Rd (g 4) 24; rw [h.g4]; exact hv.ra, trivial⟩ trivial
    ⟨.inl (by show In x.Wr (g 18) 24; rw [h.g18]; exact hv.rv), .inr ⟨_, hm, hpt⟩, trivial⟩ (List.pairwise_pair.mpr ?_) ⟨trivial, trivial, trivial⟩,
    aliasOk ⟨al4 rfl, al5 rfl h.g5 h.g18, ?_, trivial⟩⟩
  · refine ChunkWalk.apart_of (by show 0 < 24; decide) (by show 0 < 24; decide) fun i hi j hj e ↦ ?_
    exact (hv.ok.base_off (hp.byte hm (hpt.in_ hj)).2).1 (.inr (by rw [← e, show g (18, 24).1 = g 18 from rfl, h.g18]; exact hv.rv.2.2 i hi))
  · show Sym.eval _ _ = (c13.envAt k g d).base 3 + BitVec.ofInt 64 0
    rw [show (c13.envAt k g d).base 3 = g 22 from Env.base_eq (show (c13.regions g)[3]? = some (g 22, 24) from rfl), h.g22]
    have e1 := nv_add (gv (E := c13.envAt k g d) h.g19) (nv_mul (gv (E := c13.envAt k g d) h.g19) 2)
    have := gp8 (E := c13.envAt k g d) h.g21 e1
    rw [this, show 8 * (v.n + v.n * 2) = 24 * v.n by omega]
    exact (BitVec.add_zero _).symm

/-- **The entry**: there is room, or the vector grows; or its growth was refused. -/
theorem s0 (hp : Placed code k) (hv : Ok' x v) {Sg : Nat} (hgr : GrowVecsSpec x.rt Sg) (hS : Sg + 32 ≤ x.S) (g4 : g 4 = v.a) (g5 : g 5 = v.ps) (g18 : g 18 = v.v)
    (g19 : g 19 = BitVec.ofNat 64 v.n) (g20 : g 20 = BitVec.ofNat 64 v.hd.cap.toNat) (g21 : g 21 = v.hd.ptr) (h : HAt x k c0 (v.hd.block 24) (fun _ d ↦ d = x.m0) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ w g', HAt x k c11 (blk w) (F11 x v w) g' st') ∨ SubEnd Runtime.VecVecU8GrowOne.entryLabel st st') st := by
  have hx := hv.ok
  have hm0 : st.data = x.m0 := h.p
  have hle := hv.le; have hfw := hv.few
  have hcl := v.hd.cap.isLt
  have hb2 : (c0.regions g)[2]? = some (g 18, 24) := rfl
  have l0 : (Sym.var 20).eval (c0.envAt k g st.data) = BitVec.ofNat 64 v.hd.cap.toNat := gv g20
  have l16 : (Sym.var 19).eval (c0.envAt k g st.data) = BitVec.ofNat 64 v.n := gv g19
  have q := nv_not (nv_eq l16 l0 (by omega) (by omega))
  refine At2.walkReach hp h.at2 w0 ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl _ ↦ .done _ (.inl ?_), fun st1 hl hr ↦ ?_, trivial⟩
  · have e := isT q hl.2.1.1
    have hc0 : v.hd.cap ≠ 0 := fun e' ↦ by rw [e'] at hle; exact e (by rw [e']; exact Nat.le_zero.mp hle)
    have hbk : v.hd.block 24 = blk (v.hd.ptr, v.hd.cap.toNat) := ite_eq_right hc0
    rw [hbk] at h
    refine ⟨(v.hd.ptr, v.hd.cap.toNat), _, h.to hx (F11.good hv) hv.F hl e0a fun hp1 hs ↦
      { g4 := g4, g5 := g5, g18 := g18, g19 := g19, g20 := g20, g21 := g21, lt := by show v.n < v.hd.cap.toNat; omega, al8 := hv.al8, old := fun i hi ↦ ?_ }⟩
    have hz : InRange v.hd.ptr (24 * v.hd.cap.toNat) (v.hd.ptr + BitVec.ofNat 64 i) := inRange_lt (by omega)
    exact (hs.blk (c := (v.hd.ptr, 24 * v.hd.cap.toNat)) (List.mem_singleton_self _) hz noW).trans (by rw [hm0])
  · have e : v.n = v.hd.cap.toNat := Decidable.not_not.mp (isF q hl.2.1.1)
    have hrdi : reg st1.data .rdi = v.v := (hl.1.regs .rdi _ r0b).trans (gp (E := c0.envAt k g st.data) g5 (nv_lit 264))
    have hSg : Sg + x.F ≤ x.S := by rw [hv.F]; exact hS
    obtain ⟨hp1, hs1⟩ := h.leaf hx (lim := []) hl.1 (by rw [hv.F]; decide +kernel) fun _ h ↦ absurd h List.not_mem_nil
    have hrsp := h.rsp hl.1 r0a
    have hvw : ∀ q, InRange v.v 16 q → ∃ i < 16, q = v.v + BitVec.ofNat 64 i := fun q hq ↦ by obtain ⟨i, hi, e⟩ := exists_off (b := (v.v, 16)) hq; exact ⟨i, hi, e⟩
    have hnw := hv.rv.1
    have hrd : ∀ o n, o + 8 ≤ 24 → WordAt x.m0.dmem (v.v + BitVec.ofNat 64 o) 8 n → WordAt st1.data.dmem (v.v + BitVec.ofNat 64 o) 8 n := fun o n ho hw ↦ by
      have e' : ∀ i < 8, st1.data.dmem.get? (v.v + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = x.m0.dmem.get? (v.v + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ by
        rw [← hm0]; exact hs1 _ (.inr (.inl (by rw [shift_add]; exact hv.rv.2.2 _ (by omega)))) noW
      exact ⟨fun i hi ↦ by rw [e' i hi]; exact hw.1 i hi, (wordOf_congr e').trans hw.2⟩
    have H := SubEnd.of hl.2.2.1 (h.grow hx hl.1 hl.2.2 (B := c11) (Stp := AllocAbort) (S0 := Sg) (size := 24) (align := 8) (keep := v.hd.cap.toNat) hSg r0a hrdi
      (by unfold NoWrap at hnw ⊢; omega) (clim := [(2, 0, 16)]) (fun q hq ↦ ?_) (hd := v.hd)
      ⟨by have := hrd 0 _ (by decide) (by rw [BitVec.add_zero]; exact hv.w0); rwa [BitVec.add_zero] at this, hrd 8 _ (by decide) hv.w1⟩ (C := (· = max (2 * v.hd.cap.toNat) 4))
      (fun σ hpre _ ↦ hgr σ v.hd st1.data ⟨hpre, .of_lt (by decide) (by omega)⟩) (Nat.le_refl _) rfl (fun _ h ↦ h) (kp := []) (fun y ↦ by simp)
      (h.regs.onlyWr fun r b n hr hb ↦ ?_) rfl (σ := []) (res := []) (resM := [(2, 0, 20), (2, 8, 21)]) (lim := []) (hv.F.symm ▸ e0b)
      (P' := fun new' g' d ↦ ∃ w, new' = blk w ∧ F11 x v w g' d) fun d2 h' hp2 hrv hC hlt hal _ hby hsm hs0 ↦ ?_)
    · refine H.mono fun st2 h2 ↦ h2.imp (fun ⟨new', h2⟩ ↦ ?_) (.pre hr)
      obtain ⟨w, rfl, f2⟩ := h2.p
      exact ⟨w, _, HAt.imp h2 fun _ ↦ f2⟩
    · obtain ⟨i, hi, rfl⟩ := hvw q hq
      have hW := hv.rv.2.2 i (by omega)
      refine ⟨.inr hW, fun hs ↦ hx.wr _ hW ((hx.low hrsp hSg).2 hs), (2, 0, 16), List.mem_singleton_self _, g 18, 24, hb2, ?_, ?_⟩ <;>
      · unfold NoWrap at hnw
        rw [g18, toNat_add_ofNat _ _ (by omega)]
        simp only; omega
    · obtain rfl : r = 2 := by simpa [c0, Lay.cut, L0] using hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb2.symm.trans hb))
      rw [g18]; exact hv.rv
    · have hbE : (c0.envAt k g st.data).base 2 = v.v := (Env.base_eq hb2).trans g18
      have e20 : gC [] [] [(2, 0, 20), (2, 8, 21)] (c0.envAt k g st.data) d2 20 = h'.cap := by
        show word d2.dmem ((c0.envAt k g st.data).base 2 + BitVec.ofNat 64 0) = _
        rw [hbE, BitVec.add_zero]; exact word_at hrv.1
      have e21 : gC [] [] [(2, 0, 20), (2, 8, 21)] (c0.envAt k g st.data) d2 21 = h'.ptr := by
        show word d2.dmem ((c0.envAt k g st.data).base 2 + BitVec.ofNat 64 8) = _
        rw [hbE]; exact word_at hrv.2
      have hF : F11 x v (h'.ptr, h'.cap.toNat) (gC [] [] [(2, 0, 20), (2, 8, 21)] (c0.envAt k g st.data) d2) d2 :=
        { g4 := g4, g5 := g5, g18 := g18, g19 := g19, g20 := e20.trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]), g21 := e21, lt := by show v.n < h'.cap.toNat; omega, al8 := hal
          old := fun i hi ↦ by
            have hc0 : v.hd.cap ≠ 0 := fun e' ↦ by rw [e, e'] at hi; exact absurd hi (Nat.not_lt_zero _)
            have hmem : (v.hd.ptr, 24 * v.hd.cap.toNat) ∈ v.hd.block 24 := by rw [show v.hd.block 24 = [_] from ite_eq_right hc0]; exact List.mem_singleton_self _
            exact (hby i (by omega)).trans ((hs0.blk hmem (inRange_lt (a := v.hd.ptr) (by omega)) noW).trans (by rw [hm0])) }
      obtain ⟨b1, b2⟩ := F11.good (k := k) hv _ _ hF hp2
      exact ⟨b1, b2, _, rfl, hF⟩

/-- **What a run returns with.** -/
@[expose] def Out (x : Fx) (v : Cx) (w : BitVec 64 × Nat) (st' : MachineState) : Prop :=
  st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧ (∀ r, calleeSaved r = true → st'.data.regs.get64 r = x.m0.regs.get64 r) ∧ Hp x (blk w) st'.data ∧
    SameOutside x.m0.dmem st'.data.dmem (fun q ↦ x.σ0.own q ∨ scratch x.m0 x.S q ∨ x.Wr q ∨ (x.m0.dmem.get? q).isNone ∨ InRegions x.gv q) ∧
    (WordAt st'.data.dmem v.v 8 w.2 ∧ WordAt st'.data.dmem (v.v + BitVec.ofNat 64 8) 8 w.1.toNat ∧ WordAt st'.data.dmem (v.v + BitVec.ofNat 64 16) 8 (v.n + 1)) ∧
    (v.n < w.2 ∧ w.1.toNat % 8 = 0) ∧ (∀ j < 3, WordAt st'.data.dmem (w.1 + BitVec.ofNat 64 (24 * v.n + 8 * j)) 8 (wordOf x.m0.dmem (v.a + BitVec.ofNat 64 (8 * j)) 8)) ∧
    ∀ i < 24 * v.n, st'.data.dmem.get? (w.1 + BitVec.ofNat 64 i) = x.m0.dmem.get? (v.hd.ptr + BitVec.ofNat 64 i)

/-- **The opening goes to the vector's end.** -/
theorem s11 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c11 (blk w) (F11 x v w) g st) : Eventually (step1 Host.exe) (Out x v w) st := by
  have f := h.p
  have hm : (w.1, 24 * w.2) ∈ blk w := List.mem_singleton_self _
  refine h.at2.walk hp w11 ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  have e1 := nv_add (gv (E := c11.envAt k g st.data) f.g19) (nv_mul (gv (E := c11.envAt k g st.data) f.g19) 2)
  have a22 := gp8 (E := c11.envAt k g st.data) f.g21 e1
  rw [show 8 * (v.n + v.n * 2) = 24 * v.n by omega] at a22
  have hlt := f.lt
  have h13 : HAt x k c13 (blk w) (F13 x v w) _ st1 := h.to hv.ok (F13.good hv) hv.F hl e11 fun hp1 hs ↦
    { g4 := f.g4, g5 := f.g5, g18 := f.g18, g19 := f.g19, g20 := f.g20, g21 := f.g21, lt := f.lt, al8 := f.al8, g22 := a22
      old := fun i hi ↦ (hs.blk hm (inRange_lt (a := w.1) (by show i < 24 * w.2; omega)) noW).trans (f.old i hi) }
  generalize gOf _ _ = g1 at h13
  have f1 := h13.p
  have hsz := h13.hp.size hm
  simp only at hsz
  have hnw := hv.rv.1
  refine h13.at2.walk hp w13 ⟨trivial, trivial⟩ ⟨fun st2 hl2 ↦ .done _ ?_, trivial⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h13.leave hv.ok hl2.1 (lim := [(2, 16, 24), (3, 0, 24)]) hl2.2.2 (hv.F.symm ▸ e13) (by decide)
  have hb2 : (c13.regions g1)[2]? = some (g1 18, 24) := rfl
  have hb3 : (c13.regions g1)[3]? = some (g1 22, 24) := rfl
  have k0 := h13.known hl2.1 (w := ⟨2, 0, 8, .var 20⟩) (by decide) rfl hb2 (by decide) (k13 0 (by decide))
  have k1 := h13.known hl2.1 (w := ⟨2, 8, 8, .var 21⟩) (by decide) rfl hb2 (by decide) (k13 1 (by decide))
  have k2 := HAt.wroteW hl2.1 (r := 2) (o := 16) (sz := 24) hb2 (by decide) f13b
  rw [show ((Sym.var 20).eval (c13.envAt k g1 st1.data)).toNat = w.2 by rw [gv f1.g20, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], f1.g18] at k0
  rw [show ((Sym.var 21).eval (c13.envAt k g1 st1.data)).toNat = w.1.toNat from congrArg BitVec.toNat f1.g21, f1.g18] at k1
  rw [show ((Sym.bin .add .W64 (.var 19) (.lit 1)).eval (c13.envAt k g1 st1.data)).toNat = v.n + 1 by
    rw [nv_add (gv f1.g19) (nv_lit 1), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], f1.g18] at k2
  refine ⟨h1, h2, h3, h4, h6, ⟨by have := k0; simp only [BitVec.add_zero] at this; exact this, k1, k2⟩, ⟨f1.lt, f1.al8⟩, fun j hj ↦ ?_, fun i hi ↦ ?_⟩
  · have := HAt.wroteW hl2.1 (r := 3) (o := 8 * j) (sz := 24) hb3 (by omega) (f13a j hj)
    have hl : (Sym.load 1 (8 * j) 8).eval (c13.envAt k g1 st1.data) = BitVec.ofNat 64 (wordOf x.m0.dmem (v.a + BitVec.ofNat 64 (8 * j)) 8) := by
      refine (load_reg (show (c13.regions g1)[1]? = some (g1 4, 24) from rfl)).trans (num_eq ?_)
      rw [f1.g4]
      exact wordOf_congr fun t ht ↦ h13.hp.read hv.ok (by rw [shift_add]; exact hv.ra.2.2 _ (by omega))
    rw [hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (word_lt _ _), f1.g22, shift_add] at this
    exact this
  · have hz : InRange w.1 (24 * w.2) (w.1 + BitVec.ofNat 64 i) := inRange_lt (by omega)
    refine (h5.blk hm hz fun hW ↦ ?_).trans (f1.old i hi)
    rcases inLim_append.mp (show InLim (c13.envAt k g1 st1.data) ([(2, 16, 24)] ++ [(3, 0, 24)]) _ from hW) with hW | hW
    · exact offWr hv.ok h13.hp hm hb2 (by rw [f1.g18]; exact hv.rv) (Nat.le_refl _) _ hz hW
    · obtain ⟨j, -, hj, e⟩ := inLim_win hW hb3 (by unfold NoWrap; rw [f1.g22, toNat_add_ofNat _ _ (by omega)]; omega) (Nat.le_refl _)
      rw [f1.g22, shift_add] at e
      have := (addr_inj (p := w.1) (i := i) (j := 24 * v.n + j) (by omega) (by omega)).mp e
      omega

end

/-! ## The contract -/

/-- The call at `m`. -/
@[expose] def fx [Kraken.Labels] (rt : Runtime) (σ : RtState) (m : MachineData) (S : Nat) (hd : VecHdr) : Fx :=
  { Fx.of rt σ m S 32 [] [(reg m .rsi, 24)] [(reg m .rdi + BitVec.ofNat 64 264, 24)] with gv := hd.block 24 }

/-- **The calls of `add_merkle_opening` that may end at a refused allocation.** -/
@[expose] def addStage [Host] : Stage := { allocStage 0 [] with subs := [Runtime.VecVecU8GrowOne.entryLabel].map growSub }

section
variable [Host] {rt : Runtime} {k S Sg : Nat} {σ : RtState} {sponge : Sponge} {proof : List UInt8} {openings : List (List UInt8)} {b : PsBufs} {ptr : BitVec 64} {cap : Nat} {bytes : List UInt8}
  {m : MachineData}

/-- The openings' vector as a header. -/
@[expose] def hdOf (b : PsBufs) : VecHdr := ⟨BitVec.ofNat 64 b.openings.2, b.openings.1⟩

omit [Host] in
theorem hdOf_cap (b : PsBufs) (h : b.openings.2 < 2 ^ 63) : (hdOf b).cap.toNat = b.openings.2 := by
  show (BitVec.ofNat 64 b.openings.2).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

omit [Host] in
theorem usize_mapped {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) : ∀ i < 8, (d.get? (a + BitVec.ofNat 64 i)).isSome := (ProverAsm.Bus.X64.wordAt_of_usizeAt h).1

omit [Host] in
theorem mapped24 {d : DataMem} {a : BitVec 64} {n0 n1 n2 : Nat} (h0 : UsizeAt d a n0) (h1 : UsizeAt d (off a 8) n1) (h2 : UsizeAt d (off a 16) n2) : Mapped d a 24 := fun i hi ↦ by
  have e : ∀ o j, off a o + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (o + j) := fun o j ↦ shift_add a o j
  have h : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ 16 ≤ i := by omega
  rcases h with h | h | h
  · exact usize_mapped h0 i h
  · have := usize_mapped h1 (i - 8) (by omega); rwa [e, show 8 + (i - 8) = i by omega] at this
  · have := usize_mapped h2 (i - 16) (by omega); rwa [e, show 16 + (i - 16) = i by omega] at this

/-- **What the precondition gives.** -/
theorem ok_of (hpre : AddPre rt S σ sponge proof openings b ptr cap bytes m) (hS : 32 ≤ S) : Ok' (fx rt σ m S (hdOf b)) ⟨reg m .rdi, reg m .rsi, hdOf b, openings.length⟩ := by
  obtain ⟨hrt, hr, ⟨-, -, u0, u1, u2, hle, hc63, -, hal, -⟩, ⟨a0, a1, a2, -⟩, hR, hbl, -, hfw⟩ := hpre
  have hcp := hdOf_cap b hc63
  have hR1 := hR.1 _ List.mem_cons_self
  have hR2 := hR.1 (reg m .rsi, 24) (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have hap := List.pairwise_pair.mp hR.2
  have e1 : (reg m .rdi + BitVec.ofNat 64 264).toNat = (reg m .rdi).toNat + 264 := toNat_add_ofNat _ _ (by have := hR1.1.1; unfold NoWrap at this; simp only [proverStateBytes] at this; omega)
  have hsub : ∀ q, InRange (reg m .rdi + BitVec.ofNat 64 264) 24 q → InRange (reg m .rdi) 288 q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := exists_off (b := (reg m .rdi + BitVec.ofNat 64 264, 24)) hq
    simp only at hi ⊢
    rw [shift_add]; exact inRange_lt (by omega)
  have hnw1 := hR1.1.1; have hap1 := hR1.1.2; have hnw2 := hR2.1.1
  have hrg : Regions σ m S ([(reg m .rsi, 24)] ++ [(reg m .rdi + BitVec.ofNat 64 264, 24)]) := by
    refine ⟨fun r hr' ↦ ?_, List.pairwise_pair.mpr ?_⟩
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · exact hR2
      · obtain rfl := List.mem_singleton.mp hr'
        refine ⟨⟨?_, ?_⟩, fun i hi ↦ ?_, fun l hl i hi hq ↦ hR1.2.2 l hl i hi (hsub _ hq)⟩
        · unfold NoWrap at hnw1 ⊢; simp only [proverStateBytes] at hnw1 ⊢; omega
        · unfold Apart at hap1 ⊢; simp only [proverStateBytes] at hap1 ⊢; omega
        · have := hR1.2.1 (264 + i) (by show _ < 288; simp only at hi; omega)
          rwa [show off (reg m .rdi) (264 + i) = off (reg m .rdi + BitVec.ofNat 64 264) i from (shift_add _ _ _).symm] at this
    · unfold Apart at hap ⊢; simp only [proverStateBytes] at hap ⊢; omega
  have ho : ∀ o, off (reg m .rdi + BitVec.ofNat 64 264) o = off (reg m .rdi) (264 + o) := fun o ↦ shift_add _ _ _
  have hmv : Mapped m.dmem (reg m .rdi + BitVec.ofNat 64 264) 24 := mapped24 (n0 := b.openings.2) (n1 := b.openings.1.toNat) (n2 := openings.length) u0 (by rw [ho]; exact u1) (by rw [ho]; exact u2)
  have hok := Fx.of_ok (rt := rt) (gots := []) hrt hr hS (by decide) (fun _ h ↦ absurd h List.not_mem_nil) hrg fun r hr ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact mapped24 a0 a1 a2
    · obtain rfl := List.mem_singleton.mp hr; exact hmv
  obtain ⟨h1, h2, h3⟩ := in_region hrg (r := (reg m .rsi, 24)) List.mem_cons_self (by show 0 < 24; decide)
  obtain ⟨h1', h2', h3'⟩ := in_region hrg (r := (reg m .rdi + BitVec.ofNat 64 264, 24)) (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (by show 0 < 24; decide)
  have wd : ∀ {a : BitVec 64} {n : Nat}, UsizeAt m.dmem a n → WordAt m.dmem a 8 n := fun h ↦ ProverAsm.Bus.X64.wordAt_of_usizeAt h
  refine { ok := hok.give fun q ⟨c, hc, hq⟩ ↦ ?_, F := rfl, gv := rfl, ra := ⟨h1, h2, fun i hi ↦ .inr ⟨_, List.mem_singleton_self _, inRange_lt hi⟩⟩
           rv := ⟨h1', h2', fun i hi ↦ ⟨_, List.mem_singleton_self _, inRange_lt hi⟩⟩, w0 := by show WordAt _ _ 8 (hdOf b).cap.toNat; rw [hcp]; exact wd u0
           w1 := by have := wd u1; rwa [show off (reg m .rdi) 272 = reg m .rdi + BitVec.ofNat 64 264 + BitVec.ofNat 64 8 from (shift_add _ 264 8).symm] at this
           w2 := by have := wd u2; rwa [show off (reg m .rdi) 280 = reg m .rdi + BitVec.ofNat 64 264 + BitVec.ofNat 64 16 from (shift_add _ 264 16).symm] at this
           le := by show _ ≤ (hdOf b).cap.toNat; rw [hcp]; exact hle, few := hfw, al8 := hal }
  rcases block_cases (hdOf b) 24 with ⟨-, hb⟩ | ⟨h0, hb⟩
  · rw [hb] at hc; cases hc
  rw [hb] at hc
  obtain rfl := List.mem_singleton.mp hc
  rw [hcp] at hq
  have hpos : 0 < 24 * b.openings.2 := by
    have : b.openings.2 ≠ 0 := fun e ↦ h0 (by show BitVec.ofNat 64 b.openings.2 = 0; rw [e]; rfl)
    omega
  obtain ⟨-, hoff, hp1, hp2⟩ := hbl (b.openings.1, 24 * b.openings.2) (by simp) hpos
  have hsw : NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 8) := by
    have := hrt.1.1; have := hrt.1.2.1
    unfold NoWrap; rw [ChunkWalk.toNat_sub hrt.1.1]; omega
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
  · rcases hs with hs | ⟨r, hr, hs⟩
    · exact apart_not hoff.2 hoff.1 hsw hq hs
    · obtain rfl := List.mem_singleton.mp hr
      exact apart_not hp1 hoff.1 hnw1 hq (hsub _ hs)
  · rcases hs with ⟨l, hl, -⟩ | ⟨r, hr, hs⟩
    · cases hl
    · obtain rfl := List.mem_singleton.mp hr
      exact apart_not hp2 hoff.1 hnw2 hq hs

theorem enter (hpre : AddPre rt S σ sponge proof openings b ptr cap bytes m) (hS : 32 ≤ S) : ∃ g, g 4 = reg m .rsi ∧ g 5 = reg m .rdi ∧ g 18 = reg m .rdi + BitVec.ofNat 64 264 ∧
    g 19 = BitVec.ofNat 64 openings.length ∧ g 20 = BitVec.ofNat 64 (hdOf b).cap.toNat ∧ g 21 = (hdOf b).ptr ∧
    HAt (fx rt σ m S (hdOf b)) k c0 ((hdOf b).block 24) (fun _ d ↦ d = (fx rt σ m S (hdOf b)).m0) g ⟨m, Host.addrOf k⟩ := by
  have hv := ok_of hpre hS
  obtain ⟨hrt, hr, ⟨-, -, -, -, -, -, hc63, -⟩, -, -, hbl, -⟩ := hpre
  have hcp := hdOf_cap b hc63
  have hp0 : Hp (fx rt σ m S (hdOf b)) ((hdOf b).block 24) m := Hp.start (x := fx rt σ m S (hdOf b)) ⟨hrt.2.1, hrt.2.2.1, hrt.2.2.2.2.1⟩ (fun c hc ↦ by
    rcases block_cases (hdOf b) 24 with ⟨-, hb⟩ | ⟨h0, hb⟩
    · rw [show (fx rt σ m S (hdOf b)).gv = (hdOf b).block 24 from rfl, hb] at hc; cases hc
    · rw [show (fx rt σ m S (hdOf b)).gv = (hdOf b).block 24 from rfl, hb] at hc
      obtain rfl := List.mem_singleton.mp hc
      rw [hcp]
      have : b.openings.2 ≠ 0 := fun e ↦ h0 (by show BitVec.ofNat 64 b.openings.2 = 0; rw [e]; rfl)
      exact (hbl (b.openings.1, 24 * b.openings.2) (by simp) (by show 0 < 24 * b.openings.2; omega)).1) hr.2
  obtain ⟨b1, b2⟩ := good0 (k := k) (g := g0 (fx rt σ m S (hdOf b)) fun j ↦ if j = 19 then BitVec.ofNat 64 openings.length else if j = 20 then BitVec.ofNat 64 (hdOf b).cap.toNat else if j = 21 then (hdOf b).ptr else
    reg m .rdi + BitVec.ofNat 64 264) hv rfl rfl rfl hp0
  have hlt : openings.length < 2 ^ 64 := by have := hv.few; simp only at this; omega
  have hcl := (hdOf b).cap.isLt
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, .enter hv.ok hp0 b1 rfl rfl rfl (fun w hw ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) b2 rfl⟩
  have hw : w = ⟨0, 32, 8, .var 16⟩ ∨ w = ⟨2, 0, 8, .var 20⟩ ∨ w = ⟨2, 8, 8, .var 21⟩ ∨ w = ⟨2, 16, 8, .var 19⟩ := by
    simp only [c0, Lay.cut, L0, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
    tauto
  rcases hw with rfl | rfl | rfl | rfl
  · exact .inl rfl
  · refine .inr fun i hi ↦ ?_
    have := ChunkWalk.byte_of_word hv.w0 (v := BitVec.ofNat 64 (hdOf b).cap.toNat) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl]) hi
    rw [Nat.zero_add]; exact this
  · refine .inr fun i hi ↦ ?_
    have := ChunkWalk.byte_of_word hv.w1 (v := (hdOf b).ptr) rfl hi
    rw [shift_add] at this; exact this
  · refine .inr fun i hi ↦ ?_
    have := ChunkWalk.byte_of_word hv.w2 (v := BitVec.ofNat 64 openings.length) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]) hi
    rw [shift_add] at this; exact this

omit [Host] in
/-- **A `Vec<u8>` whose record moved and whose bytes stay.** -/
theorem vecBytes_move {d d' : DataMem} {a a' p : BitVec 64} {c : Nat} {bs : List UInt8} (h : VecBytesAt d a p c bs) (hh : ∀ i < 24, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hb : ∀ i < bs.length, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) : VecBytesAt d' a' p c bs := by
  obtain ⟨h0, h8, h16, h1, h2, h3, h4, h5⟩ := h
  exact ⟨ProverAsm.Bus.X64.Coarsen.UsizeAt.move h0 fun i hi ↦ hh i (by omega), ProverAsm.Bus.X64.Coarsen.UsizeAt.move h8 fun i hi ↦ by rw [show off a' 8 = a' + BitVec.ofNat 64 8 from rfl, show off a 8 = a + BitVec.ofNat 64 8 from rfl, shift_add, shift_add]; exact hh _ (by omega),
    ProverAsm.Bus.X64.Coarsen.UsizeAt.move h16 fun i hi ↦ by rw [show off a' 16 = a' + BitVec.ofNat 64 16 from rfl, show off a 16 = a + BitVec.ofNat 64 16 from rfl, shift_add, shift_add]; exact hh _ (by omega), h1, h2, h3, h4,
    fun i hi ↦ (hb i hi).trans (h5 i hi)⟩

/-- **What a run returns with is the contract's.** -/
theorem post (hpre : AddPre rt S σ sponge proof openings b ptr cap bytes m) (hS : 32 ≤ S) {w : BitVec 64 × Nat} {st : MachineState}
    (h : Out (fx rt σ m S (hdOf b)) ⟨reg m .rdi, reg m .rsi, hdOf b, openings.length⟩ w st) : AddPost rt S σ sponge proof openings b ptr cap bytes m st.data := by
  have hv := ok_of hpre hS
  obtain ⟨hrt, hr, ⟨⟨B, hB, hBat⟩, hpf, u0, u1, u2, hle, hc63, hp0, hal, hnwO, hel, heach⟩, harg, hR, hbl, hne, hfw⟩ := hpre
  obtain ⟨-, -, hsv, hp, hso, ⟨w0, w1, w2⟩, ⟨hlt, hal'⟩, hnew, hold⟩ := h
  have hcp := hdOf_cap b hc63
  have hm : (w.1, 24 * w.2) ∈ blk w := List.mem_singleton_self _
  have hsz := hp.size hm
  have hnw := hp.noWrap hm
  simp only at hsz hnw hlt hnew hold
  have hR1 := hR.1 _ List.mem_cons_self
  have hnw1 := hR1.1.1; have hap1 := hR1.1.2
  have hsw : NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 8) := by
    have := hrt.1.1; have := hrt.1.2.1
    unfold NoWrap; rw [ChunkWalk.toNat_sub hrt.1.1]; omega
  have hW : (fx rt σ m S (hdOf b)).Wr = InRange (reg m .rdi + BitVec.ofNat 64 264) 24 := by
    funext q
    exact propext ⟨fun ⟨r, hr, h⟩ ↦ by rwa [List.mem_singleton.mp hr] at h, fun h ↦ ⟨_, List.mem_singleton_self _, h⟩⟩
  -- the old block
  have hgo : ∀ {q}, InRegions ((hdOf b).block 24) q → InRange b.openings.1 (24 * b.openings.2) q := fun {q} ⟨c, hc, hq⟩ ↦ by
    rcases block_cases (hdOf b) 24 with ⟨-, hb⟩ | ⟨-, hb⟩
    · rw [hb] at hc; cases hc
    · rw [hb] at hc; obtain rfl := List.mem_singleton.mp hc; rw [hcp] at hq; exact hq
  have hgo' : ∀ {q}, InRange b.openings.1 (24 * b.openings.2) q → InRegions ((hdOf b).block 24) q := fun {q} hq ↦ by
    have h0 : (hdOf b).cap ≠ 0 := fun e ↦ by
      have := congrArg BitVec.toNat e; rw [hcp] at this
      have h2 : b.openings.2 = 0 := this
      rw [h2] at hq; exact absurd hq (Nat.not_lt_zero _)
    exact ⟨_, by rw [show (hdOf b).block 24 = [_] from ite_eq_right h0]; exact List.mem_singleton_self _, by rw [hcp]; exact hq⟩
  have hsame : ∀ q, (m.dmem.get? q).isSome → ¬ σ.own q → ¬ scratch m S q → ¬ InRange (reg m .rdi + BitVec.ofNat 64 264) 24 q → ¬ InRange b.openings.1 (24 * b.openings.2) q →
      st.data.dmem.get? q = m.dmem.get? q := fun q q1 q2 q3 q4 q5 ↦ hso q fun h' ↦ by
    rcases h' with h' | h' | h' | h' | h'
    · exact q2 h'
    · exact q3 h'
    · rw [hW] at h'; exact q4 h'
    · exact not_none_of_some q1 h'
    · exact q5 (hgo h')
  -- a block of the other buffers
  have hother : ∀ x ∈ b.proof :: (ptr, cap) :: b.each, ∀ i < x.2, st.data.dmem.get? (x.1 + BitVec.ofNat 64 i) = m.dmem.get? (x.1 + BitVec.ofNat 64 i) := fun x hx i hi ↦ by
    have h0 : 0 < x.2 := by omega
    obtain ⟨hl, ho, hp1, -⟩ := hbl x (by simp only [List.mem_cons] at hx ⊢; tauto) h0
    have hcl := hrt.2.2.1.2.2 x hl
    refine hsame _ (hcl.1 i hi) (hrt.2.2.1.1 x hl i hi) (fun hs ↦ apart_not ho.2 ho.1 hsw (inRange_lt hi) (LibcWitness.scratch_scratchRet hs)) (fun hq ↦ ?_) fun hq ↦ ?_
    · obtain ⟨j, hj, e⟩ := exists_off (b := (reg m .rdi + BitVec.ofNat 64 264, 24)) hq
      exact apart_not hp1 ho.1 hnw1 (inRange_lt hi) (by rw [e, shift_add]; exact inRange_lt (by simp only at hj; show _ < 288; omega))
    · have hop : 0 < 24 * b.openings.2 := by have := hq; unfold InRange at this; omega
      exact live_not_both hrt.2.2.1 hl (hbl (b.openings.1, 24 * b.openings.2) (by simp) hop).1 ((List.forall_iff_forall_mem.mp hne) x hx h0) (inRange_lt hi) hq
  have hpsB : ∀ i < 264, (m.dmem.get? (reg m .rdi + BitVec.ofNat 64 i)).isSome → st.data.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) = m.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) := fun i hi hs ↦ by
    have hin : InRange (reg m .rdi) 288 (reg m .rdi + BitVec.ofNat 64 i) := inRange_lt (by omega)
    refine hsame _ hs (hR1.2.1 i (by show i < 288; omega)) (fun h ↦ apart_not hap1 hnw1 hsw hin (LibcWitness.scratch_scratchRet h)) (fun hq ↦ ?_) fun hq ↦ ?_
    · unfold NoWrap at hnw1
      simp only [proverStateBytes] at hnw1
      have e1 : (reg m .rdi + BitVec.ofNat 64 264).toNat = (reg m .rdi).toNat + 264 := toNat_add_ofNat _ _ (by omega)
      rw [inRange_iff (by rw [e1]; omega), e1, toNat_add_ofNat _ _ (by omega)] at hq
      omega
    · have hop : 0 < 24 * b.openings.2 := by have := hq; unfold InRange at this; omega
      obtain ⟨-, ho, hp1, -⟩ := hbl (b.openings.1, 24 * b.openings.2) (by simp) hop
      exact apart_not hp1 ho.1 hnw1 hq hin
  have hlen : B.length = 240 := ProverAsm.Transcript.X64Tier.stateBytes_length hB
  have us : ∀ {a : BitVec 64} {n : Nat}, WordAt st.data.dmem a 8 n → n < 2 ^ 64 → UsizeAt st.data.dmem a n := fun h h' ↦ ProverAsm.Bus.X64.usizeAt_of_wordAt h h'
  have ho : ∀ o, reg m .rdi + BitVec.ofNat 64 264 + BitVec.ofNat 64 o = off (reg m .rdi) (264 + o) := fun o ↦ shift_add _ _ _
  obtain ⟨σ', hpost, hown, hsl, hbs, hfr, hdf⟩ := hp.swapped hsv hso
  have hown' : ∀ i < 24 * w.2, ¬ σ'.own (w.1 + BitVec.ofNat 64 i) := fun i hi ↦ hpost.2.2.1.1 _ ((hsl _).mpr (.inr (List.mem_singleton_self _))) i hi
  have hbase : ∀ {q}, HeapBase σ m ((hdOf b).block 24) q → σ.own q ∨ (m.dmem.get? q).isNone ∨ InRange b.openings.1 (24 * b.openings.2) q := fun h ↦ h.imp_right (Or.imp_right hgo)
  have hlv0 : ∀ y ∈ σ.live, (y ∉ (hdOf b).block 24 ↔ y ≠ (b.openings.1, 24 * b.openings.2)) := fun y hy ↦ by
    rcases block_cases (hdOf b) 24 with ⟨h0, hb⟩ | ⟨-, hb⟩
    · rw [hb]
      refine ⟨fun _ e ↦ ?_, fun _ ↦ List.not_mem_nil⟩
      have h1 := (hrt.2.2.1.2.2 y hy).2.2.2.2.1
      have h2 : b.openings.2 = 0 := by rw [← hcp, h0]; rfl
      rw [e, h2] at h1; exact absurd h1 (Nat.not_lt_zero _)
    · rw [hb, List.mem_singleton, hcp]; rfl
  refine ⟨σ', w, ?_, fun p hp' ho' ↦ ?_, ⟨⟨B, hB, fun i hi ↦ ?_⟩, ?_, ?_, ?_, ?_, ?_, by show w.2 < 2 ^ 63; omega, hsz.2.2.1, hal', ?_, ?_, ?_⟩, (hsl _).mpr (.inr (List.mem_singleton_self _)), fun y ↦ ?_, .inr ⟨?_, hnw, fun i hi ↦ ⟨?_, hown' i hi, ?_⟩⟩, hdf⟩
  · obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hpost
    refine ⟨⟨p1.1, fun q hq ↦ p1.2 q fun h ↦ hq (h.imp_right hgo)⟩, p2, p3, fun q hq ↦ p4 q fun h ↦ hq ?_, fun q hq ↦ ?_, p6, p7⟩
    · rcases h with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl (h.imp (fun h ↦ by rw [hW] at h; exact h) hgo)))
      · exact .inr (.inr (.inr h))
    · rcases p5 q hq with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (h.imp (fun h ↦ by rw [hW] at h; exact h) hgo))
  · obtain ⟨i, hi, rfl⟩ := exists_off (b := (off (reg m .rdi) 264, 24)) hp'
    have hwr := hv.rv.2.2 i hi
    rcases hbase (hown _ ho') with h | h | h
    · have := hR1.2.1 (264 + i) (by simp only at hi; show _ < 288; omega)
      rw [show off (reg m .rdi) (264 + i) = off (reg m .rdi) 264 + BitVec.ofNat 64 i from (shift_add _ _ _).symm] at this
      exact this h
    · exact (hv.ok.st _ (.inr hwr)).1 (.inr (.inl h))
    · exact (hv.ok.st _ (.inr hwr)).1 (.inr (.inr (hgo' h)))
  · exact (hpsB i (by omega) (by rw [hBat i hi]; rfl)).trans (hBat i hi)
  · refine vecBytes_move hpf (fun i hi ↦ ?_) fun i hi ↦ hother _ List.mem_cons_self i (by have := hpf.2.2.2.1; omega)
    obtain ⟨v0, v1, v2, -⟩ := id hpf
    have hmp := mapped24 v0 v1 v2 i hi
    rw [show off (reg m .rdi) 240 = reg m .rdi + BitVec.ofNat 64 240 from rfl, shift_add] at hmp ⊢
    exact hpsB _ (by omega) hmp
  · exact us w0 (by show w.2 < 2 ^ 64; omega)
  · have := us w1 w.1.isLt; rwa [show (Cx.v ⟨reg m .rdi, reg m .rsi, hdOf b, openings.length⟩) = reg m .rdi + BitVec.ofNat 64 264 from rfl, ho] at this
  · have := us w2 (by show openings.length + 1 < _; omega)
    rw [show (Cx.v ⟨reg m .rdi, reg m .rsi, hdOf b, openings.length⟩) = reg m .rdi + BitVec.ofNat 64 264 from rfl, ho] at this
    rw [List.length_append]; exact this
  · rw [List.length_append]; exact hlt
  · rw [List.length_append]; unfold NoWrap at hnw ⊢; show w.1.toNat + 24 * (openings.length + 1) ≤ 2 ^ 64; omega
  · rw [List.length_append, List.length_append, hel]; rfl
  · intro i hi hi'
    rw [List.length_append] at hi
    have hi1 : i < openings.length + 1 := hi
    by_cases h : i < openings.length
    · have h' : i < b.each.length := by omega
      simp only [List.getElem_append_left h, List.getElem_append_left h']
      refine vecBytes_move (heach i h h') (fun j hj ↦ ?_) fun j hj ↦ hother _ (by simp) j (by have := (heach i h h').2.2.2.1; omega)
      rw [show off w.1 (24 * i) = w.1 + BitVec.ofNat 64 (24 * i) from rfl, show off b.openings.1 (24 * i) = b.openings.1 + BitVec.ofNat 64 (24 * i) from rfl, shift_add, shift_add]
      exact hold _ (by omega)
    · obtain rfl : i = openings.length := by omega
      have e1 : (openings ++ [bytes])[openings.length]'(by simp) = bytes := by simp
      have e2 : (b.each ++ [(ptr, cap)])[openings.length]'(by simp [hel]) = (ptr, cap) := by simp [← hel]
      rw [e1, e2]
      obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := harg
      have hw : ∀ j < 3, ∀ n, UsizeAt m.dmem (off (reg m .rsi) (8 * j)) n → UsizeAt st.data.dmem (off w.1 (24 * openings.length + 8 * j)) n := fun j hj n hu ↦ by
        have h1 : WordAt st.data.dmem (w.1 + BitVec.ofNat 64 (24 * openings.length + 8 * j)) 8 (wordOf m.dmem (reg m .rsi + BitVec.ofNat 64 (8 * j)) 8) := hnew j hj
        have h2 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hu).2
        rw [show wordOf m.dmem (reg m .rsi + BitVec.ofNat 64 (8 * j)) 8 = n from h2] at h1
        exact us h1 hu.1
      refine ⟨by have := hw 0 (by decide) cap (by rw [show off (reg m .rsi) (8 * 0) = reg m .rsi from BitVec.add_zero _]; exact a0); exact this, ?_, ?_, a3, a4, a5, a6,
        fun j hj ↦ (hother (ptr, cap) (by simp) j (by show j < cap; omega)).trans (a7 j hj)⟩
      · have := hw 1 (by decide) _ a1
        rwa [show off w.1 (24 * openings.length + 8 * 1) = off (off w.1 (24 * openings.length)) 8 from (shift_add _ _ _).symm] at this
      · have := hw 2 (by decide) _ a2
        rwa [show off w.1 (24 * openings.length + 8 * 2) = off (off w.1 (24 * openings.length)) 16 from (shift_add _ _ _).symm] at this
  · rw [hsl y]
    refine or_congr (and_congr_right fun hy ↦ ?_) Iff.rfl
    rw [List.mem_singleton]; exact hlv0 y hy
  · exact fun i hi ↦ (hp.byte hm (inRange_lt (a := w.1) hi)).1
  · exact hbase (hbs _ (inRange_lt hi))
  · exact fun hs ↦ (hv.ok.base_off (hp.byte hm (inRange_lt (a := w.1) hi)).2).1 (.inl hs)

/-- **`ProverState::add_merkle_opening`, its refused allocation by its callee.** -/
theorem add_named (hp : Placed code k) (hgr : GrowVecsSpec rt Sg) (hS : Sg + 32 ≤ S) (σ : RtState) (sponge : Sponge) (proof : List UInt8) (openings : List (List UInt8)) (b : PsBufs)
    (ptr : BitVec 64) (cap : Nat) (bytes : List UInt8) :
    SpecOrStage addStage (Kraken.label! entryLabel) (AddPre rt S σ sponge proof openings b ptr cap bytes) (AddPost rt S σ sponge proof openings b ptr cap bytes) := by
  intro m hpre
  rw [show Kraken.label! entryLabel = Host.addrOf k from hp.label (j := 0) rfl]
  have hv := ok_of hpre (by omega)
  obtain ⟨g, g4, g5, g18, g19, g20, g21, h0⟩ := enter (k := k) hpre (by omega)
  refine (s0 (v := ⟨reg m .rdi, reg m .rsi, hdOf b, openings.length⟩) hp hv hgr hS g4 g5 g18 g19 g20 g21 h0).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨w, g1, h1⟩ | ⟨c, r1, r2, r3, r4⟩
  · exact (s11 hp hv h1).mono fun st2 h2 ↦ .inl ⟨h2.1, h2.2.1, post hpre (by omega) h2⟩
  · exact .done _ (.inr (.sub (d := growSub _) (List.mem_singleton_self _) r1 r2 ⟨r3, r4⟩))

/-- **`ProverState::add_merkle_opening` meets its contract.** -/
theorem add_spec (hp : Placed code k) (hgr : GrowVecsSpec rt Sg) (hS : Sg + 32 ≤ S) : AddOpeningSpec rt S :=
  fun σ sponge proof openings b ptr cap bytes ↦ (add_named hp hgr hS σ sponge proof openings b ptr cap bytes).orAbort (allocStage_ok 0 _ _)

end

end

#guard_axioms add_named

#guard_axioms add_spec

end ProverX64V3Clmul.Whir.Open.AddOpening
