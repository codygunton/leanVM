module

public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.PayVal
public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.Calls
public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.Ev

/-!
# The payloads' loop on the machine (x86-64): what its walks start from

The definitions and facts of `Pay` that do not mention its walks, so that the modules after it need
not wait for them.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.ProverPartClosure1
open ProverAsm.Runtime hiding Conf Placed
open ProverAsm.Runtime.X64 (Conf)
open ProverX64V3Clmul.KeccakGkr.Skip (wordAt)
open ProverAsm.Model.KeccakGkr.Clmul ProverAsm.Model.KeccakGkr.Callees

@[expose] public section

/-- The ranges of the frame that a slice writes. -/
def flPay : List (Nat × Nat) := [(32, 64), (96, 224), (448, 512), (672, 704), (1048, 1088), (1280, 1920), (7648, 8288)]

/-- What a slice writes: the frame's ranges, and the payloads. -/
def limPay : List (Nat × Nat × Nat) := frl flPay ++ [(1, 0, plBytes)]

/-- The masks in the frame. -/
def masks : List (Nat × BitVec 64) := (List.range 4).flatMap fun j ↦ [(7584 + 8 * j, 0xff00ff00ff00ff00#64), (7616 + 8 * j, 0x00ff00ff00ff00ff#64)]

/-- **The block** at `bk`, `12800` words `Bw`, which the body only reads. -/
structure BlkAt [Host] (L : Lay) (S' : Nat) (C : Conf) (d0 : DataMem) (bk : BitVec 64) (Bw : ℕ → BitVec 64) : Prop where
  rg : Rg L S' C d0 bk 102400
  w : ∀ j < 12800, wordAt d0 (bk + BitVec.ofNat 64 (8 * j)) = Bw j

/-- **The payloads in memory.** -/
def PayAt (L : Lay) (P : ℕ → Part) (d : DataMem) : Prop := ∀ p < 1600, ∀ i < 24, L.w d 1 (192 * p + 8 * i) = BitVec.ofNat 64 (P p i)

/-- The registers that the payloads' loop keeps. -/
structure PayR (L : Lay) (bk rb : BitVec 64) (m : MachineData) : Prop where
  rbp : reg m .rbp = rb
  r12 : reg m .r12 = L.pl
  r13 : reg m .r13 = bk
  r14 : reg m .r14 = BitVec.ofNat 64 1

/-- A row's slices on the payloads. -/
def rowF (Bw : ℕ → BitVec 64) (r : ℕ) (pl : ℕ → Part) : ℕ → Part :=
  (List.range 64).foldl (fun pl z ↦ (List.range 5).foldl (payloadStep Bw r z) pl) pl

/-- The words of position `x`. -/
def psW (Bw : ℕ → BitVec 64) (r z x : ℕ) : ℕ → BitVec 64 := words Bw (rowPositions r z x)

/-- **In a slice**, from memory `d1`: the registers, the five positions, and nothing changed but the ranges `lim`. -/
structure SlI [Host] (lim : List (Nat × Nat × Nat)) (L : Lay) (S' k : Nat) (d0 d1 : DataMem) (bk rb : BitVec 64) (r z i : Nat) (st : MachineState) : Prop where
  at_ : At L S' k d0 i st
  pr : PayR L bk rb st.data
  rbx : reg st.data .rbx = BitVec.ofNat 64 (320 * r)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (z + 1)
  pos : ∀ y < 5, L.w st.data.dmem 0 (1048 + 8 * y) = BitVec.ofNat 64 (rowPositions r z y)
  chg : Chg L S' lim d1 st.data.dmem

end

public section

theorem flPay_ok : LimOk (frl flPay) := by
  intro p hp
  simp only [frl, flPay, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

theorem limPay_ok : LimOk limPay := by
  intro p hp
  simp only [limPay, frl, flPay, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> exact ⟨by decide, by decide⟩

section
variable [Host] {L : Lay} {S' k : Nat} {C : Conf} {d0 d1 : DataMem} {bk rb : BitVec 64}

omit [Host] in
theorem PayR.keep {m m' : MachineData} (h : PayR L bk rb m) (hk : ∀ g ∈ [Reg64.rbp, .r12, .r13, .r14], reg m' g = reg m g) : PayR L bk rb m' :=
  ⟨(hk _ (by simp)).trans h.rbp, (hk _ (by simp)).trans h.r12, (hk _ (by simp)).trans h.r13, (hk _ (by simp)).trans h.r14⟩

/-- A walk's end is a state of the body. -/
theorem Lf.at {T : Tp} {rs : List Rk} {ret : BitVec 64} {m : MachineData} {lf : Leaf} {st : MachineState} (h : Lf k T L rs ret m lf st) {i : Nat}
    (hs : lf.stop = .at i) (hr : lf.S.reg .rsp = some (.ptr 0 0)) (hdf : m.df = false) (hl : Live L S' d0 m.dmem) {lim : List (Nat × Nat × Nat)}
    (hc : Chg L S' lim m.dmem st.data.dmem) (hk : LimOk lim) : At L S' k d0 i st :=
  ⟨by have := h.ok; rw [hs] at this; exact this, h.rsp hr, h.df.trans hdf, hl.step h.kept hc hk⟩

omit [Host] in
theorem rowPos_lt {r z x : Nat} (hr : r < 5) (hz : z < 64) (hx : x < 5) : rowPositions r z x < 1600 := by unfold rowPositions; omega

variable {B : Body L S' C k d0}

/-- The ranges of the frame that a product writes. -/
def flPr : List (Nat × Nat) := [(32, 64), (96, 224), (448, 512), (672, 704)]

/-- A walk that writes nothing, at a loop's head or end. -/
theorem smT_ok : smT.Ok L S' C d0 [] :=
  ⟨fun _ h ↦ (nomatch h), rfl, List.pairwise_singleton _ _, fun _ _ _ h ↦ (nomatch h), by decide⟩

theorem Body.sm (B : Body L S' C k d0) {i n : Nat} {cuts : List Nat} {lv : List Leaf} (hw : runZ ProverPartClosure1.code jumps cuts n i smT.tpl.S = some lv)
    (hret : ∀ lf ∈ lv, ∃ j, lf.stop = .at j) {st : MachineState} (h : At L S' k d0 i st) {P : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ st1, Lf k smT L [] 0 st.data lf st1 → Eventually C.tr P st1) : Eventually C.tr P st :=
  smT.go B.geo B.cs B.code h.live smT_ok (by decide) h.rsp (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h))
    (ret := 0) hw (fun lf hlf ↦ by obtain ⟨j, e⟩ := hret lf hlf; rw [e]; trivial) h.pc cont

/-- A walk with no write leaves memory as it was. -/
theorem Lf.same {T : Tp} {rs : List Rk} {ret : BitVec 64} {m : MachineData} {lf : Leaf} {st : MachineState} (h : Lf k T L rs ret m lf st) (hm : lf.S.mem = []) :
    Chg L S' [] m.dmem st.data.dmem := h.chg (lim := []) (by simp [writesWithin, hm]) fun _ h ↦ (nomatch h)

omit [Host] in
theorem Chg.nil {d d' : DataMem} {lim : List (Nat × Nat × Nat)} (h : Chg L S' [] d d') : Chg L S' lim d d' := h.mono fun _ h ↦ (nomatch h)

theorem PayAt.keep (hg : Geo L S' C) {Pl : ℕ → Part} {d d' : DataMem} (h : PayAt L Pl d) {lim : List (Nat × Nat × Nat)} (hc : Chg L S' lim d d')
    (hl : ∀ p ∈ lim, p.1 < 4 ∧ p.2.2 ≤ sz p.1 ∧ p.1 ≠ 1) : PayAt L Pl d' := fun p hp i hi ↦
  (hg.w hc (by decide) (show 192 * p + 8 * i + 8 ≤ 307200 by omega) fun q hq ↦ ⟨(hl q hq).1, (hl q hq).2.1, fun e ↦ absurd e (hl q hq).2.2⟩).trans (h p hp i hi)

/-- What the payloads' loop writes. -/
@[expose] def limPl : List (Nat × Nat × Nat) := frl ((64, 72) :: flPay) ++ [(1, 0, plBytes)]

omit [Host] in
theorem limPl_ok : LimOk limPl := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨by decide, by decide⟩
  · exact limPay_ok p hp

omit [Host] in
theorem limPl_of {d d' : DataMem} (h : Chg L S' limPay d d') : Chg L S' limPl d d' :=
  h.mono fun p hp ↦ ⟨p, List.mem_cons_of_mem _ hp, rfl, Nat.le_refl _, Nat.le_refl _⟩

end

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
