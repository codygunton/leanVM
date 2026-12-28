module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.EntryRun
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Glue
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.After
import Mathlib.Tactic.Ring

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the unplaced write: the frame across a piece

As `Placed.Put.Keep` (`Deref.Write.Keep` for `KECCAK`'s frame writes, `fwOffs`), for the unplaced
write's `put` (`PutKit`, its frame ranges up to `1560`) and `bump` (`RowKit`):

- `not_rows`: a frame byte off the rows' area by its offset;
- `wp_mid`: a `put` piece's writes are the callees' stack or frame bytes off the rows' area;
- `keep_at`: at a cut whose dirty ranges are `fw`'s or the segment's, the frame off `fw` is the
  piece's entry's;
- `put_keep`, `rc_keep`: a frame byte off a cut's dirty ranges is the piece's entry's;
- `cells_not_lim`, `CellsW.agree`: the output cells' lanes (`544` to `752`) off the dirty ranges
  `OffCells`, kept.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh WP FrIn)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (RC)
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome)
open LeanVM.Semantics

@[expose] public section

/-- **A dirty range of a cut that `keep_at` allows**: the segment's (region 1), or the frame's
callee slot or a range of `fw` (region 0, offsets from `R - 8`). -/
def DirtyOk (q : Nat × Nat × Nat) : Bool :=
  (q.1 == 1 && decide (q.2.2 ≤ 272)) ||
    (q.1 == 0 && (decide (q.2.2 ≤ 8) ||
      fwOffs.any fun f ↦ decide (f.1 + 8 ≤ q.2.1) && decide (q.2.2 ≤ f.1 + 8 + f.2)))

/-- **A dirty range off the output cells' lanes**: the segment's (region 1, within its `272`
bytes), or a frame range off region 0's `552` to `760` (the frame's `544` to `752`). -/
def OffCells (q : Nat × Nat × Nat) : Bool :=
  (q.1 == 1 && decide (q.2.2 ≤ 272)) ||
    (q.1 == 0 && (decide (q.2.2 ≤ 552) || decide (760 ≤ q.2.1)))

/-- **The frame's bytes an iteration keeps**: the output cells' lanes, the row's fill, its
counts. -/
def KeptO (o : Nat) : Prop := (544 ≤ o ∧ o < 752) ∨ (1792 ≤ o ∧ o < 1800) ∨ (2112 ≤ o ∧ o < 2232)

/-- **A dirty range off the kept bytes** (`KeptO`), region 0's offsets from `R - 8`. -/
def OffKept (q : Nat × Nat × Nat) : Bool :=
  (q.1 == 1 && decide (q.2.2 ≤ 272)) ||
    (q.1 == 0 && decide ((q.2.2 ≤ 552 ∨ 760 ≤ q.2.1) ∧ (q.2.2 ≤ 1800 ∨ 1808 ≤ q.2.1) ∧
      (q.2.2 ≤ 2120 ∨ 2240 ≤ q.2.1)))

/-- **A dirty range below the frame's `1792`**, region 0's offsets from `R - 8`. -/
def OffHi (q : Nat × Nat × Nat) : Bool :=
  (q.1 == 1 && decide (q.2.2 ≤ 272)) || (q.1 == 0 && decide (q.2.2 ≤ 1800))

end

public section

theorem fwOffs_le : ∀ f ∈ fwOffs, 0 < f.2 ∧ f.1 + f.2 ≤ 2800 := by decide

/-- **A frame byte off the rows' area** (`R + 1152` to `R + 1312`, `R + 1424` to `R + 1456`). -/
theorem not_rows {R p : BitVec 64} (htop : R.toNat + 2800 ≤ 2 ^ 64)
    (h : p.toNat < R.toNat + 1152 ∨ (R.toNat + 1312 ≤ p.toNat ∧ p.toNat < R.toNat + 1424) ∨
      R.toNat + 1456 ≤ p.toNat) : ¬ rowsArea R p := by
  have e : ∀ o, o ≤ 1424 → (R + BitVec.ofNat 64 o).toNat = R.toNat + o := fun o ho ↦
    ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
  rintro (h1 | h1)
  · rw [show (1152#64 : BitVec 64) = BitVec.ofNat 64 1152 from rfl,
      ProverX64V3Clmul.Runtime.inRange_iff (by rw [e 1152 (by decide)]; omega),
      e 1152 (by decide)] at h1
    omega
  · rw [show (1424#64 : BitVec 64) = BitVec.ofNat 64 1424 from rfl,
      ProverX64V3Clmul.Runtime.inRange_iff (by rw [e 1424 (by decide)]; omega),
      e 1424 (by decide)] at h1
    omega

variable [Host] {k : Nat} {X : PCtx} {c : OpCtx}

/-- **A piece's writes for `Mid`**: the callees' stack, or frame bytes off the rows' area (its
frame ranges each off them). -/
theorem wp_mid (H : HFrame X.d) (hR : X.d.R = c.R) (hS : X.d.S = c.S)
    (hm0 : rspOf c.m0 = c.R) {fr : List (Nat × Nat)}
    (hfr : ∀ q ∈ fr, 0 < q.2 ∧ q.1 + q.2 ≤ 2800 ∧
      (q.1 + q.2 ≤ 1152 ∨ (1312 ≤ q.1 ∧ q.1 + q.2 ≤ 1424) ∨ 1456 ≤ q.1))
    {p : BitVec 64} (hp : WP X fr p) :
    scratchRet c.m0 (c.S + 8) p ∨
      (InRange (frameReg c.R).1 (frameReg c.R).2 p ∧ ¬ rowsArea c.R p) := by
  obtain ⟨h8, htop⟩ := frame_num H
  rw [hR] at h8 htop
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) h8
  rcases hp with hs | hs | ⟨q, hq, hin⟩
  · left
    unfold scratchRet at hs ⊢
    rwa [H.rsp, hR, hS, ← hm0] at hs
  · right
    have hf := PutKit.slot_frame H hs
    rw [hR] at hf hs
    refine ⟨hf, not_rows htop (.inl ?_)⟩
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8] at hs
    omega
  · right
    obtain ⟨h0, hle, hoff⟩ := hfr q hq
    have hf := PutKit.frIn_of H (fr := fr) (fun q hq ↦ ⟨(hfr q hq).1, (hfr q hq).2.1⟩) q hq p hin
    rw [hR] at hf hin
    refine ⟨hf, not_rows htop ?_⟩
    have e : (c.R + BitVec.ofNat 64 q.1).toNat = c.R.toNat + q.1 :=
      ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at hin
    omega

/-- **A frame byte off a `put` cut's dirty ranges** is the piece's entry's. -/
theorem put_keep (H : HFrame X.d) {B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k X.d.m0 8 (Out X.d) NoH B P g st)
    {p : BitVec 64} (hp : InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p)
    (hnd : ¬ InLim (B.envAt k g st.data) B.dirty p) :
    st.data.dmem.get? p = X.d.m0.dmem.get? p := by
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  have hnwF : NoWrap (X.d.R - 8#64) 2808 := H.frame.noWrap
  have e8 : (X.d.R - 8#64).toNat = X.d.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have hpF := (ProverX64V3Clmul.Runtime.inRange_iff hnwF).1 hp
  rw [e8] at hpF
  refine hA.frame p fun h ↦ ?_
  rcases h with h | h | h | h
  · exact hnd h
  · exact h.elim
  · obtain ⟨i, hi, rfl⟩ := addr_of_range (b := X.d.R - 8#64) (n := 2808) (a := p)
      (by rw [e8]; omega) (by rw [e8]; omega)
    exact FrameAddress.out_frame H i hi h
  · have hm : (X.d.m0.dmem.get? p).isSome := mapped_byte H.frame.mapped hp
    unfold Unm at h
    rw [Option.isNone_iff_eq_none] at h
    rw [h] at hm
    cases hm

/-- **The frame off `fw` kept** from a piece's entry to a cut whose dirty ranges are `DirtyOk`. -/
theorem keep_at (H : HFrame X.d) (hR : X.d.R = c.R) {B : Cut2}
    {rest : List (Nat × Nat)} (hrs : B.rs = PutKit.rs ++ rest)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH B P g st) (hg : Gh X g)
    (hd : B.dirty.all DirtyOk = true) :
    ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw c p →
      st.data.dmem.get? p = X.d.m0.dmem.get? p := by
  intro p hp hfw
  obtain ⟨h8, htop⟩ := frame_num H
  have hnwF : NoWrap (X.d.R - 8#64) 2808 := H.frame.noWrap
  rw [hR] at h8 htop hnwF
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) h8
  have hpF : c.R.toNat - 8 ≤ p.toNat ∧ p.toNat < c.R.toNat - 8 + 2808 := by
    have := (ProverX64V3Clmul.Runtime.inRange_iff hnwF).1 hp
    rw [e8] at this
    exact this
  have hreg := PutKit.regions_eq (k := k) (B := B) hrs hg (d := st.data)
  refine put_keep H hA (by rw [hR]; exact hp) fun h ↦ ?_
  obtain ⟨q, hq, b, sz, hb, hq1, hq2⟩ := h
  have hok := List.all_eq_true.1 hd q hq
  rw [hreg] at hb
  rcases q with ⟨r, lo, hi⟩
  simp only [DirtyOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.any_eq_true] at hok
  dsimp only at hq1 hq2
  rcases hok with ⟨rfl, hhi⟩ | ⟨rfl, hok⟩
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hap : Apart (X.d.R - 8#64) 2808 X.d.sa 272 := H.frame.seg _ List.mem_cons_self
    rw [hR] at hap
    unfold Apart at hap
    rw [e8] at hap
    omega
  · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hR, e8] at hq1 hq2
    apply hfw
    show frameW c fwOffs p
    rcases hok with hs | ⟨f, hf, hf1, hf2⟩
    · left
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8]
      omega
    · right
      obtain ⟨h0, hle⟩ := fwOffs_le f hf
      refine ⟨f, hf, ?_⟩
      have e : (c.R + BitVec.ofNat 64 f.1).toNat = c.R.toNat + f.1 :=
        ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e]
      omega

/-- **A frame byte off a `RowKit` cut's dirty ranges** is the piece's entry's. -/
theorem rc_keep {r : RC} (P : r.Loc) {B : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k B Q g st) {p : BitVec 64}
    (hp : InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p)
    (hnd : ¬ InLim (B.envAt k g st.data) B.dirty p) :
    st.data.dmem.get? p = r.m.dmem.get? p :=
  hA.frame p fun h ↦ by
    rcases h with h | (h | h) | h | h
    · exact hnd h
    · exact P.frame_not_O hp h
    · exact not_isNone_of_isSome (mapped_byte P.fr.mapped hp) h
    · exact P.frame_not_O hp h
    · exact not_isNone_of_isSome (mapped_byte P.fr.mapped hp) h

omit [Host] in
/-- **The output cells' lanes are off dirty ranges `OffCells`**, regions 0 the frame and 1 the
segment. -/
theorem cells_not_lim [Kraken.Labels] {env : Env} {R sa : BitVec 64}
    (h0 : env.regions[0]? = some (R - 8#64, 2808)) (h1 : env.regions[1]? = some (sa, 272))
    (hR : 8 ≤ R.toNat ∧ R.toNat + 2800 ≤ 2 ^ 64) (hap : Apart (R - 8#64) 2808 sa 272)
    {D : List (Nat × Nat × Nat)} (hD : D.all OffCells = true) {i : Nat} (hi : i < 208) :
    ¬ InLim env D (R + BitVec.ofNat 64 (544 + i)) := by
  rintro ⟨q, hq, b, sz, hb, hlo, hhi⟩
  have hq' := List.all_eq_true.1 hD q hq
  have ep : (R + BitVec.ofNat 64 (544 + i)).toNat = R.toNat + (544 + i) :=
    ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
  have e8 : (R - 8#64).toNat = R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) hR.1
  rw [ep] at hlo hhi
  rcases q with ⟨rq, lo, hi'⟩
  simp only [OffCells, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  dsimp only at hb hlo hhi
  rcases hq' with ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩
  · rw [h1] at hb
    obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj
    unfold Apart at hap
    rw [e8] at hap
    omega
  · rw [h0] at hb
    obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj
    rw [e8] at hlo hhi
    omega

omit [Host] in
/-- An output cell's byte is a frame byte. -/
theorem cell_inFrame {R : BitVec 64} (hR : 8 ≤ R.toNat ∧ R.toNat + 2800 ≤ 2 ^ 64) {i : Nat}
    (hi : i < 208) : InRange (frameReg R).1 (frameReg R).2 (R + BitVec.ofNat 64 (544 + i)) := by
  have e8 : (R - 8#64).toNat = R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) hR.1
  show InRange (R - 8#64) 2808 _
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8,
    ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)]
  omega

omit [Host] in
/-- **The kept words are off dirty ranges `OffKept`**, regions 0 the frame and 1 the segment. -/
theorem kept_not_lim [Kraken.Labels] {env : Env} {R sa : BitVec 64}
    (h0 : env.regions[0]? = some (R - 8#64, 2808)) (h1 : env.regions[1]? = some (sa, 272))
    (hR : 8 ≤ R.toNat ∧ R.toNat + 2800 ≤ 2 ^ 64) (hap : Apart (R - 8#64) 2808 sa 272)
    {D : List (Nat × Nat × Nat)} (hD : D.all OffKept = true) {o : Nat} (ho : KeptO o) :
    ¬ InLim env D (R + BitVec.ofNat 64 o) := by
  rintro ⟨q, hq, b, sz, hb, hlo, hhi⟩
  have hq' := List.all_eq_true.1 hD q hq
  have ho' : o < 2800 := by unfold KeptO at ho; omega
  have ep : (R + BitVec.ofNat 64 o).toNat = R.toNat + o :=
    ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
  have e8 : (R - 8#64).toNat = R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) hR.1
  rw [ep] at hlo hhi
  rcases q with ⟨rq, lo, hi'⟩
  simp only [OffKept, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  dsimp only at hb hlo hhi
  rcases hq' with ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩
  · rw [h1] at hb
    obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj
    unfold Apart at hap
    rw [e8] at hap
    omega
  · rw [h0] at hb
    obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj
    rw [e8] at hlo hhi
    unfold KeptO at ho
    omega

omit [Host] in
/-- A kept byte is a frame byte. -/
theorem kept_inFrame {R : BitVec 64} (hR : 8 ≤ R.toNat ∧ R.toNat + 2800 ≤ 2 ^ 64) {o : Nat}
    (ho : KeptO o) : InRange (frameReg R).1 (frameReg R).2 (R + BitVec.ofNat 64 o) := by
  have e8 : (R - 8#64).toNat = R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) hR.1
  unfold KeptO at ho
  show InRange (R - 8#64) 2808 _
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8,
    ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)]
  omega

omit [Host] in
/-- **A frame byte off a leaf's frame ranges.** -/
theorem lim_miss [Kraken.Labels] {env : Env} {R : BitVec 64}
    (h0 : env.regions[0]? = some (R - 8#64, 2808))
    (hR : 8 ≤ R.toNat ∧ R.toNat + 2800 ≤ 2 ^ 64) {lim : List (Nat × Nat × Nat)} {o : Nat}
    (ho : o < 2800) (h : ∀ q ∈ lim, q.1 = 0 ∧ (q.2.2 ≤ o + 8 ∨ o + 8 < q.2.1)) :
    ¬ InLim env lim (R + BitVec.ofNat 64 o) := by
  rintro ⟨q, hq, b, sz, hb, hlo, hhi⟩
  obtain ⟨hq0, hoff⟩ := h q hq
  rw [hq0, h0] at hb
  obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj
  rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega),
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) hR.1] at hlo hhi
  omega

omit [Host] in
/-- **The frame from `R + 1792` on is off dirty ranges `OffHi`**, regions 0 the frame and 1 the
segment. -/
theorem hi_not_lim [Kraken.Labels] {env : Env} {R sa : BitVec 64}
    (h0 : env.regions[0]? = some (R - 8#64, 2808)) (h1 : env.regions[1]? = some (sa, 272))
    (hR : 8 ≤ R.toNat ∧ R.toNat + 2800 ≤ 2 ^ 64) (hap : Apart (R - 8#64) 2808 sa 272)
    {D : List (Nat × Nat × Nat)} (hD : D.all OffHi = true) {o : Nat} (hlo' : 1792 ≤ o)
    (ho : o < 2800) : ¬ InLim env D (R + BitVec.ofNat 64 o) := by
  rintro ⟨q, hq, b, sz, hb, hlo, hhi⟩
  have hq' := List.all_eq_true.1 hD q hq
  rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)] at hlo hhi
  have e8 : (R - 8#64).toNat = R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) hR.1
  rcases q with ⟨rq, lo, hi'⟩
  simp only [OffHi, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  dsimp only at hb hlo hhi
  rcases hq' with ⟨rfl, hq'⟩ | ⟨rfl, hq'⟩
  · rw [h1] at hb
    obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj
    unfold Apart at hap
    rw [e8] at hap
    omega
  · rw [h0] at hb
    obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj
    rw [e8] at hlo hhi
    omega

omit [Host] in
/-- A byte at `R + o` is a frame byte. -/
theorem byte_inFrame {R : BitVec 64} (hR : 8 ≤ R.toNat ∧ R.toNat + 2800 ≤ 2 ^ 64) {o : Nat}
    (ho : o < 2800) : InRange (frameReg R).1 (frameReg R).2 (R + BitVec.ofNat 64 o) := by
  have e8 : (R - 8#64).toNat = R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) hR.1
  show InRange (R - 8#64) 2808 _
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8,
    ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)]
  omega

omit [Host] in
theorem unframe {R : BitVec 64} (o : Nat) : R - 8#64 + BitVec.ofNat 64 (o + 8) =
    R + BitVec.ofNat 64 o := by
  rw [BitVec.ofNat_add]; ring

omit [Host] in
/-- **A frame word kept by writes to the frame ranges `lim`** (region 0, offsets from `R - 8`)
that miss it. -/
theorem word_off_lim [Kraken.Labels] {E : Env} {R : BitVec 64}
    (hb : E.regions[0]? = some (R - 8#64, 2808)) (hR : 8 ≤ R.toNat ∧ R.toNat + 2800 ≤ 2 ^ 64)
    {lim : List (Nat × Nat × Nat)} {d d' : DataMem} (hso : SameOutside d d' (InLim E lim))
    {o n v : Nat} (hon : o + n ≤ 2800)
    (hoff : lim.all (fun q ↦ q.1 == 0 && (decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)))
      = true)
    (h : WordAt d (R + BitVec.ofNat 64 o) n v) : WordAt d' (R + BitVec.ofNat 64 o) n v :=
  h.of_agree fun i hi ↦ hso _ fun ⟨q, hq, b, sz, hbq, h1, h2⟩ ↦ by
    have hq' := List.all_eq_true.1 hoff q hq
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hq'
    obtain ⟨h0, hq'⟩ := hq'
    rw [h0, hb] at hbq
    obtain ⟨rfl, rfl⟩ := Option.some.inj hbq |> Prod.mk.inj
    have e8 : (R - 8#64).toNat = R.toNat - 8 :=
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) hR.1
    have ea : (R + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = R.toNat + (o + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by have := hR.2; omega)
    rw [e8, ea] at h1 h2
    have := hR.1
    omega

omit [Host] in
/-- **A word a leaf wrote** in the frame, at `R + o`. -/
theorem leaf_word [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {R : BitVec 64} (hb : env.regions[0]? = some (R - 8#64, 2808)) {o n : Nat}
    (hle : o + 8 + n ≤ 2808) {v : Sym} {y : Nat}
    (hw : ∀ i < n, findWrite 0 (o + 8 + i) S.mem = some (v, i)) (hy : (v.eval env).toNat = y)
    (hlt : y < 256 ^ n) : WordAt m.dmem (R + BitVec.ofNat 64 o) n y := by
  subst hy
  have hB := hm.bytesAt_write hb hle hw
  rw [← unframe]
  refine wordAt_of_digits hlt fun i hi ↦ ?_
  rw [hB i (by simpa using hi)]
  simp [byteOf_eq']

omit [Host] in
/-- **The output cells' lanes kept** where memory agrees on the frame's `544` to `752`. -/
theorem CellsW.agree {o : KeccakState} {odd : Bool} {d d' : DataMem} (h : CellsW c o odd d)
    (hag : ∀ i < 208, d'.get? (c.R + BitVec.ofNat 64 (544 + i)) =
      d.get? (c.R + BitVec.ofNat 64 (544 + i))) : CellsW c o odd d' := fun i hi ↦
  ⟨(h i hi).1.of_agree fun b hb ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 544 + 16 * i + b = 544 + (16 * i + b) by
        omega]
      exact hag _ (by omega),
    (h i hi).2.of_agree fun b hb ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 552 + 16 * i + b = 544 + (16 * i + 8 + b) by
        omega]
      exact hag _ (by omega)⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced
