module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Writes
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Glue

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the placed write's put: `PAt` across a piece

As `Deref.Write.Keep` for `KECCAK`'s frame writes (`fwOffs`): a piece (`PutKit.PCtx` over the
handler's context at a later machine) writes the frame's callee slot, frame ranges of `fw` and the
segment; these carry `PAt` across it (`PAt.of_step`).

- `frame_nums`: the frame's place as numbers;
- `not_rows`: a frame byte below `R + 1152` is no row's;
- `wp_mid`: the piece's writes are the callees' stack or frame bytes off the rows' area;
- `keep_at`: at a cut whose dirty ranges are `fw`'s or the segment's, the frame off `fw` is the
  piece's entry's.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh WP FrIn)

@[expose] public section

/-- **A dirty range of a cut that `keep_at` allows**: the segment's (region 1), or the frame's
callee slot or a range of `fw` (region 0, offsets from `R - 8`). -/
def DirtyOk (q : Nat × Nat × Nat) : Bool :=
  (q.1 == 1 && decide (q.2.2 ≤ 272)) ||
    (q.1 == 0 && (decide (q.2.2 ≤ 8) ||
      fwOffs.any fun f ↦ decide (f.1 + 8 ≤ q.2.1) && decide (q.2.2 ≤ f.1 + 8 + f.2)))

end

public section

variable [Host] {k : Nat} {X : PCtx} {c : OpCtx}

omit [Host] in
theorem fwOffs_le : ∀ f ∈ fwOffs, 0 < f.2 ∧ f.1 + f.2 ≤ 2800 := by decide

/-- **The frame's place as numbers.** -/
theorem frame_nums {d : HCtx} (H : HFrame d) : 8 ≤ d.R.toNat ∧ d.R.toNat + 2800 ≤ 2 ^ 64 := by
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  have hnw : NoWrap (d.R - 8#64) 2808 := H.frame.noWrap
  unfold NoWrap at hnw
  rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] at hnw
  omega

omit [Host] in
/-- **A frame byte below `R + 1152` is no row's.** -/
theorem not_rows {R p : BitVec 64} (htop : R.toNat + 2800 ≤ 2 ^ 64)
    (h : p.toNat < R.toNat + 1152) : ¬ rowsArea R p := by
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

/-- **A piece's writes for `Mid`**: the callees' stack, or frame bytes off the rows' area (its
frame ranges below `1152`). -/
theorem wp_mid (H : HFrame X.d) (hR : X.d.R = c.R) (hS : X.d.S = c.S)
    (hm0 : rspOf c.m0 = c.R) {fr : List (Nat × Nat)}
    (hfr : ∀ q ∈ fr, 0 < q.2 ∧ q.1 + q.2 ≤ 1152) {p : BitVec 64} (hp : WP X fr p) :
    scratchRet c.m0 (c.S + 8) p ∨
      (InRange (frameReg c.R).1 (frameReg c.R).2 p ∧ ¬ rowsArea c.R p) := by
  obtain ⟨h8, htop⟩ := frame_nums H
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
    refine ⟨hf, not_rows htop ?_⟩
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8] at hs
    omega
  · right
    obtain ⟨h0, hle⟩ := hfr q hq
    have hf := PutKit.frIn_of H (fr := fr)
      (fun q hq ↦ ⟨(hfr q hq).1, by have := (hfr q hq).2; omega⟩)
      q hq p hin
    rw [hR] at hf hin
    refine ⟨hf, not_rows htop ?_⟩
    have e : (c.R + BitVec.ofNat 64 q.1).toNat = c.R.toNat + q.1 :=
      ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at hin
    omega

/-- **The frame off `fw` kept** from a piece's entry to a cut whose dirty ranges are `DirtyOk`. -/
theorem keep_at (H : HFrame X.d) (hR : X.d.R = c.R) {B : Cut2}
    {rest : List (Nat × Nat)} (hrs : B.rs = PutKit.rs ++ rest)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH B P g st) (hg : Gh X g)
    (hd : B.dirty.all DirtyOk = true) :
    ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw c p →
      st.data.dmem.get? p = X.d.m0.dmem.get? p := by
  intro p hp hfw
  obtain ⟨h8, htop⟩ := frame_nums H
  have hnwF : NoWrap (X.d.R - 8#64) 2808 := H.frame.noWrap
  rw [hR] at h8 htop hnwF
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) h8
  have hpF : c.R.toNat - 8 ≤ p.toNat ∧ p.toNat < c.R.toNat - 8 + 2808 := by
    have := (ProverX64V3Clmul.Runtime.inRange_iff hnwF).1 hp
    rw [e8] at this
    exact this
  have hreg := PutKit.regions_eq (k := k) (B := B) hrs hg (d := st.data)
  refine hA.frame p fun h ↦ ?_
  rcases h with ⟨q, hq, b, sz, hb, hq1, hq2⟩ | h | h | h
  · have hok := List.all_eq_true.1 hd q hq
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
  · exact h.elim
  · obtain ⟨i, hi, rfl⟩ := addr_of_range (b := X.d.R - 8#64) (n := 2808) (a := p)
      (by rw [hR, e8]; omega) (by rw [hR, e8]; omega)
    exact FrameAddress.out_frame H i hi h
  · have hm : (X.d.m0.dmem.get? p).isSome :=
      mapped_byte H.frame.mapped (by rw [hR]; exact hp)
    unfold Unm at h
    rw [Option.isNone_iff_eq_none] at h
    rw [h] at hm
    cases hm

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put
