module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Next
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Held
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Exit
public import ProverX64V3Clmul.Execute.SegWalk.Arith.MidOf

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: an edge's frame

- `env_gh`: a cut's environment over the frame, the segment and `malloc`'s GOT slot;
- `inLim_cls`: a leaf's write is the segment's, a region's from `3` on, or a frame byte off the
  rows' area;
- `Seg.rows`: the rows' tables in place at a cut, the machine apart from them.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- The ranges of a leaf's writes: the frame's below the rows' area, the segment's, or a region's
from `3` on. -/
def limOk (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q ↦ (q.1 == 0 && decide (q.2.2 ≤ 1160)) || (q.1 == 1 && decide (q.2.2 ≤ 272)) ||
    decide (3 ≤ q.1)

end

public section

variable [Host] {k : Nat} {r : RC}

namespace RC

/-- **A cut's environment** over the frame, the segment and the GOT slot. -/
theorem env_gh {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = rs0 ++ more)
    {g : Nat → BitVec 64} (hg : r.Gh g) {d : MachineData} :
    (B.envAt k g d).regions[0]? = some (r.c.R - 8#64, 2808) ∧
      (B.envAt k g d).regions[1]? = some (r.c.sa, 272) ∧
      (B.envAt k g d).regions[2]? = some (gotAddr "malloc", 8) ∧
      (B.envAt k g d).mem0 = d.dmem ∧ (∀ j, (B.envAt k g d).vars j = g j) := by
  have := regions_gh (k := k) hrs hg (d := d)
  refine ⟨by rw [this]; rfl, by rw [this]; rfl, by rw [this]; rfl, rfl, fun _ ↦ rfl⟩

/-- The frame's bounds as numbers. -/
theorem frame_nums (P : r.Pre) :
    8 ≤ r.c.R.toNat ∧ (r.c.R - 8#64).toNat = r.c.R.toNat - 8 ∧ r.c.R.toNat + 2800 ≤ 2 ^ 64 := by
  have hT := P.on.rt.1.1
  rw [P.pre.rsp] at hT
  have e8 : (r.c.R - 8#64).toNat = r.c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have hnw : NoWrap (frameReg r.c.R).1 (frameReg r.c.R).2 := P.fr.noWrap
  unfold NoWrap frameReg frameRegBytes at hnw
  dsimp only at hnw
  rw [e8] at hnw
  exact ⟨by omega, e8, by omega⟩

/-- **A leaf's write, classified**: in the segment, in a region from `3` on, or a frame byte off
the rows' area. -/
theorem inLim_cls (P : r.Pre) {env : Env} (h0 : env.regions[0]? = some (r.c.R - 8#64, 2808))
    (h1 : env.regions[1]? = some (r.c.sa, 272)) {lim : List (Nat × Nat × Nat)}
    (hl : limOk lim = true) {a : BitVec 64} (ha : InLim env lim a) :
    InRange r.c.sa 272 a ∨ InLim env (lim.filter (3 ≤ ·.1)) a ∨
      (InRange (frameReg r.c.R).1 (frameReg r.c.R).2 a ∧ ¬ rowsArea r.c.R a) := by
  obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := ha
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  rcases hq' with (⟨e, hle⟩ | ⟨e, hle⟩) | hge
  · rw [e, h0] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨h8, e8, htop⟩ := frame_nums P
    rw [e8] at hlo hhi
    refine .inr (.inr ⟨?_, fun hrw ↦ ?_⟩)
    · show InRange (r.c.R - 8#64) 2808 a
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8]
      omega
    · have e2 : (r.c.R + 1152#64).toNat = r.c.R.toNat + 1152 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have := (ProverX64V3Clmul.Runtime.inRange_iff (by rw [e2]; omega)).1 (rowsArea_wide hrw)
      rw [e2] at this
      omega
  · rw [e, h1] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hnwS : NoWrap r.c.sa 272 := P.on.held.disj.1 _ List.mem_cons_self
    exact .inl ((ProverX64V3Clmul.Runtime.inRange_iff hnwS).2 ⟨by omega, by omega⟩)
  · exact .inr (.inl ⟨q, List.mem_filter.2 ⟨hq, by simpa using hge⟩, b, sz, hb, hlo, hhi⟩)

/-- **A leaf's writes**: memory changed only in its ranges. -/
theorem leaf_same {A B : Cut2} {P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {d' : MachineData}
    (hA : At2 k r.m 8 r.O r.OutU A P' g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S d') {σ : List (Nat × Sym)} {p : Nat}
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B p S lim = true) :
    Kept st.data.dmem d'.dmem ∧ SameOutside st.data.dmem d'.dmem (InLim (A.envAt k g st.data) lim) :=
  ⟨hm.kept_ro hA.wf, hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim hok)⟩

/-- The piece's own writes miss the rows' area and blocks. -/
theorem W_rows (P : r.Pre) {p : BitVec 64} (hW : r.W p) :
    ¬ rowsArea r.c.R p ∧ ¬ InRegions (rowBlocks r.c.rs) p := by
  have hrsp : rspOf r.m = r.c.R := P.pre.rsp
  rcases hW with h | ⟨h, hna⟩
  · have hS := P.on.rt.1.1
    rw [hrsp] at hS
    have hstkNW : NoWrap (rspOf r.m - BitVec.ofNat 64 (r.c.S + 8)) (r.c.S + 8 + 8) :=
      stack_noWrap P.on.rt.1
    have e1 : (rspOf r.m - BitVec.ofNat 64 (r.c.S + 8)).toNat = r.c.R.toNat - (r.c.S + 8) := by
      rw [hrsp]; exact ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)
    have h1 := (ProverX64V3Clmul.Runtime.inRange_iff hstkNW).1 h
    rw [e1] at h1
    refine ⟨fun ha ↦ ?_, fun ⟨b, hb, hpb⟩ ↦ ?_⟩
    · obtain ⟨-, -, htop⟩ := frame_nums P
      have e2 : (r.c.R + 1152#64).toNat = r.c.R.toNat + 1152 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have h2 := (ProverX64V3Clmul.Runtime.inRange_iff (by rw [e2]; omega)).1 (rowsArea_wide ha)
      rw [e2] at h2
      omega
    · have hap : Apart b.1 b.2 (rspOf r.m - BitVec.ofNat 64 (r.c.S + 8)) (r.c.S + 8 + 8) := by
        have e : rspOf r.m - BitVec.ofNat 64 (r.c.S + 8) = r.c.R - 8#64 - BitVec.ofNat 64 r.c.S := by
          rw [hrsp, BitVec.ofNat_add]; ring
        rw [e]
        exact P.off.stack b hb
      exact not_inRange_of_apart' (P.rows.live b hb).2.2 hstkNW hap hpb h
  · exact ⟨hna, fun ⟨b, hb, hpb⟩ ↦ not_inRange_of_apart' (P.rows.live b hb).2.2 P.fr.noWrap
      (P.rows.frame b hb) hpb h⟩

variable {σc : RtState} {hc : SegHdrs} {sc : SegMem GPow} {tbc : Option GPowHdr} {d : MachineData}

/-- **The rows' tables at a cut**, the machine's rows the piece's entry's. -/
theorem Seg.rows (P : r.Pre) (hS : r.Seg σc hc sc tbc d) (hrows : sc.seg.rows = r.s.seg.rows) :
    RowsAt σc d.dmem r.c.R sc.seg r.c.rs ∧ RowsOff r.c hc sc tbc :=
  rows_of_step hS.step P.on.held P.on.rt.2.2.1 P.fr P.rows P.off hrows fun _ h ↦ W_rows P h

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Row
