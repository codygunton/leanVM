module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.STrampCtx
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.VTrampLoop

/-!
# `step_sums`' sums trampoline: an edge in the frame (x86-64)

- `PL`: a cut's facts, `PB` (the kept ghosts, the direction flag, the runtime) and its own;
- `frame_off`: a byte of the frame is off the runtime, was data memory, and is no byte of the
  buffer;
- `next`: **a leaf at a cut** whose writes are in the frame: `PB` kept, the buffer's bytes as they
  were (`bufAt_congr` carries `SumsLayout.BufAt` across);
- `next0`: `next` for a target with no new region and no alias.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove.STramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.Tramp (RtNow)
open ProverX64V3Clmul.KeccakGkr.Prove.VTramp (gOf_keep' gOf_given' inLim_one writes_of_edgeOkF)

@[expose] public section

/-- **A cut's facts**: what every cut knows (`PB`) and the cut's own `L`. -/
def PL [Kraken.Labels] (x : Cx) (L : (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB x g d ∧ L g d

end

public section

section

variable {x : Cx}

/-- The buffer's entry `e`'s half `h`, byte `i`, is a byte of the buffer. -/
theorem buf_half {e h i : Nat} (he : e < x.y.n) (hh : h < 2) (hi : i < 24) :
    x.Buf (x.y.halfA e h + BitVec.ofNat 64 i) := by
  show InRange x.y.buf (48 * x.y.n) (x.y.buf + BitVec.ofNat 64 (48 * e + 24 * h) + BitVec.ofNat 64 i)
  rw [add_add]
  exact inRange_of_lt _ (by omega)

/-- **The buffer at a cut, across memory whose buffer bytes are the same.** -/
theorem bufAt_congr {d0 d d' : DataMem} {s t g b : Nat} (h : x.y.BufAt d0 s t g b d)
    (hs : ∀ p, x.Buf p → d'.get? p = d.get? p) : x.y.BufAt d0 s t g b d' := by
  intro e he k hk i hi
  have hi' : i < 24 := by simpa [LeanVM.Parameters.E.toBytes, LeanVM.Parameters.K.toBytes,
    LeanVM.Protocol.KeccakHash.wordBytes] using hi
  rw [hs _ (buf_half he hk hi')]
  exact h e he k hk i hi

end

variable [Host] {x : Cx}

/-- Ghosts from `40` on, the kept ones are kept. -/
theorem vG_gOf {σ : List (Nat × Sym)} (hσ : σ.all (fun q ↦ decide (40 ≤ q.1)) = true)
    {env : Env} (hv : VG x env.vars) : VG x (gOf σ env) := fun j h1 h2 h3 ↦ by
  rw [gOf_keep' fun q hq h ↦ by
    have := List.all_eq_true.mp hσ q hq
    simp only [decide_eq_true_eq] at this
    omega]
  exact hv j h1 h2 h3

/-- Region `0` of a cut whose first region is the frame. -/
theorem region0 {k : Nat} {A : Cut2} (h0 : A.rs[0]? = some (17, fsz + 8))
    {g : Nat → BitVec 64} (hf : Fixed x.m0 fsz g) {d : MachineData} :
    (A.envAt k g d).regions[0]? = some (x.fb, fsz + 8) := by
  show (A.regions g)[0]? = _
  rw [Cut.regions_get, h0]
  simp only [Option.map_some, hf.base_eq]

/-- **The runtime and the hole survive a write of data memory off the runtime.** -/
theorem rtHole_frame {d d' : MachineData}
    (h : RtNow x.rt x.T x.tbs x.off x.lines x.σ x.m0 [] d.dmem ∧ HoleKept x.m0 d)
    (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → ¬ x.σ.own p ∧ ¬ Unm x.m0 p ∧ OffRt x.σ x.T x.tbs x.off x.lines p)
    (hM : ∀ p, W p → (d.dmem.get? p).isSome) :
    RtNow x.rt x.T x.tbs x.off x.lines x.σ x.m0 [] d'.dmem ∧ HoleKept x.m0 d' :=
  ⟨h.1.frame hk hs hW, h.2.trans (HoleKept.of_sameOutside hs hM)⟩

omit [Host] in
/-- A byte of a range of data memory is data memory. -/
theorem isSome_of_mapped {d : DataMem} {a p : BitVec 64} {n : Nat} (h : Mapped d a n)
    (hp : InRange a n p) : (d.get? p).isSome := by
  obtain ⟨j, hj, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange hp
  exact h j hj

namespace Cx

variable (hx : x.Ok)
include hx

/-- **A byte of the frame is off the runtime**, was data memory at the entry, and is no byte of the
buffer. -/
theorem frame_off {p : BitVec 64} (hp : InRange x.fb (fsz + 8) p) :
    (¬ x.σ.own p ∧ ¬ Unm x.m0 p ∧ OffRt x.σ x.T x.tbs x.off x.lines p) ∧ ¬ x.Buf p := by
  have hs := frame_scratch' hx hp
  have hoff := hx.offRt p (.inr hs)
  refine ⟨⟨hoff.1, fun hu ↦ ?_, hoff⟩, fun hb ↦ hx.J p hs (.inr hb)⟩
  obtain ⟨j, hj, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange hp
  have := (regsB_ok hx).1.1 j hj
  unfold Unm at hu
  simp_all

variable {k : Nat}

/-- **A leaf at a cut** whose writes are in the frame (`lim` over region `0`), the edge's ghosts
from `40` on: `PB` kept, and the target's facts from the buffer's bytes as they were. -/
theorem next {A B : Cut2} {L LB : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} {S : SState} {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hA : At2 k x.m0 fsz x.Out x.BufH A (PL x L) g st) (hA0 : A.rs[0]? = some (17, fsz + 8))
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOkF 18 σ A B 11 S lim = true)
    (hlim : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ fsz + 8)
    (hcov : (A.dirty ++ lim).all (covered σ [] A B) = true)
    (hσ : σ.all (fun q ↦ decide (40 ≤ q.1)) = true)
    (hfr : Fresh2 x.m0 st'.data x.Out B (gOf σ (A.envAt k g st.data)) 11)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : B.bounds = [])
    (hL : (∀ p, x.Buf p → st'.data.dmem.get? p = st.data.dmem.get? p) →
      LB (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k x.m0 fsz x.Out x.BufH B (PL x LB) (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨⟨hv, hdf, hrt⟩, -⟩ := hA.p
  have h0 := region0 (k := k) hA0 hA.fixed (d := st.data)
  have hws := hm.sameOutside_within hA.wf (writes_of_edgeOkF hok)
  have hk := hm.kept_ro hA.wf
  have hin : ∀ p, InLim (A.envAt k g st.data) lim p → InRange x.fb (fsz + 8) p := fun p h ↦
    inLim_one h0 hlim h
  have hbuf : ∀ p, x.Buf p → st'.data.dmem.get? p = st.data.dmem.get? p := fun p hp ↦
    hws p fun h ↦ (frame_off hx (hin p h)).2 hp
  exact hA.nextF (H' := x.BufH) (P' := PL x LB) hm hpc hok hfr hal
    (fun q hq ↦ by rw [hbd] at hq; cases hq)
    (covered_cov (fun _ _ ↦ rfl) hcov fun a h ↦ h)
    ⟨⟨vG_gOf hσ hv, hm.df.trans hdf, rtHole_frame hrt hk hws
      (fun p h ↦ (frame_off hx (hin p h)).1)
      fun p h ↦ isSome_of_mapped (fun i hi ↦ hA.kept _ ((regsB_ok hx).1.1 i hi)) (hin p h)⟩,
      hL hbuf⟩

/-- **A leaf at a cut with no new region and no alias**: `next`. -/
theorem next0 {A B : Cut2} {L LB : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} {S : SState} {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hA : At2 k x.m0 fsz x.Out x.BufH A (PL x L) g st) (hA0 : A.rs[0]? = some (17, fsz + 8))
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOkF 18 σ A B 11 S lim = true)
    (hlim : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ fsz + 8)
    (hcov : (A.dirty ++ lim).all (covered σ [] A B) = true)
    (hσ : σ.all (fun q ↦ decide (40 ≤ q.1)) = true) (hBrs : B.rs.length ≤ 11)
    (hBal : B.aliases = []) (hbd : B.bounds = [])
    (hL : (∀ p, x.Buf p → st'.data.dmem.get? p = st.data.dmem.get? p) →
      LB (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k x.m0 fsz x.Out x.BufH B (PL x LB) (gOf σ (A.envAt k g st.data)) st' :=
  next hx hA hA0 hm hpc hok hlim hcov hσ (fresh2_none hBrs) (fun q hq ↦ by rw [hBal] at hq; cases hq)
    hbd hL

end Cx

end

end ProverX64V3Clmul.KeccakGkr.Prove.STramp
