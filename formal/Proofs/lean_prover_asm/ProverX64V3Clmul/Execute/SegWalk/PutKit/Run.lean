module

public import ProverX64V3Clmul.Execute.SegWalk.PutKit.RunL

/-!
# An inlined `Machine::put` of `walk::<Segment>` (x86-64): a copy's run from `ensure` to `put` done

`run_ens`: a copy whose code holds the cell `t` as the kit's ghost `33`, its walks `Walks` over
the kit's atoms. Its walks are `WalksL`'s over `33` (`Walks.toL`: the kit's atoms are `nAtomsL`'s
over `33` with RSI, RDX and RCX), so `run_ens` is `run_ensL`'s instance.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.PutKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)

public section

/-- `Walks`' walks, as `WalksL`'s over `33`, the own test's bytes in RSI and RDX, the flag's in
RCX. -/
theorem Walks.toL {C : Cuts} {jt : List (Nat × Nat)} (W : Walks C jt) :
    WalksL C jt 33 (.reg .rsi) (.reg .rdx) (.reg .rcx) where
  n := W.n.imp fun _ h ↦ by
    rcases h with ⟨hs, hb, R, a34, ha, hok, hlim, hcov, hrsp, hrdi, hrsi⟩ | h | h
    · exact .inl ⟨hs, hb, R, a34, _, ha, .inr rfl, hok, hlim, hcov, hrsp, hrdi, hrsi⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  p := W.p
  c := W.c
  t := W.t
  r := W.r
  g := W.g
  v := W.v
  l := W.l.imp fun _ h ↦ by
    rcases h with ⟨hs, hb, hok, hlim, hcov, hrsp, hrdi, hrsi, hrdx⟩ | h
    · exact .inl ⟨hs, hb, hok, hlim, hcov, hrsp, hrdi, ⟨_, .inr rfl, hrsi⟩, hrdx⟩
    · exact .inr h
  a := W.a

variable [Host] {k : Nat} {X : PCtx} {fr : List (Nat × Nat)} {os : List Nat} {C : Cuts}
  {jt : List (Nat × Nat)}

/-- The kit's cell ghost `33` holds `t`. -/
theorem lowG_33 : LowG X 33 := fun g hg ↦ by
  rw [hg.t]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd _ (by decide)

/-- **A copy's run**: from `ens` (after `ensure(t)`), `put(t, v)` done at `exit`, or a stop
entry. -/
theorem run_ens (hp : Placed code k) (hO : OverSpec X.d.rt X.d.S)
    (hG : ProverAsm.Statement.RawVec.GrowOneSpecFor ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      X.d.rt X.d.S) (hSp : SpreadSpec X.d.rt X.d.S) (H : LPre X fr os) (hC : C.Ok os)
    (W : Walks C jt) (hv1 : X.v.c1.lane.toNat = 0) (hv2 : X.v.c2.lane.toNat = 0)
    {st : MachineState} (hE : AtP k X C.ens (PN X fr) st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtP k X C.exit (PX X fr) st' ∨ AtStop st') st :=
  run_ensL hp hO hG hSp H lowG_33 hC W.toL hv1 hv2 hE

end

end ProverX64V3Clmul.Execute.SegWalk.PutKit
