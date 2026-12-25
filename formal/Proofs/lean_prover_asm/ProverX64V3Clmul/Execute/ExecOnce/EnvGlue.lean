module

public import ProverX64V3Clmul.Execute.ExecOnce.EnvStep
public import ProverX64V3Clmul.Execute.ExecOnce.DispBack
public import ProverX64V3Clmul.Shim.Spec

/-!
# `execute_once` (x86-64): `env_step`'s hypotheses on the bytes a dispatch leaves

`ExecOnce.env_step` runs with a heap part `heap c ∨ D`, `D` after a dispatch the pool's memory and the
workers' scratch lines (`eoDispMem`). Those lie in blocks live at the dispatch, and a block live there is
either live at the entry or handed out since, from memory that was the runtime's or unmapped. So a byte
that is data memory at the entry, not the runtime's and in no block live there is not in `D`
(`eoDispMem_off`, `rtNow_off_live`):

- `key_off_disp`: `DBG_PROF`'s bytes (`env_step`'s `hkD`), from the statics (`ExecOnceRo.offLive`);
- `flag_off_disp`: the `segments` byte above the return address (`env_step`'s `hfD`);
- `SegArg.of_objs`: `SegArg`, from the precondition's `CallerObjs` and `WordAt (rspOf m + 8)`.

The hypotheses they name, each open:

- `PoolLive` at the dispatch, with two threads: the kit's `HeadInv` has `PoolPre` only. Producer: the
  environment's pool (`PoolReady`) or its setup (`PoolInitSpec`), kept to the dispatch.
- `hlv` (`flag_off_disp`): the flag's byte in no block live at the entry. `ExecuteOncePre` does not say
  it. Producer: `execute_with`'s frame, which holds the byte (`StackOffLive`).
- The flag's byte apart from the result and the `Vec` (`SegArg.of_objs`). `ExecuteOncePre` does not say
  it (nor `Entry.disj`). Producer: `execute_with`, which passes both.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Execute.SegRun (Fr)

public section

/-- **The dispatch's own writes lie in live blocks**: a byte of no live block is none of them. -/
theorem eoDispMem_off {X : DispPool} {lines : Nat → BitVec 64 × Nat} {σc : RtState} {d : DataMem}
    (hpl : 2 ≤ X.T → PoolLive σc X.p X.wp X.T d)
    (hln : ∀ i < X.T, 0 < (lines i).2 → lineBlock (lines i) ∈ σc.live) {a : BitVec 64}
    (ha : ∀ b ∈ σc.live, ¬InRange b.1 b.2 a) : ¬eoDispMem X lines d a := by
  rintro (⟨hT, h⟩ | ⟨i, hi, h⟩)
  · obtain ⟨h1, h2, h3⟩ := hpl hT
    obtain ⟨-, h | h | ⟨i, hi, ho, h⟩⟩ := h
    · exact ha _ h1 h
    · exact ha _ h2 h
    · exact ha _ (h3 i hi ho).1 (ProverX64V3Clmul.Hints.inRange_sub (a := threadOf d X.wp i)
        (o := threadParker) (N := 4) (M := threadBytes) (by decide) h)
  · rcases Nat.eq_zero_or_pos (lines i).2 with h0 | h0
    · have h' : (a - (lines i).1).toNat < lineBytes * (lines i).2 := h
      rw [h0, Nat.mul_zero] at h'
      exact absurd h' (Nat.not_lt_zero _)
    · exact ha _ (hln i hi h0) h

/-- **A byte off the entry's live blocks is off the live blocks now**, unless it was the runtime's or
unmapped at the entry: the blocks handed out since are made of such bytes. -/
theorem rtNow_off_live [Kraken.Labels] {c : Call} {σ' : RtState} {bl : List Region}
    {d : MachineData} (hrt : c.fr.RtNow σ' bl d) {a : BitVec 64} (hh : ¬c.fr.Heapish a)
    (hl : ∀ b ∈ c.σ.live, ¬InRange b.1 b.2 a) :
    ∀ b ∈ σ'.live, ¬InRange b.1 b.2 a := fun b hb hin ↦ by
  rcases (hrt.live b).mp hb with hb | hb
  · obtain ⟨-, -, hbyte⟩ := hrt.handed b hb
    have hi : (a - b.1).toNat < b.2 := hin
    have e : b.1 + BitVec.ofNat 64 (a - b.1).toNat = a := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have h := (hbyte _ hi).1
    rw [e] at h
    rcases h with h | h | h
    · exact hh (.inl h)
    · exact hh (.inr h)
    · exact h
  · exact hl b hb hin

/-- An area's bytes are not heap at the entry. -/
theorem area_not_heapish [Kraken.Labels] {c : Call} (hok : c.fr.Ok) {a : BitVec 64} {n : Nat}
    (ha : c.fr.Area a n) {i : Nat} (hi : i < n) : ¬c.fr.Heapish (a + BitVec.ofNat 64 i) := fun h ↦
  Fr.heapish_not_clean h (hok.clean_of_area ha) hi rfl

/-- **The key `DBG_PROF` off the dispatch's writes** (`env_step`'s `hkD`): the runtime at the dispatch
at `σc`, its memory `d`. -/
theorem key_off_disp [Host] {c : Call} (he : Entry c) {objs : List Region}
    (hst : ExecOnceStatics c.σ c.m0.dmem
      (ProverAsm.Statement.TranscriptTier.stackRegion c.m0 (c.S + frameSize)) objs)
    {X : DispPool} {lines : Nat → BitVec 64 × Nat} {σc : RtState} {bl : List Region} {d : MachineData}
    (hrt : c.fr.RtNow σc bl d) (hpl : 2 ≤ X.T → PoolLive σc X.p X.wp X.T d.dmem)
    (htl : TlsScratch σc X.T X.tbs X.off lines d.dmem) :
    ∀ i < 8, ¬eoDispMem X lines d.dmem (addrOf dbgProfKeyLabel + BitVec.ofNat 64 i) := fun i hi ↦ by
  have hi' : i < dbgProfKey.length := hi
  have hr : (addrOf dbgProfKeyLabel, dbgProfKey.length) ∈ execOnceRoRegions :=
    List.mem_cons_of_mem _ List.mem_cons_self
  refine eoDispMem_off hpl (fun j hj ↦ (htl j hj).2.1) (rtNow_off_live hrt
    (area_not_heapish he.ok (Entry.key_of_statics hst).1 hi') fun b hb ↦ ?_)
  exact Apart.not_inRange (hst.ro.offLive _ hr b hb) (hst.ro.noWrap _ hr)
    (he.ok.2.2.1.2.2 b hb).2.1 hi'

/-- **The `segments` byte off the dispatch's writes** (`env_step`'s `hfD`), off the entry's live
blocks. -/
theorem flag_off_disp [Host] {c : Call} (he : Entry c) {seg : Bool} (hs : SegArg c seg)
    (hlv : ∀ b ∈ c.σ.live, ¬InRange b.1 b.2 (rspOf c.m0 + 8#64))
    {X : DispPool} {lines : Nat → BitVec 64 × Nat} {σc : RtState} {bl : List Region} {d : MachineData}
    (hrt : c.fr.RtNow σc bl d) (hpl : 2 ≤ X.T → PoolLive σc X.p X.wp X.T d.dmem)
    (htl : TlsScratch σc X.T X.tbs X.off lines d.dmem) :
    ¬eoDispMem X lines d.dmem (rspOf c.m0 + 8#64) := by
  have h0 := area_not_heapish he.ok hs.area Nat.one_pos
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  exact eoDispMem_off hpl (fun j hj ↦ (htl j hj).2.1) (rtNow_off_live hrt h0 hlv)

/-- **`SegArg`, from the precondition**: the flag's word and its byte among the caller's objects. -/
theorem SegArg.of_objs [Kraken.Labels] {c : Call} {seg : Bool}
    (hw : WordAt c.m0.dmem (rspOf c.m0 + 8#64) 1 seg.toNat)
    {L : List Region} (hL : ProverX64V3Clmul.Shim.CallerObjs c.σ c.m0 (c.S + frameSize) L)
    (hm : (rspOf c.m0 + 8#64, 1) ∈ L) (hres : Apart (rspOf c.m0 + 8#64) 1 c.res 296)
    (hvec : Apart (rspOf c.m0 + 8#64) 1 c.vec 24) : SegArg c seg := by
  obtain ⟨hmap, hnw, hoff⟩ := hL _ hm
  exact ⟨hw, ⟨hmap, hnw, apart_of_bytes (by omega) Nat.one_pos fun i hi ↦ (hoff i hi).2,
    fun i hi ↦ (hoff i hi).1⟩, hres, hvec⟩

end

end ProverX64V3Clmul.Execute.ExecOnce
