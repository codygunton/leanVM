module

public import ProverAsm.Whir.Rec.Kit.GrindCall
import ProverAsm.Transcript.X64Tier.Grind.Entry
import ProverAsm.Heavy

/-!
# The regions that the transcript's callees get besides the `ProverState`

- `slot_region`: bytes of the frame: data memory, off the callee's stack, the `ProverState`, the runtime and the held blocks.
- `ro_region`, `rc_region`, `rcAt`: the same for the read-only data, and the round constants.
-/

namespace ProverAsm.Whir.Rec.Kit

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Whir
open ProverAsm.Statement.Keccak (firstNonceTables)
open ProverAsm.Statement.TranscriptTier (RcAt rcSize)
open LeanVM.Parameters

public section

variable [Kraken.Labels] {rt : Runtime} {S n : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {m0 m : MachineData} {q : BitVec 64}
  {F : Nat} {lines : Nat → BitVec 64 × Nat} {own blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}

local notation "Kept'" => CallKept rt S σ T pool wp tb cell sc
local notation "Home'" => Home rt S σ T pool wp tb cell sc blocks ps m0

/-- **The `k` bytes at the code offset `o`**, for a callee with `n` bytes of stack. -/
theorem slot_region (H : Home') (hA : Args σ T pool wp tb cell sc blocks ps m0 8) (hk : Kept' (F + 8) blocks ps m0 σ' lines own m) (hF : 48 ≤ F) (hn : n + (F + 8) ≤ S) {o k : Nat} (ho : o + k + 48 ≤ F) :
    NoWrap (slot m0 F o) k ∧ Mapped m.dmem (slot m0 F o) k ∧ GotApart (slot m0 F o) k ∧ ∀ q, InRange (slot m0 F o) k q →
      ¬ scratchRet m n q ∧ ¬ InRange ps 288 q ∧ ¬ σ'.own q ∧ ¬ InRegions own q ∧ Mine S ps own m0 q ∧ scratchRet m0 S q := by
  have h1 := H.rsp
  have hN := fun {i : Nat} (hi : i < k) ↦ H.slot_nat hA.wrap (F := F) (by omega) (o := o + i) (by omega)
  have h0 := H.slot_nat hA.wrap (F := F) (by omega) (o := o) (by omega)
  have e : ∀ i, slot m0 F o + BitVec.ofNat 64 i = slot m0 F (o + i) := fun i ↦ by unfold slot; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hst : ∀ {i}, i < k → scratchRet m0 S (slot m0 F (o + i)) := fun hi ↦ H.stkR.mpr (by rw [hN hi]; omega)
  have hmr : (rspOf m).toNat = (rspOf m0).toNat - (F + 8) := by rw [hk.rsp, H.sub (by omega)]
  have hmn : (rspOf m - BitVec.ofNat 64 n).toNat = (rspOf m0).toNat - (F + 8) - n := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hmr]
  refine ⟨by unfold NoWrap; rw [h0]; omega, fun i hi ↦ by rw [e]; exact hk.stk_map H (hst hi), fun l hl j hj hin ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨i, hi, he⟩ := ProverAsm.Commit.X64.InRange.exists hin
    have := H.rt.2.2.2.2.2 l hl j hj
    exact this (by rw [he, e]; exact hst hi)
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    rw [e]
    have hs := (slot_cases H hA (F := F) (by omega) (o := o + i) (by omega)).1
    have hmi : Mine S ps own m0 (slot m0 F (o + i)) := .inl ⟨H.stk.mpr (by rw [hN hi]; omega), fun h ↦ by have := (H.pushes (by omega)).mp h; rw [hN hi] at this; omega⟩
    refine ⟨fun h ↦ ?_, fun h ↦ hs.2.2 ⟨_, List.mem_cons_self, h⟩, fun h ↦ hk.still_rt hs (.inl h), fun ⟨b, hb, h⟩ ↦ ?_, hmi, hst hi⟩
    · unfold scratchRet at h
      rw [inRange_iff (by rw [hmn]; omega), hmn, hN hi] at h
      omega
    · exact hk.own_stk H hb h (hst hi)

/-- **Read-only data**, for a callee with `n` bytes of stack. -/
theorem ro_region {ts : List (BitVec 64 × Nat)} {f : Nat} (H : Home') (R : RoAt S σ T pool wp tb cell sc blocks ps m0 ts) (hk : Kept' f blocks ps m0 σ' lines own m) (hf : 8 ≤ f) (hn : n + f ≤ S)
    (hq : InRegions ts q) : ¬ scratchRet m n q ∧ ¬ InRange ps 288 q ∧ ¬ σ'.own q ∧ ¬ InRegions own q := by
  have hw := R.now H hk hq
  obtain ⟨h1, h2, -, -⟩ := R.free q hq
  have hb : ¬ InRegions ((ps, 288) :: blocks) q := fun h ↦ h2 (inRegions_append.mpr (.inr h))
  refine ⟨fun h ↦ hw.2.2.2.2.2 (stk_ret H (hk.callee_ret H hf hn h)), fun h ↦ hb ⟨_, List.mem_cons_self, h⟩, hw.2.2.1, fun ⟨b, hb', hin⟩ ↦ (hk.own_src hb' hin).elim ?_
    fun ⟨r, hr, hin⟩ ↦ hb ⟨r, List.mem_cons_of_mem _ hr, hin⟩⟩
  rintro (h | h | ⟨i, hi, hl⟩)
  · exact h1 h
  · obtain ⟨r, hr, hin⟩ := hq
    exact not_none_of_some (mapped_in (R.map r hr) hin) h
  · exact h2 (inRegions_append.mpr (.inl (line_region hi hl)))

variable {a : RecArgs} {W : Array E}

/-- The round constants are read-only data. -/
theorem rc_region : (TranscriptTier.rcAddr, rcSize) ∈ (readOnly : List (BitVec 64 × Nat)) := by
  obtain ⟨t, ht, e⟩ := List.mem_map.mp (Transcript.X64Tier.Grind.rc_tables)
  rw [← e]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, firstNonce_sub ht, rfl⟩))

/-- **The round constants** at a cut. -/
theorem rcAt (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) {f : Nat}
    (hk : Kept' f (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own m) : RcAt m.dmem := fun i hi ↦ by
  have hi' : i < rcSize := by rwa [Transcript.X64Tier.Grind.rcBytes_length] at hi
  exact ((ro_of hE hI).now (home_of hE hI htb) hk ⟨_, rc_region, inRange_lt' hi'⟩).1.trans (hE.pre.2.2.2.2.1.2.1 i hi)

end

end ProverAsm.Whir.Rec.Kit
