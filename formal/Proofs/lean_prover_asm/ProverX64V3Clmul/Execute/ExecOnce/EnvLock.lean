module

public import ProverAsm.StdEntry
public import ProverX64V3Clmul.Execute.ExecOnce.EntryStatics
public import ProverX64V3Clmul.Execute.ExecOnce.EnvGlue

/-!
# std's `ENV_LOCK`, from the entry's image to `DBG_PROF`'s lookup

`env_step` asks for the lock free at `execute_once`'s entry (`EnvLock c`) and off the bytes a dispatch leaves
(`hlD`). Both follow from where the image puts the lock:

- `LockPlaced σ d stk`: the lock free in `d`, its 12 bytes placed as a region of the image (`ImgPlace`), off the
  key `DBG_PROF`'s;
- `lockPlaced_of_entry`: at an entry, from `EntryImg`;
- `LockPlaced.frame`: kept to a later state that leaves its bytes alone;
- `EnvLock.of_placed`: `EnvLock c`;
- `lock_off_disp`: the lock off the dispatch's writes, as `key_off_disp` for the key.

Open: `LockPlaced` at `execute_once`'s call. Producer: `execute_with`'s frame, by `LockPlaced.frame`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.X64
open ProverX64V3Clmul.DispKit
open ProverAsm.Statement.TranscriptTier (Region)
open NativeRustcX64.BinaryBridge (RelroItem)

public section

/-- `ENV_LOCK` is one of the statics' regions. -/
theorem envLock_data [Kraken.Labels] : (addrOf envLockLabel, 12) ∈ relroRegions proverData := by
  obtain ⟨t, ht, hl, hn⟩ : ∃ t ∈ proverData, t.1 = envLockLabel ∧ (t.2.map RelroItem.size).sum = 12 := by
    decide +kernel
  rw [← hl, ← hn]
  exact List.mem_map_of_mem (f := fun t : Label × List RelroItem ↦
    ((Kraken.label! t.1).toBitVec, (t.2.map RelroItem.size).sum)) ht

/-- **A byte of a static is in no read-only or relocated table** (`ImageSectionsApart`). -/
theorem not_ro_of_data [Kraken.Labels] {σ : RtState} {d : DataMem} (h : ImageSafe σ d) {r q : Region}
    (hr : InRo r) (hq : q ∈ relroRegions proverData) {p : BitVec 64} (hp : InRange q.1 q.2 p) :
    ¬ InRange r.1 r.2 p := by
  intro hin
  obtain ⟨-, r', hr', o, ho, e⟩ := hr
  have hnw := (h.1 r' (ro_sub_image hr')).2.1
  rw [e] at hin
  have hin' := ProverAsm.Runtime.InRange.of_off hnw ho hin
  rcases List.mem_append.mp hr' with h0 | h0
  · exact h.2.1 _ ⟨r', h0, hin'⟩ ⟨q, List.mem_append_right _ hq, hp⟩
  · exact h.2.2.1 _ ⟨r', h0, hin'⟩ ⟨q, hq, hp⟩

/-- **std's `ENV_LOCK` in `d`**, the runtime at `σ`, the stack `stk`: free, its 12 bytes placed as a region of the
image, none of them the key `DBG_PROF`'s. -/
structure LockPlaced [Kraken.Labels] (σ : RtState) (d : DataMem) (stk : Region) : Prop where
  word : WordAt d (addrOf envLockLabel) 4 0
  place : ImgPlace σ d stk [] (addrOf envLockLabel, 12)
  key : ∀ i < 12, ¬ InRange (addrOf dbgProfKeyLabel) 8 (addrOf envLockLabel + BitVec.ofNat 64 i)

/-- **The lock at an entry**, from the end statements' premises. -/
theorem lockPlaced_of_entry [Kraken.Labels] {σ : RtState} {m : MachineData} {tb cell : BitVec 64} {off : Nat}
    {L : ScratchList} {M Lv R : BitVec 64 → Prop} {stackSize unit : Nat} {buf : BitVec 64} {cap : Nat}
    (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m) (hlive : LiveApart σ m.dmem)
    (hst : StackOk m stackSize) :
    LockPlaced σ m.dmem (ProverAsm.Statement.TranscriptTier.stackRegion m stackSize) := by
  have hC : EntryCtx σ m stackSize unit R buf cap [] :=
    ⟨hE.1, hlive, hst, fun _ h ↦ absurd h List.not_mem_nil⟩
  have hI : InImage (addrOf envLockLabel, 12) :=
    ⟨Nat.succ_pos 11, (addrOf envLockLabel, 12), envLock_mem, 0, Nat.le_of_eq (Nat.zero_add _),
      (BitVec.add_zero _).symm⟩
  have hk : (addrOf dbgProfKeyLabel, dbgProfKey.length) ∈ execOnceRoRegions :=
    List.mem_cons_of_mem _ List.mem_cons_self
  exact ⟨(envLock_of_entry hE).1, hC.place hI, fun _ hi ↦
    not_ro_of_data hE.1.1 (execOnceRo_ro hk) envLock_data (ProverAsm.Runtime.inRange_add hi)⟩

/-- **The lock kept**: from `d` to memory `d'` that agrees on its bytes, the runtime owning nothing new there, each
new live block apart from it, to a stack inside the old one. -/
theorem LockPlaced.frame [Kraken.Labels] {σ σ' : RtState} {d d' : DataMem} {stk stk' : Region}
    (h : LockPlaced σ d stk)
    (hd : ∀ i < 12, d'.get? (addrOf envLockLabel + BitVec.ofNat 64 i) =
      d.get? (addrOf envLockLabel + BitVec.ofNat 64 i))
    (hown : ∀ i < 12, σ'.own (addrOf envLockLabel + BitVec.ofNat 64 i) →
      σ.own (addrOf envLockLabel + BitVec.ofNat 64 i))
    (hlive : ∀ b ∈ σ'.live, b ∈ σ.live ∨ Apart (addrOf envLockLabel) 12 b.1 b.2)
    (hstk : RegionIn stk' stk) : LockPlaced σ' d' stk' where
  word := h.word.of_agree fun i hi ↦ hd i (Nat.lt_of_lt_of_le hi (by decide))
  place :=
    { mapped := fun i hi ↦ by rw [hd i hi]; exact h.place.mapped i hi
      noWrap := h.place.noWrap
      got := h.place.got
      own := fun i hi ho ↦ h.place.own i hi (hown i hi ho)
      offStack := apart_regionIn h.place.offStack hstk
      offObjs := fun _ hq ↦ absurd hq List.not_mem_nil
      offLive := fun b hb ↦ (hlive b hb).elim (h.place.offLive b) id }
  key := h.key

/-- **`EnvLock c`**, from the lock's place at the contract's stack. -/
theorem EnvLock.of_placed [Kraken.Labels] {c : Call}
    (h : LockPlaced c.σ c.m0.dmem (ProverAsm.Statement.TranscriptTier.stackRegion c.m0 (c.S + frameSize))) :
    EnvLock c :=
  ⟨h.word, ⟨h.place.mapped, h.place.noWrap, Apart.symm' h.place.offStack, h.place.own⟩, h.place.got, h.key⟩

/-- **The lock off the dispatch's writes** (`env_step`'s `hlD`): the runtime at the dispatch at `σc`, its memory
`d`. -/
theorem lock_off_disp [Host] {c : Call} (he : Entry c)
    (h : LockPlaced c.σ c.m0.dmem (ProverAsm.Statement.TranscriptTier.stackRegion c.m0 (c.S + frameSize)))
    {X : DispPool} {lines : Nat → BitVec 64 × Nat} {σc : RtState} {bl : List Region} {d : MachineData}
    (hrt : c.fr.RtNow σc bl d) (hpl : 2 ≤ X.T → PoolLive σc X.p X.wp X.T d.dmem)
    (htl : TlsScratch σc X.T X.tbs X.off lines d.dmem) :
    ∀ i < 12, ¬eoDispMem X lines d.dmem (addrOf envLockLabel + BitVec.ofNat 64 i) := fun _ hi ↦
  eoDispMem_off hpl (fun j hj ↦ (htl j hj).2.1) (rtNow_off_live hrt
    (area_not_heapish he.ok (EnvLock.of_placed h).area hi) fun b hb ↦
      Apart.not_inRange (h.place.offLive b hb) h.place.noWrap (he.ok.2.2.1.2.2 b hb).2.1 hi)

end

#guard_axioms lockPlaced_of_entry
#guard_axioms LockPlaced.frame
#guard_axioms EnvLock.of_placed
#guard_axioms lock_off_disp

end ProverX64V3Clmul.Execute.ExecOnce
