module

public import ProverX64V3Clmul.Execute.WalkMem.CallHoleErr
public import ProverX64V3Clmul.Execute.WalkMem.HolePost
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Spec
public import ProverX64V3Clmul.Execute.WalkMem.ContractIn
import ProverAsm.Heavy

/-!
# The calls on the `Mem` leave the hole alone, from their contracts (x86-64)

A callee's contract at every runtime `rt.holed H` that also owns bytes `H` of the hole (`Execute/Holed.lean`) gives the
contract with `HoleKept` (`WalkMem/CallHole.lean`, `WalkMem/CallHoleErr.lean`), as `WalkMemSpecIn.of_holed` does for the
walk:

- `MemCallPre.holed`, `LinkPoolsOk.holed`, `ErrArgs.holed`: a call's precondition at `rt.holed H`, `H` unmapped;
- `MemCallPost.unholed`: its return there is one at `rt`, `H` unmapped still;
- `memGrowHole_of_holed`, `memLinkHole_of_holed`, `memConflictHole_of_holed`, `memSpreadHole_of_holed`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters (E)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk (u32Arg errBytes NewErrAt OutOk)

public section

section
variable [Kraken.Labels] {rt : Runtime} {H : BitVec 64 → Prop} {S : Nat} {σ : RtState}
  {ma : BitVec 64} {hm : MemHdrs} {x x' : Mem GPow} {tb : Option GPowHdr} {d : DataMem}
  {m m' : MachineData}

theorem emptyGroupOk_unholed {rs : List Region} (h : EmptyGroupOk (σ.holed H) d ma rs) :
    EmptyGroupOk σ d ma rs := fun ctrl h1 h2 ↦
  let e := h ctrl h1 h2
  ⟨e.1, e.2.1, fun p hp ho ↦ e.2.2.1 p hp (Or.inl ho), e.2.2.2⟩

/-- **The `Mem` held, at the runtime that also owns `H`**, unmapped. -/
theorem MemHeld.holed (h : MemHeld σ d ma hm x tb) (hH : ∀ p, H p → d.get? p = none) :
    MemHeld (σ.holed H) d ma hm x tb where
  full := h.full
  mapped := h.mapped
  live := h.live
  table := dlogTableAt_holed hH h.table
  disj := h.disj
  notOwned := notOwned_holed hH h.notOwned fun r hr ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h.mapped
    · exact (h.live r hr).2.1
  got := h.got
  offTable := h.offTable
  consts := h.consts
  vtable := h.vtable
  pos := h.pos
  liveOff := h.liveOff
  empty := ⟨emptyGroupOk_holed hH h.empty.1, h.empty.2⟩

/-- The `Mem` held at the runtime that also owns `H` is held. -/
theorem MemHeld.unholed (h : MemHeld (σ.holed H) d ma hm x tb) : MemHeld σ d ma hm x tb where
  full := h.full
  mapped := h.mapped
  live := h.live
  table := dlogTableAt_unholed h.table
  disj := h.disj
  notOwned := fun p hp ho ↦ h.notOwned p hp (Or.inl ho)
  got := h.got
  offTable := h.offTable
  consts := h.consts
  vtable := h.vtable
  pos := h.pos
  liveOff := h.liveOff
  empty := ⟨emptyGroupOk_unholed h.empty.1, h.empty.2⟩

/-- **A call's precondition at the runtime that also owns `H`**, unmapped at the entry. -/
theorem MemCallPre.holed (P : MemCallPre rt S σ ma hm x tb m)
    (hH : ∀ p, H p → m.dmem.get? p = none) : MemCallPre (rt.holed H) S (σ.holed H) ma hm x tb m where
  rt := P.rt.holed hH
  df := P.df
  align := P.align
  held := P.held.holed hH
  consts := hintsConsts_holed hH P.consts
  vtable := ⟨P.vtable.1, constArea_holed hH P.vtable.2 P.vtable.1.1.1⟩
  constsOff := P.constsOff
  tableOff := P.tableOff
  vtableTable := P.vtableTable
  stack := P.stack
  emptyStack := P.emptyStack

theorem LinkPoolsOk.holed {rs : List Region} (h : LinkPoolsOk σ m S rs tb)
    (hH : ∀ p, H p → m.dmem.get? p = none) : LinkPoolsOk (σ.holed H) m S rs tb :=
  ⟨h.1, h.2.1, fun r hr ↦ ⟨constArea_holed hH (h.2.2 r hr).1 (by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    exact mapped_bytesAt (h.1 p hp).1), (h.2.2 r hr).2⟩⟩

/-- **A call's return at the runtime that also owns `H`**: one at `rt`, `H` unmapped still. -/
theorem MemCallPost.unholed {W : BitVec 64 → Prop} {eb : List Region}
    {ret : MemHdrs → MachineData → Prop} (hH : ∀ p, H p → m.dmem.get? p = none)
    (h : MemCallPost (rt.holed H) S (σ.holed H) ma hm x tb x' W eb ret m m') :
    MemCallPost rt S σ ma hm x tb x' W eb ret m m' ∧ ∀ p, H p → m'.dmem.get? p = none := by
  obtain ⟨hdf, σ', hm', tb', hrt, hkept, hown, hheld, hts, hE, hls, hnew, htn, hret⟩ := h
  obtain ⟨hH', σ1, rfl, hrt1⟩ := hrt.unholed hH
  exact ⟨⟨hdf, σ1, hm', tb', hrt1, hkept, fun p hp ↦ RtState.unholed_src hH (hown p (Or.inl hp)),
    hheld.unholed, hts, hE, hls, fun b hb ↦ (hnew b hb).imp_right fun hd ↦ hd.unholed hH,
    fun b hb ↦ ⟨(htn b hb).1.unholed hH, (htn b hb).2⟩, hret⟩, hH'⟩

omit [Kraken.Labels] in
/-- The hole's bytes unmapped at the entry, unmapped at the return. -/
theorem holeKept_of_unmapped
    (h : ∀ p, InHole p ∧ m.dmem.get? p = none → m'.dmem.get? p = none) : HoleKept m m' :=
  fun p hp hn ↦ Option.isNone_iff_eq_none.mpr (h p ⟨hp, Option.isNone_iff_eq_none.mp hn⟩)

end

section
variable [Host] {rt : Runtime} {S : Nat}

/-- **`Mem::grow` leaves the hole alone**, from its contract at the runtimes that also own bytes of
the hole. -/
theorem memGrowHole_of_holed (h : ∀ H, (∀ p, H p → InHole p) → MemGrowSpec (rt.holed H) S) :
    MemGrowHoleSpec rt S := by
  intro σ hm x tb m ⟨P, hidx, hle⟩
  have hH : ∀ p, InHole p ∧ m.dmem.get? p = none → m.dmem.get? p = none := fun _ h ↦ h.2
  refine (h (fun p ↦ InHole p ∧ m.dmem.get? p = none) (fun _ h ↦ h.1) _ hm x tb m
    ⟨P.holed hH, hidx, hle⟩).mono fun st hst ↦ hst.imp_left fun ⟨hpc, hsp, hr⟩ ↦ ⟨hpc, hsp, ?_⟩
  obtain ⟨hr, hH'⟩ := hr.unholed hH
  exact ⟨hr, holeKept_of_unmapped hH'⟩

/-- **`Mem::link` leaves the hole alone**, from its contract at the runtimes that also own bytes of
the hole. -/
theorem memLinkHole_of_holed (h : ∀ H, (∀ p, H p → InHole p) → MemLinkSpec (rt.holed H) S) :
    MemLinkHoleSpec rt S := by
  intro σ hm x tb m ⟨P, hpools, hlen⟩
  have hH : ∀ p, InHole p ∧ m.dmem.get? p = none → m.dmem.get? p = none := fun _ h ↦ h.2
  refine (h (fun p ↦ InHole p ∧ m.dmem.get? p = none) (fun _ h ↦ h.1) _ hm x tb m
    ⟨P.holed hH, hpools.holed hH, hlen⟩).mono fun st hst ↦ hst.imp_left fun ⟨hpc, hsp, hr⟩ ↦
      ⟨hpc, hsp, ?_⟩
  obtain ⟨hr, hH'⟩ := hr.unholed hH
  exact ⟨hr, holeKept_of_unmapped hH'⟩

end

/-! ## The calls that may report a conflict -/

/-- A result's bytes, which are mapped, at the runtime that also owns `H`. -/
theorem outOk_holed [Kraken.Labels] {H : BitVec 64 → Prop} {σ : RtState} {S : Nat} {m : MachineData}
    (hH : ∀ p, H p → m.dmem.get? p = none) {a : BitVec 64} {k : Nat} (h : OutOk σ m S a k) :
    OutOk (σ.holed H) m S a k :=
  ⟨h.1, h.2.1, notOwned_holed hH h.2.2.1 fun r hr ↦ by
    obtain rfl := List.mem_singleton.mp hr
    exact h.1, h.2.2.2⟩

/-- **The arguments at the runtime that also owns `H`**, unmapped at the entry. -/
theorem ErrArgs.holed [Kraken.Labels] {H : BitVec 64 → Prop} {σ : RtState} {S : Nat} {ma : BitVec 64}
    {hm : MemHdrs} {x : Mem GPow} {tb : Option GPowHdr} {v : E} {m : MachineData}
    (h : ErrArgs σ S ma hm x tb v m) (hH : ∀ p, H p → m.dmem.get? p = none) :
    ErrArgs (σ.holed H) S ma hm x tb v m := by
  obtain ⟨o1, o2, hap, ht1, ht2, hem, hwr, hco, hvt, hw, hec, R, hs, hin, hR⟩ := h
  exact ⟨outOk_holed hH o1, outOk_holed hH o2, hap, ht1, ht2, hem, hwr, hco, hvt, hw,
    errConstsAt_holed hH hec, R, hs, hin,
    fun q hq ↦ ⟨RtState.holed_not_own hH (hR q hq).1 (hR q hq).2.1, (hR q hq).2⟩⟩

section
variable [Host] {rt : Runtime} {S : Nat}

/-- **`Mem::conflict` leaves the hole alone**, from its contract at the runtimes that also own bytes of
the hole. -/
theorem memConflictHole_of_holed (h : ∀ H, (∀ p, H p → InHole p) → MemConflictSpec (rt.holed H) S) :
    MemConflictHoleSpec rt S := by
  intro σ hm x tb v m ⟨P, ha, hlt⟩
  have hH : ∀ p, InHole p ∧ m.dmem.get? p = none → m.dmem.get? p = none := fun _ h ↦ h.2
  refine (h (fun p ↦ InHole p ∧ m.dmem.get? p = none) (fun _ h ↦ h.1) _ hm x tb v m
    ⟨P.holed hH, ha.holed hH, hlt⟩).mono fun st hst ↦ hst.imp_left fun ⟨hpc, hsp, hr⟩ ↦
      ⟨hpc, hsp, ?_⟩
  obtain ⟨eb, hr⟩ := hr
  obtain ⟨hr, hH'⟩ := hr.unholed hH
  exact ⟨⟨eb, hr⟩, holeKept_of_unmapped hH'⟩

/-- **`Mem::conflict` leaves the hole alone**, from its contract at the runtimes that also own bytes of
the hole. -/
theorem memConflictBareHole_of_holed (h : ∀ H, (∀ p, H p → InHole p) → MemConflictBareSpec (rt.holed H) S) :
    MemConflictBareHoleSpec rt S := by
  intro σ hm x tb v m ⟨P, ha, hlt⟩
  have hH : ∀ p, InHole p ∧ m.dmem.get? p = none → m.dmem.get? p = none := fun _ h ↦ h.2
  refine (h (fun p ↦ InHole p ∧ m.dmem.get? p = none) (fun _ h ↦ h.1) _ hm x tb v m
    ⟨P.holed hH, ha.holed hH, hlt⟩).mono fun st hst ↦ hst.imp_left fun ⟨hpc, hsp, hr⟩ ↦
      ⟨hpc, hsp, ?_⟩
  obtain ⟨eb, hr⟩ := hr
  obtain ⟨hr, hH'⟩ := hr.unholed hH
  exact ⟨⟨eb, hr⟩, holeKept_of_unmapped hH'⟩

/-- **`Mem::spread` leaves the hole alone**, from its contract at the runtimes that also own bytes of
the hole. -/
theorem memSpreadBareHole_of_holed (h : ∀ H, (∀ p, H p → InHole p) → Spread.MemSpreadKeepSpec (rt.holed H) S) :
    MemSpreadBareHoleSpec rt S := by
  intro σ hm x tb v m ⟨P, ha⟩
  have hH : ∀ p, InHole p ∧ m.dmem.get? p = none → m.dmem.get? p = none := fun _ h ↦ h.2
  refine (h (fun p ↦ InHole p ∧ m.dmem.get? p = none) (fun _ h ↦ h.1) _ hm x tb v m
    ⟨P.holed hH, ha.holed hH⟩).mono fun st hst ↦
      hst.imp (fun ⟨hpc, hsp, hr⟩ ↦ ⟨hpc, hsp, ?_⟩) (·.imp fun ⟨⟨_, he⟩, hb⟩ ↦ ⟨by rw [he]; rfl, hb⟩)
  cases he : x.spread (u32Arg m .rdx) v with
  | ok x' =>
    simp only [he] at hr ⊢
    obtain ⟨hr, hH'⟩ := hr.unholed hH
    exact ⟨hr, holeKept_of_unmapped hH'⟩
  | error e =>
    simp only [he] at hr ⊢
    obtain ⟨x', eb, hg, hr⟩ := hr
    obtain ⟨hr, hH'⟩ := hr.unholed hH
    exact ⟨⟨x', eb, hg, hr⟩, holeKept_of_unmapped hH'⟩

/-- `Mem::spread`, for each program. -/
theorem memSpreadHole_of_holed (h : ∀ H, (∀ p, H p → InHole p) → Spread.MemSpreadKeepSpec (rt.holed H) S) :
    MemSpreadHoleSpec rt S := (memSpreadBareHole_of_holed h).wide

end

end

#guard_axioms memGrowHole_of_holed
#guard_axioms memLinkHole_of_holed
#guard_axioms memConflictHole_of_holed
#guard_axioms memSpreadHole_of_holed
#guard_axioms memConflictBareHole_of_holed
#guard_axioms memSpreadBareHole_of_holed

end ProverX64V3Clmul.Execute.WalkMem
