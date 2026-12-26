module

public import ProverAsm.Runtime.RtTail
public import ProverAsm.Runtime.X64.Reserve
public import ProverX64V3Clmul.Execute.GrowLoop
public meta import ProverAsm.Runtime.X64.Reserve
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteCellGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteCellGrowOne
import ProverAsm.Heavy
import Elf.X64.Sym.Cfg.RtPost

/-!
# `RawVec<Box<[Cell; PAGE]>>::grow_one` (x86-64)

`RawVec<Box<[Cell; PAGE]>>::grow_one(&mut vec.buf)` (RDI), ingested as
`ProverX64V3Clmul.Execute.ExecuteCellGrowOne`, which `Mem::grow` calls when the page table is full:
the new capacity is twice the old one, at least 4 (`ncapS`), and `finish_grow` (lane A's
`FinishGrow.lean`) regrows the block of 8-byte elements aligned to 8; on success the
`RawVecInner` takes the new capacity and block, on an error the run reaches `handle_error`, a stop.

The function is `do_reserve_and_handle` (lane A's `Reserve.lean`) without its length and its
overflow branch, in the same frame (two pushes, 24 bytes, the callee's return slot: 48 bytes) and
with `finish_grow`'s result at the same offset; the proof follows `Reserve.lean`'s, through the same
cuts (`entry`, `post`), and reuses its lemmas that do not mention `ReservePreFor`. The lemmas that do
are restated here on `GrowOnePreFor` (suffix `G`), with the same proofs.

`grow_one_spec`: `GrowOneSpecFor cellGrowOneSym 8 8` from `finish_grow`'s contract with 48 bytes
less of stack; `grow_one_core_spec` from the allocator's; `grow_spec_alloc`: `Mem::grow`'s contract
(`GrowLoop.grow_spec`) with `grow_one`'s hypothesis discharged.
-/

namespace ProverX64V3Clmul.Execute.GrowOne

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.ExecuteCellGrowOne ProverAsm.Runtime.X64.FinishGrow
open ProverAsm.Runtime.X64.Reserve (OutR EntR frameR cut_regionsR not_entR RtAtR
  bytesAt_prefix apart_of wordAt_at g0R inLim_frame inLim_outR load_wordAt wordAt_of_bytes)

set_option Elab.async false

public section

@[expose] public section

/-- The entry: the frame (48 bytes), region 1 the `RawVecInner` (RDI, 16 bytes); the call of
`finish_grow` returns to directive 16. -/
def entry : Cut2 := Cut2.entry 48 [(5, 16)] [] [] 16

/-- After `finish_grow`: R14 the new capacity (ghost 20), the result's tag (ghost 21) and pointer
(ghost 22); the call of `handle_error` returns to 29. -/
def post : Cut2 where
  i := 16
  rs := [(17, 56), (5, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .var 20), (.rbp, .var 7), (.r12, .var 12),
    (.r13, .var 13), (.r15, .var 15)]
  words := ProverAsm.Runtime.X64.Reserve.frameWords ++ [⟨0, 8, 8, .var 21⟩, ⟨0, 16, 8, .var 22⟩]
  dirty := [(0, 0, 48)]
  ret := 29

sym_walk wEntry := run code (jumpTable code) [] entry.i entry.S

sym_walk wPost := run code (jumpTable code) [] post.i post.S

/-- Twice the capacity. -/
def dblS : Sym := .bin .add .W64 (.load 1 0 8) (.load 1 0 8)

/-- The new capacity (R14, RCX at the call of `finish_grow`): twice the old one, at least 4. -/
def ncapS : Sym := .ite (.not (.cmp .ult .W64 dblS (.lit 5))) dblS (.lit 4)

end

/-- **The new capacity**: `max (2 · cap) 4`, for a capacity below `2^63`. -/
theorem ncap_spec [Kraken.Labels] {env : Env} {c : Nat} (hc : (env.load 1 0 8).toNat = c)
    (hc63 : c < 2 ^ 63) : (ncapS.eval env).toNat = max (2 * c) 4 := by
  have hd : (dblS.eval env).toNat = 2 * c := by
    simp only [dblS, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq,
      BitVec.toNat_add, hc]
    omega
  have e : ncapS.eval env = if (!(dblS.eval env).ult (BitVec.ofNat 64 5)) = true then dblS.eval env
      else BitVec.ofNat 64 4 := by
    simp only [ncapS, Sym.eval, SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  rw [e, ProverAsm.Runtime.X64.Reserve.ult_eq]
  have h5 : (BitVec.ofNat 64 5).toNat = 5 := rfl
  rw [hd, h5]
  split
  · rename_i hh
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hh
    rw [hd]
    omega
  · rename_i hh
    have h2 : 2 * c < 5 := Classical.byContradiction fun hn ↦ hh (by simp [hn])
    show (BitVec.ofNat 64 4).toNat = _
    simp only [BitVec.toNat_ofNat]
    omega

/-! ## The contract's parts -/

open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

section
variable [Host] {k : Nat} {rt : Runtime} {S Sf size : Nat} {σ0 : RtState}
  {h : VecHdr} {m0 : MachineData}

/-- The precondition's parts. -/
theorem pre_partsG (hpre : GrowOnePreFor size rt S σ0 h m0) :
    (rspOf m0).toNat + 8 ≤ 2 ^ 64 ∧ S ≤ (rspOf m0).toNat ∧ NoWrap (reg m0 .rdi) 16 ∧
      Apart (reg m0 .rdi) 16 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      (∀ r ∈ h.block size, NoWrap r.1 r.2 ∧ Apart (reg m0 .rdi) 16 r.1 r.2 ∧
        Apart (rspOf m0 - BitVec.ofNat 64 S) (S + 8) r.1 r.2) := by
  obtain ⟨-, ⟨⟨hS0, hS1, -⟩, -⟩, -, -, hlive, ⟨hnw, hpw⟩, -⟩ := hpre
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hpw
  obtain ⟨⟨hst, hold⟩, hold2, -⟩ := hpw
  refine ⟨hS1, hS0, hnw (reg m0 .rdi, 16) (by simp), hst, fun r hr => ⟨(hlive r hr).2.2, hold r hr, hold2 r hr⟩⟩

/-- An address of the stack, the return address included, is data memory, not the runtime's and
not the old block. -/
theorem stack_okG (hpre : GrowOnePreFor size rt S σ0 h m0) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬InRegions (h.block size) a := by
  obtain ⟨-, ⟨⟨hS0, hS1, hmap⟩, -, -, hscr, -⟩, -⟩ := id hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  obtain ⟨-, -, -, -, hold⟩ := pre_partsG hpre
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by omega) (by omega)
  refine ⟨hmap i hi, hscr _ ?_, fun ⟨r, hr, hin⟩ => ?_⟩
  · unfold scratchRet InRange
    rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
    exact hi
  · obtain ⟨hnw, -, hap⟩ := hold r hr
    rw [inRange_nat hnw] at hin
    unfold Apart at hap
    rw [hlo] at hap
    omega

/-- **The regions of the cuts are the function's**, do not wrap and are apart. -/
theorem frame_factsG (hpre : GrowOnePreFor size rt S σ0 h m0) (hS : 48 ≤ S) :
    (∀ x ∈ frameR m0, NoWrap x.1 x.2 ∧ ∀ i < x.2, EntR σ0 S size h m0 (x.1 + BitVec.ofNat 64 i)) ∧
      (frameR m0).Pairwise fun x y => Apart x.1 x.2 y.1 y.2 := by
  obtain ⟨hS1, hS0, hnwa, hapa, hold⟩ := pre_partsG hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  have hraw := hpre.2.2.1
  have hno := hpre.2.2.2.2.2.2.1
  unfold Apart at hapa
  unfold NoWrap at hnwa
  rw [hlo] at hapa
  have hent : ∀ a : BitVec 64, (m0.dmem.get? a).isSome → ¬σ0.own a →
      ¬((rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 48) →
      ¬InRegions (h.block size) a → EntR σ0 S size h m0 a := by
    intro a hm ho hb hr
    refine ⟨hm, fun hc => hc.elim ho fun hc => hc.elim (fun hc => hb ?_) hr⟩
    rw [inRange_iff (by rw [hlo]; omega), hlo] at hc
    omega
  refine ⟨?_, ?_⟩
  · simp only [frameR, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨by unfold NoWrap; rw [h48]; omega, fun i hi => ?_⟩, ⟨hnwa, fun i hi => ?_⟩⟩
    · have ht : (rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 i).toNat =
          (rspOf m0).toNat - 48 + i := by rw [toNat_add_ofNat _ _ (by omega), h48]
      obtain ⟨hm, ho, hr⟩ := stack_okG hpre (a := rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 i)
        (by omega) (by omega)
      exact hent _ hm ho (by omega) hr
    · have ht : (reg m0 .rdi + BitVec.ofNat 64 i).toNat = (reg m0 .rdi).toNat + i :=
        toNat_add_ofNat _ _ (by omega)
      have hm : (m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i)).isSome := by
        by_cases hi8 : i < 8
        · exact hraw.1.1 i hi8
        · have := hraw.2.1 (i - 8) (by omega)
          rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at this
      have hin0 : InRange (reg m0 .rdi) 16 (reg m0 .rdi + BitVec.ofNat 64 i) := by
        rw [inRange_nat (by unfold NoWrap; omega)]; omega
      refine hent _ hm (hno _ ⟨_, List.mem_singleton_self _, hin0⟩) (by omega) fun ⟨r, hr, hin⟩ => ?_
      obtain ⟨hnw, hap, -⟩ := hold r hr
      rw [inRange_nat hnw] at hin
      unfold Apart at hap
      omega
  · simp only [frameR, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, Apart, List.Pairwise.nil, and_true, false_implies, implies_true]
    rw [h48]
    have := Nat.sub_add_cancel hS0
    have := Nat.sub_add_cancel (show 48 ≤ (rspOf m0).toNat by omega)
    omega

/-- The regions are the function's bytes. -/
theorem regions_entG (hpre : GrowOnePreFor size rt S σ0 h m0) (hS : 48 ≤ S)
    {rs : List Region} (he : rs = frameR m0) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : rs[r]? = some (b, n)) :
    NoWrap b n ∧ ∀ i < n, EntR σ0 S size h m0 (b + BitVec.ofNat 64 i) := by
  rw [he] at hr
  exact (frame_factsG hpre hS).1 _ (List.mem_of_getElem? hr)

/-- A byte a walk wrote is the function's. -/
theorem inLim_entG (hpre : GrowOnePreFor size rt S σ0 h m0) (hS : 48 ≤ S) {env : Env}
    (he : env.regions = frameR m0) {L : List (Nat × Nat × Nat)} (hL : L.all ProverAsm.Runtime.X64.Reserve.okq = true)
    {a : BitVec 64} (hin : InLim env L a) : EntR σ0 S size h m0 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hin
  have hq' := List.all_eq_true.mp hL q hq
  have hsz : q.2.2 ≤ sz := by
    rw [he] at hb
    rcases q with ⟨_ | _ | r, lo, hi⟩ <;> dsimp only at hq' ⊢ <;> simp [ProverAsm.Runtime.X64.Reserve.okq] at hq' <;>
      simp [frameR] at hb <;> omega
  obtain ⟨hnw, hent⟩ := regions_entG hpre hS he hb
  unfold NoWrap at hnw
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
  exact hent i hi

/-- **The entry.** -/
theorem entry_atG (hpre : GrowOnePreFor size rt S σ0 h m0) (hS : 48 ≤ S) {ret : Nat} :
    At2 k m0 48 (OutR σ0 S size h m0) NoH (Cut2.entry 48 [(5, 16)] [] [] ret)
      (fun _ d => d.df = false) (g0R m0) ⟨m0, Host.addrOf k⟩ := by
  have hreg : (Cut2.entry 48 [(5, 16)] [] [] ret).regions (g0R m0) = frameR m0 := by
    show [(g0R m0 17, 56), (g0R m0 5, 16)] = _
    rw [g0R, entryG_low (by decide), entryG_low (by decide)]
    show [(fixedG m0 48 17, 56), (fixedG m0 48 Reg64.rdi.idx, 16)] = _
    rw [fixedG_reg]
    rfl
  obtain ⟨h1, h2⟩ := frame_factsG hpre hS
  have he : ((Cut2.entry 48 [(5, 16)] [] [] ret).envAt k (entryG m0 48 []) m0).regions =
      frameR m0 := hreg
  exact At2.entry2 (rest := [(5, 16)]) (labs := []) (lw := []) (ret := ret) (ro := [])
    (wfro_of (by rw [he]; exact fun x hx => (h1 x hx).1)
      (by rw [he]; exact fun x hx i hi => ((h1 x hx).2 i hi).1) (by rw [he]; exact h2))
    (fun w hw => by cases hw)
    (fun _ _ _ hr i hi => (regions_entG hpre hS hreg hr).2 i hi |>.2) hpre.1

/-- A byte of the stack, the return address included, is no byte of the runtime's GOT slots. -/
theorem not_got_stackG (hpre : GrowOnePreFor size rt S σ0 h m0) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    ∀ l ∈ runtimeSyms, ∀ i < 8, a ≠ gotAddr l + BitVec.ofNat 64 i := by
  intro l hl i hi ha
  obtain ⟨-, ⟨⟨hS0, hS1, -⟩, -, -, -, -, hoff⟩, -⟩ := id hpre
  refine hoff l hl i hi ?_
  rw [← ha]
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A write to the frame's first 48 bytes is no byte of the runtime's GOT slots. -/
theorem frame_not_gotG (hpre : GrowOnePreFor size rt S σ0 h m0) (hS : 48 ≤ S) {env : Env}
    (he : env.regions = frameR m0) :
    ∀ l ∈ runtimeSyms, ∀ i < 8, ¬InLim env [(0, 0, 48)] (gotAddr l + BitVec.ofNat 64 i) :=
  fun l hl i hi hin => by
    have hS0 := (pre_partsG hpre).2.1
    have := inLim_frame (by omega) he hin
    exact not_got_stackG hpre (by omega) (by omega) l hl i hi rfl

/-- A write to the `RawVecInner` (region 1) is no byte of the runtime's GOT slots. -/
theorem raw_not_gotG (hpre : GrowOnePreFor size rt S σ0 h m0) {env : Env}
    (hb1 : env.regions[1]? = some (reg m0 .rdi, 16)) :
    ∀ l ∈ runtimeSyms, ∀ i < 8, ¬InLim env [(1, 0, 16)] (gotAddr l + BitVec.ofNat 64 i) := by
  intro l hl i hi hin
  obtain ⟨q, hq, b, sz, hbq, hq1, hq2⟩ := hin
  simp only [List.mem_singleton] at hq
  subst hq
  rw [hb1, Option.some.injEq, Prod.mk.injEq] at hbq
  obtain ⟨rfl, rfl⟩ := hbq
  refine hpre.2.2.2.2.2.2.2 l hl i hi ?_
  rw [inRange_nat (pre_partsG hpre).2.2.1]
  simp only at hq1 hq2
  omega

/-- **A callee's stack**: entered with RSP 48 bytes below the entry's. -/
theorem rtpre_calleeG (hpre : GrowOnePreFor size rt S σ0 h m0) (hS : Sf + 48 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 48) (hk : Kept m0.dmem d.dmem)
    (hinv : rt.Inv σ0 d.dmem) (hgs : GotSlots σ0 d.dmem) : RtPre rt Sf σ0 d := by
  obtain ⟨-, ⟨⟨hS0, hS1, hmap⟩, -, hla, -⟩, -⟩ := id hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  have hin : ∀ a, scratchRet d Sf a →
      (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := fun a ha => by
    unfold scratchRet at ha
    rw [hd] at ha
    have h3 : (rspOf m0 - BitVec.ofNat 64 48 - BitVec.ofNat 64 Sf).toNat =
        (rspOf m0).toNat - 48 - Sf := by rw [rsp_sub (by omega), h48]
    rw [inRange_iff (by omega), h3] at ha
    omega
  refine ⟨⟨by rw [hd, h48]; omega, by rw [hd, h48]; omega, fun i hi => ?_⟩, hinv,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk, fun a ha ho => ?_, hgs,
    fun l hl i hi ha => not_got_stackG hpre (hin _ ha).1 (hin _ ha).2 l hl i hi rfl⟩
  · have := hk _ (hmap (S - 48 - Sf + i) (by omega))
    have he : rspOf m0 - BitVec.ofNat 64 48 - BitVec.ofNat 64 Sf + BitVec.ofNat 64 i =
        rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 48 - Sf + i) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by rw [rsp_sub (by omega), h48]; omega), rsp_sub (by omega), h48,
        toNat_add_ofNat _ _ (by omega), hlo]
      omega
    rw [hd, he]
    exact this
  · unfold scratchRet at ha
    rw [hd] at ha
    have h3 : (rspOf m0 - BitVec.ofNat 64 48 - BitVec.ofNat 64 Sf).toNat =
        (rspOf m0).toNat - 48 - Sf := by rw [rsp_sub (by omega), h48]
    rw [inRange_iff (by omega), h3] at ha
    exact (stack_okG hpre (a := a) (by omega) (by omega)).2.1 ho


/-- After `finish_grow`: the new capacity (ghost 20); the tag (ghost 21) is `1`, or `0` and the
pointer (ghost 22) the new block, the hole left alone. -/
@[expose] def PostQ (rt : Runtime) (σ0 : RtState) (S size : Nat) (h : VecHdr) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (g 20).toNat = max (2 * h.cap.toNat) 4 ∧
    (g 21 = 1#64 ∨ (g 21 = 0#64 ∧ ∃ σ1, RtAtR rt σ0 size h m0 σ1 d ∧ HoleKept m0 d ∧
      size * (g 20).toNat + 8 ≤ 2 ^ 63 ∧ g 22 ≠ 0 ∧ (g 22).toNat % 8 = 0 ∧
      Handed S σ0 σ1 (InRegions (h.block size)) m0 d (g 22) (size * (g 20).toNat) ∧
      BytesAt d.dmem (g 22) (NativeRustcX64.bytesOf m0.dmem h.ptr (size * h.cap.toNat)) ∧
      σ1.live = (g 22, size * (g 20).toNat) :: (h.block size).foldl List.erase σ0.live))

/-- **The entry's walk**: the call of `finish_grow`, to the cut after it. -/
theorem entry_step (hp : Placed code k) (hfg : FgSpec fgSym rt Sf 8) (hS : Sf + 48 ≤ S)
    (hpre : GrowOnePreFor 8 rt S σ0 h m0) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 48 (OutR σ0 S 8 h m0) NoH post (PostQ rt σ0 S 8 h m0) g' st')
      ⟨m0, Host.addrOf k⟩ := by
  have hS48 : 48 ≤ S := by omega
  have hA : At2 k m0 48 (OutR σ0 S 8 h m0) NoH entry (fun _ d => d.df = false) (g0R m0)
      ⟨m0, Host.addrOf k⟩ := entry_atG (k := k) hpre hS48
  obtain ⟨hS1, hS0, hnwa, hapa, holdp⟩ := pre_partsG hpre
  have hreg : (entry.envAt k (g0R m0) m0).regions = frameR m0 :=
    cut_regionsR (c := entry) rfl hA.fixed
  have hlo := rsp_sub (x := rspOf m0) hS0
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wEntry ⟨rfl, trivial⟩ ?_
  refine ⟨?_, trivial⟩
  intro st1 ⟨hm, hc, hpc⟩
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 48 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (entry.envAt k (g0R m0) m0).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := entry.envAt k (g0R m0) m0) (b := rspOf m0 - BitVec.ofNat 64 48)
      (n := 56) (by rw [hreg]; rfl)]
    exact BitVec.add_zero _
  have hb1 : (entry.envAt k (g0R m0) m0).base 1 = reg m0 .rdi :=
    Env.base_eq (env := entry.envAt k (g0R m0) m0) (n := 16) (by rw [hreg]; rfl)
  have hraw := hpre.2.2.1
  have hrsi1 : reg st1.data .rsi = h.cap := by
    show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi (.load 1 0 8) rfl]
    show (entry.envAt k (g0R m0) m0).load 1 0 8 = _
    rw [load_wordAt (by rw [hb1, BitVec.add_zero]; exact hraw.1), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hrdx1 : reg st1.data .rdx = h.ptr := by
    show st1.data.regs.get64 .rdx = _
    rw [hm.regs .rdx (.load 1 8 8) rfl]
    show (entry.envAt k (g0R m0) m0).load 1 8 8 = _
    rw [load_wordAt (by rw [hb1]; exact hraw.2), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hrdi1 : reg st1.data .rdi = rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 8 := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi (.ptr 0 8) rfl]
    show (entry.envAt k (g0R m0) m0).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq (env := entry.envAt k (g0R m0) m0) (b := rspOf m0 - BitVec.ofNat 64 48)
      (n := 56) (by rw [hreg]; rfl)]
    rfl
  have hout : (reg st1.data .rdi).toNat = (rspOf m0).toNat - 40 := by
    rw [hrdi1, toNat_add_ofNat _ _ (by rw [h48]; omega), h48]
    omega
  have hrcx1 : reg st1.data .rcx = ncapS.eval (entry.envAt k (g0R m0) m0) := hm.regs .rcx ncapS rfl
  have hncap : (ncapS.eval (entry.envAt k (g0R m0) m0)).toNat = max (2 * h.cap.toNat) 4 :=
    ncap_spec (by
      rw [load_wordAt (by rw [hb1, BitVec.add_zero]; exact hraw.1)]
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h.cap.isLt) (by have := hpre.2.2.2.1; omega)
  have hr8 : (reg st1.data .r8).toNat = 8 := by
    rw [show reg st1.data .r8 = BitVec.ofNat 64 8 from hm.regs .r8 (.lit 8) rfl]; rfl
  have hr9 : (reg st1.data .r9).toNat = 8 := by
    rw [show reg st1.data .r9 = BitVec.ofNat 64 8 from hm.regs .r9 (.lit 8) rfl]; rfl
  have hhdr : ProverAsm.Runtime.X64.FinishGrow.hdr st1.data = h := by
    cases h; simp only [ProverAsm.Runtime.X64.FinishGrow.hdr, hrsi1, hrdx1]
  have hold1 : ProverAsm.Runtime.X64.FinishGrow.old 8 st1.data = h.block 8 := by
    unfold ProverAsm.Runtime.X64.FinishGrow.old; rw [hhdr]
  have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 48)]) (by decide +kernel)
  have hfr : ∀ a, InLim (entry.envAt k (g0R m0) m0) [(0, 0, 48)] a →
      (rspOf m0).toNat - 48 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat :=
    fun a hin => inLim_frame (by omega) hreg hin
  have hinv : rt.Inv σ0 st1.data.dmem := rt.inv_frame σ0 _ _ hpre.2.1.2.1 fun a ha =>
    hso1 a fun hin => (stack_okG hpre (by have := (hfr a hin).1; omega)
      (by have := (hfr a hin).2; omega)).2.1 ha
  have hPc := rtpre_calleeG hpre hS hrsp hk1 hinv
    (ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hpre.2.1.2.2.2.2.1 hso1
      (frame_not_gotG hpre hS48 hreg))
  -- the 8 of the new block
  have hnb : 8 ≤ ProverAsm.Runtime.X64.FinishGrow.nbOf 8 st1.data := by
    unfold ProverAsm.Runtime.X64.FinishGrow.nbOf
    rw [hrcx1, hncap]
    omega
  have hFg : FgPre rt Sf 8 σ0 st1.data := by
    have hrsf : (rspOf st1.data - BitVec.ofNat 64 Sf).toNat = (rspOf m0).toNat - 48 - Sf := by
      rw [hrsp, rsp_sub (by rw [h48]; omega), h48]
    refine ⟨hm.df.trans hA.p, hPc, ⟨by omega, by omega⟩, hr9, hnb, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hold1]
      exact fun b hb => ⟨(hpre.2.2.2.2.1 b hb).1, fun i hi => hk1 _ ((hpre.2.2.2.2.1 b hb).2.1 i hi),
        (hpre.2.2.2.2.1 b hb).2.2⟩
    · intro i hi
      exact hk1 _ (stack_okG hpre (a := reg st1.data .rdi + BitVec.ofNat 64 i)
        (by rw [toNat_add_ofNat _ _ (by omega), hout]; omega)
        (by rw [toNat_add_ofNat _ _ (by omega), hout]; omega)).1
    · unfold NoWrap; omega
    · unfold Apart; rw [hrsf, hout]; omega
    · intro i hi
      exact (stack_okG hpre (a := reg st1.data .rdi + BitVec.ofNat 64 i)
        (by rw [toNat_add_ofNat _ _ (by omega), hout]; omega)
        (by rw [toNat_add_ofNat _ _ (by omega), hout]; omega)).2.1
    · rw [hold1]
      intro r hr
      obtain ⟨hnw, -, hap⟩ := holdp r hr
      unfold Apart at hap ⊢
      rw [hlo] at hap
      rw [hrsf, hout]
      omega
    · intro l hl i hi hin
      rw [inRange_nat (by unfold NoWrap; omega), hout] at hin
      exact not_got_stackG hpre (by omega) (by omega) l hl i hi rfl
  have hb0 : (entry.envAt k (g0R m0) m0).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
    rw [hreg]; rfl
  have hbase0 : (entry.envAt k (g0R m0) m0).base 0 = rspOf m0 - BitVec.ofNat 64 48 :=
    Env.base_eq hb0
  have hnwo : NoWrap (reg st1.data .rdi) 24 := by unfold NoWrap; omega
  have hscr : ∀ a, scratch st1.data Sf a → InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 48) a := by
    intro a ha
    unfold scratch at ha
    rw [hrsp] at ha
    have h3 : (rspOf m0 - BitVec.ofNat 64 48 - BitVec.ofNat 64 Sf).toNat =
        (rspOf m0).toNat - 48 - Sf := by rw [rsp_sub (by omega), h48]
    rw [inRange_iff (by omega), h3] at ha
    rw [inRange_iff (by rw [hlo]; omega), hlo]
    omega
  refine Eventually.mono (At2.call hA hm hpc (hfg σ0) hFg rfl (σ := [(20, ncapS)]) (res := [])
    (resM := [(0, 8, 21), (0, 16, 22)]) (p := 2) (lim := [(0, 0, 48)]) (clim := [(0, 8, 32)])
    (cp := [])
    (Rc := fun a => σ0.own a ∨ scratch st1.data Sf a ∨ InRegions (h.block 8) a ∨
      (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨hdf2, σ1, hpost, hown1, hres⟩
  have hg20 : gC [(20, ncapS)] [] [(0, 8, 21), (0, 16, 22)] (entry.envAt k (g0R m0) m0) st2.data 20 =
      ncapS.eval (entry.envAt k (g0R m0) m0) := rfl
  have hg21 : gC [(20, ncapS)] [] [(0, 8, 21), (0, 16, 22)] (entry.envAt k (g0R m0) m0) st2.data 21 =
      word st2.data.dmem (reg st1.data .rdi) := by
    show word _ ((entry.envAt k (g0R m0) m0).base 0 + BitVec.ofNat 64 8) = _
    rw [hbase0, hrdi1]
  have hg22 : gC [(20, ncapS)] [] [(0, 8, 21), (0, 16, 22)] (entry.envAt k (g0R m0) m0) st2.data 22 =
      word st2.data.dmem (reg st1.data .rdi + 8#64) := by
    show word _ ((entry.envAt k (g0R m0) m0).base 0 + BitVec.ofNat 64 16) = _
    rw [hbase0, hrdi1, addr_add]
  have hentR : ∀ r b n, (entry.envAt k (g0R m0) m0).regions[r]? = some (b, n) →
      ∀ i < n, EntR σ0 S 8 h m0 (b + BitVec.ofNat 64 i) :=
    fun r b n hr i hi => (regions_entG hpre hS48 hreg hr).2 i hi
  refine ⟨⟨hpost.2.2.2.1.mono fun a ha => ?_, fun a ha => ?_, fun r b n hr i hi ha => ?_,
      hpost.1.2, hpost.1.1⟩,
    (fun c hc => by cases hc), fresh2_none (by decide : post.rs.length ≤ 2),
    (fun q hq => by cases hq), (fun q hq => by cases hq),
    fun a hh => .inl (covered_all (ex := exOf [] [(0, 8, 21), (0, 16, 22)]) (gC_gok _ _ _ _ _)
      (by decide +kernel) (hh.elim id False.elim)), ?_⟩
  · -- the callee's footprint
    rcases ha with ha | ha | ha | ha
    · exact .inr (.inl (.inl ha))
    · exact .inr (.inl (.inr (.inl ha)))
    · rcases ha with ha | ha
      · refine .inl ⟨(0, 8, 32), List.mem_singleton_self _, _, 56, hb0, ?_, ?_⟩ <;>
        · rw [inRange_nat hnwo, hout] at ha
          simp only
          rw [h48]
          omega
      · exact .inr (.inl (.inr (.inr (.inl (hold1 ▸ ha)))))
    · exact .inr (.inl (.inr (.inr (.inr ha))))
  · rcases ha with ha | ha | ha | ha
    · exact .inl (.inl ha)
    · exact .inl (.inr (.inl (hscr a ha)))
    · exact .inl (.inr (.inr ha))
    · exact .inr (unm_of_kept hk1 ha)
  · have he := hentR r b n hr i hi
    rcases ha with ha | ha | ha | ha
    · exact he.2 (.inl ha)
    · exact he.2 (.inr (.inl (hscr _ ha)))
    · exact he.2 (.inr (.inr ha))
    · have := hk1 _ he.1
      rw [Option.isNone_iff_eq_none.mp ha] at this
      cases this
  · -- `PostQ`
    refine ⟨hdf2, by rw [hg20]; exact hncap, ?_⟩
    rw [hg21, hg22, hg20]
    rcases hres with ⟨hw, -⟩ | ⟨hw0, hb, hq, hal, hH, hby, hlv, hhk⟩
    · exact .inl hw
    have hhk2 : HoleKept m0 st2.data :=
      (HoleKept.of_sameOutside hso1 fun a hin => (stack_okG hpre (by have := (hfr a hin).1; omega)
        (by have := (hfr a hin).2; omega)).1).trans hhk
    have hnb' : ProverAsm.Runtime.X64.FinishGrow.nbOf 8 st1.data = 8 * (ncapS.eval (entry.envAt k (g0R m0) m0)).toNat := by
      unfold ProverAsm.Runtime.X64.FinishGrow.nbOf; rw [hrcx1]
    rw [hnb'] at hb hH hby hlv
    rw [hold1] at hH hlv
    rw [hhdr] at hby
    refine .inr ⟨hw0, σ1, ⟨hpost.2.1, hpost.2.2.1, hpost.tail, fun a ha => ?_⟩, hhk2,
      by omega, hq, hal 3 (by decide) hnb, ⟨hH.1, hH.2.1, fun i hi => ?_⟩, ?_, hlv⟩
    · rcases hown1 a ha with h1 | h1 | h1
      · exact .inl h1
      · exact .inr (.inl (unm_of_kept hk1 h1))
      · exact .inr (.inr (hold1 ▸ h1))
    · obtain ⟨h1, h2, -⟩ := hH.2.2 i hi
      have h1' : σ0.own (word st2.data.dmem (reg st1.data .rdi + 8#64) + BitVec.ofNat 64 i) ∨
          Unm m0 (word st2.data.dmem (reg st1.data .rdi + 8#64) + BitVec.ofNat 64 i) ∨
          InRegions (h.block 8) (word st2.data.dmem (reg st1.data .rdi + 8#64) + BitVec.ofNat 64 i) :=
        h1.elim .inl fun h => h.elim (fun h => .inr (.inl (unm_of_kept hk1 h))) fun h => .inr (.inr h)
      refine ⟨h1'.elim .inl fun h => h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr h), h2,
        fun hs => ?_⟩
      unfold scratchRet at hs
      rw [inRange_iff (by rw [hlo]; omega), hlo] at hs
      obtain ⟨hm0, ho0, hr0⟩ := stack_okG hpre
        (a := word st2.data.dmem (reg st1.data .rdi + 8#64) + BitVec.ofNat 64 i) (by omega) (by omega)
      rcases h1' with h1' | h1' | h1'
      · exact ho0 h1'
      · unfold Unm at h1'; rw [Option.isNone_iff_eq_none.mp h1'] at hm0; cases hm0
      · exact hr0 h1'
    · -- the old block's first bytes
      refine bytesAt_prefix (K := min (8 * h.cap.toNat)
        (8 * (ncapS.eval (entry.envAt k (g0R m0) m0)).toNat))
        (Nat.le_min.mpr ⟨le_rfl, Nat.mul_le_mul_left _ (by omega)⟩) ?_
      rw [ProverAsm.Runtime.X64.FinishGrow.bytesOf_congr (d := m0.dmem) (d' := st1.data.dmem) fun i hi => ?_] at hby
      · exact hby
      · have hcap : h.cap ≠ 0 := by
          intro h0; rw [h0] at hi; simp at hi
        refine hso1 _ fun hin => ?_
        have hfr' := hfr _ hin
        have hmem : (h.ptr, 8 * h.cap.toNat) ∈ h.block 8 := by
          unfold VecHdr.block
          split
          · exact absurd ‹_› hcap
          · exact List.mem_singleton_self _
        exact (stack_okG hpre (a := h.ptr + BitVec.ofNat 64 i) (by omega) (by omega)).2.2
          ⟨_, hmem, by unfold InRange; rw [add_ofNat_sub]; omega⟩

/-- **After `finish_grow`**: its error stops at `handle_error`; else the `RawVecInner` takes the
new capacity and block, and the function returns. -/
theorem post_step (hp : Placed code k) (hpre : GrowOnePreFor 8 rt S σ0 h m0)
    (hS48 : 48 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutR σ0 S 8 h m0) NoH post (PostQ rt σ0 S 8 h m0) g st) :
    Eventually (step1 Host.exe) (fun st' => (st'.pc = retOf m0 ∧
      rspOf st'.data = rspOf m0 + 8#64 ∧ GrowOnePostFor 8 8 rt S σ0 h m0 st'.data) ∨
      AtStop st') st := by
  obtain ⟨hS1, hS0, hnwa, hapa, holdp⟩ := pre_partsG hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  have hreg : (post.envAt k g st.data).regions = frameR m0 := cut_regionsR (c := post) rfl hA.fixed
  have hb1 : (post.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 16) := by rw [hreg]; rfl
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wPost ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    exact .done _ (.inr (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩))
  intro st' ⟨hm, hc, hpc⟩
  obtain ⟨hdf, hn, htag⟩ := hA.p
  have hn4 : 4 ≤ (g 20).toNat := by rw [hn]; omega
  have h21 : g 21 ≠ 1#64 := fun h1 => by
    have hc1 : (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 21)) (.lit 1)).eval
        (post.envAt k g st.data) = false := hc.1
    have hv : (post.envAt k g st.data).vars 21 = 1#64 := h1
    simp only [SBool.eval, Sym.eval, hv] at hc1
    revert hc1
    decide
  obtain ⟨-, σ1, hrt, hhk, hb, hq, hal, hH, hby, hlv⟩ := htag.resolve_left h21
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc (lim := [(1, 0, 16)]) (by decide +kernel)
  have hso := hm.sameOutside_within hA.wf (lim := [(1, 0, 16)]) (by decide +kernel)
  have hW : ∀ a, InLim (post.envAt k g st.data) [(1, 0, 16)] a → EntR σ0 S 8 h m0 a :=
    fun a hin => inLim_entG hpre hS48 hreg (by decide) hin
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hrt' : RtAtR rt σ0 8 h m0 σ1 st'.data :=
    ⟨rt.inv_frame σ1 _ _ hrt.1 fun a ha => hso a fun hin => not_entR (hrt.2.2.2 a ha) (hW a hin),
      ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk,
      RtTail.frame hrt.2.2.1 hso (raw_not_gotG hpre hb1),
      hrt.2.2.2⟩
  have hw0 := wordAt_at hm hb1 (off := 0) (v := .var 20) (by decide) (by decide +kernel)
  have hw8 := wordAt_at hm hb1 (off := 8) (v := .var 22) (by decide) (by decide +kernel)
  rw [BitVec.add_zero] at hw0
  have h20 : g 20 ≠ 0 := fun h0 => by rw [h0] at hn4; simp at hn4
  have hblk : (⟨g 20, g 22⟩ : VecHdr).block 8 = [(g 22, 8 * (g 20).toNat)] := by
    unfold VecHdr.block
    split
    · exact absurd ‹_› h20
    · rfl
  have hN : 0 < 8 * (g 20).toNat := by omega
  have hbad : ∀ j < 8 * (g 20).toNat, σ0.own (g 22 + BitVec.ofNat 64 j) ∨
      Unm m0 (g 22 + BitVec.ofNat 64 j) ∨ InRegions (h.block 8) (g 22 + BitVec.ofNat 64 j) :=
    fun j hj => (hH.2.2 j hj).1
  have hraw : ∀ i < 16, EntR σ0 S 8 h m0 (reg m0 .rdi + BitVec.ofNat 64 i) :=
    (frame_factsG hpre hS48).1 (reg m0 .rdi, 16) (by simp [frameR]) |>.2
  refine .done _ (.inl ⟨h1, h2, σ1, ⟨g 20, g 22⟩, ⟨h3, hrt'.1, hrt'.2.1, h4.mono fun a ha => ?_,
    fun a ha => ?_, hrt'.2.2.1⟩, ⟨hw0, hw8⟩, hn,
    by show 8 * (g 20).toNat < 2 ^ 63; omega, hal, ?_, ?_, ?_, ?_, ?_, ?_,
    hhk.trans (HoleKept.of_sameOutside hso fun a hin => hA.kept _ (hW a hin).1), hm.df.trans hdf⟩)
  · rcases ha with ha | ha | ha | ha
    · rcases inLim_outR hS0 hS48 hnwa hreg (by decide) ha with ha | ha
      · exact .inr (.inl ha)
      · exact .inr (.inr (.inl (.inl ha)))
    · exact ha.elim
    · rcases ha with ha | ha | ha
      · exact .inl ha
      · refine .inr (.inl ?_)
        unfold scratch
        rw [inRange_iff (by rw [hlo]; omega), hlo] at ha ⊢
        omega
      · exact .inr (.inr (.inl (.inr ha)))
    · exact .inr (.inr (.inr ha))
  · rcases hrt'.2.2.2 a ha with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
  · rw [hblk]
    intro b hb'
    rw [List.mem_singleton] at hb'
    subst hb'
    exact ⟨by rw [hlv]; exact List.mem_cons_self .., fun j hj => hk _ (hH.1 j hj), hH.2.1⟩
  · intro j hj
    have hj' : j < 8 * (g 20).toNat := by
      simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hj; omega
    rw [hso _ fun hin => not_entR (hbad j hj') (hW _ hin)]
    exact hby j hj
  · rw [hblk]; exact hlv
  · refine .inr fun b hb' => ?_
    rw [hblk, List.mem_singleton] at hb'
    subst hb'
    exact ⟨fun j hj => hk _ (hH.1 j hj), hH.2.1, hH.2.2⟩
  · rintro p ⟨r, hr, hin⟩ ho
    rw [List.mem_singleton] at hr
    subst hr
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := reg m0 .rdi) (a := p) (n := 16)
      ((inRange_nat hnwa).mp hin).1 ((inRange_nat hnwa).mp hin).2
    exact not_entR (hrt'.2.2.2 _ ho) (hraw i hi)
  · rw [hblk]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        stackRegion]
      exact ⟨hnwa, by unfold NoWrap; rw [hlo]; omega, hH.2.1⟩
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true,
        stackRegion]
      refine ⟨⟨hapa, apart_of (by omega) hN hraw hbad fun x he hb' => not_entR hb' he⟩,
        apart_of (by omega) hN (P := fun x => (m0.dmem.get? x).isSome ∧ ¬σ0.own x ∧
          ¬InRegions (h.block 8) x)
          (Q := fun x => σ0.own x ∨ Unm m0 x ∨ InRegions (h.block 8) x)
          (fun i hi => ?_) hbad fun x hx hb' => ?_⟩
      · have ht : (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 i).toNat =
            (rspOf m0).toNat - S + i := by rw [toNat_add_ofNat _ _ (by omega), hlo]
        exact stack_okG hpre (by omega) (by omega)
      · rcases hb' with hb' | hb' | hb'
        · exact hx.2.1 hb'
        · have := hx.1; unfold Unm at hb'; rw [Option.isNone_iff_eq_none.mp hb'] at this; cases this
        · exact hx.2.2 hb'

/-- **`RawVec<Box<[Cell; PAGE]>>::grow_one` meets `GrowOneSpecFor`**, given `finish_grow`'s
contract with 48 bytes less of stack. -/
theorem grow_one_spec (hp : Placed code k) (hfg : FgSpec fgSym rt Sf 8) (hS : Sf + 48 ≤ S) :
    GrowOneSpecFor Grow.cellGrowOneSym 8 8 rt S := by
  intro σ0 h m0 hpre
  rw [show Kraken.label! Grow.cellGrowOneSym = Host.addrOf k from hp.label (j := 0) rfl]
  exact Eventually.bind (entry_step hp hfg hS hpre) fun st ⟨g, hA⟩ =>
    post_step hp hpre (by omega) hA

end

/-- **`grow_one`, from the allocator's contracts**: `finish_grow` takes 80 bytes of stack and the
allocator `Sr`, `grow_one` 48 more. -/
public theorem grow_one_core_spec [Host] {k kf : Nat} (hp : Placed code k)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf) {rt : Runtime} {S Sr : Nat}
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) :
    GrowOneSpecFor Grow.cellGrowOneSym 8 8 rt S :=
  grow_one_spec hp (fg_spec hpf hmal hre (S := Sr + 80) (Nat.le_refl _)) (by omega)

end

/-- **`Mem::grow` meets its contract** from the allocator's contracts alone (`calloc`, `malloc`,
`realloc`): `grow_one` is `grow_one_core_spec`'s. -/
public theorem grow_spec_alloc [Host] {k kg kf : Nat} (hp : Placed ProverX64V3Clmul.Execute.MemGrow.code k)
    (hpg : Placed code kg) (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    {rt : Runtime} {S Sr : Nat} (hcalloc : CallocSpec rt S) (hmal : MallocSpec rt Sr)
    (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) : Grow.GrowSpec rt S :=
  Grow.grow_spec hp hcalloc (grow_one_core_spec hpg hpf hmal hre hS)

#guard_axioms grow_spec_alloc

end ProverX64V3Clmul.Execute.GrowOne
