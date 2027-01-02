module

public import ProverAsm.Contract.Whir.OpenCut
public import ProverAsm.Contract.Whir.OpenImage
public import ProverAsm.Whir.Rec.Kit.Callee
import ProverAsm.Whir.Rec.Kit.Ps
import ProverX64V3Clmul.Runtime.Publish
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Heavy

/-!
# The opening's entry, for the kit

From `OpenPre` and `OpenImage`: `home_of` (what each step of the body needs of the entry) and `args_of` (the two stack arguments). `CallKept.start`: what a cut keeps, after the pushes and the first
writes to the frame.
-/

namespace ProverAsm.Whir.Open

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit
open LeanVM.Parameters

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 : MachineData} {q : BitVec 64}

/-- The blocks that the call takes. -/
local notation "taken" => a.owned ++ a.psBufs.blocks

omit [Kraken.Labels] in
theorem inRegions_append {l l' : List (BitVec 64 × Nat)} : InRegions (l ++ l') q ↔ InRegions l q ∨ InRegions l' q :=
  ⟨fun ⟨r, hr, h⟩ ↦ (List.mem_append.mp hr).imp (fun hr ↦ ⟨r, hr, h⟩) fun hr ↦ ⟨r, hr, h⟩,
    fun h ↦ h.elim (fun ⟨r, hr, h⟩ ↦ ⟨r, List.mem_append_left _ hr, h⟩) fun ⟨r, hr, h⟩ ↦ ⟨r, List.mem_append_right _ hr, h⟩⟩

omit [Kraken.Labels] in
theorem ps_region : (a.ps, proverStateBytes) ∈ a.regions := by simp [OpenArgs.regions]

omit [Kraken.Labels] in
/-- The `ProverState` and the taken blocks are among the call's regions. -/
theorem region_of {r : BitVec 64 × Nat} (h : r ∈ (a.ps, proverStateBytes) :: taken) : r ∈ a.regions ++ a.owned ++ a.psBufs.blocks := by
  rw [List.append_assoc]
  exact (List.mem_cons.mp h).elim (fun e ↦ e ▸ List.mem_append_left _ ps_region) (List.mem_append_right _)

/-- The `ProverState` is data memory at the entry. -/
theorem ps_mapped (hE : OpenPre rt S σ T pool wp tb cell sc a m0) : Mapped m0.dmem a.ps proverStateBytes := by
  obtain ⟨hrt, -, -, -, -, -, -, hps, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hl, ⟨hreg, -⟩, -⟩ := hE
  have hpw : ((a.ps, proverStateBytes) :: a.psBufs.blocks).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
    refine hreg.2.sublist ?_
    rw [show (a.ps, proverStateBytes) :: a.psBufs.blocks = [(a.ps, proverStateBytes)] ++ a.psBufs.blocks from rfl, List.append_assoc]
    exact (List.singleton_sublist.mpr ps_region).append (List.sublist_append_right _ _)
  exact ProverAsm.Transcript.X64Tier.ProverStateAt.mapped (ProverAsm.Whir.Rec.toHeap hps hrt.2.2.1 hl
    ⟨fun r hr ↦ (List.mem_cons.mp hr).elim (fun e ↦ e ▸ (hreg.1 _ (region_of List.mem_cons_self)).1.1) fun hr ↦ (hrt.2.2.1.2.2 r (hl r hr)).2.1, hpw⟩) _ List.mem_cons_self

/-- **The entry**, for each step of the body. -/
theorem home_of (hE : OpenPre rt S σ T pool wp tb cell sc a m0) (hI : OpenImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) :
    Home rt S σ T pool wp tb cell sc taken a.ps m0 := by
  have hm := ps_mapped hE
  obtain ⟨hrt, hready, h16, -, ⟨-, -, -, -, -, -, -, -, -, ht0, hsh⟩, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlo, -, hlp, ⟨hreg, -⟩, hscr, ⟨-, hw1, hw2, hshared, hro, hstart⟩, -, -, -, -, -, -, hoffs, -⟩ := hE
  have hbl : ∀ b ∈ (a.ps, proverStateBytes) :: taken, b ∈ a.regions ++ a.owned ++ a.psBufs.blocks := fun b hb ↦ region_of hb
  have hcr : ∀ q, ¬ InRegions (sc.regions T ++ (a.regions ++ a.owned ++ a.psBufs.blocks)) q → ¬ InRegions (sc.regions T ++ (a.ps, proverStateBytes) :: taken) q := fun q h ⟨r, hr, hin⟩ ↦
    h ⟨r, (List.mem_append.mp hr).elim (List.mem_append_left _) fun hr ↦ List.mem_append_right _ (hbl r hr), hin⟩
  have htask := hsh (inTaskAt tb) (.inr (.inr (by simp [InRange])))
  exact {
    rt := hrt
    align := h16
    ready := hready
    live := fun b hb ↦ (List.mem_append.mp hb).elim (hlo b) (hlp b)
    psMap := hm
    regs := fun r hr ↦ hreg.1 r (hbl r hr)
    apart := fun b hb ↦ by
      have hl := hreg.2
      rw [List.append_assoc] at hl
      exact (List.pairwise_append.mp hl).2.2 _ ps_region b hb
    scr := fun q hq ⟨r, hr, hin⟩ ↦ hscr q hq ⟨r, List.mem_append_left _ (hbl r hr), hin⟩
    scrStack := fun q ⟨r, hr, hin⟩ ↦ Fragment.not_scratchRet_of_offStack hrt.1 (hoffs r hr) hin
    shared := fun q hq ↦ ⟨(hshared q hq).1, (hshared q hq).2.1, hcr q (hshared q hq).2.2.2⟩
    got := fun q hq ↦ (hshared q hq).2.2.1
    wraps := ⟨hw1, hw2⟩
    threadRo := fun hT q hq ↦ by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hro hT q hq
      exact ⟨h1, h2, h3, hcr q fun h ↦ (inRegions_append.mp h).elim h4 fun ⟨r, hr, hin⟩ ↦ List.not_mem_nil (h5 r hr hin)⟩
    start := hstart
    task0 := ht0
    taskMap := by simpa using ht0.1 0 (by decide)
    taskOwn := htask.2
    taskOff := ⟨fun h ↦ htask.1 ⟨_, List.mem_cons_self, h⟩, fun ⟨r, hr, hin⟩ ↦ htask.1 ⟨r, by
      rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_right _ (List.mem_append_right _ hr)
      · exact List.mem_append_right _ (List.mem_append_left _ (hbl r hr)), hin⟩⟩
    taskPool := ⟨fun h ↦ hI.inTaskOff (.inl (.inl h)), fun hT ↦ htb ▸ (hready.2.2.2.1 hT).1⟩ }

/-- **The two stack arguments**, above the return address. -/
theorem args_of (hE : OpenPre rt S σ T pool wp tb cell sc a m0) (hI : OpenImage S σ T pool wp tb cell sc a m0) : Args σ T pool wp tb cell sc taken a.ps m0 16 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hm, -⟩ := hE
  obtain ⟨hw, ha⟩ := hI.arg
  have hin : ∀ {i}, i < 16 → InRange (off (rspOf m0) 8) 16 (off (off (rspOf m0) 8) i) := fun hi ↦ inRange_lt' hi
  refine ⟨hw, hm, fun i hi ↦ ?_, fun i hi ↦ (ha _ (hin hi)).2.2.2.1⟩
  obtain ⟨h2, h3, h4, -⟩ := ha _ (hin hi)
  refine ⟨?_, ?_, fun ⟨r, hr, hq⟩ ↦ h4 ⟨r, List.mem_append_right _ (region_of hr), hq⟩⟩
  · rintro (h | h | ⟨j, hj, h⟩)
    · exact h2 h
    · exact not_none_of_some (hm i hi) h
    · obtain ⟨r, hr, hq⟩ := line_region hj h
      exact h4 ⟨r, List.mem_append_left _ hr, hq⟩
  · rintro (h | h | ⟨j, hj, h⟩)
    · exact h3 (.inl h)
    · exact h3 (.inr h)
    · obtain ⟨r, hr, hq⟩ := cell_region hj h
      exact h4 ⟨r, List.mem_append_left _ hr, hq⟩

/-- **The read-only data**: nothing that the call runs writes it. -/
theorem ro_of (hE : OpenPre rt S σ T pool wp tb cell sc a m0) (hI : OpenImage S σ T pool wp tb cell sc a m0) : RoAt S σ T pool wp tb cell sc taken a.ps m0 openReadOnly := by
  obtain ⟨hrt, -, -, -, ⟨-, -, htab, hap, -, -, -, -, -, -, -⟩, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hreg, hro, hrr⟩, -⟩ := hE
  have hoff : ∀ r ∈ openReadOnly, ∀ b ∈ (a.ps, proverStateBytes) :: taken, ∀ q, InRange r.1 r.2 q → ¬ InRange b.1 b.2 q := fun r hr b hb q hq hq' ↦ by
    have hb' := region_of hb
    have hw := (hreg.1 b hb').1.1
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
        exact not_both_of_apart (hap b (List.mem_append_left _ hb') t ht) hw (htab t ht).2.2.1 hq' hq
      · exact not_both_of_apart (hrr r hr b hb') (hro r hr).1.1 hw hq hq'
    · exact hI.vtable q ⟨r, hr, hq⟩ ⟨b, hb, hq'⟩
  refine ⟨fun r hr i hi ↦ (hI.ro.1 r hr).some _ (inRange_lt' hi), fun r hr ↦ ⟨(hI.ro.1 r hr).offStack hrt.1, (hI.ro.1 r hr).got⟩, fun q ⟨r, hr, hq⟩ ↦ ?_⟩
  have h := hI.ro.1 r hr
  refine ⟨h.own q hq, fun hx ↦ (inRegions_append.mp hx).elim (h.scratch q hq) fun ⟨b, hb, hq'⟩ ↦ hoff r hr b hb q hq hq', h.shared q hq, fun e ↦ hI.ro.2 r hr (e ▸ hq)⟩

/-- The stack arguments are off the GOT slots. -/
theorem args_got (hI : OpenImage S σ T pool wp tb cell sc a m0) : ∀ i < 16, GotApart (off (off (rspOf m0) 8) i) 1 := fun _ hi ↦ (hI.arg.2 _ (inRange_lt' hi)).2.2.2.2

end

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} {m0 m : MachineData}
  {f : Nat}

/-- **What a cut keeps, after the first writes**: these are on the stack below the return address, with the registers to restore in their places. The held blocks are the caller's. -/
theorem _root_.ProverAsm.Whir.Rec.Kit.CallKept.start (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hb : blocks.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) (hsp : rspOf m = rspOf m0 - BitVec.ofNat 64 f)
    (hdf : m.df = false) (hsv : Saved (pushed m0) m0 m.dmem) (hk : Kept m0.dmem m.dmem) (hs : SameOutside m0.dmem m.dmem (scratch m0 S)) :
    CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ sc.lines blocks m := by
  have h1 := H.rsp
  have up : ∀ q, scratch m0 S q → scratchRet m0 S q := fun q hq ↦ H.stkR.mpr (by have := H.stk.mp hq; omega)
  have pool' : ∀ q, PoolReads pool wp T cell sc.tbs sc.off m0.dmem q → ¬ scratch m0 S q := fun q hq hx ↦ (H.poolByte (hq.elim .inl fun h ↦ .inr (.inr h))).1 (up q hx)
  have hid : ∀ q, IdMem T sc.tbs q → ¬ scratch m0 S q := fun q ⟨i, _, hi, hin⟩ hx ↦ (H.poolByte (.inr (.inl (.inl ⟨i, hi, .inr hin⟩)))).1 (up q hx)
  have hrt : RtAt rt σ m.dmem := ProverX64V3Clmul.Runtime.RtAt.of_same ⟨H.rt.2.1, H.rt.2.2.1, H.rt.2.2.2.2.1⟩ hk hs (fun q hq ↦ H.rt.2.2.2.1 q (up q hq))
    fun l hl i hi hq ↦ H.rt.2.2.2.2.2 l hl i hi (up _ hq)
  refine ⟨hsp, hdf, hsv, ?_, ⟨[], fun _ h ↦ absurd h List.not_mem_nil, DispatchRt.of_agree hrt H.ready ⟨rfl, rfl⟩ (fun q _ hq ↦ hk q hq) (fun q hq _ ↦ hs q (pool' q hq)) rfl (fun q hq ↦ .inl hq)
      fun q hq ↦ hs q (hid q hq), fun q _ hq ↦ hk q hq⟩,
    H.task0.of_agree fun i hi ↦ hs _ fun hx ↦ ?_, fun q hq ↦ hs q fun hx ↦ hq (.inl (.inl hx)), fun b hb _ ↦ .inl hb, fun b hb hl ↦ ?_, ⟨H.live, hb, fun b hb ↦ (H.regs b (List.mem_cons_of_mem _ hb)).1⟩⟩
  · unfold retOf
    show Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt m.dmem (rspOf m0) 8).getD 0)) = Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt m0.dmem (rspOf m0) 8).getD 0))
    rw [loadInt_congr fun i hi ↦ hs _ fun hx ↦ by
      have := H.stk.mp hx
      rw [toNat_add_ofNat _ _ (by omega)] at this
      omega]
  · obtain rfl : i = 0 := by omega
    exact H.taskOff.1 (up _ (by simpa using hx))
  · have hp := (H.rt.2.2.1.2.2 b (H.live b hb)).2.2.2.2.1
    obtain ⟨i, hi, he⟩ := List.mem_map.mp hl
    have hq := inRange_self (a := b.1) hp
    exact H.scr b.1 (line_region (List.mem_range.mp hi) (he ▸ hq)) ⟨b, List.mem_cons_of_mem _ hb, hq⟩

end

#guard_axioms home_of
#guard_axioms args_of
#guard_axioms CallKept.start

end

end ProverAsm.Whir.Open
