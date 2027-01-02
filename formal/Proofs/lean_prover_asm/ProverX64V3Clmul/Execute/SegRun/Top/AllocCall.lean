module

public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import Elf.X64.Sym.Cfg.Rt
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Call
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Free
public import ProverAsm.Runtime.X64.CallRule

/-!
# `segments::run`'s cuts (x86-64): a call into the allocator from a template

A walk's call leaf pushes its return address at `R - 8`; the callee runs on the call's own stack
below it (`Ctx.callStk`: `c.S + walkFrame` bytes and the return address, `Sofar.free_call`'s). From
the cut's `Sofar` at the leaf:

- `Sofar.rtPre_callee`: the runtime's precondition for the callee (`RtPre.of_push`);
- `Sofar.allocEff`: an allocator's return is a `CallEff` (`CallEff.of_rtpost`) whose footprint
  (the runtime's memory, the callee's stack, unmapped bytes) is the templates' outer memory
  (`Sofar.out_of_own`, `Sofar.out_of_calleeScratch`), given that the template's regions are
  neither the runtime's nor on the callee's stack (`happ`, the template's);
- `Sofar.alloc`: `Sofar` after the call (`Sofar.call`), the block handed out, if any, added to the
  call's own.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints ProverX64V3Clmul.Runtime

open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)

open ProverAsm.Commit.X64 (inRange_sub not_inRange_of_apart')

public section

variable [Host] {c : Ctx} {σ : RtState} {lv : List Region} {tb : Option GPowHdr}

/-! ## The callees' stack -/

/-- **The callees' stack** (`c.S + walkFrame` bytes below RSP `R - 8`) is the entry's scratch
stack's bottom. -/
theorem calleeScratch_sb {m : MachineData} (hrsp : rspOf m = c.R - 8#64) {p : BitVec 64}
    (hp : scratch m (c.S + WalkMem.walkFrame) p) : InRange c.sb (c.S + WalkMem.walkFrame) p := by
  unfold scratch at hp
  rw [hrsp, c.callStk_base] at hp
  exact hp

/-- The callees' stack is the entry's scratch stack. -/
theorem scratch_callee {m : MachineData} (hrsp : rspOf m = c.R - 8#64) {p : BitVec 64}
    (hp : scratch m (c.S + WalkMem.walkFrame) p) : scratch c.m0 (c.S + segRunFrame) p :=
  inRange_sub (calleeScratch_sb hrsp hp) (Nat.le_refl _)
    (Nat.add_le_add_left (by rw [segRunFrame_eq]; omega) _)

/-- **The callee's runtime precondition** (`RtPre` on the callees' stack) at a call leaf, RSP
`R - 8`, from `Sofar` (`RtPre.of_push`, as `Sofar.free_call`). -/
theorem Sofar.rtPre_callee {m : MachineData} (h : Sofar c σ lv tb m.dmem)
    (hrsp : rspOf m = c.R - 8#64) : RtPre c.rt (c.S + WalkMem.walkFrame) σ m := by
  have hpre0 : RtPre c.rt (c.S + WalkMem.walkFrame + 2448) σ (c.virt m.dmem) := by
    rw [show c.S + WalkMem.walkFrame + 2448 = c.S + segRunFrame by rw [segRunFrame_eq]; omega]
    exact h.rtPre
  exact RtPre.of_push hpre0 (by rw [hrsp, c.R_sub8]; rfl) (fun _ h ↦ h) fun _ _ ↦ rfl

/-- **The calling rule at a call leaf**, RSP `R - 8`. -/
theorem Sofar.callRule {d : DataMem} {m : MachineData} (h : Sofar c σ lv tb d) (hL : Layout c) (hrsp : rspOf m = c.R - 8#64)
    (hdf : m.df = false) : CallRule m :=
  .of_push (by have := hL.align; have := h.toNats; omega) hrsp hdf

/-! ## The templates' outer memory -/

/-- **The runtime's memory is outer memory**: no byte of the writable regions (the frame, on the
call's own stack; the objects, which the call writes itself) is the runtime's. -/
theorem Sofar.out_of_own {d : DataMem} (h : Sofar c σ lv tb d) {a : BitVec 64} (ha : σ.own a) :
    Out c a := by
  rintro ⟨w, hw, hin⟩
  simp only [wrs, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact h.rtPre.2.2.2.1 a (h.frame_stack hin) ha
  · exact (h.wOk a (.inr ⟨_, List.mem_append_left _ List.mem_cons_self, hin⟩)).1 ha
  · exact (h.wOk a (.inr ⟨_, List.mem_append_left _
      (List.mem_cons_of_mem _ List.mem_cons_self), hin⟩)).1 ha
  · exact (h.wOk a (.inr ⟨_, List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), hin⟩)).1 ha
  · exact (h.wOk a (.inr ⟨_, List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))), hin⟩)).1 ha

/-- **The callees' stack is outer memory**: below the frame, and apart from the objects, which are
off the call's stack (`Sofar.objsOff`). -/
theorem Sofar.out_of_calleeScratch (hL : Layout c) {d : DataMem} (h : Sofar c σ lv tb d)
    {m : MachineData} (hrsp : rspOf m = c.R - 8#64) {a : BitVec 64}
    (ha : scratch m (c.S + WalkMem.walkFrame) a) : Out c a := by
  have hs := calleeScratch_sb hrsp ha
  obtain ⟨hsb, hR8, -, h1, h2⟩ := h.toNats
  have hn := segRunFrame_eq
  have hsr : InRange c.sb (c.S + segRunFrame + 8) a :=
    inRange_sub hs (Nat.le_refl _) (Nat.add_le_add_left (by omega) _)
  have hobj : ∀ r ∈ objRegions c, ¬ InRange r.1 r.2 a := fun r hr hin ↦
    not_inRange_of_apart' (h.objsOff r hr) (hL.objs_noWrap r hr) h.stack_noWrap hin hsr
  unfold NoWrap at h2
  have e1 : NoWrap c.sb (c.S + WalkMem.walkFrame) := by
    have hsw := h.stack_noWrap
    have hle : c.S + WalkMem.walkFrame ≤ c.S + segRunFrame + 8 := by omega
    unfold NoWrap at hsw ⊢
    exact Nat.le_trans (Nat.add_le_add_left hle _) hsw
  have e2 : NoWrap (c.R - 8#64) 2456 := by unfold NoWrap; rw [hR8]; omega
  rw [ProverX64V3Clmul.Runtime.inRange_iff e1, hsb] at hs
  rintro ⟨w, hw, hin⟩
  simp only [wrs, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · dsimp only at hin
    rw [ProverX64V3Clmul.Runtime.inRange_iff e2, hR8] at hin
    omega
  · exact hobj _ List.mem_cons_self hin
  · exact hobj _ (List.mem_cons_of_mem _ List.mem_cons_self) hin
  · exact hobj _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hin
  · exact hobj _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      hin

/-! ## An allocator's call -/

/-- What the runtime owns at a cut is what the call may have unmapped, or was no data memory at the entry. -/
theorem Sofar.own_rel {d : DataMem} (h : Sofar c σ lv tb d) {a : BitVec 64} (ha : σ.own a) :
    c.relB a ∨ Unm c.m0 a := by
  rcases h.own a ha with h' | h' | h'
  · exact .inl ⟨.inl h', h.out_of_own ha⟩
  · exact .inr h'
  · exact .inl ⟨.inr h', h.out_of_own ha⟩

/-- A live block is outer memory: off the frame and the objects. -/
theorem Sofar.out_of_live (hL : Layout c) {d : DataMem} (h : Sofar c σ lv tb d) {b : Region} (hb : b ∈ σ.live)
    {a : BitVec 64} (ha : InRange b.1 b.2 a) : Out c a := fun ⟨y, hy, hin⟩ ↦ by
  have hy' : y = (c.R - 8#64, 2456) ∨ y ∈ objRegions c := by
    simp only [wrs, objRegions, List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
    exact hy
  rcases hy' with rfl | hy'
  · exact not_inRange_of_apart' (h.stackLive b hb) (h.apart.2.2 b hb).2.1 h.stack_noWrap ha (h.frame_stack hin)
  · exact not_inRange_of_apart' (h.objsLive y hy' b hb) (hL.objs_noWrap y hy') (h.apart.2.2 b hb).2.1 hin ha

/-- **A block of the call's own is what it may have unmapped**, or was no data memory at the entry: a `free` of it may
release its bytes. -/
theorem Sofar.lv_rel (hL : Layout c) {d : DataMem} (h : Sofar c σ lv tb d) {b : Region} (hb : b ∈ lv)
    {a : BitVec 64} (ha : InRange b.1 b.2 a) : c.relB a ∨ Unm c.m0 a := by
  have hout := h.out_of_live hL (h.live_of_lv hb) ha
  rcases h.handed b hb with h' | h'
  · exact .inl ⟨.inr ⟨b, h', ha⟩, hout⟩
  · obtain ⟨hi, he⟩ := eq_add_of_inRange ha
    have h1 := (h'.2.2 _ hi).1
    rw [he] at h1
    rcases h1 with h1 | h1 | h1
    · exact .inl ⟨.inl h1, hout⟩
    · exact .inr h1
    · exact .inl ⟨.inr h1, hout⟩

/-- **An allocator's return is a `CallEff`** at a template's call leaf (RSP `R - 8`, memory `m`
with `Sofar`), its footprint the runtime's memory, the callees' stack and unmapped bytes, the
call's environment `E`'s regions data memory (`hmapped`), neither the runtime's nor on the callees'
stack (`happ`). -/
theorem Sofar.allocEff (hL : Layout c) {m m' : MachineData} (h : Sofar c σ lv tb m.dmem)
    (hrsp : rspOf m = c.R - 8#64) {σ' : RtState}
    (hpost : RtPost c.rt (c.S + WalkMem.walkFrame) σ σ' (fun _ ↦ False) m m') {E : Env}
    {B : Cut2} {g' : Nat → BitVec 64} {p : Nat}
    (hmapped : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, (m.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    (happ : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) → ∀ i < n,
      ¬ σ.own (b + BitVec.ofNat 64 i) ∧
        ¬ scratch m (c.S + WalkMem.walkFrame) (b + BitVec.ofNat 64 i)) :
    CallEff E (Out c) c.m0 B g' p []
      (fun a ↦ σ.own a ∨ scratch m (c.S + WalkMem.walkFrame) a ∨ False ∨ (m.dmem.get? a).isNone)
      m m' c.rel :=
  CallEff.of_rt hpost h.keptRel (fun _ ↦ h.own_rel) (fun _ ha ↦ .inl ha.2)
    (fun _ ha ↦ .inl (h.out_of_calleeScratch hL hrsp ha)) (fun _ hg ↦ False.elim hg) hmapped
    fun r b n hr i hi h' ↦ by
      rcases h' with h' | h' | h'
      · exact (happ r b n hr i hi).1 h'
      · exact (happ r b n hr i hi).2 h'
      · exact h'

/-- **`Sofar` after an allocator's call** at a template's call leaf (RSP `R - 8`, `TABLE` in
place): a failure leaves the call's blocks; a block handed out joins them. -/
theorem Sofar.alloc {m m' : MachineData} (h : Sofar c σ lv tb m.dmem)
    (hrsp : rspOf m = c.R - 8#64) (htb : DlogTableAt σ m.dmem tb) {σ' : RtState} {q : BitVec 64}
    {n : Nat} {al : BitVec 64 → Prop}
    (ha : Allocated c.rt (c.S + WalkMem.walkFrame) σ σ' m m' q n al Host.refuses) :
    (q = 0 ∧ Sofar c σ' lv tb m'.dmem) ∨ (q ≠ 0 ∧ Sofar c σ' ((q, n) :: lv) tb m'.dmem) := by
  obtain ⟨hpost, hcase, hhole⟩ := ha
  have hsc : ∀ x, scratch m (c.S + WalkMem.walkFrame) x → scratch c.m0 (c.S + segRunFrame) x :=
    fun x hx ↦ scratch_callee hrsp hx
  have hgift : ∀ x, σ'.own x → σ.own x ∨ (m.dmem.get? x).isNone := fun x hx ↦
    (hpost.2.2.2.2.1 x hx).elim .inl fun h' ↦ h'.elim .inr False.elim
  rcases hcase with ⟨rfl, hl⟩ | ⟨hq, hH, -, hl⟩
  · exact .inl ⟨rfl, h.call rfl hsc (fun _ hg ↦ False.elim hg) htb hpost hgift hhole (nb := [])
      (fun b hb ↦ by cases hb) fun x ↦ by rw [hl.1]; simp⟩
  · exact .inr ⟨hq, h.call rfl hsc (fun _ hg ↦ False.elim hg) htb hpost hgift hhole
      (nb := [(q, n)]) (fun b hb ↦ by rw [List.mem_singleton] at hb; subst hb; exact hH)
      fun x ↦ by rw [hl]; simp⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top
