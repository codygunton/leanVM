module

public import ProverAsm.Witness.X64.Tramp.Run.Exit
public import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Runtime.X64.CallRule

/-!
# `run`'s trampoline: its calls

At every call of the trampoline (`calloc`, `free`, the `lanes` closure) RSP is the frame less `8`:
the callee's stack is the claim's stack below the frame's region, part of the outer memory.

- `Ok.regionMapped`: the bytes of a cut's regions were data memory at the entry;
- `Ok.callEff`: what the `lanes` closure does, from its frame (its footprint its stack and the claim's blocks), as
  `At2.call` asks for it
  (`CallEff`); `Ok.backEff`: what an allocator's call and the other claims did until its return;
- `Ok.heapCall`: the claim at a call into the allocator; `ColDone.back`: the finished blocks after it.
-/

namespace ProverAsm.Witness.X64.Tramp.Run

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

section
variable [Host] {k : Nat} {x : Ctx}

/-- **The bytes of a cut's regions from the head on were data memory at the entry.** -/
theorem Ok.regionMapped (hx : Ok x) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out H c P g st (rtRel x.Oth)) (hrs : c.rs = rs9) (hl : c.labels = labs)
    (hB : BaseG x g) {r : Nat} {b : BitVec 64} {n : Nat} (hb : (c.regions g)[r]? = some (b, n))
    {i : Nat} (hi : i < n) : (x.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
  obtain ⟨⟨f20, f21⟩, -, f22, f23, f24, -⟩ := hB
  have h17 := g17_of hA
  have h5 : g 5 = x.data := (hA.fixed.regs .rdi).trans hx.rdi
  have h18 : g 18 = gotAddr "calloc" := by
    have := hA.m.labels "calloc@GOTPCREL" 2 (by show List.lookup _ c.labels = _; rw [hl]; rfl)
    rwa [show (c.envAt k g st.data).base 2 = g 18 by
      show (((c.regions g)[2]?).map (·.1)).getD 0 = _
      rw [Cut.regions_get, hrs]; rfl] at this
  have h19 : g 19 = gotAddr "free" := by
    have := hA.m.labels "free@GOTPCREL" 3 (by show List.lookup _ c.labels = _; rw [hl]; rfl)
    rwa [show (c.envAt k g st.data).base 3 = g 19 by
      show (((c.regions g)[3]?).map (·.1)).getD 0 = _
      rw [Cut.regions_get, hrs]; rfl] at this
  rcases regions_rs9 hrs hb with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
      ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · rw [h17]; exact hx.stackMapped (hx.pushByte hi).2
  · rw [h5]; exact (hx.words _ data_mem).1 i hi
  · rw [h18]; exact (hx.got.1 _ calloc_mem).1.1 i hi
  · rw [h19]; exact (hx.got.1 _ free_mem).1.1 i hi
  · rw [f20]; exact hx.stackMapped (hx.frameByte hi).2.1
  · rw [f21]
    obtain ⟨q, hq, j, hj, e⟩ := closureByte (x := x) hi
    rw [e]; exact (hx.wordByte hq hj).1
  · rw [f22]; exact (hx.words _ w_mem).1 i hi
  · rw [f23]; exact (hx.words _ dp_mem).1 i hi
  · rw [f24]; exact (hx.words _ sl_mem).1 i hi

/-- The callee's stack: the `x.S'` bytes below RSP at a call, the frame less `8`, are the outer
memory's. -/
theorem Ok.calleeStack (hx : Ok x) {m1 : MachineData} (hr : rspOf m1 = x.fr - 8#64) {a : BitVec 64}
    (h : scratch m1 x.S' a) : InRange x.lo (x.fr - 8#64 - x.lo).toNat a := by
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  have e : (x.fr - 8#64 - x.lo).toNat = x.fr.toNat - 8 - x.lo.toNat := by
    simp only [Ctx.lo, Ctx.rsp0] at *; bv_omega
  have e2 : (x.fr - 8#64 - BitVec.ofNat 64 x.S').toNat = x.fr.toNat - 8 - x.S' := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Ctx.rsp0] at *
    omega
  simp only [scratch, InRange, hr] at h ⊢
  rw [e, BitVec.toNat_sub]
  rw [BitVec.toNat_sub, e2] at h
  have := a.isLt
  simp only [Ctx.rsp0] at *
  omega

/-- **What the `lanes` closure does, from the trampoline's call**: memory changed in its footprint `Rc`, the claim's
blocks or the
callee's stack; the mapped memory and the callee-saved registers kept. -/
theorem Ok.callEff (hx : Ok x) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out H A P g st (rtRel x.Oth)) (hborn : A.born = []) {st1 st2 : MachineState}
    (hr : rspOf st1.data = x.fr - 8#64) {Rc : BitVec 64 → Prop} (hframe : SameOutside st1.data.dmem st2.data.dmem Rc)
    {K : BitVec 64 → Prop} (hsv : SavedOff K st1.data st2.data) (hK : ∀ a, ¬ K a)
    (hRc : ∀ a, Rc a → x.Mine a ∨ scratch st1.data x.S' a) {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (A.envAt k g st.data) x.Out x.m0 B g' p [] Rc st1.data st2.data (rtRel x.Oth) := by
  have rc : ∀ a, Rc a → x.Out a := fun a h ↦ (hRc a h).elim (fun h ↦ .inr (.inr h)) fun h ↦ .inl (hx.calleeStack hr h)
  exact ⟨hframe.mono fun a h ↦ .inr (.inl h), fun a h ↦ .inl (rc a h),
    fun r b n hb i hi hrc ↦ hA.outer r b n hb (by rw [hborn]; exact List.not_mem_nil) i hi (rc _ hrc),
    hsv.2.map_rt fun a h ↦ (hK a h).elim, hsv.1⟩

/-- **What a call of the allocator did**, the other claims' steps until its return included, as `At2.call_result` asks
for it. -/
theorem Ok.backEff (hx : Ok x) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out H A P g st (rtRel x.Oth)) (hborn : A.born = []) {st1 st2 : MachineState}
    (hr : rspOf st1.data = x.fr - 8#64) {bs : List (BitVec 64 × Nat)}
    (hq : CallBack x.S x.S' x.R x.W x.m0 bs (fun _ ↦ False) st1 st2) {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (A.envAt k g st.data) x.Out x.m0 B g' p [] (fun q ↦ scratch st1.data x.S' q ∨
        ¬ AllocRd x.S x.R x.W x.m0 bs q)
      st1.data st2.data (rtRel x.Oth) := by
  have out : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      ¬ x.Out (b + BitVec.ofNat 64 i) := fun r b n hb ↦ hA.outer r b n hb (by rw [hborn]; exact List.not_mem_nil)
  have e : x.Out = AllocOut x.S x.R x.W x.m0 fun q ↦ InRange x.lo (x.fr - 8#64 - x.lo).toNat q ∨ x.Mine q := by
    funext q
    exact propext ⟨fun h ↦ h.elim (fun h ↦ .inl (.inl h)) fun h ↦ h.elim .inr fun h ↦ .inl (.inr h),
      fun h ↦ h.elim (fun h ↦ h.elim .inl fun h ↦ .inr (.inr h)) fun h ↦ .inr (.inl h)⟩
  rw [e]
  exact hq.callEff (fun q h ↦ .inl (hx.calleeStack hr h)) (fun _ h ↦ h.elim) fun r b n hb i hi ↦
    ⟨(Classical.not_not.1 fun ho ↦ out r b n hb i hi (.inr (.inl ho))).nil, fun hs ↦ out r b n hb i hi (.inl
        (hx.calleeStack hr hs))⟩

/-- A byte of the callee's stack, or its return address, is on the claim's stack. -/
theorem Ok.calleeRet (hx : Ok x) {m1 : MachineData} (hr : rspOf m1 = x.fr - 8#64) {a : BitVec 64}
    (h : scratchRet m1 x.S' a) : scratchRet x.m0 x.S a := by
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have e2 : (x.fr - 8#64 - BitVec.ofNat 64 x.S').toNat = x.fr.toNat - 8 - x.S' := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Ctx.rsp0] at *
    omega
  simp only [scratchRet, InRange, hr] at h
  rw [BitVec.toNat_sub, e2] at h
  have := a.isLt
  refine hx.stackOf ?_ ?_ <;> simp only [Ctx.rsp0] at * <;> omega

/-- The callee's stack at a call: data memory that does not wrap. -/
theorem Ok.calleeOk (hx : Ok x) {m1 : MachineData} (hr : rspOf m1 = x.fr - 8#64)
    (hk : KeptOff x.Oth x.m0.dmem m1.dmem) :
    StackOk m1 x.S' := by
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  have hR : (rspOf m1).toNat = x.fr.toNat - 8 := by rw [hr, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨by omega, by simp only [Ctx.rsp0] at *; omega, fun i hi ↦ ?_⟩
  have hs := hx.calleeRet hr (inRange_ofNat hi (by have := hst.2.1; simp only [Ctx.rsp0] at *; omega))
  exact hk _ (hx.stackOff hs).1 (hx.stackMapped hs)

/-- **The claim at a call into the allocator**, RSP the frame less `8`. -/
theorem Ok.heapCall (hx : Ok x) {st : MachineState} (hr : rspOf st.data = x.fr - 8#64)
    (hk : KeptOff x.Oth x.m0.dmem st.data.dmem) (hdf : st.data.df = false) : HeapCall x.rt x.S x.S' x.m0 st := by
  obtain ⟨h1, -, -, h4⟩ := hx.fr_toNat
  have := x.fr.isLt
  refine ⟨by have := hx.budget; omega, hx.calleeOk hr hk, fun q hq ↦ hx.calleeRet hr hq,
    .of (by rw [hr, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega) hdf⟩

/-- **The finished blocks stay through a call of the allocator.** -/
theorem ColDone.back (hx : Ok x) {t : Nat} (ht : t ≤ x.stop) {bs : List (BitVec 64 × Nat)} {st1 st2 : MachineState}
    (h : ColDone x x.start t st1.data.dmem) (hr : rspOf st1.data = x.fr - 8#64)
    (hq : CallBack x.S x.S' x.R x.W x.m0 bs (fun _ ↦ False) st1 st2) : ColDone x x.start t st2.data.dmem :=
  fun t' h1 h2 s hs i hi ↦ (h t' h1 h2 s hs i hi).of_agree fun j hj ↦ by
    have hm : x.Mine _ := ⟨t', h1, by omega, colWord_block hs hi hj⟩
    refine hq.mem _ (.inr (.inl (hx.mineW _ hm))) (fun hs ↦ (hx.mineOff hm).1 (hx.calleeRet hr ?_)) id
    simp only [scratch, scratchRet, InRange] at hs ⊢; omega

end

end

end ProverAsm.Witness.X64.Tramp.Run
