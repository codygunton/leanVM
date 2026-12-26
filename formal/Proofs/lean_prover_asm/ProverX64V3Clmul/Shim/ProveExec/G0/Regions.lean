module

public import ProverX64V3Clmul.Shim.ProveExec.G0.Cuts
public import ProverX64V3Clmul.Shim.ProveExec.Frame
public import ProverAsm.Runtime.Ranges

/-!
# `cpu::prove_execution`'s entry: the regions of G0's cuts (B2.7)

G0's cuts (`G0/Cuts.lean`) have five regions: the frame (`2952` bytes from `base m0 - 8`… region `0`, from the
callees' return slot), the result (RDI, 296 bytes), the run (RDX, 296), `keccak_blocks`' `Vec` (RCX, 24) and
`free`'s GOT slot (`frameRs`). `Hyp` is what the entry gives of them: the runtime's precondition, the callees'
stack budget, the three objects the caller's (`CallerObjs`), apart from the GOT, from each other and from the
blocks `fr` the function frees, and `fr` live and off the stack. From it: every region is the function's
(`Ent`) and they are pairwise apart (`Hyp.frame_facts`), the entry is at `entry` (`Hyp.entry_at`), and a cut
`mk` has regions `frameRs` (`mk_regions`).
-/

namespace ProverX64V3Clmul.Shim.ProveExec.G0

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions RegionsApart)
open ProverX64V3Clmul.Shim (CallerObjs)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub wfro_of)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The caller's objects G0's cuts hold as regions: the result, the run, `keccak_blocks`' `Vec`. -/
def objs (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(reg m0 .rdi, 296), (reg m0 .rdx, 296), (reg m0 .rcx, 24)]

/-- The regions of G0's cuts: the frame, the objects, `free`'s GOT slot. -/
def frameRs [Kraken.Labels] (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(base m0, frameSize + 8), (reg m0 .rdi, 296), (reg m0 .rdx, 296), (reg m0 .rcx, 24), (gotAddr "free", 8)]

/-- **What G0 takes at the entry `m0`**: the runtime's precondition with `S` bytes of stack, `Sc` of them the
callees', the objects the caller's, apart from the GOT, from each other and from the blocks `fr`; `fr` live and off
the stack. -/
structure Hyp [Kraken.Labels] (rt : Runtime) (S Sc : Nat) (σ0 : RtState) (m0 : MachineData)
    (fr : List (BitVec 64 × Nat)) : Prop where
  rt : RtPre rt S σ0 m0
  hS : Sc + frameSize ≤ S
  callerObjs : CallerObjs σ0 m0 S (objs m0)
  got : ∀ q ∈ objs m0, GotApart q.1 q.2
  pair : (objs m0).Pairwise fun q q' ↦ Apart q.1 q.2 q'.1 q'.2
  frObjs : RegionsApart fr (objs m0)
  frStack : ∀ a, scratchRet m0 S a → ¬InRegions fr a
  frLive : ∀ b ∈ fr, b ∈ σ0.live

theorem free_mem : "free" ∈ runtimeSyms := by decide

section
variable [Kraken.Labels] {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {m0 : MachineData}
  {fr : List (BitVec 64 × Nat)}

theorem Hyp.hS0 (h : Hyp rt S Sc σ0 m0 fr) : frameSize ≤ S := by
  have := h.hS
  omega

/-- An object's bytes are the function's. -/
theorem Hyp.obj_ent (h : Hyp rt S Sc σ0 m0 fr) {q : BitVec 64 × Nat} (hq : q ∈ objs m0) :
    NoWrap q.1 q.2 ∧ ∀ i < q.2, Ent σ0 S m0 fr (q.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hm, hnw, ho⟩ := h.callerObjs q hq
  exact ⟨hnw, fun i hi ↦ ent_of_obj h.hS0 hm (fun j hj ↦ (ho j hj).1) (fun j hj ↦ (ho j hj).2)
    (fun j hj hf ↦ h.frObjs _ hf ⟨q, hq, inRange_add hj⟩) hi⟩

/-- `free`'s GOT slot is the function's. -/
theorem Hyp.got_ent (h : Hyp rt S Sc σ0 m0 fr) :
    NoWrap (gotAddr "free") 8 ∧ ∀ i < 8, Ent σ0 S m0 fr (gotAddr "free" + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, ⟨hgs, hglive, -⟩, hgoff⟩ := id h.rt
  refine ⟨(hgs _ free_mem).2.1, fun i hi ↦ ent_of_obj h.hS0 (hgs _ free_mem).1.1 (hgs _ free_mem).2.2
    (fun j hj ↦ hgoff _ free_mem j hj) (fun j hj ⟨b, hb, hin⟩ ↦ hglive b (h.frLive b hb) _ free_mem j hj hin) hi⟩

/-- **The regions of G0's cuts**: not wrapping, the function's, pairwise apart. -/
theorem Hyp.frame_facts (h : Hyp rt S Sc σ0 m0 fr) :
    (∀ q ∈ frameRs m0, NoWrap q.1 q.2 ∧ ∀ i < q.2, Ent σ0 S m0 fr (q.1 + BitVec.ofNat 64 i)) ∧
      (frameRs m0).Pairwise fun q q' ↦ Apart q.1 q.2 q'.1 q'.2 := by
  obtain ⟨⟨hS0, hS1, -⟩, -, -, -, ⟨hgs, -, -⟩, hgoff⟩ := id h.rt
  have hS := h.hS0
  have hb := base_toNat (m0 := m0) (by omega)
  have m0' : (reg m0 .rdi, 296) ∈ objs m0 := List.mem_cons_self ..
  have m1' : (reg m0 .rdx, 296) ∈ objs m0 := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have m2' : (reg m0 .rcx, 24) ∈ objs m0 :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have o0 := h.obj_ent m0'
  have o1 := h.obj_ent m1'
  have o2 := h.obj_ent m2'
  have off : ∀ q ∈ objs m0, ∀ i < q.2, ¬scratchRet m0 S (q.1 + BitVec.ofNat 64 i) :=
    fun q hq i hi ↦ ((h.callerObjs q hq).2.2 i hi).2
  have hp := h.pair
  simp only [objs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hp
  have hpos : ∀ q ∈ objs m0, 0 < q.2 := by
    simp only [objs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    decide
  have gap : ∀ q ∈ objs m0, Apart q.1 q.2 (gotAddr "free") 8 := fun q hq ↦
    apart_got (hpos q hq) (h.obj_ent hq).1 (h.got q hq) free_mem (hgs _ free_mem).2.1
  refine ⟨?_, ?_⟩
  · simp only [frameRs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨by unfold NoWrap; omega, fun i hi ↦ ent_frame h.rt hS h.frStack hi⟩, o0, o1, o2, h.got_ent⟩
  · simp only [frameRs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    exact ⟨⟨apart_frame h.rt hS (by decide) (off _ m0'),
        apart_frame h.rt hS (by decide) (off _ m1'),
        apart_frame h.rt hS (by decide) (off _ m2'),
        apart_frame h.rt hS (by decide) fun j hj ↦ hgoff _ free_mem j hj⟩,
      ⟨hp.1.1, hp.1.2, gap _ m0'⟩, ⟨hp.2.1, gap _ m1'⟩, gap _ m2'⟩

/-- The regions of an environment that are `frameRs` are the function's bytes. -/
theorem Hyp.regions_ent (h : Hyp rt S Sc σ0 m0 fr) {rs : List (BitVec 64 × Nat)} (he : rs = frameRs m0)
    {r : Nat} {b : BitVec 64} {n : Nat} (hr : rs[r]? = some (b, n)) :
    NoWrap b n ∧ ∀ i < n, Ent σ0 S m0 fr (b + BitVec.ofNat 64 i) := by
  rw [he] at hr
  exact h.frame_facts.1 _ (List.mem_of_getElem? hr)

end

/-! ## The entry cut -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {m0 : MachineData}
  {fr : List (BitVec 64 × Nat)}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 :=
  entryG m0 frameSize (gotLabs ["free"])

theorem entry_regions (m0 : MachineData) : entry.regions (g0 m0) = frameRs m0 := by
  show [(g0 m0 17, frameSize + 8), (g0 m0 5, 296), (g0 m0 3, 296), (g0 m0 2, 24), (g0 m0 18, 8)] = _
  have h18 : g0 m0 18 = gotAddr "free" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]; rfl
  rw [h18, g0, entryG_low (by decide), entryG_low (by decide), entryG_low (by decide),
    entryG_low (by decide)]
  show [(fixedG m0 frameSize 17, frameSize + 8), (fixedG m0 frameSize Reg64.rdi.idx, 296),
    (fixedG m0 frameSize Reg64.rdx.idx, 296), (fixedG m0 frameSize Reg64.rcx.idx, 24), _] = _
  rw [fixedG_reg, fixedG_reg, fixedG_reg]
  rfl

/-- **The regions of a cut past the entry** are `frameRs`, then `extra`'s. -/
theorem mk_regions {i ret : Nat} {regs : List (Reg64 × Sym)} {dirty : List (Nat × Nat × Nat)}
    {extra : List (Nat × Nat)} {aliases : List (Sym × Nat × Int)} {born : List Nat} {O : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize O H (mk i regs dirty ret extra aliases born) P g st) :
    (mk i regs dirty ret extra aliases born).regions g = frameRs m0 ++ extra.map fun q ↦ (g q.1, q.2) := by
  have h18 := hA.m.labels (gotLabel "free") 4 rfl
  have hb4 : ((mk i regs dirty ret extra aliases born).envAt k g st.data).base 4 = g 18 :=
    Env.base_eq (env := (mk i regs dirty ret extra aliases born).envAt k g st.data) (b := g 18) (n := 8) rfl
  rw [hb4] at h18
  have h17 : g 17 = base m0 := by unfold base; rw [← hA.fixed.base]; bv_omega
  show (g 17, frameSize + 8) :: (g 5, 296) :: (g 3, 296) :: (g 2, 24) :: (g 18, 8) ::
    extra.map (fun q ↦ (g q.1, q.2)) = _
  rw [h17, h18, show g 5 = reg m0 .rdi from hA.fixed.regs .rdi, show g 3 = reg m0 .rdx from hA.fixed.regs .rdx,
    show g 2 = reg m0 .rcx from hA.fixed.regs .rcx]
  rfl

theorem entry_wf (h : Hyp rt S Sc σ0 m0 fr) : (entry.envAt k (g0 m0) m0).WFRo := by
  have he : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  obtain ⟨h1, h2⟩ := h.frame_facts
  exact wfro_of (by rw [he]; exact fun q hq ↦ (h1 q hq).1)
    (by rw [he]; exact fun q hq i hi ↦ ((h1 q hq).2 i hi).1) (by rw [he]; exact h2)

/-- **The entry**, with the facts `P`. -/
theorem entry_at (h : Hyp rt S Sc σ0 m0 fr) {P : (Nat → BitVec 64) → MachineData → Prop} (hP : P (g0 m0) m0) :
    At2 k m0 frameSize (Out σ0 S m0 fr) NoH entry P (g0 m0) ⟨m0, Host.addrOf k⟩ :=
  At2.entry2 (rest := [(5, 296), (3, 296), (2, 24)]) (labs := gotLabs ["free"])
    (lw := gotWords 3 ["free"]) (ret := 28) (ro := gotRo 3 1) (entry_wf h)
    (entryGot_words (rest := [(5, 296), (3, 296), (2, 24)]) (syms := ["free"]) (ret := 28) (k := k)
      (fun l hl i hi ↦ (h.rt.gotAt (by decide : ["free"].Sublist runtimeSyms)
        (areas := []) (fun _ h ↦ by cases h)).1.byte
        (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hl ⊢; exact hl) hi))
    (fun _ _ _ hr i hi ↦ (h.regions_ent (entry_regions m0) hr).2 i hi |>.2) hP

end

end

end ProverX64V3Clmul.Shim.ProveExec.G0
