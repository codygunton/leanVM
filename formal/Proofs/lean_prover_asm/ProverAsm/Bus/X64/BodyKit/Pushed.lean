module

public import ProverAsm.Bus.X64.BodyKit.Step
public import ProverAsm.Bus.X64.BodyKit.Walk
public import ProverAsm.Bus.X64.BodyKit.InTask
import ProverAsm.Heavy

/-!
# A call of the body with two arguments on the stack

The kit's frame has a callee's return address below the body's RSP and no more. A call that pushes two words goes 16 bytes deeper.

- `wide`: the local area with 64 bytes more below it, for the walk that pushes. `Home.wide`, `depth_wide`: the entry in it. `kept_wide`: what the cut keeps, of the state with RSP at that area's start; so `tmpl_leaf` applies.
- `pushed_step`: the call itself, RSP `24` below the body's, and `16` at the return. The callee gives the runtime nothing, leaves the live blocks as they are, and writes the ranges `L` of the frame.
-/

namespace ProverAsm.Bus.X64.BodyKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut

@[expose] public section

/-- The local area and 64 bytes more below it. -/
@[reducible] def wide (A : LocalArea) : LocalArea := ⟨A.bytes + 64, by have := A.mult; omega⟩

/-- RSP lowered by 64. -/
def lowered [A : LocalArea] (m0 m : MachineData) : MachineData := { m with regs := m.regs.set64 .rsp (rspOf m0 - BitVec.ofNat 64 (depth m0 + 64)) }

end

public section

theorem depth_wide [A : LocalArea] (m0 : MachineData) : @depth (wide A) m0 = depth m0 + 64 := by
  show A.bytes + 64 + 48 + ((rspOf m0).toNat - 48) % 64 = A.bytes + 48 + ((rspOf m0).toNat - 48) % 64 + 64
  omega

section
variable [A : LocalArea] [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 m : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)}

theorem Home.wide (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hS : LocalArea.bytes + 176 ≤ S) : @Home (wide A) _ rt S σ T pool wp tb cell sc blocks rw W m0 :=
  @Home.mk (BodyKit.wide A) _ rt S σ T pool wp tb cell sc blocks rw W m0 H.rt (by show A.bytes + 64 + 112 ≤ S; have : A.bytes + 176 ≤ S := hS; omega) H.align H.ready H.live H.written H.rwMap H.regs H.apart H.scr H.scrStack H.shared H.got H.wraps
    H.threadRo H.start H.task0 H.taskMap H.taskOwn H.taskOff H.taskPool

/-- **What the cut keeps, in the wider area.** -/
theorem kept_wide (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hS : 48 ≤ S) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines' own m) :
    KeptAt rt S σ T pool wp tb cell sc (@depth (wide A) m0) blocks W m0 σ' lines' own (lowered m0 m) :=
  h.congr H hS (by rw [depth_wide]; show (m.regs.set64 .rsp _).get64 .rsp = _; exact get64_set64_self _ _ _) rfl fun _ ↦ rfl

end

section
variable [A : LocalArea] [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k : Nat} {C : Cut2} {g : Nat → BitVec 64} {s0 st : MachineState} {R : MachineState → Prop}

/-- **The body's RSP**, `72` bytes above the start of the wider area's region. -/
theorem wide_base (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (o : Nat) : (@frameReg (wide A) m0).1 + BitVec.ofNat 64 (o + 72) = gf m0 o := by
  have e : (@frameReg (wide A) m0).1 = rspOf m0 - BitVec.ofNat 64 (depth m0 + 72) := by
    show rspOf m0 - BitVec.ofNat 64 (@depth (wide A) m0 + 8) = _
    rw [depth_wide]
  rw [e, show gf m0 o = gf m0 0 + BitVec.ofNat 64 o by rw [← gf_add, Nat.zero_add], H.gf0, Nat.add_comm o 72, BitVec.ofNat_add 72 o, BitVec.ofNat_add (depth m0) 72, ← BitVec.sub_sub, ← BitVec.add_assoc]
  congr 1
  exact BitVec.sub_add_cancel _ _

/-- **A walk that pushes two words and calls**, from a template whose one region is the wider area. -/
theorem pushed_walk (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hS : LocalArea.bytes + 176 ≤ S) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines' own st.data)
    {code : List Directive} (hpl : Placed code k) {jt : List (Nat × Nat)} {cuts : List Nat} {lf : Leaf} (hw : run code jt cuts C.i C.S = some [lf]) (hrs : C.regions g = @frameReg (wide A) m0 :: [])
    (hpc : st.pc = Host.addrOf (k + C.i)) (hregs : ∀ p ∈ C.regs, reg st.data p.1 = p.2.eval (C.envAt k g st.data))
    (hwords : ∀ w ∈ C.words, ByteWord st.data.dmem ((C.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (C.envAt k g st.data))) (h0 : C.labels = [] ∧ C.aliases = [] ∧ C.vregs = [] ∧ C.bounds = [])
    (hret : lf.stop.RetOk (C.envAt k g st.data) k) (hs : Reaches s0 st) (hsp : lf.S.reg .rsp = some (.ptr 0 48)) (hwr : writesWithin lf.S [(0, 48, 72)] = true)
    (cont : ∀ st1, lf.Holds (C.envAt k g st.data) k st1 → Reaches s0 st1 → KeptAt rt S σ T pool wp tb cell sc (depth m0 + 24) blocks W m0 σ' lines' own st1.data → FrSame m0 [] st.data.dmem st1.data.dmem →
      (∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q) → Eventually (step1 Host.exe) R st1) : Eventually (step1 Host.exe) R st := by
  have Hw := H.wide hS
  have kw := kept_wide H (by omega) h
  have h1 := H.rsp
  have h3 := H.depth
  obtain ⟨e1, e2, e3, e4⟩ := h0
  have nil : ∀ {α : Type} {l : List α} {Q : α → Prop}, l = [] → ∀ x ∈ l, Q x := fun e x hx ↦ by rw [e] at hx; cases hx
  have dw := depth_wide (A := A) m0
  have hsub := H.sub (n := depth m0 + 24) (by omega)
  let _ : LocalArea := BodyKit.wide A
  refine tmpl_walk Hw h hpl hw hrs (fun _ h ↦ by cases h) trivial hpc hregs hwords (nil e1) (nil e2) (nil e3) (nil e4) ⟨hret, trivial⟩ hs ⟨fun st1 hl r1 ↦ ?_, trivial⟩
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 (@depth A m0 + 24) := by
    have e : rspOf st1.data = (frameReg m0).1 + BitVec.ofNat 64 48 := hl.1.regs .rsp _ hsp |>.trans (by
      show (((C.regions g)[0]?).map (·.1)).getD 0 + _ = _
      rw [hrs]
      rfl)
    have h5 := Hw.base_nat
    rw [e]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by show (frameBase m0).toNat + 48 < _; rw [h5]; omega), show (frameReg m0).1 = frameBase m0 from rfl, h5, hsub]
    omega
  obtain ⟨a1, a2, a3⟩ := leaf_keep Hw kw (env := C.envAt k g st.data) rfl rfl (tmpl_wf Hw h hrs (fun _ h ↦ by cases h) trivial) (by rw [show (C.envAt k g st.data).regions = C.regions g from rfl, hrs]; rfl) hl.1 hrsp hwr fun p hp ↦ .inl (by
    rw [List.mem_singleton.mp hp]
    exact ⟨rfl, by show 72 ≤ A.bytes + 64 + 8; omega⟩)
  refine cont st1 hl r1 a1 (fun i hi _ ↦ ?_) fun q hq ↦ a3 q hq fun p hp hne ↦ absurd (by rw [List.mem_singleton.mp hp]) hne
  have e : gf m0 (i + 64) = @gf A m0 i := by
    have x1 : gf m0 (i + 64) = (frameReg m0).1 + BitVec.ofNat 64 (i + 64 + 8) := (Hw.slot (i + 64)).symm
    rw [x1]
    exact wide_base (A := A) H i
  have := a2 (i + 64) (by show i + 64 < A.bytes + 64; exact Nat.add_lt_add_right hi 64) fun r hr ↦ .inr (by
    have e : r = (40, 64) := List.mem_singleton.mp hr
    rw [e]
    simp only
    omega)
  rw [e] at this
  exact this

end

section
variable [LocalArea] [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {st : MachineState} {R : MachineState → Prop} {l : Label} {Q : MachineData → Prop} {E : MachineState → Prop} {L : List (Nat × Nat)}

/-- **A call with two words pushed.** -/
theorem pushed_step (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hSr : Sr + LocalArea.bytes + 128 ≤ S)
    (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 24) blocks W m0 σ' lines' own st.data)
    (hrun : RtPre rt Sr σ' st.data → CallRule st.data → Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf st.data ∧ rspOf st'.data = rspOf st.data + 8#64 ∧ Q st'.data) ∨ E st') st)
    (stop : ∀ st', Reaches st st' → E st' → Eventually (step1 Host.exe) R st')
    (cont : ∀ st', Reaches st st' → st'.pc = retOf st.data → Q st'.data → ∃ (σ'' : RtState) (G : BitVec 64 → Prop), RtPost rt Sr σ' σ'' G st.data st'.data ∧ HoleKept st.data st'.data ∧ st'.data.df = false ∧ NoGift σ' σ'' st.data ∧
      σ''.live = σ'.live ∧ (∀ q, G q → ∃ o < LocalArea.bytes, q = gf m0 o ∧ ∃ r ∈ L, r.1 ≤ o ∧ o < r.2) ∧
      (KeptAt rt S σ T pool wp tb cell sc (depth m0 + 16) blocks W m0 σ'' lines' own st'.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → FrSame m0 L st.data.dmem st'.data.dmem →
        OwnSame own st.data.dmem st'.data.dmem → (∀ q, InRegions rw q → st'.data.dmem.get? q = st.data.dmem.get? q) → Eventually (step1 Host.exe) R st')) : Eventually (step1 Host.exe) R st := by
  have h1 := H.rsp
  have h2 := H.room
  have h3 := H.depth
  refine (eventually_reaches (hrun (h.rtPre H (by omega) (by omega)) (h.rule H (by omega) (by omega)))).bind fun st' ⟨hst, hre⟩ ↦ ?_
  rcases hst with ⟨hpc', hsp, hq⟩ | hst
  swap
  · exact stop st' hre hst
  obtain ⟨σ'', G, hp, hh, hdf, hg, hlive, hG, cont⟩ := cont st' hre hpc' hq
  have hsp' : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 (depth m0 + 16) := by
    rw [hsp, h.rsp, show depth m0 + 24 = depth m0 + 16 + 8 from rfl, BitVec.ofNat_add (depth m0 + 16) 8, ← BitVec.sub_sub]
    exact BitVec.sub_add_cancel _ _
  have frS : ∀ q, G q → scratchRet m0 S q := fun q hq ↦ by obtain ⟨o, ho, e, -⟩ := hG q hq; exact e ▸ H.slot_stk (by omega)
  have offG : ∀ q, G q → ¬ σ''.own q := fun q hq ho ↦ by
    have hm := h.mine_map H (q := q) (by
      obtain ⟨o, ho, e, -⟩ := hG q hq
      have h4 := H.gf_nat (o := o) (by omega)
      exact e ▸ .inl ⟨H.stk.mpr (by omega), fun hx ↦ by have := (H.pushes (by omega)).mp hx; omega⟩)
    exact (hg q ho).elim (fun hx ↦ h.stk_rt H (frS q hq) (.inl hx)) fun hx ↦ not_none_of_some hm hx
  have hk := h.rtCall H (by omega) (by omega) hp hsp' hdf hh (old := []) (new := []) (own' := own) (fun b ↦ by rw [hlive]; simp) (fun _ hb ↦ by cases hb) (fun q hq ↦ by
      obtain ⟨o, ho, e, -⟩ := hG q hq
      have h4 := H.gf_nat (o := o) (by omega)
      exact e ▸ .inl ⟨H.stk.mpr (by omega), fun hx ↦ by have := (H.pushes (by omega)).mp hx; omega⟩) (fun q hq ho ↦ absurd ho (offG q hq)) (fun _ hx ↦ hx.elim) (fun _ hb ↦ by cases hb) (fun b hb ↦ .inl ⟨hb, List.not_mem_nil⟩) (own_nodup h)
  refine cont hk hp.1.1 (fun o ho hr ↦ h.stk_keep_rt H (by omega) hp ?_ ?_ fun hx ↦ ?_) (ownSame_rt H h (by omega) (by omega) hp (fun _ hb ↦ hb) fun b hb q hq hx ↦ h.own_stk H hb hq (frS q hx)) fun q hq ↦ hp.2.2.2.1 q fun hx ↦ ?_
  · rw [H.gf_nat (by omega)]; omega
  · rw [H.gf_nat (by omega)]; omega
  · obtain ⟨o', ho', e, r, hr', a1, a2⟩ := hG _ hx
    have e1 := H.gf_nat (o := o) (by omega)
    have e2 := H.gf_nat (o := o') (by omega)
    rw [e] at e1
    have := hr r hr'
    omega
  · have offRt : ¬ RtMem σ' T lines' st.data.dmem q := fun hx ↦ (h.back hx).elim (H.rw_rt hq).2 (H.rw_blocks hq)
    rcases hx with hx | hx | hx | hx
    · exact offRt (.inl hx)
    · exact H.stk_blocks (H.stkR.mpr (by have := (h.callee_stk H (by omega)).mp hx; omega)) (inl_reg hq)
    · exact H.stk_blocks (frS q hx) (inl_reg hq)
    · exact offRt (.inr (.inl hx))

end

end

#guard_axioms kept_wide
#guard_axioms pushed_walk
#guard_axioms pushed_step

end ProverAsm.Bus.X64.BodyKit
