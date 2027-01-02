module

public import ProverX64V3Clmul.Whir.FnWalk.Edges
public import ProverX64V3Clmul.Whir.FnWalk.Call
public import ProverAsm.Runtime.AllocWalk
public import ProverAsm.Runtime.X64.AllocWalk
public import ProverAsm.Runtime.ClaimAlloc
public import ProverAsm.Runtime.X64.ClaimEnds

/-!
# `FnWalk`: a claim that calls the allocator

The calls of the allocator cut a claim's walk into segments. Each segment is a call of its own (`Fx`), entered at the memory that it starts with.

- `Cl`: what a claim finds at its entry: `Fix`, the bytes that it only reads, `W`, its own bytes of the job, its stack, and its constants `G`. `Cl.fx`: a segment that
  holds the blocks `bs` and starts with memory `d`. `Sg`: what a segment starts with; `Cl.ctx`: what its steps share. `AS`: a segment at a cut.
- `Cl.malloc`, `Cl.free`: the rest of the claim from a walk's state at a call of `malloc` or of `free`. `Same`: the bytes of the job and of the held blocks stay.
- `Cl.null`: a refused allocation. `Cl.runs`: a walk inside a segment, then the rest of the claim.
-/

namespace ProverX64V3Clmul.Whir.FnWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off toNat_sub apart_of)

@[expose] public section

/-- **A claim at its entry**, in its machine `m` with `S` bytes of stack; `R` is what the contract lets it read. -/
structure Cl [Host] (L : Lay) (G : Nat → BitVec 64) (Fix W R : BitVec 64 → Prop) (m : MachineData) (S : Nat) : Prop where
  stk : StackOk m S
  room : L.F ≤ S
  h16 : (rspOf m).toNat % 16 = 8
  f16 : L.F % 16 = 0
  df : m.df = false
  off : ∀ q, scratchRet m S q → ¬ Fix q ∧ ¬ W q
  apart : ∀ q, Fix q → ¬ W q
  fixMap : ∀ q, Fix q → (m.dmem.get? q).isSome
  con : ∀ p ∈ L.ro, 18 ≤ p.1 ∧ p.1 < L.N ∧ Reg Fix (G p.1) p.2
  rd : ∀ q, Fix q → R q ∨ HeapGot q

/-- A segment from memory `d`, holding the blocks `bs`. -/
abbrev fxOf (Fix W : BitVec 64 → Prop) (m : MachineData) (S : Nat) (bs : List (BitVec 64 × Nat)) (d : DataMem) : Fx :=
  ⟨{ m with dmem := d }, S, Fix, fun q ↦ W q ∨ InWords bs q⟩

/-- **What a segment starts with**: the claim's own bytes are data memory, what it reads is as at its entry, and its blocks are apart from all that. -/
structure Sg (Fix W : BitVec 64 → Prop) (m : MachineData) (S : Nat) (bs : List (BitVec 64 × Nat)) (d : DataMem) : Prop where
  fix : ∀ q, Fix q → d.get? q = m.dmem.get? q
  stk : ∀ q, scratchRet m S q → (d.get? q).isSome
  out : ∀ q, W q → (d.get? q).isSome
  blk : ∀ b ∈ bs, NoWrap b.1 b.2 ∧ (∀ q, InRange b.1 b.2 q → (d.get? q).isSome ∧ ¬ Fix q ∧ ¬ W q ∧ ¬ scratchRet m S q)
  pos : ∀ b ∈ bs, 0 < b.2
  apart : bs.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2
  ret : word d (rspOf m) = word m.dmem (rspOf m)

/-- **A step of a segment** that holds the blocks `bs`. -/
abbrev TrS [Host] (rt : Runtime) (R W : BitVec 64 → Prop) (m : MachineData) (S : Nat) (bs : List (BitVec 64 × Nat)) : MachineState → (MachineState → Prop) → Prop :=
  RunStepIn Host.exe rt.loose (AllocRd S R W m bs) (AllocWr S W m bs)

/-- The bytes of the job and of the held blocks are as in the memory `d0`. -/
def Same (W : BitVec 64 → Prop) (bs : List (BitVec 64 × Nat)) (d0 d : DataMem) : Prop := ∀ q, W q ∨ InWords bs q → d.get? q = d0.get? q

end

public section

/-- A byte of a range. -/
theorem byteOfRange {b q : BitVec 64} {n : Nat} (hN : NoWrap b n) (h : InRange b n q) : ∃ i < n, q = b + BitVec.ofNat 64 i := by
  have := (inRange_iff hN).1 h
  exact addr_of_range this.1 this.2

variable {L : Lay} {G : Nat → BitVec 64} {Fix W R : BitVec 64 → Prop} {m : MachineData} {S : Nat} {bs : List (BitVec 64 × Nat)} {d : DataMem}

/-- A claim starts a segment without blocks. -/
theorem Cl.sg0 [Host] (c : Cl L G Fix W R m S) (hW : ∀ q, W q → (m.dmem.get? q).isSome) : Sg Fix W m S [] m.dmem where
  fix := fun _ _ ↦ rfl
  stk := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := byteOfRange (by have := c.stk.1; have := c.stk.2.1; unfold NoWrap; rw [toNat_sub c.stk.1]; omega) hq
    exact c.stk.2.2 i hi
  out := hW
  blk := by simp
  pos := by simp
  apart := .nil
  ret := rfl

/-- **A segment is a call's entry.** -/
theorem Cl.ok [Host] (c : Cl L G Fix W R m S) (hs : Sg Fix W m S bs d) : Ok L.F (fxOf Fix W m S bs d) where
  stk := ⟨c.stk.1, c.stk.2.1, fun i hi ↦ hs.stk _ (by
    have h1 := c.stk.1
    have h2 := c.stk.2.1
    have hN : NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 8) := by unfold NoWrap; rw [toNat_sub h1]; omega
    have hi : i < S + 8 := hi
    show InRange (rspOf m - BitVec.ofNat 64 S) (S + 8) (rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 i)
    rw [inRange_iff hN, toNat_off hN hi]; omega)⟩
  room := c.room
  df := c.df
  off := fun q hq ↦ ⟨(c.off q hq).1, fun ho ↦ ho.elim (c.off q hq).2 fun ⟨b, hb, hi⟩ ↦ ((hs.blk b hb).2 q hi).2.2.2 hq⟩
  apart := fun q hq ho ↦ ho.elim (c.apart q hq) fun ⟨b, hb, hi⟩ ↦ ((hs.blk b hb).2 q hi).2.1 hq
  fixMap := fun q hq ↦ by show (d.get? q).isSome; rw [hs.fix q hq]; exact c.fixMap q hq
  ownMap := fun q hq ↦ hq.elim (hs.out q) fun ⟨b, hb, hi⟩ ↦ ((hs.blk b hb).2 q hi).1

/-- **What an edge leaves as it was** that writes to the block `b` at most: the bytes of the job and of the other blocks. -/
theorem Sg.keep [Host] (c : Cl L G Fix W R m S) (hs : Sg Fix W m S bs d) {b : BitVec 64 × Nat} (hb : b ∈ bs) {X : BitVec 64 → Prop} (hX : ∀ q, X q → InRange b.1 b.2 q)
    {d0 d' : DataMem} (h : ∀ q, ¬ scratch m S q → ¬ X q → d'.get? q = d0.get? q) :
    (∀ q, W q → d'.get? q = d0.get? q) ∧ ∀ b' ∈ bs, b' ≠ b → ∀ q, InRange b'.1 b'.2 q → d'.get? q = d0.get? q := by
  refine ⟨fun q hq ↦ h q (fun hsc ↦ (c.off q (LibcWitness.scratch_scratchRet hsc)).2 hq) fun hx ↦ ((hs.blk b hb).2 q (hX q hx)).2.2.1 hq, fun b' hb' hne q hq ↦
    h q (fun hsc ↦ ((hs.blk b' hb').2 q hq).2.2.2 (LibcWitness.scratch_scratchRet hsc)) fun hx ↦ ?_⟩
  have h1 := (inRange_iff (hs.blk b hb).1).1 (hX q hx)
  have h2 := (inRange_iff (hs.blk b' hb').1).1 hq
  have h3 : Apart b.1 b.2 b'.1 b'.2 := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb'
    have hp := List.pairwise_iff_getElem.mp hs.apart
    rcases Nat.lt_trichotomy i j with hl | rfl | hl
    · exact hp i j hi hj hl
    · exact absurd rfl hne
    · have := hp j i hj hi hl
      unfold Apart at this ⊢; omega
  unfold Apart at h3; omega

/-- **What an edge leaves as it was** that writes to the frame only. -/
theorem Sg.keep0 [Host] (c : Cl L G Fix W R m S) (hs : Sg Fix W m S bs d) {env : Env} {d0 d' : DataMem}
    (h : ∀ q, ¬ scratch m S q → ¬ InLim env [] q → d'.get? q = d0.get? q) : Same W bs d0 d' := fun q hq ↦
  h q (fun hsc ↦ ((c.ok hs).off q (LibcWitness.scratch_scratchRet hsc)).2 hq) (by rintro ⟨_, h, _⟩; cases h)

/-- `n` bytes of a block are an own region. -/
theorem blkReg {b : BitVec 64 × Nat} (hb : b ∈ bs) (hN : NoWrap b.1 b.2) {o n : Nat} (hn : 0 < n) (ho : o + n ≤ b.2) :
    Reg (fxOf Fix W m S bs d).Own (b.1 + BitVec.ofNat 64 o) n := regSub hN ho hn fun _ hq ↦ .inr ⟨b, hb, hq⟩

theorem gC_ne [Kraken.Labels] {res : List (Reg64 × Nat)} {env : Env} {d2 : MachineData} {i : Nat} (h : ∀ q ∈ res, q.2 ≠ i) : gC [] res [] env d2 i = env.vars i := by
  unfold gC
  rw [List.find?_eq_none.mpr fun q hq e ↦ h q hq (by simpa using e)]; rfl

section
variable [Host] {rt : Runtime} {tb : BitVec 64} {k n : Nat} {stop : MachineState → Prop} {End : List (BitVec 64 × Nat) → MachineState → Prop}
  {g : Nat → BitVec 64} {st st1 st' : MachineState} {A B : Cut2} {P M : (Nat → BitVec 64) → DataMem → Prop}

theorem Cl.sub_rd (c : Cl L G Fix W R m S) {q : BitVec 64} (h : (fxOf Fix W m S bs d).Rd q) : AllocRd S R W m bs q := by
  rcases h with h | (h | h) | h
  · exact (c.rd q h).elim .inl fun h ↦ .inr (.inr (.inr (.inl h)))
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (.inr h)))
  · exact .inr (.inr (.inl h))

theorem Cl.sub_wr (_ : Cl L G Fix W R m S) {q : BitVec 64} (h : (fxOf Fix W m S bs d).Wr q) : AllocWr S W m bs q := by
  rcases h with (h | h) | h
  · exact .inl h
  · exact .inr (.inr h)
  · exact .inr (.inl h)

theorem Cl.lift (c : Cl L G Fix W R m S) : ∀ s P, step1Acc (fxOf Fix W m S bs d).Rd (fxOf Fix W m S bs d).Wr Host.exe s P → TrS rt R W m S bs s P := fun _ _ h ↦
  .inl (step1Acc_iff.mp (Kraken.Effects.AllAcc.mono (fun _ ↦ c.sub_rd) (fun _ ↦ c.sub_wr) h))

theorem Cl.callLift (c : Cl L G Fix W R m S) : ∀ s P, MemCallIn rt.loose (fxOf Fix W m S bs d).Rd (fxOf Fix W m S bs d).Wr s P → TrS rt R W m S bs s P := fun s P h ↦ .inr (by
  have h1 := fun q ↦ c.sub_rd (bs := bs) (d := d) (q := q)
  have h2 := fun q ↦ c.sub_wr (bs := bs) (d := d) (q := q)
  rcases h with ⟨S, a0, a1, a2, a3, a4, a5, a6, a7⟩ | ⟨S, a0, a1, a2, a4, a5, a6, a7⟩ | ⟨S, a0, a1, a2, a3, a4, a5, a6, a7⟩ | ⟨S, a0, a1, a2, a4, a5, a6, a7⟩
  · exact .inl ⟨S, a0, a1, a2, a3, a4, fun q hq ↦ h1 q (a5 q hq), fun q hq ↦ h2 q (a6 q hq), a7⟩
  · exact .inr (.inl ⟨S, a0, a1, a2, a4, fun q hq ↦ h1 q (a5 q hq), fun q hq ↦ h2 q (a6 q hq), a7⟩)
  · exact .inr (.inr (.inl ⟨S, a0, a1, a2, a3, a4, fun q hq ↦ h1 q (a5 q hq), fun q hq ↦ h2 q (a6 q hq), a7⟩))
  · exact .inr (.inr (.inr ⟨S, a0, a1, a2, a4, fun q hq ↦ h1 q (a5 q hq), fun q hq ↦ h2 q (a6 q hq), a7⟩)))

/-- **What the steps of a segment share.** -/
theorem Cl.ctx (c : Cl L G Fix W R m S) (hs : Sg Fix W m S bs d) {code : List Directive} (hp : Placed code k) :
    Ctx (fxOf Fix W m S bs d) L G code k (TrS rt R W m S bs) := ⟨hp, c.lift, c.ok hs, c.con⟩

/-- **At a cut of a segment** from memory `d` with the blocks `bs`, with its ghosts. -/
abbrev AS (L : Lay) (G : Nat → BitVec 64) (Fix W : BitVec 64 → Prop) (m : MachineData) (S k : Nat) (bs : List (BitVec 64 × Nat)) (d : DataMem) (B : Cut2)
    (P : (Nat → BitVec 64) → DataMem → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k (fxOf Fix W m S bs d).m0 L.F ((fxOf Fix W m S bs d).Out L.F) noH B (PB (fxOf Fix W m S bs d) L.N G P) g st

/-- **The stack at a call** from the frame's base: `n` bytes below it are the claim's. -/
theorem callStk {x : Fx} {P' : (Nat → BitVec 64) → MachineData → Prop} {SS : SState} {n : Nat} (h : Ok L.F x) (hA : At2 k x.m0 L.F (x.Out L.F) noH A P' g st)
    (hm : Match (A.envAt k g st.data) SS st1.data) (r1 : rspOf st1.data = g 17) (hn : L.F + n ≤ x.S) :
    StackOk st1.data n ∧ ∀ q, scratchRet st1.data n q → scratchRet x.m0 x.S q := by
  have hf := h.fb hA.fixed
  have hr := h.rsp
  have hk : Kept x.m0.dmem st1.data.dmem := fun q hq ↦ hm.kept_ro hA.wf q (hA.kept q hq)
  have hs : ∀ q, scratchRet st1.data n q → scratchRet x.m0 x.S q := fun q hq ↦ by
    unfold scratchRet at hq
    rw [r1, inRange_iff (by rw [toNat_sub (by omega)]; omega), toNat_sub (by omega)] at hq
    exact (h.scrR q).2 (by omega)
  refine ⟨⟨by rw [r1]; omega, by rw [r1]; omega, fun i hi ↦ ?_⟩, hs⟩
  have h1 : scratchRet st1.data n (rspOf st1.data - BitVec.ofNat 64 n + BitVec.ofNat 64 i) := by
    have hN : NoWrap (rspOf st1.data - BitVec.ofNat 64 n) (n + 8) := by unfold NoWrap; rw [r1, toNat_sub (by omega)]; omega
    unfold scratchRet
    rw [inRange_iff hN, toNat_off hN hi]; omega
  have h2 := (h.scrR _).1 (hs _ h1)
  obtain ⟨o, ho, e⟩ := addr_of_range (b := rspOf x.m0 - BitVec.ofNat 64 x.S) (n := x.S + 8) (a := rspOf st1.data - BitVec.ofNat 64 n + BitVec.ofNat 64 i)
    (by rw [toNat_sub hr.1]; exact h2.1) (by rw [toNat_sub hr.1]; omega)
  rw [e]; exact hk _ (h.stk.2.2 o ho)

/-- RSP at the frame's base. -/
theorem rsp_base {x : Fx} {P' : (Nat → BitVec 64) → MachineData → Prop} {SS : SState} (hA : At2 k x.m0 L.F (x.Out L.F) noH A P' g st) {rx own : List (Nat × Nat)}
    (hsA : Shape L rx own A) (hm : Match (A.envAt k g st.data) SS st1.data) (h : SS.reg .rsp = some (.ptr 0 0)) : rspOf st1.data = g 17 := by
  have _ := hA.pc
  refine (hm.regs .rsp _ h).trans ?_
  show (A.envAt k g st.data).base 0 + BitVec.ofNat 64 0 = g 17
  rw [Env.base_eq (env := A.envAt k g st.data) (b := g 17) (n := L.F + 8) (by show (A.regions g)[0]? = _; rw [Cut.regions_get, hsA.rs]; rfl)]
  exact BitVec.add_zero _

/-- **At a call of the allocator.** -/
theorem Cl.heap (c : Cl L G Fix W R m S) (hsg : Sg Fix W m S bs d) (hA : AS L G Fix W m S k bs d A P g st) {SS : SState} (hm : Match (A.envAt k g st.data) SS st1.data)
    (r1 : rspOf st1.data = g 17) (hS : L.F + rt.budget ≤ S) : HeapCall rt S rt.budget m st1 := by
  obtain ⟨h1, h2⟩ := callStk (c.ok hsg) hA hm r1 hS
  refine ⟨Nat.le_refl _, h1, h2, ?_, hm.df.trans hA.p.df⟩
  have hb : (g 17).toNat + L.F = (rspOf m).toNat := (c.ok hsg).fb hA.fixed
  have := c.h16
  have := c.f16
  rw [r1]; omega

/-- **A cut after a call of the allocator**, which held the blocks `bs1`, from the memory that other claims leave. -/
theorem Cl.after (c : Cl L G Fix W R m S) (hsg : Sg Fix W m S bs d) (hA : AS L G Fix W m S k bs d A P g st) (hsA : Shape L [] [] A) (hsB : Shape L [] [] B) {SS : SState}
    (hm : Match (A.envAt k g st.data) SS st1.data) {res : List (Reg64 × Nat)} (hco : callOk L res A B SS = true) (hr1 : rspOf st1.data = g 17)
    (hret : retOf st1.data = Host.addrOf (k + B.i)) (hS : L.F + rt.budget ≤ S) {bs1 bs' : List (BitVec 64 × Nat)}
    (hb : CallBack S rt.budget R W m bs1 (fun _ ↦ False) st1 st') (hsub : bs1.Sublist bs)
    (hbs : bs' = bs1 ∨ ∃ b, NewBlock S R W m bs1 st'.data.dmem b.1 b.2 ∧ bs' = b :: bs1) (hbo : baseOk L B = true)
    (hln : ∀ p ∈ B.labels, B.labels.lookup p.1 = some p.2) (hal : B.aliases = []) (hbd : B.bounds = [])
    (hM : Same W bs1 st.data.dmem st'.data.dmem → M (gC [] res [] (A.envAt k g st.data) st'.data) st'.data.dmem) :
    Sg Fix W m S bs' st'.data.dmem ∧ AS L G Fix W m S k bs' st'.data.dmem B M (gC [] res [] (A.envAt k g st.data) st'.data) st' := by
  have hok := c.ok hsg
  obtain ⟨-, hsc⟩ := callStk hok hA hm hr1 hS
  have hfb : (g 17).toNat + L.F = (rspOf m).toNat := hok.fb hA.fixed
  have scr : ∀ q, scratch st1.data rt.budget q → scratchRet m S q := fun q hq ↦ hsc q (LibcWitness.scratch_scratchRet hq)
  have nstk : ∀ q, W q ∨ InWords bs1 q → ¬ scratchRet m S q := fun q hq hs ↦
    (hok.off q hs).2 (hq.imp_right fun ⟨b, hb, h⟩ ↦ ⟨b, hsub.subset hb, h⟩)
  have h1 := callL (M := fun _ d' ↦ ∀ q, W q ∨ InWords bs1 q → d'.get? q = st.data.dmem.get? q) (st2 := ⟨{ st'.data with dmem := st1.data.dmem }, st'.pc⟩)
    hok c.con hA hsA hsB (by simp) hm hco (hb.pc.trans hret) hb.rsp hb.df hb.regs (Kept.refl _) (fun q _ _ ↦ rfl) hal hbd fun _ q hq ↦ ?_
  swap
  · have hlim : writesWithin SS [(0, 0, L.F)] = true := by
      have h := hco
      simp only [FnWalk.callOk, callOk2, Bool.and_eq_true] at h
      exact h.1.1.1.1.1.1.2
    exact hm.sameOutside_within hA.wf hlim q fun hl ↦ nstk q hq (LibcWitness.scratch_scratchRet (hok.limF hsA hA.fixed hl))
  have hg : gC [] res [] (A.envAt k g st.data) { st'.data with dmem := st1.data.dmem } = gC [] res [] (A.envAt k g st.data) st'.data := by
    funext j; unfold gC; cases res.find? (fun q ↦ q.2 == j) <;> rfl
  rw [hg] at h1
  have hP := h1.p
  have blkR : ∀ b ∈ bs1, ∀ q, InRange b.1 b.2 q → AllocRd S R W m bs1 q := fun b hb q hq ↦ .inr (.inr (.inr (.inr ⟨b, hb, hq⟩)))
  have hsW : ∀ q, W q ∨ InWords bs1 q → st'.data.dmem.get? q = st1.data.dmem.get? q := fun q hq ↦
    hb.mem q (hq.elim (fun h ↦ .inr (.inl h)) fun ⟨b, hb, h⟩ ↦ blkR b hb q h) (fun hs ↦ nstk q hq (scr q hs)) id
  have hsF : ∀ q, Fix q → st'.data.dmem.get? q = st1.data.dmem.get? q := fun q hq ↦
    hb.mem q (c.sub_rd (d := d) (.inl hq)) (fun hs ↦ (c.off q (scr q hs)).1 hq) id
  have old : ∀ b ∈ bs1, NoWrap b.1 b.2 ∧ (∀ q, InRange b.1 b.2 q → (st'.data.dmem.get? q).isSome ∧ ¬ Fix q ∧ ¬ W q ∧ ¬ scratchRet m S q) := fun b hb1 ↦ by
    obtain ⟨n1, n2⟩ := hsg.blk b (hsub.subset hb1)
    exact ⟨n1, fun q hq ↦ ⟨hb.mapped q (blkR b hb1 q hq) (hP.map q (.inr ⟨b, hsub.subset hb1, hq⟩)), (n2 q hq).2⟩⟩
  -- the frame, off its lowest bytes, is as at the call
  have hfr8 : ∀ i < L.F + 8, 8 ≤ i → st'.data.dmem.get? (g 17 + BitVec.ofNat 64 i) = st1.data.dmem.get? (g 17 + BitVec.ofNat 64 i) := fun i hi h8 ↦ by
    have hfr := hok.frameB hA.fixed hi
    refine hb.mem _ (.inr (.inr (.inl hfr.1))) (fun hs ↦ ?_) id
    have hr := hok.rsp
    have hrm : (rspOf m).toNat = (rspOf (fxOf Fix W m S bs d).m0).toNat := rfl
    have hSx : (fxOf Fix W m S bs d).S = S := rfl
    unfold scratch at hs
    rw [hr1, inRange_iff (by rw [toNat_sub (by omega)]; omega), toNat_sub (by omega)] at hs
    have := hfr.2
    omega
  have g17 : gC [] res [] (A.envAt k g st.data) st'.data 17 = g 17 := (BitVec.add_left_inj _).1 (h1.fixed.base.trans hA.fixed.base.symm)
  have hlab : ∀ p ∈ B.labels, (B.envAt k (gC [] res [] (A.envAt k g st.data) st'.data) { st'.data with dmem := st1.data.dmem }).base p.2 = (Kraken.Labels.label! p.1).toBitVec :=
    fun ⟨l, r⟩ hp ↦ h1.m.labels l r (hln _ hp)
  have hbo' := hbo
  simp only [baseOk, Bool.and_eq_true] at hbo'
  have hF8 : 8 ≤ L.F := Nat.le_of_ble_eq_true hbo'.1.1.1.1.1.1
  have hretE : word st'.data.dmem (rspOf m) = word m.dmem (rspOf m) := by
    refine Eq.trans ?_ hsg.ret
    have hmr : Mapped (fxOf Fix W m S bs d).m0.dmem (rspOf m) 8 := fun i hi ↦ by
      have h2 := hok.rsp
      refine hsg.stk _ ((hok.scrR _).2 ?_)
      have e : (rspOf m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + i := toNat_off (n := 8) (by unfold NoWrap; exact h2.2) hi
      have e2 : rspOf (fxOf Fix W m S bs d).m0 = rspOf m := rfl
      rw [e2, e]; omega
    have hw8 : ∀ i < 8, st'.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) = d.get? (rspOf m + BitVec.ofNat 64 i) := fun i hi ↦ by
      have h2 := hfr8 (L.F + i) (by omega) (by omega)
      have hbase : g 17 + BitVec.ofNat 64 L.F = rspOf m := hA.fixed.base
      rw [← add_ofNat_add, hbase] at h2
      refine h2.trans (retSlot hok h1 hsB (by simpa using hbo'.2) (q := rspOf m + BitVec.ofNat 64 i) ?_ fun hs ↦ ?_)
      · have h2 := hok.rsp
        refine (hok.scrR _).2 ?_
        have e : (rspOf m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + i := toNat_off (n := 8) (by unfold NoWrap; exact h2.2) hi
        have e2 : rspOf (fxOf Fix W m S bs d).m0 = rspOf m := rfl
        rw [e2, e]; omega
      · have h2 := hok.rsp
        have h3 := (hok.scr _).1 hs
        have e : (rspOf m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + i := toNat_off (n := 8) (by unfold NoWrap; exact h2.2) hi
        have e2 : rspOf (fxOf Fix W m S bs d).m0 = rspOf m := rfl
        rw [e2, e] at h3; omega
    exact (word_of_wordAt (WordAt.of_agree (d := d) ⟨hmr, rfl⟩ hw8)).trans (word_of_wordAt (d := d) ⟨hmr, rfl⟩).symm
  have base : Sg Fix W m S bs1 st'.data.dmem :=
    ⟨fun q hq ↦ (hsF q hq).trans ((hP.fix q hq).trans (hsg.fix q hq)), fun q hq ↦ hb.mapped q (.inr (.inr (.inl hq))) (h1.kept q (hsg.stk q hq)),
      fun q hq ↦ hb.mapped q (.inr (.inl hq)) (hP.map q (.inl hq)), old, fun b hb ↦ hsg.pos b (hsub.subset hb), hsg.apart.sublist hsub, hretE⟩
  have hsg' : Sg Fix W m S bs' st'.data.dmem := by
    rcases hbs with rfl | ⟨b, hn, rfl⟩
    · exact base
    refine ⟨base.fix, base.stk, base.out, fun b' hb' ↦ ?_, fun b' hb' ↦ ?_, List.pairwise_cons.2 ⟨fun b' hb' ↦ ?_, base.apart⟩, hretE⟩
    · rcases List.mem_cons.1 hb' with rfl | hb'
      · refine ⟨hn.noWrap, fun q hq ↦ ⟨?_, fun h ↦ hn.off q hq (c.sub_rd (d := d) (.inl h)), fun h ↦ hn.off q hq (.inr (.inl h)), fun h ↦ hn.off q hq (.inr (.inr (.inl h)))⟩⟩
        obtain ⟨i, hi, rfl⟩ := byteOfRange hn.noWrap hq
        exact hn.mapped i hi
      · exact base.blk b' hb'
    · rcases List.mem_cons.1 hb' with rfl | hb'
      · exact hn.pos
      · exact base.pos b' hb'
    · refine apart_of hn.pos (base.pos b' hb') fun i hi j hj e ↦ hn.off (b.1 + BitVec.ofNat 64 i) ?_ (blkR b' hb' _ ?_)
      · rw [inRange_iff hn.noWrap, toNat_off hn.noWrap hi]; omega
      · have hN := (old b' hb').1
        rw [e, inRange_iff hN, toNat_off hN hj]; omega
  exact ⟨hsg', rebase (x := fxOf Fix W m S bs d) (x' := fxOf Fix W m S bs' st'.data.dmem) (c.ok hsg') c.con h1 hsB hbo hlab rfl
    (fun i hi h8 ↦ by rw [g17]; exact hfr8 i hi h8) (fun q hq ↦ hsF q hq) (hM fun q hq ↦ (hsW q hq).trans (hP.p q hq))⟩

/-- **A walk inside a segment, then the rest of the claim.** -/
theorem Cl.runs (h : Eventually (TrS rt R W m S bs) (fun st1 ↦ stop st1 ∨ AllocGo rt S tb R W m (fun _ _ ↦ True) stop End n bs st1) st) :
    AllocGo rt S tb R W m (fun _ _ ↦ True) stop End n bs st := .runs h

/-- **At a call of `malloc`**, the rest of the claim from its return, `j` its answer. -/
theorem Cl.malloc (c : Cl L G Fix W R m S) (hsg : Sg Fix W m S bs d) (hS : L.F + rt.budget ≤ S) (hA : AS L G Fix W m S k bs d A P g st) (hsA : Shape L [] [] A)
    (hsB : Shape L [] [] B) {SS : SState} (hm : Match (A.envAt k g st.data) SS st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" B.i)) {j : Nat}
    (hco : callOk L [(.rax, j)] A B SS = true) (hrsp : SS.reg .rsp = some (.ptr 0 0)) {N : Nat} (hN : (reg st1.data .rdi).toNat = N) (h0 : 0 < N) (h63 : N < 2 ^ 63)
    (hbo : baseOk L B = true) (hln : ∀ p ∈ B.labels, B.labels.lookup p.1 = some p.2) (hal : B.aliases = []) (hbd : B.bounds = [])
    (cont : ∀ st' bs' g', Sg Fix W m S bs' st'.data.dmem → AS L G Fix W m S k bs' st'.data.dmem B (fun _ ↦ Same W bs st.data.dmem) g' st' →
      (g' j = 0 ∧ bs' = bs ∨ bs' = (g' j, N) :: bs ∧ (g' j).toNat + N < 2 ^ 64) → (g' j = 0 → Host.refuses) → (∀ i, i ≠ j → g' i = g i) → AllocGo rt S tb R W m (fun _ _ ↦ True) stop End n bs' st') :
    AllocGo rt S tb R W m (fun _ _ ↦ True) stop End (n + 1) bs st1 := by
  have r1 := rsp_base hA hsA hm hrsp
  refine goCall (.malloc (c.heap hsg hA hm r1 hS) hpc.1 (by omega) fun st' bs' hb hr ↦ ?_)
  have hj : gC [] [(.rax, j)] [] (A.envAt k g st.data) st'.data j = reg st'.data .rax := by
    unfold gC
    rw [List.find?_cons_of_pos (by simp)]
  obtain ⟨h1, h2⟩ := c.after (M := fun _ ↦ Same W bs st.data.dmem) hsg hA hsA hsB hm hco r1 hpc.2 hS hb (List.Sublist.refl _)
    (hr.imp (fun h ↦ h.2.1) fun h ↦ ⟨(reg st'.data .rax, (reg st1.data .rdi).toNat), h.1, h.2.2⟩) hbo hln hal hbd id
  refine cont st' bs' _ h1 h2 ?_ ?_ fun i hi ↦ gC_ne fun q hq ↦ ?_
  · rw [hj, ← hN]
    exact hr.imp (fun h ↦ ⟨h.1, h.2.1⟩) fun h ↦ ⟨h.2.2, h.1.top⟩
  · intro h0
    rw [hj] at h0
    exact hr.elim (fun h ↦ h.2.2) fun h ↦ absurd h0 h.1.ne
  · rw [List.mem_singleton] at hq; subst hq; exact fun e ↦ hi e.symm

/-- **At a call of `free`** of the block `b`, the rest of the claim from its return. -/
theorem Cl.free (c : Cl L G Fix W R m S) (hsg : Sg Fix W m S bs d) (hS : L.F + rt.budget ≤ S) (hA : AS L G Fix W m S k bs d A P g st) (hsA : Shape L [] [] A)
    (hsB : Shape L [] [] B) {SS : SState} (hm : Match (A.envAt k g st.data) SS st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" B.i))
    (hco : callOk L [] A B SS = true) (hrsp : SS.reg .rsp = some (.ptr 0 0)) (hbo : baseOk L B = true) (hln : ∀ p ∈ B.labels, B.labels.lookup p.1 = some p.2)
    (hal : B.aliases = []) (hbd : B.bounds = []) {b : BitVec 64 × Nat} (hb : b ∈ bs) (hbj : reg st1.data .rdi = b.1)
    (cont : ∀ st' g', Sg Fix W m S (bs.erase b) st'.data.dmem → AS L G Fix W m S k (bs.erase b) st'.data.dmem B (fun _ ↦ Same W (bs.erase b) st.data.dmem) g' st' →
      (∀ i, g' i = g i) → AllocGo rt S tb R W m (fun _ _ ↦ True) stop End n (bs.erase b) st') :
    AllocGo rt S tb R W m (fun _ _ ↦ True) stop End (n + 1) bs st1 := by
  have r1 := rsp_base hA hsA hm hrsp
  refine goCall (.free (c.heap hsg hA hm r1 hS) hpc.1 hb hbj fun st' hbk ↦ ?_)
  obtain ⟨h1, h2⟩ := c.after (M := fun _ ↦ Same W (bs.erase b) st.data.dmem) hsg hA hsA hsB hm hco r1 hpc.2 hS hbk List.erase_sublist (.inl rfl) hbo hln hal hbd id
  exact cont st' _ h1 h2 fun i ↦ gC_ne (by simp)

/-- **At the call of `handle_error`**, with a number that is not `0`. -/
theorem vecExit {r N : Nat} {SS : SState} (hm : Match (A.envAt k g st.data) SS st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" r)) (hrdi : SS.reg .rdi = some (.lit N)) (hN : BitVec.ofNat 64 N ≠ 0) (href : Host.refuses) :
    VecExit st1 := ⟨hpc.1, by rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]; exact hN, href⟩

/-- **A refused allocation**: from its return the claim runs to `handle_error`. -/
theorem Cl.null (c : Cl L G Fix W R m S) {Cs : List LibSite} (hmem : LibSite.c "malloc" (Host.addrOf (k + A.i)) VecExit ∈ Cs)
    (hA : AS L G Fix W m S k bs d A P g st) {j : Nat} (hrax : A.S.reg .rax = some (.var j)) (hj : g j = 0) (href : Host.refuses)
    (hw : Eventually (step1Acc (fxOf Fix W m S bs d).Rd (fxOf Fix W m S bs d).Wr Host.exe) VecExit st) :
    Eventually (TrS rt R W m S bs) (ClaimNull Cs) st :=
  Eventually.of_imp c.lift (ClaimNull.of_run hmem (by rw [hA.pc]; rfl) ((hA.m.regs .rax _ hrax).trans hj) href hw)

/-- **The same place with other values and another return address.** -/
theorem reRet {x : Fx} {P' : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k x.m0 L.F (x.Out L.F) noH B P' g st) {regs : List (Reg64 × Sym)} {r : Nat}
    (hw : B.words.all (fun w ↦ flat w.v) = true) (hln : ∀ p ∈ B.labels, B.labels.lookup p.1 = some p.2) (hal : B.aliases = []) (hbd : B.bounds = []) (hv : B.vregs = [])
    (hfl : regs.all (fun p ↦ flat p.2) = true) (hr : ∀ p ∈ regs, st.data.regs.get64 p.1 = p.2.eval (B.envAt k g st.data)) :
    At2 k x.m0 L.F (x.Out L.F) noH { B with regs := regs, ret := r } P' g st := by
  have hev : ∀ {s : Sym}, flat s = true → s.eval (({ B with regs := regs, ret := r } : Cut2).envAt k g st.data) = s.eval (B.envAt k g st.data) := fun hs ↦
    flat_eval (e := ({ B with regs := regs, ret := r } : Cut2).envAt k g st.data) (e' := B.envAt k g st.data) rfl rfl hs
  exact { hA with
    wf := ⟨hA.wf.noWrap, hA.wf.mapped, hA.wf.disjointOf⟩
    m := Cut2.match_of (c := { B with regs := regs, ret := r }) (fun p hp ↦ (hr p hp).trans (hev (List.all_eq_true.mp hfl p hp)).symm)
      (fun w hw' i hi ↦ (hA.m.known w hw' i hi).trans (congrArg (fun v ↦ some (byteOf v i)) (hev (List.all_eq_true.mp hw w hw')).symm))
      (fun p hp ↦ hA.m.labels p.1 p.2 (hln p hp)) (fun p hp ↦ by rw [show ({ B with regs := regs, ret := r } : Cut2).aliases = [] from hal] at hp; cases hp)
      (fun p hp ↦ by rw [show ({ B with regs := regs, ret := r } : Cut2).vregs = [] from hv] at hp; cases hp)
      (fun p hp ↦ by rw [show ({ B with regs := regs, ret := r } : Cut2).bounds = [] from hbd] at hp; cases hp) }

/-- **The return of the claim**, without blocks. -/
theorem Cl.leave {W' : Claim → BitVec 64 → Prop} {eff : Claim → DataMem → DataMem} {cl : Claim} (c : Cl L G Fix (W' cl) R m S) (hsg : Sg Fix (W' cl) m S [] d)
    (hA : AS L G Fix (W' cl) m S k [] d A P g st) {SS : SState} (hm : Match (A.envAt k g st.data) SS st1.data) {a : Sym}
    (hpc : st1.pc = Int64.ofBitVec (a.eval (A.envAt k g st.data))) (hok : exitOk L.F A.toCut SS a [] = true)
    (hK : ∀ q, W' cl q → st.data.dmem.get? q = (eff cl m.dmem).get? q) : ClaimEnd eff W' cl m st1 := by
  have _ := c.df
  obtain ⟨e1, e2, e3, e4, e5⟩ := FnWalk.leave hA hm hpc hok
  exact ⟨e1.trans (congrArg Int64.ofBitVec hsg.ret), e2, e3, e4, fun q hq ↦ by rw [e5]; exact hK q hq⟩

end

end

end ProverX64V3Clmul.Whir.FnWalk
