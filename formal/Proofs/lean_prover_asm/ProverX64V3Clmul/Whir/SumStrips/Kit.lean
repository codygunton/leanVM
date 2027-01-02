module

public import ProverX64V3Clmul.Whir.SumStrips.Base
public import ProverAsm.Runtime.X64.AllocWalk
public import ProverAsm.Runtime.AllocWalk

/-!
# The sparse transform's second pass: what the walks of a claim's segments share

- `Clm.mapped`: what a claim reads is data memory. `RS`, `WS`, `Tr`: the bytes of a segment and its steps. `lift`, `liftC`: a step or a call of `memcpy` of a
  walk is one.
- `callStk`: the stack at a call. `AT`: at a cut of a segment.
- `goWalk'`: a walk inside a segment, then the rest of the claim.
-/

namespace ProverX64V3Clmul.Whir.SumStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off)

@[expose] public section

/-- What a claim reads outside its stack, on the thread whose storage is at `tb`. -/
abbrev RS [Kraken.Labels] (A : SumAt) (D : SumData) (c : Claim) (ids : Prop) (tb : BitVec 64) : BitVec 64 → Prop := RdNum ids tb (RdGot (fun _ ↦ sumRd A D) c)

/-- **A step of a segment** that holds the blocks `bs`. -/
abbrev Tr [Host] (rt : Runtime) (A : SumAt) (D : SumData) (c : Claim) (ids : Prop) (tb : BitVec 64) (m : MachineData) (S : Nat) (bs : List (BitVec 64 × Nat)) :
    MachineState → (MachineState → Prop) → Prop :=
  RunStepIn Host.exe rt.loose (AllocRd S (RS A D c ids tb) (sumW A D c) m bs) (AllocWr S (sumW A D c) m bs)

/-- **At a cut of a segment** from memory `d` with the blocks `bs`. -/
abbrev AT [Host] (A : SumAt) (D : SumData) (c : Claim) (m : MachineData) (S k : Nat) (bs : List (BitVec 64 × Nat)) (d : DataMem) (B : Cut2)
    (P : (Nat → BitVec 64) → DataMem → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k (CX A D c m S bs d).m0 L.F ((CX A D c m S bs d).Out L.F) noH B (PB (CX A D c m S bs d) L.N (Gj A D) P) g st

end

public section

variable {A : SumAt} {D : SumData} {c : Claim} {m : MachineData} {S : Nat} {bs : List (BitVec 64 × Nat)} {d : DataMem}

/-- A byte of a range. -/
theorem byteOfRange {b q : BitVec 64} {n : Nat} (hN : NoWrap b n) (h : InRange b n q) : ∃ i < n, q = b + BitVec.ofNat 64 i := by
  have := (inRange_iff hN).1 h
  exact addr_of_range this.1 this.2

/-- **What a claim only reads is data memory.** -/
theorem Clm.mapped [Kraken.Labels] (h : Clm A D c m S) : ∀ q, Fixs A D q → (m.dmem.get? q).isSome := by
  have s := h.inv.src
  have pl := h.inv.place
  have B : ∀ {b : BitVec 64} {l : List UInt8} {n : Nat}, NativeRustcX64.BytesAt m.dmem b l → l.length = n → NoWrap b n → ∀ q, InRange b n q → (m.dmem.get? q).isSome :=
    fun {b l n} hb hl hN q hq ↦ by
      obtain ⟨i, hi, rfl⟩ := byteOfRange hN hq
      rw [hb i (by omega)]; rfl
  have W : ∀ {b : BitVec 64} {n v : Nat}, WordAt m.dmem b n v → NoWrap b n → ∀ q, InRange b n q → (m.dmem.get? q).isSome := fun {b n v} hw hN q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := byteOfRange hN hq
    exact hw.1 i hi
  have V : ∀ {b : BitVec 64} {n : Nat}, NoWrap b (8 * n) → (∀ i < n, ∃ v, WordAt m.dmem (b + BitVec.ofNat 64 (8 * i)) 8 v) → ∀ q, InRange b (8 * n) q →
      (m.dmem.get? q).isSome := fun {b n} hN hv q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := byteOfRange hN hq
    obtain ⟨v, hv⟩ := hv (i / 8) (by omega)
    have := hv.1 (i % 8) (by omega)
    rwa [add_ofNat_add, show 8 * (i / 8) + i % 8 = i by omega] at this
  rintro q (hq | ⟨l, hl, hq⟩)
  · rcases hq with hq | ⟨a, ha, hq⟩ | ⟨a, ha, hq⟩ | hq | hq | hq | hq | hq | hq | hq | hq
    · refine V (n := 10) pl.env (fun i hi ↦ ?_) q hq
      have : ∃ v, [A.rowsP, A.stripP, A.occV, A.stageV, A.keepP, A.kP, A.lay, A.repP, A.keptP, A.winP][i]? = some v := ⟨_, List.getElem?_eq_getElem (by simpa using hi)⟩
      obtain ⟨v, hv⟩ := this
      exact ⟨_, s.env i v hv⟩
    · have : ∃ v, (a, v) ∈ [(A.rowsP, 2 ^ D.k), (A.stripP, 16), (A.keepP, 2 ^ D.k * 1024), (A.kP, D.k), (A.repP, 2 ^ D.R), (A.keptP, A.kept.toNat), (A.winP, 1024),
          (A.kl, D.k)] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨2 ^ D.k, by simp⟩
        · exact ⟨16, by simp⟩
        · exact ⟨2 ^ D.k * 1024, by simp⟩
        · exact ⟨D.k, by simp⟩
        · exact ⟨2 ^ D.R, by simp⟩
        · exact ⟨A.kept.toNat, by simp⟩
        · exact ⟨1024, by simp⟩
        · exact ⟨D.k, by simp⟩
      obtain ⟨v, hv⟩ := this
      exact W (s.nums _ hv) (pl.words a ha) q hq
    · have hN := pl.vecs a ha
      have vv := s.vecs
      have M : Mapped m.dmem a 24 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl
        · exact (vv (A.occV, A.occB, D.occ.size) (by simp)).1
        · exact (vv (A.stageV, A.stageB, D.stage.size) (by simp)).1
        · intro i hi
          refine V (n := 3) hN (fun i hi ↦ ?_) _ (by rw [inRange_iff hN, toNat_off hN hi]; omega)
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
          · exact ⟨_, by rw [show A.lay + BitVec.ofNat 64 (8 * 0) = A.lay from BitVec.add_zero _]; exact s.lay.1⟩
          · exact ⟨_, s.lay.2.1⟩
          · exact ⟨_, s.lay.2.2⟩
        · exact (vv (A.planV, A.planB, D.steps.flatten.length) (by simp)).1
        · exact (vv (A.endsV, A.endsB, D.steps.length + 1) (by simp)).1
      obtain ⟨i, hi, rfl⟩ := byteOfRange hN hq
      exact M i hi
    · exact B s.occ (by simp) pl.occ q hq
    · obtain ⟨i, hi, rfl⟩ := byteOfRange pl.stage hq
      exact s.stageMap i hi
    · exact B s.plan (RunReplica.planBytes_length D) pl.plan q hq
    · exact V pl.ends (fun i hi ↦ ⟨_, s.ends i (by omega)⟩) q hq
    · exact B s.tab.1 rfl (RunReplica.tabN s.tab).1 q hq
    · exact B s.over.1 rfl pl.over.1 q hq
    · exact B s.over.2.1 rfl pl.over.2.1 q hq
    · exact B s.over.2.2 rfl pl.over.2.2 q hq
  · exact W (h.got l hl).1 (h.got l hl).2 q hq

section
variable [Host] {rt : Runtime} {ids : Prop} {tb : BitVec 64} {k : Nat} {stop : MachineState → Prop} {End : List (BitVec 64 × Nat) → MachineState → Prop}
  {g : Nat → BitVec 64} {st st1 : MachineState} {B : Cut2} {P : (Nat → BitVec 64) → DataMem → Prop}

/-- The bytes of a segment's cuts are the claim's. -/
theorem sub_rd {q : BitVec 64} (h : (CX A D c m S bs d).Rd q) : AllocRd S (RS A D c ids tb) (sumW A D c) m bs q := by
  rcases h with (h | ⟨l, hl, h⟩) | (h | h) | h
  · exact .inl (.inl (.inl h))
  · exact .inr (.inr (.inr (.inl ⟨l, (got_mem hl).1, (got_mem hl).2, h⟩)))
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (.inr h)))
  · exact .inr (.inr (.inl h))

theorem sub_wr {q : BitVec 64} (h : (CX A D c m S bs d).Wr q) : AllocWr S (sumW A D c) m bs q := by
  rcases h with (h | h) | h
  · exact .inl h
  · exact .inr (.inr h)
  · exact .inr (.inl h)

theorem step_lift {Rd Wr : BitVec 64 → Prop} (h1 : ∀ q, Rd q → AllocRd S (RS A D c ids tb) (sumW A D c) m bs q) (h2 : ∀ q, Wr q → AllocWr S (sumW A D c) m bs q) :
    ∀ s P, step1Acc Rd Wr Host.exe s P → Tr rt A D c ids tb m S bs s P := fun s P h ↦ allocRun s P (Kraken.Effects.AllAcc.mono h1 h2 h)

theorem call_lift {Rd Wr : BitVec 64 → Prop} (h1 : ∀ q, Rd q → AllocRd S (RS A D c ids tb) (sumW A D c) m bs q) (h2 : ∀ q, Wr q → AllocWr S (sumW A D c) m bs q) :
    ∀ s P, MemCallIn rt.loose Rd Wr s P → Tr rt A D c ids tb m S bs s P := fun s P h ↦ .inr (by
  rcases h with ⟨S, a0, a1, a2, a3, a4, a5, a6, a7⟩ | ⟨S, a0, a1, a2, a4, a5, a6, a7⟩ | ⟨S, a0, a1, a2, a3, a4, a5, a6, a7⟩ | ⟨S, a0, a1, a2, a4, a5, a6, a7⟩
  · exact .inl ⟨S, a0, a1, a2, a3, a4, fun q hq ↦ h1 q (a5 q hq), fun q hq ↦ h2 q (a6 q hq), a7⟩
  · exact .inr (.inl ⟨S, a0, a1, a2, a4, fun q hq ↦ h1 q (a5 q hq), fun q hq ↦ h2 q (a6 q hq), a7⟩)
  · exact .inr (.inr (.inl ⟨S, a0, a1, a2, a3, a4, fun q hq ↦ h1 q (a5 q hq), fun q hq ↦ h2 q (a6 q hq), a7⟩))
  · exact .inr (.inr (.inr ⟨S, a0, a1, a2, a4, fun q hq ↦ h1 q (a5 q hq), fun q hq ↦ h2 q (a6 q hq), a7⟩)))

/-- **The stack at a call** from the frame's base: `n` bytes below it are the claim's. -/
theorem callStk {x : Fx} {A' : Cut2} {P' : (Nat → BitVec 64) → MachineData → Prop} {SS : SState} {n : Nat} (h : Ok L.F x) (hA : At2 k x.m0 L.F (x.Out L.F) noH A' P' g st)
    (hm : Match (A'.envAt k g st.data) SS st1.data) (r1 : rspOf st1.data = g 17) (hn : 368 + n ≤ x.S) :
    StackOk st1.data n ∧ ∀ q, scratchRet st1.data n q → scratchRet x.m0 x.S q := by
  have hf := h.fb hA.fixed
  have hr := h.rsp
  have hF : L.F = 368 := rfl
  have hk : Kept x.m0.dmem st1.data.dmem := fun q hq ↦ hm.kept_ro hA.wf q (hA.kept q hq)
  have hs : ∀ q, scratchRet st1.data n q → scratchRet x.m0 x.S q := fun q hq ↦ by
    unfold scratchRet at hq
    rw [r1, inRange_iff (by rw [ChunkWalk.toNat_sub (by omega)]; omega), ChunkWalk.toNat_sub (by omega)] at hq
    exact (h.scrR q).2 (by omega)
  refine ⟨⟨by rw [r1]; omega, by rw [r1]; omega, fun i hi ↦ ?_⟩, hs⟩
  have h1 : scratchRet st1.data n (rspOf st1.data - BitVec.ofNat 64 n + BitVec.ofNat 64 i) := by
    have hN : NoWrap (rspOf st1.data - BitVec.ofNat 64 n) (n + 8) := by unfold NoWrap; rw [r1, ChunkWalk.toNat_sub (by omega)]; omega
    unfold scratchRet
    rw [inRange_iff hN, toNat_off hN hi]; omega
  have h2 := (h.scrR _).1 (hs _ h1)
  obtain ⟨o, ho, e⟩ := addr_of_range (b := rspOf x.m0 - BitVec.ofNat 64 x.S) (n := x.S + 8) (a := rspOf st1.data - BitVec.ofNat 64 n + BitVec.ofNat 64 i)
    (by rw [ChunkWalk.toNat_sub hr.1]; exact h2.1) (by rw [ChunkWalk.toNat_sub hr.1]; omega)
  rw [e]; exact hk _ (h.stk.2.2 o ho)

/-- **A walk inside a segment, then the rest of the claim.** -/
theorem goRun {n : Nat} (h : Eventually (Tr rt A D c ids tb m S bs)
      (fun st1 ↦ stop st1 ∨ AllocGo rt S tb (RS A D c ids tb) (sumW A D c) m (fun _ _ ↦ True) stop End n bs st1) st) :
    AllocGo rt S tb (RS A D c ids tb) (sumW A D c) m (fun _ _ ↦ True) stop End n bs st := .runs h

end

end

end ProverX64V3Clmul.Whir.SumStrips
