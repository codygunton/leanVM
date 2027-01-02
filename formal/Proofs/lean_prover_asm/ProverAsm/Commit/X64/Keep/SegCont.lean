module

public import ProverAsm.Commit.X64.Keep.SegPub

/-!
# One sink call from the model's allocation to its claim's `xchgb`

The facts of the run of a sink call with the read bytes in its job, from the closure's entry to the claim's `xchgb`, no
other call's step in between, against the model's step `pstep` (`s1` is the model's state after it).

- `claim_to_once`: from the closure's entry to `Once::call`, or past it when the flags are there. The `Once` word at the
  entry decides, since the run to there writes only the stack.
- `claim_warm`: with the flags allocated at the entry, the machine gets to the `xchgb` by its own instructions. `pstep`
  changes nothing then (`samePRep_warm`).
- `ClaimRep`: at the `xchgb` memory still represents `s1`: these steps write only the call's stack, and the job's
  bytes and the flags' block are off it (`claimAt_heap`, `samePRep_frame`). The flags are allocated, the access is to
  the flag of the call's block, and that flag is clear if the model has the block's task at its first step
  (`samePRep_flag`).

Not here: other calls' steps between, and the `xchgb` itself.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn PO)
open ProverAsm.Commit.X64.Finish (AtF)

@[expose] public section

/-! ## The run -/

/-- The return address is in the call's stack. -/
theorem scratchRet_ret {m : MachineData} {S : Nat} {q : BitVec 64} (h : InRange (rspOf m) 8 q) : scratchRet m S q := by
  have e : q = rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S + (q - rspOf m).toNat) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    exact eq_add_of_inRange h
  rw [e]
  exact ProverAsm.Runtime.inRange_add (Nat.add_lt_add_left h S)

/-- An `OnceLock` that holds a block: the job's heap is that block. -/
theorem heap_of_onceLock {d : DataMem} {p f : BitVec 64} {n : Nat} (h : OnceLockAt d (off p 288) (some (f, n))) :
    merkleHeap p d = [(f, n)] := by
  obtain ⟨hw, hu, hu8, -⟩ := h
  have h304 : wordOf d (p + BitVec.ofNat 64 mbOnce) 4 = 0 := by
    have := hw.2
    unfold off at this
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  have hf : flagsPtr p d = f := by
    show BitVec.ofNat 64 (wordOf d (off p 288) 8) = _
    rw [wordOf_of_usizeAt hu, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hn : flagsLen p d = n := by
    unfold off at hu8
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hu8
    exact wordOf_of_usizeAt hu8
  unfold merkleHeap
  rw [ite_eq_left h304, hf, hn]

section
variable [Host] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
  {Rd Wr : BitVec 64 → Prop} {m : MachineData}

/-- `absorb`'s own steps, entered at `m1`, are within the call's `prefixRd` and its stack. -/
theorem liftL_call {m1 : MachineData} (ht : Sink.Tail m m1) :
    Absorb.LiftL S m1 (step1Acc (prefixRd S m) (scratchRet m S) Host.exe) := by
  have hsr : ∀ q, scratchRet m1 S q → scratchRet m S q := fun q hq ↦ by
    unfold scratchRet at hq ⊢; rwa [Sink.rspOf_tail ht] at hq
  refine fun _ _ h ↦ .step _ _ (Kraken.Effects.AllAcc.mono (fun q hq ↦ ?_) hsr h) fun _ hq ↦ .done _ hq
  rcases hq with hq | hq | hq
  · exact .inl (hsr q hq)
  · rw [ht.2.2.1] at hq; exact .inr (.inr (.inl hq))
  · exact .inr (.inr (.inr hq))

/-- **From the closure's entry to `absorb`'s cut `c13`, or to its call of `OnceLock::initialize`**, or a stop for a
block that is not `Absorb.Whole`, writing only the call's stack. The `Once` word at the entry decides: `c13` if the
flags are allocated there, else the call. -/
theorem claim_to_once {kc ka Sr : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hkc : Kraken.label! Sink.closureLabel = Host.addrOf kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hst : StackOk m S) (hdm : Mapped m.dmem (reg m .rdi) 8) (hdnw : NoWrap (reg m .rdi) 8)
    (hpre : ∀ m1, Sink.Tail m m1 → AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m1)
    (hSr : Sr + Absorb.fsz ≤ S) :
    Eventually (step1Acc (prefixRd S m) (scratchRet m S) Host.exe)
      (fun s ↦ (AtStop s ∧ ¬ Absorb.Whole st first xs fp) ∨ ∃ m1, Sink.Tail m m1 ∧
      SameOutside m.dmem s.data.dmem (scratchRet m S) ∧
      ((OnceDone (word m.dmem (reg m .rdi)) m.dmem ∧ ∃ g, AtF ka m1 Absorb.fsz σ0 S (Xa m1 st np up ups fp) Absorb.c13
          (PO rt S σ0 m1 (Xa m1 st np up ups fp) (Xn m1 st np up ups) st fp done first xs) g s (rtRel σ0.own)) ∨
        (¬ OnceDone (word m.dmem (reg m .rdi)) m.dmem ∧
          Absorb.AtInit rt S Sr σ0 m1 (Xa m1 st np up ups fp) (Xn m1 st np up ups) st fp done first xs ka s)))
      ⟨m, Kraken.label! Sink.closureLabel⟩ := by
  have hS : Absorb.fsz ≤ S := Nat.le_trans (Nat.le_add_left _ _) hSr
  refine (eventually_accFrame (claim_prefixR (tr := step1Acc (prefixRd S m) (scratchRet m S) Host.exe)
    (fun _ _ h ↦ .single h) hpc hkc hpa hst hdm hdnw hpre hS (fun _ h ↦ h) fun _ h ↦ h)).bindR fun s8 ⟨hs, hsame8⟩ ↦ ?_
  rcases hs with hs | ⟨m1, ht, g, hA⟩
  · exact .done _ (.inl hs)
  have h := hpre m1 ht
  refine (eventually_accFrame (Absorb.c8_callR (liftL_call ht) hpa h hS hSr hA)).bindR fun s ⟨hs, hsame⟩ ↦ ?_
  have hp : reg m1 .rdi = word m.dmem (reg m .rdi) := ht.2.2.1
  have hsm : SameOutside m.dmem s.data.dmem (scratchRet m S) := fun q hq ↦ (hsame q hq).trans (hsame8 q hq)
  -- the `Once` word is off the stack
  have hw : wordOf s.data.dmem (reg m1 .rdi + BitVec.ofNat 64 mbOnce) 4 =
      wordOf m.dmem (reg m1 .rdi + BitVec.ofNat 64 mbOnce) 4 := by
    refine wordOf_congr fun i hi ↦ hsm _ fun hq ↦ ?_
    rw [add_ofNat_add] at hq
    exact (Absorb.p_mine h (i := mbOnce + i) (by unfold mbOnce; omega)).2.2.1
      (by unfold scratchRet at hq ⊢; rwa [Sink.rspOf_tail ht])
  rw [hp] at hw
  rcases hs with hs | ⟨g, hA⟩ | hi
  · exact .done _ (.inl hs)
  · obtain ⟨-, -, -, ⟨_, ⟨_, _⟩, -, -, ⟨⟨-, hl⟩, -⟩, -⟩, -⟩ := hA.p
    have ho : OnceDone (word m.dmem (reg m .rdi)) s.data.dmem := by
      rw [hp] at hl
      unfold off at hl
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hl
      exact hl
    exact .done _ (.inr ⟨m1, ht, hsm, .inl ⟨hw.symm.trans ho, g, hA⟩⟩)
  · obtain ⟨n, -, hpi0, hc, -⟩ := id hi
    have h3 : wordOf s.data.dmem (off (reg s.data .rdi) 16) 4 = 3 := hpi0.2.2.2.2.1.2
    rw [hc.rdi, hp] at h3
    unfold off at h3
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h3
    exact .done _ (.inr ⟨m1, ht, hsm, .inr
      ⟨fun ho ↦ absurd (ho.symm.trans (hw.symm.trans h3)) (by decide), hi⟩⟩)

/-- **Warm: from the closure's entry to the claim's `xchgb`**, or a stop for a block that is not `Absorb.Whole`, the
flags allocated at the entry: the program's own instructions, no `Once::call`, writing only the call's stack. -/
theorem claim_warm {kc ka : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hkc : Kraken.label! Sink.closureLabel = Host.addrOf kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hst : StackOk m S) (hdm : Mapped m.dmem (reg m .rdi) 8) (hdnw : NoWrap (reg m .rdi) 8)
    (hpre : ∀ m1, Sink.Tail m m1 → AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m1)
    (hS : Absorb.fsz ≤ S) (hwarm : OnceDone (word m.dmem (reg m .rdi)) m.dmem) :
    Eventually (step1Acc (prefixRd S m) (scratchRet m S) Host.exe)
      (fun s ↦ (AtStop s ∧ ¬ Absorb.Whole st first xs fp) ∨ ClaimAt rt S σ0 st np up ups fp done first xs ka m s)
      ⟨m, Kraken.label! Sink.closureLabel⟩ := by
  refine (claim_to_once (Sr := 0) hpc hkc hpa hst hdm hdnw hpre (by rwa [Nat.zero_add])).bindR fun s hs ↦ ?_
  rcases hs with hs | ⟨m1, ht, -, ⟨-, g, hA⟩ | ⟨hcold, -⟩⟩
  · exact .done _ (.inl hs)
  · exact (Absorb.c13_stepR (liftL_call ht) hpa (hpre m1 ht) hS hA).monoR fun _ h ↦
      h.imp_right fun h ↦ ⟨m1, ht, h⟩
  · exact (hcold hwarm).elim

/-- **At the claim's `xchgb` the flags' block is off the call's stack.** -/
theorem claimAt_heap {ka : Nat} {s : MachineState} (hs : ClaimAt rt S σ0 st np up ups fp done first xs ka m s)
    {q : BitVec 64} (hq : ∃ b ∈ merkleHeap (word m.dmem (reg m .rdi)) s.data.dmem, InRange b.1 b.2 q) :
    ¬ scratchRet m S q := by
  obtain ⟨m1, ht, g, hA⟩ := hs
  obtain ⟨⟨-, -, -, ⟨_, ⟨f, n⟩, -, -, hol, -, hfl, -⟩, -⟩, -⟩ := hA.p
  rw [ht.2.2.1] at hol
  obtain ⟨b, hb, hq⟩ := hq
  rw [heap_of_onceLock hol, List.mem_singleton] at hb
  subst hb
  have hq : InRange f n q := hq
  have h3 : ¬ scratchRet m1 S (f + BitVec.ofNat 64 (q - f).toNat) := (hfl _ hq).2.2.1
  rw [← eq_add_of_inRange hq] at h3
  unfold scratchRet at h3 ⊢
  rwa [Sink.rspOf_tail ht] at h3

end

/-! ## The representation along the run -/

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {first0 wt : Nat} {J : BitVec 64 → Prop}
  {M M' : DataMem} {s : DataMem × (Claim → MLoc)}

/-- **Memory with the same job's bytes represents the same state**, the job's bytes `J` with the builder's header. -/
theorem samePRep_frame (hJ : ∀ i < mbBytes, J (p + BitVec.ofNat 64 i))
    (h : samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt J (merkleHeap p) M s)
    (hk : ∀ q, JobByte J (merkleHeap p) M' q → M'.get? q = M.get? q) :
    samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt J (merkleHeap p) M' s := by
  obtain ⟨hq, d, hd, hO, ha⟩ := h
  have hH : merkleHeap p M' = merkleHeap p M := merkleHeap_reads (J := J) (fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := hdr_of_hdrW hq
    exact hJ i hi) M' M hk
  refine ⟨hq, d, hd, hO, fun q hb ↦ (hk q hb).trans (ha q ?_)⟩
  unfold JobByte at hb ⊢
  rwa [← hH]

/-- **With the flags allocated in the machine's memory, the allocation changes nothing in the model**, by any claim for
any task: the model's `Once` word is complete too. -/
theorem samePRep_warm (hJ : ∀ i < mbBytes, J (p + BitVec.ofNat 64 i))
    (h : samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt J (merkleHeap p) M s) (ho : OnceDone p M)
    (fa : DataMem → BitVec 64) (c : Claim) (t : Nat) : liftStep c (pstep cx p Arena fa t) s = s := by
  obtain ⟨-, d, hd, -, ha⟩ := h
  have hs : OnceDone p s.1 := hd.once_iff.mp
    ((hdr_words (cx := cx) (Arena := Arena) fun i hi ↦ (ha _ (.inl (hJ i hi))).symm).1.mpr ho)
  refine liftStep_self ?_
  unfold pstep preClaim; dsimp only; rw [ite_eq_left hs, ite_self]

/-- **An allocated flag in the machine's memory reads whether its block is begun in the model**, for each
configuration `x` that the model's state represents. -/
theorem samePRep_flag (hL : Layout p base uptr N cut Arena Free) (hJ : ∀ i < mbBytes, J (p + BitVec.ofNat 64 i))
    (h : samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt J (merkleHeap p) M s) (ho : OnceDone p M)
    {t : Nat} (ht : t < flagsLen p M) {d0 : DataMem} {f0 : Nat} {x : MerkleConf}
    (hR : RepP cx p base uptr N cut d0 Arena Free f0 s x) :
    M.get? (flagsPtr p M + BitVec.ofNat 64 t) = OutFlags x.2 t := by
  obtain ⟨-, d, hd, -, ha⟩ := h
  obtain ⟨o, pe, le, -⟩ := hdr_words (cx := cx) (p := p) (Arena := Arena) (d := M) (d' := d)
    fun i hi ↦ (ha _ (.inl (hJ i hi))).symm
  have hod : OnceDone p d := o.mpr ho
  have hos : OnceDone p s.1 := hd.once_iff.mp hod
  have hG : t < cx.G0 := by rw [← (len_of_onceP hL hR hos).2, ← hd.len_eq, le]; exact ht
  refine (ha _ (.inr ⟨_, mem_merkleHeap ho, ProverAsm.Runtime.inRange_add ht⟩)).trans
    (Eq.trans ?_ (flag_of_onceP hL hR hos hG))
  rw [← pe]
  exact hd.flags hod t (by rw [le]; exact ht)

end

/-! ## A call with the read bytes in its job -/

/-- **At the claim's `xchgb` for block `t`, memory represents the model's state `s1`**, the publication apart: the
flags are allocated, `t` is below their count, the machine is at an atomic access to flag `t`, and that flag is clear if
a configuration that `s1` represents has task `t` at its first step. -/
def ClaimRep [Host] (cx : Ctx) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData) (pin : JPins)
    (w : Nat) (s1 : DataMem × (Claim → MLoc)) (t : Nat) (s : MachineState) : Prop :=
  readPRep cx σ0 T sc lanes m0 pin w s.data.dmem s1 ∧ OnceDone (frameAt m0 1344) s.data.dmem ∧
    t < flagsLen (frameAt m0 1344) s.data.dmem ∧
    AtomicAt Host.exe [(flagsPtr (frameAt m0 1344) s.data.dmem + BitVec.ofNat 64 t, 1)] s ∧
    ∀ (d0 : DataMem) (f0 : Nat) (x : MerkleConf),
      RepP cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut d0
        (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) f0 s1 x → AtStart (x.2 t) →
      s.data.dmem.get? (flagsPtr (frameAt m0 1344) s.data.dmem + BitVec.ofNat 64 t) = some 0

section
variable [Host] {rt : Runtime} {S Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx}

/-- The builder's header is among the job's bytes. -/
theorem readJ_header : ∀ i < mbBytes, readJ m0 lanes pin (frameAt m0 1344 + BitVec.ofNat 64 i) :=
  fun i hi ↦ readJ_of_keepJ (merkleJ_hdr ⟨i, hi, rfl⟩)

end

end

#guard_axioms claim_to_once
#guard_axioms claim_warm
#guard_axioms samePRep_flag

end ProverAsm.Commit.X64.Keep
