module

public import ProverAsm.Commit.X64.Keep.SegPub

/-!
# One sink call from the model's allocation to its claim's `xchgb`

The run of a sink call with the read bytes in its job, from the closure's entry to the claim's `xchgb`, no other call's
step in between, against the model's step `pstep` (`s1` is the model's state after it).

- Warm: the flags are allocated at the entry. Then `pstep` changes nothing (`samePRep_warm`), and the machine gets to
  the `xchgb` by its own instructions, without `Once::call` (`claim_warm`, `claim_warm_rep`).
- Cold: no flags at the entry. The machine gets to `Once::call` or a stop (`claim_cold_once`), and from the cut after
  that call to the `xchgb` or a stop, again by its own instructions (`claim_seg2_stack`, `claim_cold_rep`).
- `claim_to_once`: the part that both share. The `Once` word at the entry decides between them, since the run to there
  writes only the stack.
- `ClaimRep`: at the `xchgb` memory still represents `s1`: these steps write only the call's stack, and the job's
  bytes and the flags' block are off it (`claimAt_heap`, `samePRep_frame`). The flags are allocated, the access is to
  the flag of the call's block, and that flag is clear if the model has the block's task at its first step
  (`samePRep_flag`).
- `claim_cont_read`: the whole run, with at most one `Once::call`, on the cold path only. Its premises are those of
  `claim_pstep_read`.

`Absorb.init_tail` allows writes to the `OnceLock` too, so it does not give that memory stays as it was there.
`claim_seg2_stack` runs the same two parts at a smaller write set: `OnceInit.back_ret` writes nothing and
`Absorb.claim_tailR` only the stack.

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
  refine fun _ _ h ↦ Kraken.Effects.AllAcc.mono (fun q hq ↦ ?_) hsr h
  rcases hq with hq | hq | hq
  · exact .inl (hsr q hq)
  · rw [ht.2.2.1] at hq; exact .inr (.inr (.inl hq))
  · exact .inr (.inr (.inr hq))

/-- **From the closure's entry to `absorb`'s cut `c13`, or to its call of `OnceLock::initialize`**, or a stop, writing
only the call's stack. The `Once` word at the entry decides: `c13` if the flags are allocated there, else the call. -/
theorem claim_to_once {kc ka Sr : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hkc : Kraken.label! Sink.closureLabel = Host.addrOf kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hst : StackOk m S) (hdm : Mapped m.dmem (reg m .rdi) 8) (hdnw : NoWrap (reg m .rdi) 8)
    (hpre : ∀ m1, Sink.Tail m m1 → AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m1)
    (hSr : Sr + Absorb.fsz ≤ S) :
    Eventually (step1Acc (prefixRd S m) (scratchRet m S) Host.exe) (fun s ↦ AtStop s ∨ ∃ m1, Sink.Tail m m1 ∧
      SameOutside m.dmem s.data.dmem (scratchRet m S) ∧
      ((OnceDone (word m.dmem (reg m .rdi)) m.dmem ∧ ∃ g, AtF ka m1 Absorb.fsz σ0 S (Xa m1 st np up ups fp) Absorb.c13
          (PO rt S σ0 m1 (Xa m1 st np up ups fp) (Xn m1 st np up ups) st fp done first xs) g s (rtRel σ0.own)) ∨
        (¬ OnceDone (word m.dmem (reg m .rdi)) m.dmem ∧
          Absorb.AtInit rt S Sr σ0 m1 (Xa m1 st np up ups fp) (Xn m1 st np up ups) st fp done first xs ka s)))
      ⟨m, Kraken.label! Sink.closureLabel⟩ := by
  have hS : Absorb.fsz ≤ S := Nat.le_trans (Nat.le_add_left _ _) hSr
  refine (eventually_accFrame (claim_prefixR (tr := step1Acc (prefixRd S m) (scratchRet m S) Host.exe)
    (fun _ _ h ↦ h) hpc hkc hpa hst hdm hdnw hpre hS (fun _ h ↦ h) fun _ h ↦ h)).bindR fun s8 ⟨hs, hsame8⟩ ↦ ?_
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

/-- **Warm: from the closure's entry to the claim's `xchgb`**, or a stop, the flags allocated at the entry: the
program's own instructions, no `Once::call`, writing only the call's stack. -/
theorem claim_warm {kc ka : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hkc : Kraken.label! Sink.closureLabel = Host.addrOf kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hst : StackOk m S) (hdm : Mapped m.dmem (reg m .rdi) 8) (hdnw : NoWrap (reg m .rdi) 8)
    (hpre : ∀ m1, Sink.Tail m m1 → AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m1)
    (hS : Absorb.fsz ≤ S) (hwarm : OnceDone (word m.dmem (reg m .rdi)) m.dmem) :
    Eventually (step1Acc (prefixRd S m) (scratchRet m S) Host.exe)
      (fun s ↦ AtStop s ∨ ClaimAt rt S σ0 st np up ups fp done first xs ka m s)
      ⟨m, Kraken.label! Sink.closureLabel⟩ := by
  refine (claim_to_once (Sr := 0) hpc hkc hpa hst hdm hdnw hpre (by rwa [Nat.zero_add])).bindR fun s hs ↦ ?_
  rcases hs with hs | ⟨m1, ht, -, ⟨-, g, hA⟩ | ⟨hcold, -⟩⟩
  · exact .done _ (.inl hs)
  · exact (Absorb.c13_stepR (liftL_call ht) hpa (hpre m1 ht) hS hA).monoR fun _ h ↦
      h.imp_right fun h ↦ ⟨m1, ht, h⟩
  · exact (hcold hwarm).elim

/-- **Cold: from the closure's entry through one `Once::call`**, or to a stop, no flags allocated at the entry:
`claim_seg1_kept`, which cannot get to the `xchgb` before that call. -/
theorem claim_cold_once {kc ka ki kf Sc : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hkc : Kraken.label! Sink.closureLabel = Host.addrOf kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf)
    (hst : StackOk m S) (hdm : Mapped m.dmem (reg m .rdi) 8) (hdnw : NoWrap (reg m .rdi) 8)
    (hpre : ∀ m1, Sink.Tail m m1 → AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m1)
    (hb : rt.budget ≤ Sc) (hσ : rt.pre σ0) (hSc : OnceInit.initStack Sc + Absorb.fsz ≤ S)
    (hcold : ¬ OnceDone (word m.dmem (reg m .rdi)) m.dmem)
    (hRd : ∀ q, callRd S m q → Rd q) (hWr : ∀ q, callWr S m q → Wr q) :
    Eventually (step1In Host.exe Rd Wr) (fun s ↦ AtStop s ∨
      OnceCallIn Host.exe rt Rd Wr s fun s' ↦ AtStop s' ∨
        (ClaimCut rt S Sc σ0 st np up ups fp done first xs ka ki m s' ∧
          KeptCut (word m.dmem (reg m .rdi)) S σ0 m s'.data.dmem)) ⟨m, Kraken.label! Sink.closureLabel⟩ := by
  refine ((claim_to_once hpc hkc hpa hst hdm hdnw hpre hSc).of_imp fun _ _ h ↦ step1Acc_iff.mp
    (Kraken.Effects.AllAcc.mono (fun q hq ↦ hRd q (.inr (.inl hq))) (fun q hq ↦ hWr q (.inl hq)) h)).bindR
    fun s hs ↦ ?_
  rcases hs with hs | ⟨m1, ht, hsm, ⟨hwarm, -⟩ | ⟨-, n, hl, hpi0, hc, hres⟩⟩
  · exact .done _ (.inl hs)
  · exact (hcold hwarm).elim
  obtain ⟨mi, pc⟩ := s
  subst hl
  obtain ⟨hW, hR⟩ := call_sets (S := S) ht
  have h := hpre m1 ht
  have hsr : ∀ q, scratchRet m1 S q → scratchRet m S q := fun q hq ↦ by
    unfold scratchRet at hq ⊢; rwa [Sink.rspOf_tail ht] at hq
  have hmi : ∀ q, ¬ scratchRet m S q → mi.dmem.get? q = m.dmem.get? q := fun q hq ↦ hsm q hq
  have hrdi : reg mi .rdi = word m.dmem (reg m .rdi) + BitVec.ofNat 64 mbFlagsPtr := by
    rw [hc.rdi, ht.2.2.1]; rfl
  obtain ⟨hW', hR'⟩ := Absorb.once_init_in (Absorb.apre_rt h) hSc hc
  refine (OnceInit.once_init_to hpi hpi0 fun _ _ h ↦ step1Acc_iff.mp (Kraken.Effects.AllAcc.mono
    (fun q hq ↦ hRd q (hR q (hR' q hq))) (fun q hq ↦ hWr q (hW q (hW' q hq))) h)).monoR fun s hs ↦ ?_
  rcases hs with ⟨hn, -⟩ | ⟨-, a, hl, hret⟩
  · exact (hn rfl).elim
  refine .inr (Absorb.onceCallIn_mono (fun q hq ↦ hRd q (hR q (hR' q hq))) (fun q hq ↦ hWr q (hW q (hW' q hq)))
    (fun s' hs' ↦ ?_) (OnceInit.once_call_in (Once.closure_specIn hpf hb) hσ hpi0 a hl))
  refine hs'.symm.imp_right fun hs' ↦ ⟨⟨m1, ht, n, mi, hc, hpi0, .of_ret hpi0 a hret hs', hres⟩, hcold,
    fun q h1 h2 h3 h4 ↦ ?_⟩
  refine (callRet_same hpi0 a hs' (fun hs ↦ h1 (hsr q (Finish.callee_stack (Absorb.apre_rt h) hSc hc.rsp hs).1)) h2
    (by rw [hmi q h1]; exact h3) (by rw [hrdi]; exact h4)).trans (hmi q h1)

/-- **Cold: from the cut after `Once::call` to the claim's `xchgb`**, or a stop, writing only the call's stack
(`claim_seg2` with the smaller write set): `initialize`'s last block writes nothing, `absorb`'s checks the stack. -/
theorem claim_seg2_stack {ka ki Sc : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpre : ∀ m1, Sink.Tail m m1 → AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m1)
    (hS : OnceInit.initStack Sc + Absorb.fsz ≤ S) {s : MachineState}
    (hs : ClaimCut rt S Sc σ0 st np up ups fp done first xs ka ki m s) :
    Eventually (step1Acc (callRd S m) (scratchRet m S) Host.exe)
      (fun s ↦ AtStop s ∨ ClaimAt rt S σ0 st np up ups fp done first xs ka m s) s := by
  obtain ⟨m1, ht, n, mi, hc, hpi0, hbk, hres⟩ := hs
  have h := hpre m1 ht
  have hR := (call_sets (S := S) ht).2
  have hR' := (Absorb.once_init_in (Absorb.apre_rt h) hS hc).2
  refine (OnceInit.back_ret hpi (ProverX64V3Clmul.Runtime.StackOk.mono hpi0.1.1 (Nat.zero_le _)) hbk.1 hbk.2.1
    (hbk.ret_byte hpi0)).thenR (fun _ _ h ↦ Kraken.Effects.AllAcc.mono
      (fun q hq ↦ hR q (hR' q (.inl (.inl (scratchRet_ret hq))))) (fun _ h ↦ h.elim) h)
    fun s' ⟨h1, h2, h3, h4, h5⟩ ↦ ?_
  obtain ⟨g, hA⟩ := hres s' (hbk.ret_of h1 h2 h3 h4 h5)
  exact (Absorb.claim_tailR (fun s P h ↦ Kraken.Effects.AllAcc.mono (fun q hq ↦ .inr (.inl hq)) (fun _ h ↦ h)
    (liftL_call ht s P h)) hpa h (Nat.le_trans (Nat.le_add_left _ _) hS) (.inl hA)).monoR fun _ h ↦
      h.imp_right fun h ↦ ⟨m1, ht, h⟩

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

/-- **From memory `d` that represents `s1`, a run that wrote only the call's stack is at the `xchgb` with memory that
represents `s1`** (`ClaimRep`), for the block of the call's rows. The builder is that of the configuration `x` which
the memory at the call's entry represents. -/
theorem claimAt_rep (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg) {a : BitVec 64} {w : Nat} {σ₀ : RtState} {k first ka : Nat} {xs : List K}
    {m : MachineData} (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hword : word m.dmem (reg m .rdi) = frameAt m0 1344)
    (hpre : Sink.SinkCallPre rt Ss (keepSink m0) (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) σ₀ k first xs m) {d0 : DataMem} {x : MerkleConf}
    (hRep : Rep cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut d0
      (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) 0 (m.dmem, canonLs x.2) x)
    {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {s1 : DataMem × (Claim → MLoc)} {d : DataMem}
    (hM : readPRep cx σ0 T sc lanes m0 pin w d s1) {s : MachineState}
    (hk : SameOutside d s.data.dmem (scratchRet m Ss))
    (hs : ClaimAt rt Ss σ₀ x.1 pin.np pin.up pin.ups fp done first xs ka m s) :
    ClaimRep cx σ0 T sc lanes m0 pin w s1 (first / 2 ^ cx.sh.b) s := by
  obtain ⟨-, -, -, -, -, -, ⟨hxs, -⟩, -, -, -, -, hsJ, -⟩ := hpre
  -- the job's bytes and the flags' block are off the stack
  have hrep : readPRep cx σ0 T sc lanes m0 pin w s.data.dmem s1 :=
    samePRep_frame (J := readJ m0 lanes pin) readJ_header hM fun q hq ↦ hk q fun hq' ↦ by
      rcases hq with hj | hb
      · exact hsJ q hq' hj
      · exact claimAt_heap hs (by rw [hword]; exact hb) hq'
  obtain ⟨m1, ht, g, hX⟩ := hs
  obtain ⟨ho, hlt, hat⟩ := xchg_flag_read h hcx hRep hxs hpa (p := frameAt m0 1344) (ht.2.2.1.trans hword) hX
  exact ⟨hrep, ho, hlt, hat, fun _ _ _ hR hst ↦ (samePRep_flag (J := readJ m0 lanes pin) (layout_of_pin h hS hps)
    readJ_header hrep ho hlt hR).trans (by simp [OutFlags, hst])⟩

/-- **A warm call, against the model**: the flags are allocated in the memory at the call's entry, which represents
`s0`. Then the model's allocation changes nothing (`s1 = s0`), and from the closure's entry, each step one instruction
within `Rd` and `Wr`, the machine gets to a stop or to the claim's `xchgb`, its memory representing `s1`. `hRep` and
`hA` fix the builder `x.1` that memory represents: `apreW_of_sinkCall` gives them. -/
theorem claim_warm_rep {kc ka : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hR : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg) {a : BitVec 64} (hSs : Absorb.fsz ≤ Ss) {w : Nat} {σ σ₀ : RtState}
    {k first : Nat} {xs : List K} {m : MachineData}
    (hpre : Sink.SinkCallPre rt Ss (keepSink m0) (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) σ k first xs m)
    (hsees : SinkSees rt Ss (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) xs σ₀ m m.dmem)
    (hlive : ∀ r ∈ (pinRegions lanes m0 pin).tail, r ∈ σ₀.live) {d0 : DataMem} {x : MerkleConf}
    (hRep : Rep cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut d0
      (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) 0 (m.dmem, canonLs x.2) x)
    {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
    (hA : ∀ m1, Sink.Tail m m1 → AbsorbPreW rt Ss lanes σ₀ x.1 pin.np pin.up pin.ups fp done first xs m1)
    {s0 : DataMem × (Claim → MLoc)} (hM : readPRep cx σ0 T sc lanes m0 pin w m.dmem s0) (c : Claim)
    (hwarm : OnceDone (frameAt m0 1344) m.dmem)
    {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, callRd Ss m q → Rd q) (hWr : ∀ q, callWr Ss m q → Wr q) :
    liftStep c (pstep cx (frameAt m0 1344) (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) (first / 2 ^ cx.sh.b)) s0 =
        s0 ∧
      Eventually (step1In Host.exe Rd Wr) (fun s ↦ AtStop s ∨
        (ClaimAt rt Ss σ₀ x.1 pin.np pin.up pin.ups fp done first xs ka m s ∧
          ClaimRep cx σ0 T sc lanes m0 pin w (liftStep c (pstep cx (frameAt m0 1344)
            (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) (first / 2 ^ cx.sh.b)) s0) (first / 2 ^ cx.sh.b) s))
        ⟨m, (keepSink m0).entry⟩ := by
  have hpre := sinkCallPre_sees hpre hsees
  have hI := claimImage_of_read h hR hpre hlive
  have hrdi : reg m .rdi = frameAt m0 296 := hpre.2.1
  have hword : word m.dmem (reg m .rdi) = frameAt m0 1344 := by rw [hrdi]; exact hI.env
  have he : liftStep c (pstep cx (frameAt m0 1344) (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a)
      (first / 2 ^ cx.sh.b)) s0 = s0 := samePRep_warm (J := readJ m0 lanes pin) readJ_header hM hwarm _ c _
  refine ⟨he, ?_⟩
  rw [he]
  refine ((eventually_accFrame (claim_warm hpc (hpc.label (j := 0) rfl) hpa hpre.1.1 (by rw [hrdi]; exact hI.envm)
    (by rw [hrdi]; exact noWrap_slot h (by decide) (by decide)) hA hSs (by rw [hword]; exact hwarm))).of_imp
      fun _ _ h' ↦ step1Acc_iff.mp (Kraken.Effects.AllAcc.mono (fun q hq ↦ hRd q (.inr (.inl hq)))
        (fun q hq ↦ hWr q (.inl hq)) h')).monoR fun s ⟨hs, hk⟩ ↦ hs.imp_right fun hs ↦ ⟨hs, ?_⟩
  exact claimAt_rep h hS hps hcx hpa hword hpre hRep hM hk hs

/-- **A cold call after its `Once::call`, against the model**: from the cut (`ClaimCut`), its memory representing
`s1`, each step one instruction within `Rd` and `Wr`, the machine gets to a stop or to the claim's `xchgb`, its memory
still representing `s1`. `claimCut_pstep` gives `hM` at the cut, from `KeptCut`, for `s1` the model's state after its
allocation. `hRep` and `hA` are as in `claim_warm_rep`. -/
theorem claim_cold_rep {ka ki Sc : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hR : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg) {a : BitVec 64} (hSs : OnceInit.initStack Sc + Absorb.fsz ≤ Ss) {w : Nat}
    {σ σ₀ : RtState} {k first : Nat} {xs : List K} {m : MachineData}
    (hpre : Sink.SinkCallPre rt Ss (keepSink m0) (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) σ k first xs m)
    (hsees : SinkSees rt Ss (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) xs σ₀ m m.dmem)
    (hlive : ∀ r ∈ (pinRegions lanes m0 pin).tail, r ∈ σ₀.live) {d0 : DataMem} {x : MerkleConf}
    (hRep : Rep cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut d0
      (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) 0 (m.dmem, canonLs x.2) x)
    {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
    (hA : ∀ m1, Sink.Tail m m1 → AbsorbPreW rt Ss lanes σ₀ x.1 pin.np pin.up pin.ups fp done first xs m1)
    {s : MachineState} (hs : ClaimCut rt Ss Sc σ₀ x.1 pin.np pin.up pin.ups fp done first xs ka ki m s)
    {s1 : DataMem × (Claim → MLoc)} (hM : readPRep cx σ0 T sc lanes m0 pin w s.data.dmem s1)
    {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, callRd Ss m q → Rd q) (hWr : ∀ q, callWr Ss m q → Wr q) :
    Eventually (step1In Host.exe Rd Wr) (fun s ↦ AtStop s ∨
      (ClaimAt rt Ss σ₀ x.1 pin.np pin.up pin.ups fp done first xs ka m s ∧
        ClaimRep cx σ0 T sc lanes m0 pin w s1 (first / 2 ^ cx.sh.b) s)) s := by
  have hpre := sinkCallPre_sees hpre hsees
  have hI := claimImage_of_read h hR hpre hlive
  have hrdi : reg m .rdi = frameAt m0 296 := hpre.2.1
  have hword : word m.dmem (reg m .rdi) = frameAt m0 1344 := by rw [hrdi]; exact hI.env
  refine ((eventually_accFrame (claim_seg2_stack hpa hpi hA hSs hs)).of_imp fun _ _ h' ↦ step1Acc_iff.mp
    (Kraken.Effects.AllAcc.mono hRd (fun q hq ↦ hWr q (.inl hq)) h')).monoR fun s' ⟨hs', hk⟩ ↦
      hs'.imp_right fun hs' ↦ ⟨hs', ?_⟩
  exact claimAt_rep h hS hps hcx hpa hword hpre hRep hM hk hs'

/-- **One sink call from its first model step to its claim's `xchgb`**, from the premises of `claim_pstep_read`, no
other call's step in between. `s1` is the model's state after the allocation for the call's block. From the closure's
entry, each step one instruction within `Rd` and `Wr`, the machine gets to a stop, or

- with the flags allocated at the entry (warm), to the claim's `xchgb`, without `Once::call`; there `s1` is `s0`;
- with none there (cold), to a state from which one `Once::call` ends in a stop or at the cut, memory representing `s1`,
  and from the cut, again by single instructions, to a stop or to the claim's `xchgb`.

At the `xchgb` memory represents `s1`, and the access is to the flag of the call's block (`ClaimRep`). -/
theorem claim_cont_read {kc ka ki kf Sc : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hR : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg) {a : BitVec 64}
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i))
    (hb : rt.budget ≤ Sc) (hSs : OnceInit.initStack Sc + Absorb.fsz ≤ Ss) {w : Nat} {σ σ₀ : RtState} {k first : Nat}
    {xs : List K} {m : MachineData}
    (hpre : Sink.SinkCallPre rt Ss (keepSink m0) (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) σ k first xs m)
    (hsees : SinkSees rt Ss (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) xs σ₀ m m.dmem)
    (hlive : ∀ r ∈ (pinRegions lanes m0 pin).tail, r ∈ σ₀.live)
    {s0 : DataMem × (Claim → MLoc)} (hM : readPRep cx σ0 T sc lanes m0 pin w m.dmem s0) (c : Claim)
    {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, callRd Ss m q → Rd q) (hWr : ∀ q, callWr Ss m q → Wr q) :
    ∃ d0 x, Rep cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut d0
        (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) 0 (m.dmem, canonLs x.2) x ∧
      AtStart (x.2 (first / 2 ^ cx.sh.b)) ∧
      let p := frameAt m0 1344
      let t := first / 2 ^ cx.sh.b
      let s1 := liftStep c (pstep cx p (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) t) s0
      let AtX := fun s : MachineState ↦
        ClaimAt rt Ss σ₀ x.1 pin.np pin.up pin.ups (flagsOf p m.dmem) (flagsDone p m.dmem) first xs ka m s ∧
          ClaimRep cx σ0 T sc lanes m0 pin w s1 t s
      let Cut := fun s : MachineState ↦
        ClaimCut rt Ss Sc σ₀ x.1 pin.np pin.up pin.ups (flagsOf p m.dmem) (flagsDone p m.dmem) first xs ka ki m s ∧
          KeptCut p Ss σ₀ m s.data.dmem ∧ readPRep cx σ0 T sc lanes m0 pin w s.data.dmem s1
      (OnceDone p m.dmem → s1 = s0) ∧
        Eventually (step1In Host.exe Rd Wr) (fun s ↦ AtStop s ∨ (OnceDone p m.dmem ∧ AtX s) ∨
          (¬ OnceDone p m.dmem ∧ OnceCallIn Host.exe (rt.at σ₀) Rd Wr s fun s' ↦ AtStop s' ∨
            (Cut s' ∧ Eventually (step1In Host.exe Rd Wr) (fun s ↦ AtStop s ∨ AtX s) s')))
          ⟨m, (keepSink m0).entry⟩ := by
  have hpre' := sinkCallPre_sees hpre hsees
  have hI := claimImage_of_read h hR hpre' hlive
  obtain ⟨d0, x, hRep, hst, hA⟩ := apreW_of_sinkCall h hS hps hcx (sinkCallPre_keep hpre') hI
  have hrdi : reg m .rdi = frameAt m0 296 := hpre'.2.1
  have hword : word m.dmem (reg m .rdi) = frameAt m0 1344 := by rw [hrdi]; exact hI.env
  refine ⟨d0, x, hRep, hst, fun ho ↦ samePRep_warm (J := readJ m0 lanes pin) readJ_header hM ho _ c _, ?_⟩
  by_cases ho : OnceDone (frameAt m0 1344) m.dmem
  · exact (claim_warm_rep hpc hpa h hS hR hps hcx (Nat.le_trans (Nat.le_add_left _ _) hSs) hpre hsees hlive hRep hA hM c
      ho hRd hWr).2.monoR fun _ hs ↦ hs.imp_right fun hs ↦ .inl ⟨ho, hs⟩
  refine (claim_cold_once (rt := rt.at σ₀) hpc (hpc.label (j := 0) rfl) hpa hpi hpf hpre'.1.1
    (by rw [hrdi]; exact hI.envm) (by rw [hrdi]; exact noWrap_slot h (by decide) (by decide)) hA hb rfl hSs
    (by rw [hword]; exact ho) hRd hWr).monoR fun s hs ↦ ?_
  refine hs.imp_right fun hs ↦ .inr ⟨ho, Absorb.onceCallIn_mono (fun _ h ↦ h) (fun _ h ↦ h) (fun s' hs' ↦ ?_) hs⟩
  refine hs'.imp_right fun ⟨hc, hk⟩ ↦ ?_
  rw [hword] at hk
  obtain ⟨-, h2, -⟩ := claimCut_pstep h hS hps hcx hfa ⟨hrdi, hI.env⟩ hpre' rfl hA hM hc hk c
  exact ⟨⟨hc, hk, h2⟩, claim_cold_rep hpa hpi h hS hR hps hcx hSs hpre hsees hlive hRep hA hc h2 hRd hWr⟩

end

end

#guard_axioms claim_to_once
#guard_axioms claim_warm
#guard_axioms claim_cold_once
#guard_axioms claim_seg2_stack
#guard_axioms samePRep_flag
#guard_axioms claim_warm_rep
#guard_axioms claim_cold_rep
#guard_axioms claim_cont_read

end ProverAsm.Commit.X64.Keep
