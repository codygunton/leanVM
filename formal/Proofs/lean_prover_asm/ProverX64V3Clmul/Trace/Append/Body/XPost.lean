module

public import ProverX64V3Clmul.Trace.Append.Body.XRelease
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Runtime.Order
public import ProverAsm.Runtime.Ranges
public import ProverAsm.Runtime.DispatchRt

/-!
# What the `XOR` table's release reads, mapped at the wait's `out` (x86-64)

`XOut` reads three things at `out`: the guard's word at `F + 24` (one of the site's slots, `xwaitCtx`'s `[8, 24]`), the `Pool`'s 32 bytes
from `p + 536` (the dispatch lock, the result mutex and its poison byte, the panic payload), and `GLOBAL_PANIC_COUNT`. This module
derives that they are mapped at `out` from what `ClaimRunIn.dispatch` returns there, in its exact form: a state of the site's `I`
(`Quiet.Inv` of `xor_quiet`) and `DrainEnd` of the sequential view `m` of `drain`'s call, but for `LateFree`, with the
dispatch's own premises (`DispatchAt`), the claims' footprints (`Confined`) and the job's bytes (`JobOk`).

- `xpost_same`: a byte of the `Pool` off its counter and its counts, or of `GLOBAL_PANIC_COUNT`, is as at `m` at `out`. No
  claim writes it (`JobOk.writes`: not `Fixed`; `JobOk.off`: not `Barred`), and it is in none of `DrainEnd.run`'s exceptions:
  `drain`'s stack and the runtime's memory (`BarFix`), the counter and the counts (offsets), what the pool's threads write late
  (`PoolThere.late`, `PoolThere.apart`, the `Pool` and the workers' array apart as live blocks).
- `xpost_mapped`: the three are mapped at `out`: the `Pool`'s bytes and `GLOBAL_PANIC_COUNT` as at `m`, where they are not
  `RtMem` (`BarFix`), so mapped; the guard's word as at `m` (`Sat.slots`), mapped there (`SlotsOk`).

Only mapping (and, for these bytes, the value at `m`) is derived. Nothing says that workers finish, or that a side exit is not taken.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Quiet
open ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {job : Job} {cell : BitVec 64}
  {σ : RtState} {lines : Nat → BitVec 64 × Nat} {wp : BitVec 64} {o : MachineState} {m : MachineData}
  {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop}
  {eff : Claim → DataMem → DataMem} {W R : Claim → BitVec 64 → Prop} {Jb : BitVec 64 → Prop}

omit [Host] in
/-- A byte that no claim of the list writes is as it was. -/
theorem runClaims_off' (hc : Confined eff W R cell) {q : BitVec 64} :
    ∀ (cs : List Claim) (d : DataMem), (∀ c ∈ cs, ¬ W c q) → (runClaims eff cs d).get? q = d.get? q
  | [], _, _ => rfl
  | c :: cs, d, h => (runClaims_off' hc cs _ fun k hk ↦ h k (List.mem_cons_of_mem _ hk)).trans
      (hc.1 c d q (h c List.mem_cons_self))

/-- **A byte of the `Pool` off its counter and counts, or of `GLOBAL_PANIC_COUNT`, is as at `drain`'s call** at the wait's end. -/
theorem xpost_same (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop)
    (hc : Confined eff W R cell)
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) Jb R W)
    {d : DataMem} {σ' : RtState} {lines' : Nat → BitVec 64 × Nat}
    (hE : DrainEnd S T job 0 eff (LateFree σ wp T tbs) rt σ tbs off lines m { m with dmem := d } σ' lines')
    {q : BitVec 64}
    (hq : (InRange (reg m .rdi) poolBytes q ∧ ¬ InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∧
      ¬ Counts (reg m .rdi) q) ∨ InRange (addrOf globalPanicCountLabel) 8 q) :
    d.get? q = m.dmem.get? q ∧ ¬ RtMem σ T lines m.dmem q := by
  let D := dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem
  have hB := hA.pool (fun _ ↦ 0) m.dmem
  have hJ0 := hJ (fun _ ↦ 0) m.dmem
  have hT := hA.there.two
  have hla := hA.rtAt.2.1
  have hL := hA.there.live
  have hpnw : NoWrap (reg m .rdi) poolBytes := hA.pre.2.2.2.1
  have hwnw : NoWrap wp (workerBytes * T) := (hla.2.2 _ hL.2.1).2.1
  -- The workers' array's entries are its bytes; the `Pool` and the array are apart.
  have arrIn : ∀ {i : Nat} {q : BitVec 64}, i < T → InRange (wp + BitVec.ofNat 64 (workerBytes * i)) workerBytes q →
      InRange wp (workerBytes * T) q := fun {i q} hi h ↦ by
    have := hwnw
    unfold NoWrap workerBytes at this
    unfold InRange workerBytes at *
    bv_omega
  have hne : ((reg m .rdi, poolBytes) : BitVec 64 × Nat) ≠ (wp, workerBytes * T) := fun e ↦ by
    have := congrArg Prod.snd e
    simp only [workerBytes, poolBytes] at this
    omega
  -- The byte is `Fixed` or `Barred`, so no claim writes it, and it is off `drain`'s stack and the runtime's memory.
  have hFB : D.Fixed q ∨ D.Barred q := by
    rcases hq with ⟨hp, -⟩ | hg
    · exact .inr (.inl (.inl hp))
    · exact .inl (.inr (.inr (.inl hg)))
  have noW : ∀ c ∈ hE.run.choose, ¬ W c q := fun c hcs hw ↦ by
    obtain ⟨hj, hnf⟩ := hJ0.writes c q (hE.run.choose_spec.1.claimOf c hcs) hw
    rcases hFB with hf | hb
    · exact hnf hf
    · exact (hJ0.off q hj).2.2.1 hb
  have noScr : ¬ scratch m (S + drainFrame) q ∧ ¬ RtMem σ T lines m.dmem q := by
    rcases hFB with hf | hb
    · exact ⟨(hB.fix q hf).1, (hB.fix q hf).2.1⟩
    · exact ⟨(hB.bar q hb).1, (hB.bar q hb).2.2.1⟩
  have hpool : ∀ {q : BitVec 64}, InRange (reg m .rdi) poolBytes q → PoolMem (reg m .rdi) wp T m.dmem q := fun h ↦ ⟨hT, .inl h⟩
  refine ⟨(hE.run.choose_spec.2 q fun hw ↦ ?_).trans (runClaims_off' hc _ _ noW), noScr.2⟩
  rcases hw with hs | hcnt | hlf | ⟨hr, -⟩
  · exact noScr.1 hs
  · rcases hq with ⟨-, h1, h2⟩ | hg
    · rcases hcnt with h | h
      · exact h1 h
      · exact h2 h
    · have hin : InRange (reg m .rdi) poolBytes q := by
        have := hpnw
        unfold NoWrap poolBytes at this
        rcases hcnt with h | h | h
        · unfold InRange poolBytes poolCounter at *; bv_omega
        · unfold InRange poolBytes poolEntry at *; bv_omega
        · unfold InRange poolBytes poolExited at *; bv_omega
      exact (hA.there.apart q (hpool hin)).2 hg
  · rcases hlf with hlm | ⟨i, -, hi, harr⟩
    · have := hA.there.late hT q hlm
      rcases hq with ⟨hp, -⟩ | hg
      · exact this.1 hp
      · exact this.2.2.2 hg
    · have ha := arrIn hi harr
      rcases hq with ⟨hp, -⟩ | hg
      · exact live_apart_byte' hla hL.1 hL.2.1 hne hp ha
      · exact (hA.there.apart q ⟨hT, .inr (.inl ha)⟩).2 hg
  · exact noScr.2 hr
where
  /-- No byte is in two live blocks. -/
  live_apart_byte' {σ : RtState} {d : DataMem} (hla : LiveApart σ d) {b c : BitVec 64 × Nat}
      (hb : b ∈ σ.live) (hc : c ∈ σ.live) (hne : b ≠ c) {a : BitVec 64} (h1 : InRange b.1 b.2 a)
      (h2 : InRange c.1 c.2 a) : False :=
    ProverAsm.Runtime.not_inRange_both
      (ProverAsm.Runtime.pairwise_of_mem (fun x y h => by unfold Apart at h ⊢; omega) hla.2.1 hb hc hne)
      (hla.2.2 b hb).2.1 (hla.2.2 c hc).2.1 h1 h2

/-- **What `XOut` reads is mapped at the wait's `out`**: the guard's word at `F + 24` (`rspOf m + 8 + 24`), the `Pool`'s 32 bytes
from `p + 536` and `GLOBAL_PANIC_COUNT`, for the `XOR` site's `I` (`xor_quiet`) and what `ClaimRunIn.dispatch` returns there. -/
theorem xpost_mapped {k : Nat}
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m (xwaitCtx (reg m .rdi) m).Slot priv out J₀ I stop)
    (hc : Confined eff W R cell)
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m (xwaitCtx (reg m .rdi) m).Slot priv stop stk mem) Jb R W)
    {tab : List (Nat × AS)} {st : MachineState} (hI : Quiet.Inv (xwaitCtx (reg m .rdi) m) k tab st)
    (hE : ∃ σ' lines', DrainEnd S T job 0 eff (LateFree σ wp T tbs) rt σ tbs off lines m { m with dmem := st.data.dmem } σ'
      lines') :
    Mapped st.data.dmem (rspOf m + 8#64 + BitVec.ofNat 64 24) 8 ∧
      Mapped st.data.dmem (reg m .rdi + BitVec.ofNat 64 536) 32 ∧ Mapped st.data.dmem (addrOf globalPanicCountLabel) 8 := by
  obtain ⟨σ', lines', hE⟩ := hE
  have hpnw : NoWrap (reg m .rdi) poolBytes := hA.pre.2.2.2.1
  have mapOf : ∀ {q : BitVec 64}, st.data.dmem.get? q = m.dmem.get? q ∧ ¬ RtMem σ T lines m.dmem q →
      (st.data.dmem.get? q).isSome := fun {q} ⟨e, hr⟩ ↦ by
    rw [e]
    cases h : m.dmem.get? q with
    | none => exact absurd (.inr (.inl (by rw [h]; rfl))) hr
    | some _ => rfl
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨x, -, -, t, hs⟩ := hI
    have hq : (xwaitCtx (reg m .rdi) m).Slot (rspOf m + 8#64 + BitVec.ofNat 64 24 + BitVec.ofNat 64 i) :=
      ⟨24, by simp, inRange_off0 hi (by decide)⟩
    rw [hs.slots _ hq]
    exact (hA.slots (fun _ ↦ 0) m.dmem _ (.inl hq)).1
  · refine mapOf (xpost_same hA hc hJ hE (.inl ⟨?_, ?_, ?_⟩))
    · have := hpnw
      unfold NoWrap poolBytes at this
      unfold InRange poolBytes
      bv_omega
    · have := hpnw
      unfold NoWrap poolBytes at this
      unfold InRange poolCounter
      bv_omega
    · have := hpnw
      unfold NoWrap poolBytes at this
      unfold Counts InRange poolEntry poolExited
      bv_omega
  · exact mapOf (xpost_same hA hc hJ hE (.inr (inRange_off0 hi (by decide))))

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.xpost_same
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.xpost_mapped
