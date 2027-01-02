module

public import ProverAsm.Contract.Commit.TransformOnce
public import ProverAsm.Contract.Commit.MerkleComposes
public import ProverAsm.Runtime.LibcWitness.Steps
public import ProverAsm.Runtime.SegQuiet
import ProverAsm.Heavy

/-!
# A sink whose code is one `ret`

`transform_once` takes much of its sink. The witness for its premises needs a sink whose code is in the program of
each host that has `transform`. One `ret` of `transform`'s own code is such a sink: it does nothing.

The job still has bytes and a heap. Its invariant and each block's `Pre` say that the 8 bytes at `a` are data memory,
and its heap is one block `b`. So no clause that speaks of them is vacuous.

- `retJob_steps`, `retJob_composes`: the job's laws.
- `ret_spec`: the sink's contract (`SinkSpec`).
- `ret_admissible`: the trusted `SinkAdmissible`, on its branch without a race.
- `ret_admissibleOnce`: `SinkAdmissibleOnce`, from the code: each block is one segment, the `ret`.
-/

namespace ProverAsm.Witness.RetSink

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness (retq_step)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit
open ProverAsm.Contract.Commit.Merkle (patch get?_patch)

@[expose] public section

/-! ## The job -/

/-- The job: its bytes are the 8 at `a`, its `Fresh` is `F`, its calls change nothing. -/
def retJob (a : BitVec 64) (F : BitVec 64 → Prop) : SinkJob where
  Inv d := Mapped d a 8
  Done _ _ := False
  Fits _ _ _ _ := True
  eff _ _ d := d
  Same d d' := ∀ q, ¬ F q → d.get? q = d'.get? q
  Pre _ _ d := Mapped d a 8
  Fresh := F

/-- Its bytes. -/
def retJ (a : BitVec 64) (q : BitVec 64) : Prop := InRange a 8 q

/-- Its heap: the block `b`. -/
def retH (b : BitVec 64 × Nat) (_ : DataMem) : List (BitVec 64 × Nat) := [b]

/-- The sink: its data at `x`, its vtable at `vt`, its code at `e`. -/
abbrev retSink (x vt : BitVec 64) (e : Int64) : Sink := ⟨x, vt, e⟩

end

public section

section
variable {a : BitVec 64} {F : BitVec 64 → Prop} {b : BitVec 64 × Nat}

theorem mapped_in {d : DataMem} {x q : BitVec 64} {n : Nat} (h : Mapped d x n) (hq : InRange x n q) :
    (d.get? q).isSome := by
  have := h _ hq
  rwa [← ProverAsm.Runtime.eq_add_of_inRange hq] at this

theorem mapped_same {d d' : DataMem} (hF : ∀ q, retJ a q → ¬ F q) (h : (retJob a F).Same d d') (hm : Mapped d a 8) :
    Mapped d' a 8 := fun i hi => by
  rw [← h _ (hF _ (ProverAsm.Runtime.inRange_add hi))]
  exact hm i hi

theorem mapped_agree {d d' : DataMem} (h : AgreeJH (retJ a) (retH b) d d') (hm : Mapped d a 8) : Mapped d' a 8 :=
  fun i hi => by
    rw [← h _ (.inl (ProverAsm.Runtime.inRange_add hi))]
    exact hm i hi

theorem retJob_steps : (retJob a F).Steps :=
  fun _ _ _ _ _ hI _ _ _ => ⟨hI, fun _ h => h, fun _ _ _ _ => ⟨fun h => h, fun _ h => h, fun h => h⟩⟩

/-- **The calls compose**: with no change of memory, two orders differ on `F` alone. -/
theorem retJob_composes (hF : ∀ q, retJ a q → ¬ F q) : (retJob a F).Composes (retJ a) (retH b) where
  refl _ _ _ := rfl
  symm _ _ h q hq := (h q hq).symm
  writes _ _ _ _ _ := rfl
  heap _ _ _ _ h := .inl h
  mapped _ _ hI hp := mapped_in hI hp
  inv _ _ := mapped_agree
  invSame _ _ := mapped_same hF
  notDone _ _ _ _ h := h
  notDoneSame _ _ _ _ h := h
  fits _ _ _ _ _ _ _ := trivial
  fitsSame _ _ _ _ _ _ _ := trivial
  pre _ _ h _ _ := mapped_agree h
  preSame _ _ h _ _ := mapped_same hF h
  step G F' _ _ m e m' _ _ _ h1 h2 := by
    classical
    obtain ⟨d1, hs1, ho1⟩ := h1
    obtain ⟨d2, hs2, ho2⟩ := h2
    refine ⟨patch e m' F, fun q hq => ?_, fun q hq => ?_⟩
    · rw [get?_patch, ite_eq_right hq]
      rfl
    · have hG : ¬ G q := fun h => hq (.inl ⟨h, fun ⟨_, hb, hn, _⟩ => hn hb⟩)
      have hF' : ¬ F' q := fun h => hq (.inr h)
      rw [get?_patch]
      split
      · rfl
      · rename_i h
        rw [ho2 q hF', hs2 q h]
        exact (ho1 q hG).trans (hs1 q h)

/-! ## The trusted steps -/

theorem claimEff_same {be : Nat → DataMem → DataMem} (hb : ∀ i d, be i d = d) (c : Claim) (d : DataMem) :
    claimEff be c d = d := by
  unfold claimEff
  generalize List.range' c.start (c.stop - c.start) = l
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldl_cons, hb, ih]

/-- **The sink's calls are admissible**: they write nothing, so no two of them race. -/
theorem ret_admissible [Host] {exe : Executable} {rt : Runtime} {Ss : Nat} {sink : Sink} {j : SinkJob}
    {first k : Nat} {blk : Nat → List K} {σ : RtState} {T : Nat} {sc : Scratches} {cell : BitVec 64}
    {be : Nat → DataMem → DataMem} {Pre : DataMem → Prop} {Ready : Claim → DataMem → Prop} {Free : BitVec 64 → Prop}
    {rs : List (BitVec 64 × Nat)} {n : Nat} (hb : ∀ i d, be i d = d) (hF : ∀ q, retJ a q → ¬ F q)
    (hC : ∀ q, retJ a q → ¬ Free q) (hJ : ∀ q, retJ a q → OffRt σ T sc.tbs sc.off sc.lines q)
    (hR : ∀ c d d', Ready c d → (Mapped d a 8 → Mapped d' a 8) → Ready c d') :
    SinkAdmissible exe rt Ss sink j first k blk σ T sc cell be (retJob a F).Same Pre (retJob a F).Inv (retJ a) (retH b)
      Ready Free rs n := by
  have hfree : ∀ {d d' : DataMem}, KeptOff Free d d' → Mapped d a 8 → Mapped d' a 8 := fun hk hm i hi =>
    hk _ (hC _ (ProverAsm.Runtime.inRange_add hi)) (hm i hi)
  refine ⟨fun _ _ => False, F, fun _ _ => False, fun _ _ => False,
    ⟨fun _ _ _ => rfl, fun _ _ h q hq => (h q hq).symm, fun _ _ _ h h' q hq => (h q hq).trans (h' q hq),
      fun c d d' h => ?_, fun _ _ h q _ _ hq => h q hq⟩,
    ⟨fun c d q _ => ?_, fun _ _ _ _ _ h => h.elim, fun _ _ _ => ⟨id, id⟩⟩, fun _ _ h => h.elim,
    fun d d' hI hk _ i hi => hk _ (hI i hi), fun _ _ => mapped_same hF,
    fun c d d' h hr => hR c d d' hr (mapped_same hF h),
    ⟨fun _ _ hI hk _ => hfree hk hI, fun c d d' hr hk _ => hR c d d' hr (hfree hk), fun c d d' hs q hq => ?_⟩, hJ,
    fun _ _ h => h.elim, .inl ⟨fun _ => False, fun _ _ h => h, fun _ _ _ _ h => h.elim, fun _ h => h.elim,
      fun c c' _ d => ?_, fun c d d' hr hk _ => hR c d d' hr fun hm i hi => hk _ (hm i hi)⟩⟩
  · rw [claimEff_same hb, claimEff_same hb]
    exact h
  · rw [claimEff_same hb]
  · rw [claimEff_same hb, claimEff_same hb]
    exact (hs q hq).symm
  · rw [claimEff_same hb, claimEff_same hb, claimEff_same hb, claimEff_same hb]
    exact fun _ _ => rfl

end

/-! ## The code -/

section
variable [Host] {k : Nat}

/-- The directive `ret`. -/
abbrev retD : Directive := .instr (.regular .W64 .W64 .ret)

/-- The state after the `ret`. -/
abbrev afterRet (m : MachineData) : MachineData := { m with regs := m.regs.set64 .rsp (rspOf m + 8) }

omit [Host] in
theorem afterRet_rsp (m : MachineData) : rspOf (afterRet m) = rspOf m + 8#64 := by
  show (m.regs.set64 .rsp (rspOf m + 8)).get64 .rsp = _
  exact get64_set64_self _ _ _

omit [Host] in
theorem afterRet_saved (m : MachineData) (r : Reg64) (h : calleeSaved r = true) :
    (afterRet m).regs.get64 r = m.regs.get64 r := by
  refine get64_set64_ne _ _ fun e => ?_
  subst e
  exact absurd h (by decide)

/-- **The sink's contract.** -/
theorem ret_spec {rt : Runtime} {S : Nat} {x vt a : BitVec 64} {F : BitVec 64 → Prop} {b : BitVec 64 × Nat}
    (hk : Host.prog[k]? = some retD) :
    SinkSpec rt S (retSink x vt (Host.addrOf k)) (retJob a F) (retJ a) (retH b) := by
  rintro σ _ first xs m ⟨hpre, -, -, -, -, -, -, -, -, hdf, -, -, -, hlive, -⟩
  obtain ⟨hs, hinv, hla, -, hg, -⟩ := hpre
  have hslot : Mapped m.dmem (rspOf m) 8 := fun i hi => by
    have := hs.2.2 (S + i) (by omega)
    rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S + i) = rspOf m + BitVec.ofNat 64 i by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this
  refine NativeRustcX64.Eventually.bind (Kraken.Effects.AllAcc.step1 (step1Acc_iff.mpr (retq_step (Rd := fun _ => True) (Wr := fun _ => False)
    (post := fun st => st = ⟨afterRet m, retOf m⟩) hk hslot hs.2.1 (fun _ _ => trivial) rfl))) fun st h =>
      .done _ (.inl ?_)
  subst h
  exact ⟨rfl, afterRet_rsp m, ⟨σ, ⟨m.dmem, fun _ _ => rfl, fun _ _ => rfl⟩, ⟨hinv, hla, hg⟩, fun _ h => h, hlive,
    fun _ h => .inl h, fun _ h hn => absurd h hn, fun _ h => .inl h, fun _ h => h, fun _ h hn => absurd h hn,
    fun _ _ => rfl, rfl, rfl⟩, ⟨afterRet_saved m, fun _ _ h => h⟩, hdf, fun _ _ h => h⟩

/-- **The boundaries of a call**: `0` at the `ret`, `1` after it. -/
structure At (rt : Runtime) (S T : Nat) (a : BitVec 64) (F : BitVec 64 → Prop) (b : BitVec 64 × Nat)
    (Base : BitVec 64 × Nat → Prop) (H0 : List (BitVec 64 × Nat)) (k n : Nat) (m0 : MachineData) (i : Nat) (γ : Ghost)
    (on : Option OnceRun) (st : MachineState) (s : DataMem) : Prop where
  ghost : GhostOk rt T γ st.data.dmem
  job : ∀ q, JobByte (retJ a) (retH b) st.data.dmem q → st.data.dmem.get? q = s.get? q
  known : ∀ x, HeldBlock T γ x → Base x ∨ x = b
  old : ∀ x ∈ H0, x = b
  idle : on = none
  pc : (i = 0 ∧ st.pc = Host.addrOf k ∧ st.data.regs = m0.regs) ∨
    (i ≠ 0 ∧ st.pc = retOf m0 ∧ st.data.regs = (afterRet m0).regs)
  df : st.data.df = false
  stack : StackOk m0 S
  slot : ∀ q, scratchRet m0 S q → st.data.dmem.get? q = m0.dmem.get? q
  kept : KeptOff (fun q => F q ∧ ¬ InRange (reg m0 .rdx) n q) m0.dmem st.data.dmem
  live : b ∈ γ.rt.live

omit [Host] in
theorem ghostStep_same {w : Nat} {γ : Ghost} {d : DataMem} : GhostStep w γ γ d d :=
  ⟨fun _ _ h => h, fun _ _ => rfl, fun _ h => .inl h, fun _ h => .inl h, fun _ h hn => absurd h hn, fun _ h => .inl h,
    fun _ h => .inl h, rfl, rfl⟩

/-- **The code realizes the steps**: a call has no step of the model and one segment. -/
theorem ret_steps_at {rt : Runtime} {S T n first κ : Nat} {blk : Nat → List K} {x vt a : BitVec 64}
    {F Bad Ro : BitVec 64 → Prop} {b : BitVec 64 × Nat} {Pre : DataMem → Prop} (hk : Host.prog[k]? = some retD) :
    SinkStepsRealizedAt AtStop Bad Ro Host.exe rt S (retSink x vt (Host.addrOf k)) (retJob a F) (retJ a) (retH b) T n first κ
      blk (fun _ => []) (fun _ => False) (Loc := Unit) (fun _ => []) (fun _ => ()) Pre (retJob a F).Same := by
  classical
  intro Base H0
  refine ⟨fun _ _ => [], fun _ => False, fun M γ s => GhostOk rt T γ M ∧
    (∀ q, JobByte (retJ a) (retH b) M q → M.get? q = s.1.get? q) ∧ (∀ x, HeldBlock T γ x → Base x ∨ x = b) ∧
      ∀ x ∈ H0, x = b, fun _ _ _ => True, fun _ _ m0 _ _ q => scratchRet m0 S q, fun _ _ _ _ _ _ => False,
    fun _ _ _ _ _ _ => False, fun _ _ => [[]], fun _ i m0 e γ on st s =>
      At rt S T a F b Base H0 k (8 * (blk (first + i * 2 ^ κ)).length) m0 e γ on st s.1, fun _ _ => Nat.zero_lt_one,
    ⟨fun _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ ⟨_, h, _⟩ => absurd h List.not_mem_nil, fun _ _ h => h.elim⟩, ?_⟩
  have hsingle : ∀ {y : BitVec 64 × Nat}, y ∈ [b] ↔ y = b := List.mem_singleton
  exact {
    init := fun d γ _ hg _ hB he => ⟨hg, fun _ _ => rfl, fun x hx => .inl (hB x hx), fun x hx =>
      hsingle.mp (show x ∈ retH b d from he ▸ hx)⟩
    ghost := fun _ _ _ h => h.1
    reads := fun M M' _ _ _ ⟨_, h2, h3, h4⟩ hg _ hB hj => ⟨hg, fun q hq => (hj q hq).trans (h2 q hq),
      fun x hx => h3 x (hB x hx), h4⟩
    final := fun M _ s ⟨_, h2, _, _⟩ _ => ⟨patch s.1 M F, fun q hq => by rw [get?_patch, ite_eq_right hq],
      fun q hq => by
        rw [get?_patch]
        split
        · rfl
        · rename_i h
          exact h2 q (hq.resolve_right h)⟩
    known := fun _ _ _ h _ x hx => (h.2.2.1 x hx).imp_right hsingle.mpr
    old := fun _ _ _ h x hx => hsingle.mpr (h.2.2.2 x hx)
    split := fun _ => by simp
    bl0 := fun _ => trivial
    idle0 := fun _ h => h
    flat := fun _ _ => rfl
    start := fun c i γ m0 s _ _ _ hc _ _ hR _ _ _ _ _ _ => {
      ghost := hR.1
      job := hR.2.1
      known := hR.2.2.1
      old := hR.2.2.2
      idle := rfl
      pc := .inl ⟨rfl, rfl, rfl⟩
      df := hc.2.2.2.2.2.1
      stack := hc.1.1
      slot := fun _ _ => rfl
      kept := fun _ _ h => h
      live := hc.2.2.2.2.2.2.2.2.2.1 b (hsingle.mpr rfl) }
    rep := fun _ _ _ _ _ _ _ _ h => ⟨h.ghost, h.job, h.known, h.old⟩
    link := fun _ _ _ _ _ _ _ _ h => ⟨⟨fun h => h.elim, fun hn => hn h.idle⟩, fun o ho => by
      rw [h.idle] at ho
      cases ho⟩
    seg := fun c i m0 e γ on st s tb held Sh oR oW he h _ _ _ _ _ _ => by
      obtain rfl : e = 0 := Nat.lt_one_iff.mp he
      obtain ⟨-, hpc, hregs⟩ := h.pc.resolve_right fun h => h.1 rfl
      obtain ⟨d, pc⟩ := st
      change pc = _ at hpc
      subst hpc
      have hsp : rspOf d = rspOf m0 := congrArg (·.get64 .rsp) hregs
      have hin : ∀ q, InRange (rspOf d) 8 q → scratchRet m0 S q := fun q hq => by
        rw [hsp] at hq
        have h1 := h.stack.1
        have h2 := h.stack.2.1
        have h3 := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
        have e1 : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := by
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
          omega
        exact (NativeRustcX64.Sym.inRange_iff (by rw [e1]; omega)).mpr (by rw [e1]; omega)
      have hslot : Mapped d.dmem (rspOf d) 8 := fun i hi => by
        have hq := hin _ (ProverAsm.Runtime.inRange_add (a := rspOf d) hi)
        rw [h.slot _ hq]
        exact mapped_in h.stack.2.2 hq
      have hret : retOf d = retOf m0 :=
        ProverAsm.Runtime.LibcWitness.retOf_congr hsp fun q hq => h.slot q (hin q (by rw [hsp]; exact hq))
      refine .step _ (fun st => st = ⟨afterRet d, retOf d⟩) (.inl (ProverAsm.Runtime.LibcWitness.retq_step hk hslot
        (by rw [hsp]; exact h.stack.2.1) hin rfl)) fun st1 e1 =>
        .done _ (.inr (.inr (.inl ⟨fun _ h => h, γ, ?_, ?_, ?_⟩)))
      · subst e1
        exact { h with
          pc := .inr ⟨Nat.one_ne_zero, hret, by
            show d.regs.set64 .rsp (rspOf d + 8) = m0.regs.set64 .rsp (rspOf m0 + 8)
            rw [hsp, hregs]⟩ }
      · subst e1
        exact ⟨ghostStep_same, rfl, fun _ h => h, fun _ _ h => h, fun _ _ => rfl⟩
      · exact .inr fun _ h => h
    rdIn := fun _ _ _ _ _ _ h => .inr (.inl h)
    wrIn := fun _ _ _ _ _ _ h => h.elim
    sets := fun _ _ m0 m1 _ _ q h _ => ⟨fun hq => by unfold scratchRet at hq ⊢; rwa [← h], fun h => h⟩
    heap := fun _ _ _ _ _ _ h => .inl h
    words := fun _ _ ⟨_, h, _⟩ => absurd h List.not_mem_nil
    wordsOff := fun _ _ _ _ _ _ _ h => h.elim
    wordsRead := fun _ _ _ => rfl
    later := fun _ _ _ e _ _ _ _ _ _ _ _ _ _ h => by
      match e with
      | 0 => exact h
      | _ + 1 => exact h
    excl := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h.elim
    held := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ => by
      have := h.idle
      cases this
    priv := fun _ _ _ _ _ _ _ _ _ _ h => h.elim
    atomicOnly := fun _ _ _ _ _ _ _ _ _ _ _ ⟨_, h, _⟩ => absurd h List.not_mem_nil
    keep := fun _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun h => h, fun h => h⟩
    stable := fun c i m0 e γ γ' on st s s' M' h _ hR _ _ hk hs hl _ _ _ => {
      ghost := hR.1
      job := hR.2.1
      known := hR.2.2.1
      old := hR.2.2.2
      idle := h.idle
      pc := h.pc
      df := h.df
      stack := h.stack
      slot := fun q hq => (hs q (.inl hq)).trans (h.slot q hq)
      kept := fun q hq hm => by
        have h1 := h.kept q hq hm
        by_cases h2 : InRange (reg m0 .rdx) (8 * (blk (first + i * 2 ^ κ)).length) q
        · show (M'.get? q).isSome
          rw [hs q (.inr (.inl h2))]
          exact h1
        · exact hk q (fun hf => hq ⟨hf, h2⟩) h1
      live := hl b (hsingle.mpr rfl) }
    done := fun _ i m0 _ _ st _ h => by
      obtain ⟨-, hpc, hregs⟩ := h.pc.resolve_left fun h => Nat.one_ne_zero h.1
      exact ⟨h.idle, hpc, (congrArg (·.get64 .rsp) hregs).trans (afterRet_rsp m0),
        ⟨fun r hr => (congrArg (·.get64 r) hregs).trans (afterRet_saved m0 r hr), h.kept⟩, h.df, trivial,
        fun x hx => hsingle.mp hx ▸ h.live⟩ }

/-- **The code realizes the steps**: a call has no step of the model and one segment. -/
theorem ret_steps {rt : Runtime} {S T n first κ : Nat} {blk : Nat → List K} {x vt a : BitVec 64}
    {F Bad Ro : BitVec 64 → Prop} {b : BitVec 64 × Nat} {Pre : DataMem → Prop} (hk : Host.prog[k]? = some retD) :
    SinkStepsRealizedOnce Bad Ro Host.exe rt S (retSink x vt (Host.addrOf k)) (retJob a F) (retJ a) (retH b) T n first κ
      blk (fun _ => []) (fun _ => False) (Loc := Unit) (fun _ => []) (fun _ => ()) Pre (retJob a F).Same :=
  ⟨_, .plain, fun short => by
    have h := @ret_steps_at (Host.because short)
    exact h hk⟩

omit [Host] in
/-- With no step, the only interleaving is empty. -/
theorem no_steps {T : Nat} {cs : List Claim} {ι : List (DataMem × (Claim → Unit) → DataMem × (Claim → Unit))}
    (h : Interleaving (workerSteps (fun _ => []) T cs) ι) : ι = [] := by
  cases h with
  | nil _ => rfl
  | step i hi _ =>
    have := List.mem_of_getElem? hi
    simp only [workerSteps, List.map_nil, List.mem_map] at this
    obtain ⟨w, -, h⟩ := this
    rw [List.flatMap_eq_nil_iff.mpr fun _ _ => rfl] at h
    cases h

/-- **`SinkAdmissibleOnce` for the sink** at `transform`'s arguments. -/
theorem ret_admissibleOnce {rt : Runtime} {S T : Nat} {x vt a : BitVec 64} {F Bad Ro : BitVec 64 → Prop}
    {b : BitVec 64 × Nat} {A : TransformArgs} (hs : A.sink = retSink x vt (Host.addrOf k))
    (hk : Host.prog[k]? = some retD) :
    SinkAdmissibleOnce Bad Ro Host.exe rt S T A (retJob a F) (retJ a) (retH b) := by
  have hb : ∀ i d, A.blockEff (retJob a F) (A.blockLog T) i d = d := fun _ _ => rfl
  have hr : ∀ (cs : List Claim) (d : DataMem),
      runClaims (claimEff (A.blockEff (retJob a F) (A.blockLog T))) cs d = d := by
    intro cs
    induction cs with
    | nil => exact fun _ => rfl
    | cons c cs ih => exact fun d => by rw [runClaims, claimEff_same hb, ih]
  refine ⟨Unit, fun _ => [], fun _ => (), fun _ => [], fun _ => False, ⟨fun c d => (claimEff_same hb c d).symm,
    fun c n cs _ ι hι d _ => ⟨cs, .refl _, ?_⟩⟩, ⟨fun s => (retJob a F).Inv s.1, fun _ h => h.1, fun _ h => h,
      fun _ _ _ h => absurd h List.not_mem_nil, fun _ _ _ _ _ _ h => absurd h List.not_mem_nil⟩,
    fun _ _ h => absurd h List.not_mem_nil, ?_⟩
  · rw [no_steps hι, hr]
    exact fun _ _ => rfl
  · rw [hs]
    exact ret_steps hk

end

end

#guard_axioms retJob_steps
#guard_axioms retJob_composes
#guard_axioms ret_admissible
#guard_axioms ret_spec
#guard_axioms ret_admissibleOnce

end ProverAsm.Witness.RetSink
