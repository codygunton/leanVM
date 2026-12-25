module

public import ProverAsm.Commit.X64.Keep.SegFillSeg
public import ProverAsm.Commit.X64.Keep.SegClaim
public import ProverAsm.Commit.X64.Absorb.In
public import ProverAsm.Commit.X64.Keep.SegFill

/-!
# A sink call's first segment: the claim, ending at the block's flag's swap

The block's first segment (`Keep/BlockSegs.lean`) is the claim alone (`cstep_claim`): it ends with `absorb`'s
`xchgb` on the block's flag, an atomic access to a word of `L` (the flags), after which other claims step.

- `xchg_atomicAt`: at `absorb`'s `cX` the machine is at an atomic access (`AtomicAt`) to the flag's byte
  (ghost `29`), when that byte is a word of `L`;
- `claim_segIn`: from the sink closure's entry, each step confined to `Rd` and `Wr` holding the closure's and
  `absorb`'s accesses (`Sink.closure_tailIn`, `Absorb.to_xchgIn`), the machine reaches a stop, or the swap
  (`xchg_atomicAt`), one step from right after it (`Absorb.cX_xchg`, cut `Absorb.cXs`);
- `XchgRun`: the machine right after the swap with only the direction flag known (`absorb`'s `cXs`), as
  `FillRun` holds `complete`'s `cXa`; `XchgRun.stable`: it survives a change of memory that keeps mapped memory
  mapped, the call's stack and `memcpy`'s GOT slot (`At2.reanchorAt`);
- `XQ`: the claim's place against the old flag: clear and the task held `claimed`, or set and the task not
  held (the model skips it);
- `XchgB`: the boundary right after the swap, task `t` of claim `c`: the call's precondition at the memory
  there, memory representing the model, the claim holding no task after `t`, `XQ`, and `XchgRun`;
  `XchgB.stable`: it survives another claim's step (`SinkCodeSteps.stable`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime
  ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle
  ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn PX PXs absorbRd absorbWr)
open ProverAsm.Commit.X64.Finish (AtF)

@[expose] public section

/-! ## The swap, on the machine -/

section
variable [Host]

/-- **`absorb`'s claim is an atomic access to a word of `Lw`**: at `cX`, the flag's byte (ghost `29`) one of the
words `Lw`. -/
theorem xchg_atomicAt {ka : Nat} (hpa : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop} {Hh : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 ka m0 fsz Out Hh Absorb.cX P g s) {Lw : List (BitVec 64 × Nat)} (hm : (g 29, 1) ∈ Lw) :
    AtomicAt Host.exe Lw s := by
  obtain ⟨k', sz, e, r, h1, h2, h3, h4⟩ := xchg_atomic hpa hA
  exact ⟨k', _, sz, h1, h2, h3, (g 29, 1), hm, rfl, h4⟩

variable {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}

/-- **The claim segment, confined**: from the closure's entry `m`, each step within `Rd` and `Wr`, which hold the
return address and the environment's word (`hRd0`) and, at `absorb`'s entry after the tail jump, `absorb`'s
accesses (`hRd`, `hWr`), the machine reaches a stop, or `absorb`'s `xchgb` on the block's flag, an atomic access
to a word of `Lw` (`hLw`), from which one step reaches right after it (`Absorb.cXs`). -/
theorem claim_segIn {kc ka : Nat} (hpc : Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hkc : Kraken.label! Sink.closureLabel = Host.addrOf kc)
    (hpa : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka) {m : MachineData}
    (hrm : Mapped m.dmem (rspOf m) 8) (hrnw : NoWrap (rspOf m) 8) (hdm : Mapped m.dmem (reg m .rdi) 8)
    (hdnw : NoWrap (reg m .rdi) 8)
    (hpre : ∀ m1, Sink.Tail m m1 → AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m1)
    (hS : Absorb.fsz ≤ S) {Sr : Nat} (honce : OnceInit.OnceInitSpecIn rt Sr)
    (hSr : OnceInit.initStack Sr + Absorb.fsz ≤ S)
    (hfit : ∀ m1, Sink.Tail m m1 → ∃ kb, MerkleFits (reg m1 .rdi) kb first xs.length m1.dmem)
    {Rd Wr : BitVec 64 → Prop}
    (hRd0 : ∀ i < 8, Rd (rspOf m + BitVec.ofNat 64 i) ∧ Rd (reg m .rdi + BitVec.ofNat 64 i))
    (hRd : ∀ m1, Sink.Tail m m1 → ∀ q, absorbRd σ0 S m1 st np first xs q → Rd q)
    (hWr : ∀ m1, Sink.Tail m m1 → ∀ q, absorbWr σ0 S m1 st np first xs q → Wr q)
    {Lw : DataMem → List (BitVec 64 × Nat)}
    (hLw : ∀ m1 g s, Sink.Tail m m1 → AtF ka m1 Absorb.fsz σ0 S (Xa m1 st np up ups fp) Absorb.cX
      (PX rt S σ0 m1 (Xa m1 st np up ups fp) (Xn m1 st np up ups) st fp done first xs) g s →
      (g 29, 1) ∈ Lw s.data.dmem) :
    Eventually (SegStepIn Host.exe rt Rd Wr) (fun s ↦ AtStop s ∨
      (AtomicAt Host.exe (Lw s.data.dmem) s ∧ step1 Host.exe s (fun s' ↦ ∃ m1, Sink.Tail m m1 ∧ ∃ g',
        AtF ka m1 Absorb.fsz σ0 S (Xa m1 st np up ups fp) Absorb.cXs
          (PXs rt S σ0 m1 (Xa m1 st np up ups fp) (Xn m1 st np up ups) st fp done first xs) g' s')))
      ⟨m, Kraken.label! Sink.closureLabel⟩ := by
  have hlab : Kraken.label! absorbLabel = Host.addrOf (ka + 0) := hpa.label (j := 0) rfl
  refine (Sink.closure_tailIn (rt := rt) (Wr := Wr) hpc hkc hrm hrnw hdm hdnw hRd0).bindR fun ⟨m1, pc⟩ ⟨hpc1, ht⟩ ↦ ?_
  simp only at hpc1
  rw [hpc1, hlab, Nat.add_zero]
  exact (Absorb.to_xchgIn (hRd m1 ht) (hWr m1 ht) hpa (hpre m1 ht) hS honce hSr (hfit m1 ht)).monoR
    fun s h ↦ h.imp_right fun ⟨g, hA⟩ ↦ ⟨xchg_atomicAt hpa hA (hLw m1 g s ht hA),
      step1_mono (Absorb.cX_xchg hpa (hpre m1 ht) hS hA) fun _ ⟨g', h', _⟩ ↦ ⟨m1, ht, g', h'⟩⟩

end

/-! ## The boundary right after the swap -/

/-- `cXs` reads no memory. -/
theorem cXs_memFree : MemFree Absorb.cXs := by decide +kernel

/-- `cXs`'s words: the frame's (region `0`, within `fsz + 8`) and `memcpy`'s GOT slot (region `2`). -/
theorem cXs_words : ∀ w ∈ Absorb.cXs.words, (w.r = 0 ∧ w.off + w.n ≤ Absorb.fsz + 8) ∨ (w.r = 2 ∧ w.off + w.n ≤ 8) := by
  decide +kernel

section
variable [Host] {rt : Runtime} {S : Nat} {m : MachineData} {st : MachineState}

/-- **A sink call right after its swap of the block's flag**, entered at `m`: after the closure's tail jump to
`absorb` at `m1` (with `absorb`'s precondition there), the machine at `absorb`'s `cXs` with only the direction
flag known, its ghosts meeting `Q`. -/
def XchgRun (rt : Runtime) (S : Nat) (Q : (Nat → BitVec 64) → Prop) (m : MachineData) (st : MachineState) :
    Prop :=
  ∃ (m1 : MachineData) (ka lanes : Nat) (σA : RtState) (st0 : Builder) (np up : BitVec 64)
    (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat)) (done0 : Nat → Bool) (first : Nat) (xs : List K)
    (Out : BitVec 64 → Prop) (Hc : (Nat → BitVec 64) → BitVec 64 → Prop) (g : Nat → BitVec 64),
    Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka ∧ Sink.Tail m m1 ∧
    AbsorbPreW rt S lanes σA st0 np up ups fp done0 first xs m1 ∧ Absorb.fsz ≤ S ∧
    At2 ka m1 Absorb.fsz Out Hc Absorb.cXs (fun _ d => d.df = false) g st ∧ Q g

/-- **`XchgRun` survives a change of memory** that keeps mapped memory mapped, the call's stack and `memcpy`'s GOT
slot: `cXs` re-anchored on the same entry (`At2.reanchorAt`). -/
theorem XchgRun.stable {Q : (Nat → BitVec 64) → Prop} (h : XchgRun rt S Q m st) {M' : DataMem}
    (hk : Kept st.data.dmem M') (hstk : ∀ q, scratchRet m S q → M'.get? q = st.data.dmem.get? q)
    (hgot : ∀ q, InRange (gotAddr "memcpy") 8 q → M'.get? q = st.data.dmem.get? q) :
    XchgRun rt S Q m ⟨{ st.data with dmem := M' }, st.pc⟩ := by
  obtain ⟨m1, ka, lanes, σA, st0, np, up, ups, fp, done0, first, xs, Out, Hc, g, hpa, ht, hpre, hS, hA, hQ⟩ := h
  have h17 : g 17 = rspOf m1 - BitVec.ofNat 64 Absorb.fsz := hA.fixed.base_eq
  have hreg : ∀ r, (Absorb.cXs.regions g)[r]? = (Absorb.rs3[r]?).map fun p : Nat × Nat => (g p.1, p.2) :=
    Cut.regions_get _ _
  have hA' := At2.reanchorAt hA cXs_memFree (dA := m1.dmem) (H' := fun _ _ => True)
    (P' := fun _ d => d.df = false)
    (Out' := fun a => ¬ (InRange (g 17) (Absorb.fsz + 8) a ∨ InRange (g 5) 328 a ∨ InRange (g 18) 8 a)) hk
    (hA.kept.trans hk) (fun a ha => absurd (.inl trivial) ha) (fun w hw i hi => ?_) hA.fixed.ret.symm
    (fun r b n hb _ i hi => ?_) (fun r hr => by simp [Absorb.cXs] at hr) hA.p
  · exact ⟨m1, ka, lanes, σA, st0, np, up, ups, fp, done0, first, xs, _, _, g, hpa, ht, hpre, hS, hA', hQ⟩
  · rcases cXs_words w hw with ⟨hr, hn⟩ | ⟨hr, hn⟩
    · rw [hr, Env.base_eq (env := Absorb.cXs.envAt ka g st.data) (r := 0) (b := g 17) (n := Absorb.fsz + 8)
        (by rw [show (Absorb.cXs.envAt ka g st.data).regions = Absorb.cXs.regions g from rfl, hreg]; rfl)]
      obtain ⟨j, hj, e⟩ : ∃ j < Absorb.fsz + 8, g 17 + BitVec.ofNat 64 (w.off + i) =
          rspOf m1 - BitVec.ofNat 64 Absorb.fsz + BitVec.ofNat 64 j := ⟨w.off + i, by omega, by rw [h17]⟩
      rw [e]
      refine hstk _ ?_
      have := Absorb.frame_scratchRet hpre hS hj
      unfold scratchRet at this ⊢
      rwa [← Sink.rspOf_tail ht]
    · rw [hr, hA.m.labels (gotLabel "memcpy") 2 (by show Absorb.cXs.labels.lookup _ = some 2; rfl)]
      exact hgot _ (Runtime.inRange_add (by omega))
  · rw [hreg] at hb
    match r, hb with
    | 0, hb =>
      simp only [Absorb.rs3, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact fun h => h (.inl (Runtime.inRange_add hi))
    | 1, hb =>
      simp only [Absorb.rs3, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact fun h => h (.inr (.inl (Runtime.inRange_add hi)))
    | 2, hb =>
      simp only [Absorb.rs3, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact fun h => h (.inr (.inr (Runtime.inRange_add hi)))
    | r + 3, hb => simp [Absorb.rs3] at hb

end

/-! ## The boundary against the model -/

section
variable [Host] {rt : Runtime} {S : Nat} {sink : Sink} {j : SinkJob} {J : BitVec 64 → Prop}
  {H : DataMem → List (BitVec 64 × Nat)} {f : Nat} {xs : List K} {m0 : MachineData}

/-- **The call's precondition survives another claim's step** (`SinkCodeSteps.stable`'s hypotheses on the memory
and the runtime), and `memcpy`'s GOT slot is kept (`got_of_rtAt`). -/
theorem CallF.drift {M : DataMem} (h : CallF rt S sink J H j f xs m0 M) {M' : DataMem} (hk : Kept M M')
    (hrows : ∀ q, InRange (reg m0 .rdx) (8 * xs.length) q → M'.get? q = M.get? q)
    (hrt : ∀ σ₀, RtAt rt σ₀ M → (∀ b ∈ H M, b ∈ σ₀.live) →
      ∃ σ₁, RtAt rt σ₁ M' ∧ (∀ b ∈ H M', b ∈ σ₁.live) ∧
        (∀ q, σ₁.own q → σ₀.own q ∨ ¬ (scratchRet m0 S q ∨
          InRange (reg m0 .rdx) (8 * xs.length) q ∨ JobByte J H M q)) ∧
        RtFresh j σ₁ M' ∧
        ∀ b ∈ H M', b ∈ H M ∨ ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m0 S q ∨
          InRange (reg m0 .rdx) (8 * xs.length) q)) :
    CallF rt S sink J H j f xs m0 M' ∧ ∀ q, InRange (gotAddr "memcpy") 8 q → M'.get? q = M.get? q := by
  obtain ⟨σ₀, hc, -⟩ := h
  obtain ⟨⟨-, hinv, hla, -, hgs, -⟩, -, -, -, -, -, -, -, -, hHl, -⟩ := id hc
  obtain ⟨σ₁, h1, h2, h3, h4, h5⟩ := hrt σ₀ ⟨hinv, hla, hgs⟩ hHl
  exact ⟨⟨σ₁, SinkCallAt.drift (m := { m0 with dmem := M }) hc hk hrows h1 h2 h3 h5, h4⟩,
    fun q hq ↦ got_of_rtAt ⟨hinv, hla, hgs⟩ h1 hq⟩

/-- **The claim's place against the old flag** (ghost `48`, the swap's old byte): clear and task `t` held
`claimed` (`cstep_claim`), or set and `t` not held (the model skips it, `cstep_skip`). -/
def XQ (cx : Ctx) (t : Nat) (l : MLoc) (g : Nat → BitVec 64) : Prop :=
  (low .W8 (g 48) = 0 ∧ l t = some (.claimed (t * 2 ^ cx.sh.b) (cx.rows t))) ∨ (low .W8 (g 48) ≠ 0 ∧ l t = none)

/-- **The boundary right after the swap**, task `t` of claim `c`: the call's precondition at the memory there,
memory representing the model (`R`), the claim holding no task after `t`, and the machine right after the swap
(`XchgRun`), its old flag against the claim's place (`XQ`). -/
def XchgB (rt : Runtime) (S : Nat) (sink : Sink) (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat))
    (j : SinkJob) (f : Nat) (xs : List K) (R : DataMem → DataMem × (Claim → MLoc) → Prop) (cx : Ctx)
    (c : Claim) (t : Nat) (m0 : MachineData) (st : MachineState) (s : DataMem × (Claim → MLoc)) : Prop :=
  CallF rt S sink J H j f xs m0 st.data.dmem ∧ R st.data.dmem s ∧ (∀ t', t < t' → s.2 c t' = none) ∧
    XchgRun rt S (XQ cx t (s.2 c)) m0 st

/-- **`XchgB` survives another claim's step** (`SinkCodeSteps.stable`): the claim's own place kept
(`otherStep_loc`), the call's precondition (`CallF.drift`), the machine (`XchgRun.stable`). -/
theorem XchgB.stable {R : DataMem → DataMem × (Claim → MLoc) → Prop} {cx : Ctx} {c : Claim} {t : Nat}
    {st : MachineState} {s s' : DataMem × (Claim → MLoc)} {T n : Nat}
    {steps : Claim → List (DataMem × MLoc → DataMem × MLoc)}
    (h : XchgB rt S sink J H j f xs R cx c t m0 st s) (ho : OtherStep T n steps c s s') {M' : DataMem}
    (hR : R M' s') (hk : Kept st.data.dmem M')
    (hsame : ∀ q, scratchRet m0 S q ∨ InRange (reg m0 .rdx) (8 * xs.length) q →
      M'.get? q = st.data.dmem.get? q)
    (hrt : ∀ σ₀, RtAt rt σ₀ st.data.dmem → (∀ b ∈ H st.data.dmem, b ∈ σ₀.live) →
      ∃ σ₁, RtAt rt σ₁ M' ∧ (∀ b ∈ H M', b ∈ σ₁.live) ∧
        (∀ q, σ₁.own q → σ₀.own q ∨ ¬ (scratchRet m0 S q ∨
          InRange (reg m0 .rdx) (8 * xs.length) q ∨ JobByte J H st.data.dmem q)) ∧
        RtFresh j σ₁ M' ∧
        ∀ b ∈ H M', b ∈ H st.data.dmem ∨ ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m0 S q ∨
          InRange (reg m0 .rdx) (8 * xs.length) q)) :
    XchgB rt S sink J H j f xs R cx c t m0 ⟨{ st.data with dmem := M' }, st.pc⟩ s' := by
  obtain ⟨hcf, -, hlater, hrun⟩ := h
  obtain ⟨hcf', hgot⟩ := CallF.drift hcf hk (fun q hq ↦ hsame q (.inr hq)) hrt
  have hl := otherStep_loc ho
  refine ⟨hcf', hR, fun t' ht' ↦ by rw [hl]; exact hlater t' ht', ?_⟩
  rw [hl]
  exact hrun.stable hk (fun q hq ↦ hsame q (.inl hq)) hgot

end

end

#guard_axioms claim_segIn
#guard_axioms XchgRun.stable
#guard_axioms CallF.drift
#guard_axioms XchgB.stable

end ProverAsm.Commit.X64.Keep
