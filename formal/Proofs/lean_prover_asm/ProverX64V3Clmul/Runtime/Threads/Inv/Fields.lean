import ProverX64V3Clmul.Runtime.Threads.Inv.Window

/-!
# The instance's fields that could be false, proved from their sources (the pool's invariant, x86)

- `ro_of`: `WinInst.ro` (no byte a free worker may write is a read-only word only the threads' code reads, and none
  of those is the entry word's), from the trusted opening's `PoolThere.ro` (no such word is the pool's memory: its
  block, the workers' array) and the layout's one premise `hreg` (no such word is in a worker's record, thread-locals,
  `errno` word or stack). The statics a free worker may write leave them out by `x64Own`'s definition.
- `keep_x64`: `Gen.Claims.keep` (`claimsB_of`'s `hkeep`) at `Lc = x64Lg`, from `LibCalls.ok_keep` and
  `X64Inst.held`'s `lo` (the library takes no byte at a move from a phase, so every `NoOwn` is kept).
-/

namespace ProverAsm.Threads.Inv

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

variable [Host]

/-- **`WinInst.ro`**, from the opening's `PoolThere.ro` (`hro`, at the opening's memory `d` with the pool at `L.p`)
and the layout (`hreg`): a byte of a worker's regions is not read-only (`hreg`), its slot of the workers' array and
the entry word are the pool's memory (`hro`), and `x64Own`'s statics leave out `ThreadRo`. -/
theorem ro_of {L : PoolLayout} {C : Gen.Cls MachineState} {P : Gen.Site} (hown : C.own = x64Own L)
    (hent : P.ent = L.p + BitVec.ofNat 64 poolEntry) (hT : 2 ≤ L.T) {d : DataMem}
    (hro : ∀ q, ThreadRo q → ¬ PoolMem L.p L.wp L.T d q)
    (hreg : ∀ i, 0 < i → i < L.T → ∀ q, ThreadRo q → ¬ (InRange (L.record i) threadBytes q ∨
      InRange (L.tls i).1 (L.tls i).2 q ∨ InRange ((L.tb i) + L.errnoOff) 4 q ∨ InRange (L.stack i).1 (L.stack i).2 q)) :
    (∀ tb x, C.own tb x → ¬ ThreadRo x) ∧ ∀ x, ThreadRo x → ¬ Gen.In8 P.ent x := by
  refine ⟨fun tb x h hr ↦ ?_, fun x hr h8 ↦ hro x hr ⟨hT, .inl ?_⟩⟩
  · rw [hown] at h
    rcases h with ⟨i, h0, hi, -, hx | hx | hx | hx | ⟨hw, -⟩⟩ | hs
    · exact hreg i h0 hi x hr (.inl hx)
    · exact hreg i h0 hi x hr (.inr (.inl hx))
    · exact hreg i h0 hi x hr (.inr (.inr (.inl hx)))
    · exact hreg i h0 hi x hr (.inr (.inr (.inr hx)))
    · exact hro x hr ⟨hT, .inr (.inl hw)⟩
    · exact hs.2.1 hr
  · rw [hent] at h8
    simp only [Gen.In8, InRange, poolEntry, poolBytes] at h8 ⊢
    bv_omega

omit [Host] in
/-- **A claim writes no byte of `drain`'s frame** (`claimsB_of`'s `hpost`, its `Keep`: `drain` keeps the loop's
callee-saved registers, the remembered generation R13 among them, in its 88 bytes at `sp - 80`, Drain/Run's `frame`,
`sp` its RSP at entry): a claim's segments write its output `W` and its own stack below its RSP at the call with the
return address (`ClaimGo`'s `Wr`, `scratchRet`), which lies below `drain`'s frame (the trampoline's frame between),
and the output is off the worker's stack. -/
theorem claim_off_drainFrame {m : MachineData} {sp : BitVec 64} {S : Nat} {W : BitVec 64 → Prop}
    (hbelow : (rspOf m).toNat + 8 ≤ (sp - 80#64).toNat) (hS : S ≤ (rspOf m).toNat)
    (hnw : (sp - 80#64).toNat + 88 ≤ 2 ^ 64) (hW : ∀ q, InRange (sp - 80#64) 88 q → ¬ W q) {q : BitVec 64}
    (hq : InRange (sp - 80#64) 88 q) : ¬ (W q ∨ scratchRet m S q) := by
  rintro (h | h)
  · exact hW q hq h
  · simp only [scratchRet, InRange] at h hq
    bv_omega

/-- **`Claims.keep` at `x64Lg`** (`claimsB_of`'s `hkeep`): a move from a state at a phase, at a view agreeing with
it and with the read-only values, keeps the library in order (`LibCalls.ok_keep`) and owning no byte of `IdleW L`,
of the array's pointer and length or tracked, since it owns after the move only bytes it owned before
(`HeldCls.lo`). -/
theorem keep_x64 {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
    {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
    {L : PoolLayout} {C : Gen.Cls MachineState} {P : Gen.Site}
    (hHC : Gen.HeldCls (arch lib Call Spawn) x64Rd C P Call.own) :
    ∀ tb g s m g' l es p, C.ph s = some p → Gen.SmAg x64Rd C tb m s → Gen.RoAg x64Rd C (C.roOf p) m →
      Moves (arch lib Call Spawn) tb g (s, m) g' (l, es) → x64Lg Call L P g → x64Lg Call L P g' := by
  intro tb g s m g' l es p hp hsm hro hmv ⟨⟨hok, hi, ha⟩, ht⟩
  have hlo := hHC.lo tb g s m g' l es p hp hsm hro hmv
  exact ⟨⟨Pool.moves_keep hmv hok fun _ h ↦ Call.mono _ _ _ _ _ (fun _ _ h ↦ h.2 hok) (Call.ok_keep _ _ _ _ h),
    fun q hq ho ↦ hi q hq (hlo q ho), fun q hq ho ↦ ha q hq (hlo q ho)⟩, fun q hq ho ↦ ht q hq (hlo q ho)⟩

end ProverAsm.Threads.Inv
