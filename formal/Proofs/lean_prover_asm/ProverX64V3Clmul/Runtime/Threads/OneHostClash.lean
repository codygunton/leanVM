import ProverX64V3Clmul.Runtime.Threads.Design.X64
import ProverAsm.Runtime.LibcWitness.NoReturn
import ProverAsm.Transcript.X64Tier.Announce.Start

/-!
# The one-thread contracts and the thread model's library on one host: the clash (threads)

The one-thread contracts of the runtime (`MallocSpec` and the others, `Bridge/ProverAsm/Statement/Runtime/Alloc.lean`)
are `Spec`s of `step1 Host.exe`: they ask that the library's code is host code that returns. The thread model's library
(`LibModel`, the one `Start.libModel_exists` gives) asks the opposite of the same host: `TextOk lib` puts `malloc` among
the library's places and lets the host have no code there (`TextOk.off`: a directive with bytes at a place of `lib`
is data). The two meet only on the rebuild's host (`Instance.lean`, "The two on one host").

- `lib_stays`: at a place of `lib` a step of the host changes nothing (labels only) or has no next state (data);
- `mallocSpec_empty`: so `MallocSpec rt Sr` holds only if no state meets its precondition;
- `call_of_frame`: but a state of `ProveFrame`'s runtime precondition, with `Sr + 16` bytes of stack to spare, gives
  one (RSP 8 lower, RDI `1`);
- **`clash`**: `TextOk lib`, `StartPre rt S σ iv pi m`, `Sr + 96 ≤ S` and `MallocSpec rt Sr` are contradictory. These are
  premises of `Deployment.C3.C302InitAnnounce` (`drafts/targets/C3.lean`) on a host carrying the thread model's library;
  `clash_libModel` takes `TextOk` from `LibModel`.
-/

namespace ProverAsm.Threads.Clash

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverAsm.Contract.Transcript

section
variable [Host]

/-- **A directive with bytes that is data has no next state.** -/
theorem data_stuck {k : Nat} {d : Directive} (hd : Host.prog[k]? = some d) (hD : IsData d)
    (hz : 0 < Host.layout.size k) {m : MachineData} {P : MachineState → Prop} :
    ¬ step1 Host.exe ⟨m, Host.addrOf k⟩ P := fun hs ↦ by
  have h' := LibcWitness.interp_of_step1 hd hz hs
  cases d with
  | byteArray bs =>
    simp only [Kraken.Layout.size, hd] at hz
    simp [Directive.interp, ByteArray.isEmpty, Nat.pos_iff_ne_zero.mp hz, Kraken.Effects.All] at h'
  | word b e =>
    simp only [Kraken.Layout.size, hd] at hz
    simp [Directive.interp, Nat.pos_iff_ne_zero.mp hz, Kraken.Effects.All] at h'
  | _ => exact hD.elim

/-- **At a place of the library the host's step changes nothing**, on a host whose library places are its text
(`TextOk`): the directives there with no bytes pass, and one with bytes is data, which has no next state. -/
theorem lib_stays {lib : Int64 → Prop} (hT : TextOk lib) {s : MachineState} (hl : lib s.pc)
    {P : MachineState → Prop} (h : step1 Host.exe s P) : P s := by
  by_cases hz : ∀ c ∈ Host.exe.directivesAtAddress s.pc, c.size = 0
  · unfold step1 Executable.step at h
    rw [show Host.exe = Host.prog.toExecutable from rfl,
      Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog) (rest := [])
        ⟨_, (List.append_nil _).symm, hz⟩] at h
    exact h
  · simp only [not_forall] at hz
    obtain ⟨c, hc, hpos⟩ := hz
    obtain ⟨i, rfl, ha⟩ := Kraken.Program.mem_directivesAtAddress Host.prog hc
    have hd : Host.prog[i.1]? = some Host.prog[i] := List.getElem?_eq_getElem i.isLt
    have hpos' : 0 < Host.layout.size i := Nat.pos_of_ne_zero hpos
    obtain ⟨m, pc⟩ := s
    obtain rfl : Host.addrOf i = pc := ha
    exact (data_stuck hd (hT.off i _ hd hpos' hl) hpos' h).elim

/-- **`malloc`'s one-thread contract holds only vacuously** on such a host: no run from `malloc` returns, so no state
meets its precondition. -/
theorem mallocSpec_empty {lib : Int64 → Prop} (hT : TextOk lib) {rt : Runtime} {Sr : Nat} (hmal : MallocSpec rt Sr)
    (σ : RtState) (m : MachineData) (hpre : RtPre rt Sr σ m) (hdi : 0 < (reg m .rdi).toNat) (hc : CallRule m) :
    False := by
  have hl : lib (Kraken.label! "malloc") := hT.entries _ (by simp [libEntries, glibcAlloc])
  refine LibcWitness.never (J := fun s ↦ s = ⟨m, Kraken.label! "malloc"⟩) ?_ ?_ rfl (hmal σ m ⟨hpre, hdi, hc⟩)
  · rintro s rfl P hs
    exact ⟨_, rfl, lib_stays hT hl hs⟩
  · rintro s rfl ⟨-, hr, -⟩
    exact absurd hr (by bv_omega)

end

/-- The state `m` at a call: RSP 8 lower, RDI `1`. -/
def callAt (m : MachineData) : MachineData :=
  { m with regs := { m.regs with rsp := UInt64.ofBitVec (rspOf m - 8#64), rdi := 1 } }

/-- **A state of `ProveFrame`'s runtime precondition gives a call of `malloc(1)`**: with RSP `0` modulo `16`, the
direction flag clear and `Sr + 16` bytes of stack to spare, `callAt m` meets `MallocSpec`'s precondition at `Sr`. -/
theorem call_of_frame [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ : RtState} {m : MachineData}
    (hpre : RtPre rt S σ m) (hal : (rspOf m).toNat % 16 = 0) (hdf : m.df = false) (hS : Sr + 16 ≤ S) :
    RtPre rt Sr σ (callAt m) ∧ 0 < (reg (callAt m) .rdi).toNat ∧ CallRule (callAt m) := by
  obtain ⟨⟨h1, h2, h3⟩, hinv, hla, hown, hgot, hoff⟩ := hpre
  have hr : rspOf (callAt m) = rspOf m - 8#64 := rfl
  have hlt := (rspOf m).isLt
  have hrN : (rspOf m - 8#64).toNat = (rspOf m).toNat - 8 := by bv_omega
  have hsc : ∀ p, scratchRet (callAt m) Sr p → scratchRet m S p := fun p hp ↦ by
    unfold scratchRet InRange at hp ⊢
    rw [hr] at hp
    bv_omega
  refine ⟨⟨⟨by rw [hr, hrN]; omega, by rw [hr, hrN]; omega, fun i hi ↦ ?_⟩, hinv, hla, fun p hp ↦ hown p (hsc p hp),
    hgot, fun l hl i hi hp ↦ hoff l hl i hi (hsc _ hp)⟩, by show 0 < (1 : UInt64).toBitVec.toNat; decide,
    ⟨by rw [hr, hrN]; omega, hdf⟩⟩
  have := h3 (S - 8 - Sr + i) (by omega)
  rw [show rspOf (callAt m) - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i =
    rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 8 - Sr + i) by rw [hr]; bv_omega]
  exact this

/-- **The clash**: on a host whose library places `lib` are its text (`TextOk`), `StartPre` at `S`, `Sr + 96 ≤ S` and
`malloc`'s one-thread contract at `Sr` do not hold together. -/
theorem clash [Host] {lib : Int64 → Prop} (hT : TextOk lib) {rt : Runtime} {S Sr : Nat} {σ : RtState}
    {iv pi : LeanVM.Protocol.Digest256} {m : MachineData} (h : StartPre rt S σ iv pi m) (hS : Sr + 96 ≤ S)
    (hmal : MallocSpec rt Sr) : False := by
  obtain ⟨hpre, hd, hc⟩ := call_of_frame (Sr := Sr) h.base.rtPre h.base.align h.init.df (by omega)
  exact mallocSpec_empty hT hmal σ _ hpre hd hc

/-- **The same with the thread model's library** (`LibModel`, as `Start.libModel_exists` gives it): its `TextOk`. -/
theorem clash_libModel [Host] {G : Type} {rt : Runtime} {C : LibCalls G} {lib : Int64 → Prop} {off : BitVec 64}
    (hL : LibModel rt C lib off) {S Sr : Nat} {σ : RtState} {iv pi : LeanVM.Protocol.Digest256} {m : MachineData}
    (h : StartPre rt S σ iv pi m) (hS : Sr + 96 ≤ S) (hmal : MallocSpec rt Sr) : False :=
  let ⟨_, _, hc⟩ := hL
  clash hc.text h hS hmal

#guard_axioms clash
#guard_axioms clash_libModel

end ProverAsm.Threads.Clash
