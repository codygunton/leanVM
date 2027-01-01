import ProverX64V3Clmul.Runtime.Threads.Start.Stage1

/-!
# The pieces of a stage's advance (threads, a thread's start)

Each stage's `Advance` chains single accesses and frame walks of the start's functions. Each piece is a run of the
start up to `M` (`spos_keep`, `frame_keep`) under the guard `Inv` (`Guard`: each of its steps, from a place of `Ok₀`,
stands at a state of `Inv`, `hinv`) that carries the handle's count on the view (`count_keep`) and a set `DTORS` key
(`dtors_keep`):

- `word_upto`: an access of a word that the others keep and the thread alone writes (`word_stepP`: the thread-local
  words);
- `ro_upto`: a read of kept bytes (`ro_stepP`: the box, the handle's words);
- `fr_upto`: a walk on a frame in the start's stack region (`frame_keep`).

`tFrame`: `thread_start`'s frame (the 88 bytes at `sp - 80`) lies in the start's stack region, mapped.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Runtime.LibcWitness (inRange_ofNat eq_add_of_inRange)

/-- The start's stack region below `sp`. -/
abbrev StackReg (rt : Runtime) (sp q : BitVec 64) : Prop :=
  InRange (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8) q

/-- **`thread_start`'s frame in the start's stack region**: its 88 bytes at `sp - 80` are in the region, mapped where
the region is, and do not wrap. -/
theorem tFrame {d : DataMem} {rt : Runtime} {sp : BitVec 64} (h : StartStack d rt sp) :
    (∀ q, InRange (sp - 80#64) 88 q → StackReg rt sp q) ∧ Mapped d (sp - 80#64) 88 ∧
      (sp - 80#64).toNat + 88 ≤ 2 ^ 64 := by
  have hnw := h.noWrap
  unfold NoWrap at hnw
  have hD : 80 ≤ startDepth rt := by unfold startDepth startFrames; omega
  have hfb : ∀ j < 88, StackReg rt sp (sp - 80#64 + BitVec.ofNat 64 j) := by
    intro j hj
    unfold StackReg InRange
    bv_omega
  refine ⟨fun q hq ↦ ?_, fun j hj ↦ ?_, by bv_omega⟩
  · obtain ⟨he, hlt⟩ := eq_add_of_inRange hq
    rw [he]; exact hfb _ hlt
  · obtain ⟨he, hlt⟩ := eq_add_of_inRange (hfb j hj)
    rw [he]; exact h.mapped _ hlt

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop}
  (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
  (hlib : LibOffProg lib)
  {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
  {tb sp box tp dp p wp np : BitVec 64} {num nl : Nat} {o : Nat → Nat} {M : Nat} {Inv : MachineState → Prop}
  {Kp : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp Kp (StartWr L i box tp wp num))
  (hG : Guard r i F R Lg Inv n n M) (hcnt : CountOn r i F tp o n M)
  (hown : ∀ k q, InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
include hsys hsp hlib hy hG hcnt hown

/-- **An access of a kept word that the thread alone writes, up to `M`** (`word_stepP` by `spos_keep`): the start
runs at `M`, or reached the access's end at a fresh moment `m'`, the count on the view its `v` plus the others', and
`DTORS` still set on the view if it was. -/
theorem word_upto (hFW : ∀ q, StartWr L i box tp wp num q → ¬ F q)
    (hca : StartCountApart L i box tp dp p wp np nl num) {a : BitVec 64} {len : Nat}
    (hK : ∀ q, InRange a len q → Kp q)
    (hW : ∀ q, InRange a len q → StartWr L i box tp wp num q)
    (hD : ∀ q, InRange a len q → ¬ InRange (addrOf dtorsKeyLabel) 8 q) {Ok₀ : Int64 → Prop}
    (hok₀ : ∀ pc, Ok₀ pc → CodePc pc) (hinv : ∀ s, Ok₀ s.pc → Inv s) {Q : MachineState → Prop} {s : MachineState}
    {m : Nat} (h : Eventually (fun s P ↦ Sym.step1Acc (InRange a len) (InRange a len) Host.exe s P ∧ Ok₀ s.pc) Q s)
    (hp : SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s m) (hmM : m ≤ M) {v : Nat}
    (hc : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (v + o m))
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m' s', m ≤ m' ∧ m' ≤ M ∧ Q s' ∧ SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s' m' ∧
        WordAt ((r.s m').view (arch lib Call Spawn) i) tp 8 (v + o m') ∧
        (¬ WordAt ((r.s m).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) := by
  rcases spos_keep hsys hsp r i n hy.trans hG (F₂ := fun q ↦ F q ∨ ¬ InRange a len q) (fun _ h ↦ .inl h)
      hy.keep (fun g hg q hq ↦ hy.not_own hg hq) (W := fun _ ↦ False)
      (Lift.eventually_rel (fun _ _ h ↦ h.mono (fun _ h ↦ h) (fun _ h ↦ h)
          (fun q h ↦ .inl (hKi.sub q (hK q h)))
          (fun _ h ↦ h))
        (word_stepP (F := fun q ↦ F q ∨ ¬ InRange a len q) (W' := fun _ ↦ False) (Ok := StartPlace lib) hlib
          (fun _ h ↦ CodePc.prog (hok₀ _ h)) hy hK hW (fun q hq hin ↦ hq.elim (fun hF ↦ hFW q (hW q hin) hF) (· hin))
          hD (fun _ h ↦ .inr (.inl (hok₀ _ h))) hinv h))
      hp hmM Lift.noReadOn_none with
    hrun | ⟨m', s', hm, hm', hQ, hp', hq', -, hst⟩
  · exact .inl hrun
  refine .inr ⟨m', s', hm, hm', hQ, hp', ?_, fun hd ↦ ?_⟩
  · have h := count_keep r i n hcnt (F₂ := fun q ↦ F q ∨ ¬ InRange a len q)
      (fun q hq ↦ .inr fun hin ↦ hca q hq (hKi.sub q (hK q hin))) hown hp.1.1.1 v hc (m' - m) (by omega)
    rw [show m + (m' - m) = m' by omega] at h
    exact h hp'.1.1.2.1 hq'
  · have h := dtors_keep r i n hy hG (F₂ := fun q ↦ F q ∨ ¬ InRange a len q)
      (fun q hq ↦ .inr fun hin ↦ hD q hin hq) hp.1.1.1 hd (m' - m) (by omega)
    rw [show m + (m' - m) = m' by omega] at h
    exact h hp'.1.1.2.1 hq' hst

/-- **A read of kept bytes, up to `M`** (`ro_stepP` by `spos_keep`): the start runs at `M`, or reached the read's end
at a fresh moment `m'`, the count on the view its `v` plus the others', and `DTORS` still set on the view if it
was. -/
theorem ro_upto {a : BitVec 64} {len : Nat} (hK : ∀ q, InRange a len q → Kp q)
    {Ok₀ : Int64 → Prop} (hok₀ : ∀ pc, Ok₀ pc → CodePc pc) (hinv : ∀ s, Ok₀ s.pc → Inv s)
    {Q : MachineState → Prop} {s : MachineState} {m : Nat}
    (h : Eventually (fun s P ↦ Sym.step1Acc (InRange a len) (fun _ ↦ False) Host.exe s P ∧ Ok₀ s.pc) Q s)
    (hp : SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s m) (hmM : m ≤ M) {v : Nat}
    (hc : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (v + o m))
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m' s', m ≤ m' ∧ m' ≤ M ∧ Q s' ∧ SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s' m' ∧
        WordAt ((r.s m').view (arch lib Call Spawn) i) tp 8 (v + o m') ∧
        (¬ WordAt ((r.s m).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) := by
  rcases spos_keep hsys hsp r i n hy.trans hG (F₂ := fun _ ↦ True) (fun _ _ ↦ trivial) hy.keep
      (fun g hg q hq ↦ hy.not_own hg hq) (W := fun _ ↦ False)
      (Lift.eventually_rel (fun _ _ h ↦ h.mono (fun _ h ↦ h) (fun _ h ↦ h)
          (fun q h ↦ .inl (hKi.sub q (hK q h)))
          (fun _ h ↦ h))
        (ro_stepP (W' := fun _ ↦ False) (Ok := StartPlace lib) hlib (fun _ h ↦ CodePc.prog (hok₀ _ h)) hy hK
          (fun _ h ↦ .inr (.inl (hok₀ _ h))) hinv h))
      hp hmM Lift.noReadOn_none with
    hrun | ⟨m', s', hm, hm', hQ, hp', hq', -, hst⟩
  · exact .inl hrun
  refine .inr ⟨m', s', hm, hm', hQ, hp', ?_, fun hd ↦ ?_⟩
  · have h := count_keep r i n hcnt (F₂ := fun _ ↦ True) (fun _ _ ↦ trivial) hown hp.1.1.1 v hc (m' - m) (by omega)
    rw [show m + (m' - m) = m' by omega] at h
    exact h hp'.1.1.2.1 hq'
  · have h := dtors_keep r i n hy hG (F₂ := fun _ ↦ True) (fun _ _ ↦ trivial) hp.1.1.1 hd (m' - m) (by omega)
    rw [show m + (m' - m) = m' by omega] at h
    exact h hp'.1.1.2.1 hq' hst

/-- **A walk on a frame in the start's stack region, up to `M`** (`frame_keep`): the start runs at `M`, or reached
the walk's end at a fresh moment `m'`, the count on the view its `v` plus the others', and `DTORS` still set on the
view if it was. -/
theorem fr_upto (hFW : ∀ q, StartWr L i box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num) {b : BitVec 64} {len : Nat}
    (hfr : ∀ q, InRange b len q → StackReg rt sp q) {Ok₀ : Int64 → Prop} (hok₀ : ∀ pc, Ok₀ pc → CodePc pc)
    (hinv : ∀ s, Ok₀ s.pc → Inv s) {Q : MachineState → Prop} {s : MachineState} {m : Nat}
    (h : Eventually (fun s P ↦ Sym.step1Acc (InRange b len) (InRange b len) Host.exe s P ∧ Ok₀ s.pc) Q s)
    (hp : SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s m) (hmM : m ≤ M) {v : Nat}
    (hc : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (v + o m))
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m' s', m ≤ m' ∧ m' ≤ M ∧ Q s' ∧ SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s' m' ∧
        WordAt ((r.s m').view (arch lib Call Spawn) i) tp 8 (v + o m') ∧
        (¬ WordAt ((r.s m).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) := by
  rcases frame_keep (hKi := hKi) hsys hsp r i n hlib hy hG (b := b) (len := len) (fun q hq ↦ hstk q (hfr q hq))
      (fun q hF hq ↦ hFW q (.inl (hstk q (hfr q hq))) hF) (fun q hq hd ↦ hap q (off_dtors hd) (hfr q hq))
      (Ok := StartPlace lib) (fun _ h ↦ CodePc.prog (hok₀ _ h)) (fun _ h ↦ .inr (.inl (hok₀ _ h))) hinv h hp
      hmM with
    hrun | ⟨m', s', hm, hm', hQ, hp', hq', -, hst⟩
  · exact .inl hrun
  refine .inr ⟨m', s', hm, hm', hQ, hp', ?_, fun hd ↦ ?_⟩
  · have h := count_keep r i n hcnt (F₂ := fun q ↦ F q ∨ ¬ InRange b len q)
      (fun q hq ↦ .inr fun hf ↦ hap q (off_tp (in_wide hq (by decide))) (hfr q hf)) hown hp.1.1.1 v hc (m' - m)
      (by omega)
    rw [show m + (m' - m) = m' by omega] at h
    exact h hp'.1.1.2.1 hq'
  · have h := dtors_keep r i n hy hG (F₂ := fun q ↦ F q ∨ ¬ InRange b len q)
      (fun q hq ↦ .inr fun hf ↦ hap q (off_dtors hq) (hfr q hf)) hp.1.1.1 hd (m' - m) (by omega)
    rw [show m + (m' - m) = m' by omega] at h
    exact h hp'.1.1.2.1 hq' hst

end

end ProverAsm.Threads.Start
