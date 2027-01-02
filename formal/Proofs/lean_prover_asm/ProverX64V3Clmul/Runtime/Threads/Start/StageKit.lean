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

`carry_upto` is the carrying they share (and `Stage9`'s `frun_upto`). `stkFrame`: a frame of the start below `sp`
lies in the start's stack region, mapped; `tFrame` is `thread_start`'s (the 88 bytes at `sp - 80`).
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Runtime.LibcWitness (inRange_ofNat eq_add_of_inRange)

/-- The start's stack region below `sp`. -/
abbrev StackReg (rt : Runtime) (sp q : BitVec 64) : Prop :=
  InRange (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8) q

/-- **A frame of the start in its stack region**: the `len` bytes at `sp - o` (`o` within `startFrames`, the frame
ending at most at the entry's return address) are in the region, mapped where the region is, and do not wrap. -/
theorem stkFrame {d : DataMem} {rt : Runtime} {sp : BitVec 64} (h : StartStack d rt sp) {o len : Nat}
    (hlen : len ≤ o + 8) (ho : o ≤ startFrames) :
    (∀ q, InRange (sp - BitVec.ofNat 64 o) len q → StackReg rt sp q) ∧ Mapped d (sp - BitVec.ofNat 64 o) len ∧
      (sp - BitVec.ofNat 64 o).toNat + len ≤ 2 ^ 64 := by
  have hnw := h.noWrap
  unfold NoWrap at hnw
  have hD : o ≤ startDepth rt := by unfold startDepth; omega
  have hfb : ∀ j < len, StackReg rt sp (sp - BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
    intro j hj
    unfold StackReg InRange
    bv_omega
  refine ⟨fun q hq ↦ ?_, fun j hj ↦ ?_, by bv_omega⟩
  · obtain ⟨he, hlt⟩ := eq_add_of_inRange hq
    rw [he]; exact hfb _ hlt
  · obtain ⟨he, hlt⟩ := eq_add_of_inRange (hfb j hj)
    rw [he]; exact h.mapped _ hlt

/-- **`thread_start`'s frame in the start's stack region**: its 88 bytes at `sp - 80`. -/
theorem tFrame {d : DataMem} {rt : Runtime} {sp : BitVec 64} (h : StartStack d rt sp) :
    (∀ q, InRange (sp - 80#64) 88 q → StackReg rt sp q) ∧ Mapped d (sp - 80#64) 88 ∧
      (sp - 80#64).toNat + 88 ≤ 2 ^ 64 :=
  stkFrame h (by decide) (by decide)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop}
  (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
  (hlib : TextOk lib)
  {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
  {tb sp box tp dp p wp np : BitVec 64} {num nl : Nat} {o : Nat → Nat} {M : Nat} {Inv : MachineState → Prop}
  {Kp : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp Kp (StartWr L i box tp wp num))
  (hG : Guard r i F R Lg Inv n n M) (hcnt : CountOn r i F tp o n M)
  (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
include hsys hsp hlib hy hG hcnt hown

omit hsys hsp hlib in
/-- **The count and a set `DTORS` across a piece of a stage** (`count_keep`, `dtors_keep`): from a position at `m` to
one at `m'`, the thread's steps keeping `F₂` (the count's and `DTORS`' bytes among them) and standing at states of
`Inv`, the count on the view stays its `v` references plus the others', and `DTORS`, set at `m`, stays set. -/
theorem carry_upto {F₂ : BitVec 64 → Prop} (hcF : ∀ q, InRange tp 8 q → F₂ q)
    (hdF : ∀ q, InRange (addrOf dtorsKeyLabel) 8 q → F₂ q) {Rd : BitVec 64 → Prop} {s s' : MachineState}
    {m m' : Nat} (hp : SPos r i n tb F Rd R s m) (hm : m ≤ m') (hm' : m' ≤ M) (hp' : SPos r i n tb F Rd R s' m')
    (hq : Lift.Quiet r i F₂ m m') (hst : ∀ j, m ≤ j → j < m' → StandsAt r i Inv j) {v : Nat}
    (hc : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (v + o m)) :
    WordAt ((r.s m').view (arch lib Call Spawn) i) tp 8 (v + o m') ∧
      (¬ WordAt ((r.s m).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
        ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact ⟨count_keep r i n hcnt hcF hown hp.1.1.1 v hc e hm' hp'.1.1.2.1 hq,
    fun hd ↦ dtors_keep r i n hy hG hdF hp.1.1.1 hd e hm' hp'.1.1.2.1 hq hst⟩

/-- **An access of a kept word that the thread alone writes, up to `M`** (`word_stepP` by `spos_keep`), from places
`Ok₀` of the program that are places of the start: the start runs at `M`, or reached the access's end at a fresh
moment `m'`, the count on the view its `v` plus the others', and `DTORS` still set on the view if it was; thread `i`
stood at states of `Inv` from `m` up to `m'`, and its steps kept `DTORS`' bytes (`DKept`). -/
theorem wordO_upto_st {Wr₀ : BitVec 64 → Prop} (hFW : ∀ q, Wr₀ q → ¬ F q)
    (hca : StartCountApart L i box tp dp p wp np nl num) {a : BitVec 64} {len : Nat}
    (hK : ∀ q, InRange a len q → Kp q)
    (hW : ∀ q, InRange a len q → Wr₀ q)
    (hD : ∀ q, InRange a len q → ¬ InRange (addrOf dtorsKeyLabel) 8 q) {Ok₀ : Int64 → Prop}
    (hpl : ∀ pc, Ok₀ pc → StartPlace lib pc) (hinv : ∀ s, Ok₀ s.pc → Inv s)
    {Q : MachineState → Prop} {s : MachineState}
    {m : Nat} (h : Eventually (fun s P ↦ Sym.step1Acc (InRange a len) (InRange a len) Host.exe s P ∧ Ok₀ s.pc) Q s)
    (hp : SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s m) (hmM : m ≤ M) {v : Nat}
    (hc : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (v + o m))
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b)
    (hWr₀ : ∀ q, Wr₀ q → StartWr L i box tp wp num q := by exact fun _ h ↦ StartWrO.wr h) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m' s', m ≤ m' ∧ m' ≤ M ∧ Q s' ∧ SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s' m' ∧
        WordAt ((r.s m').view (arch lib Call Spawn) i) tp 8 (v + o m') ∧
        (¬ WordAt ((r.s m).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) ∧
        (∀ j, m ≤ j → j < m' → StandsAt r i Inv j) ∧ DKept r i m m' := by
  rcases spos_keep hsys hsp r i n hy.trans hG (F₂ := fun q ↦ F q ∨ ¬ InRange a len q) (fun _ h ↦ .inl h)
      hy.keep (fun g hg q hq ↦ hy.not_own hg hq) (W := fun _ ↦ False)
      (Lift.eventually_rel (fun _ _ h ↦ h.mono (fun _ h ↦ h) (fun _ h ↦ h)
          (fun q h ↦ .inl (hKi.sub q (hK q h)))
          (fun _ h ↦ h))
        (word_stepP (F := fun q ↦ F q ∨ ¬ InRange a len q) (W' := fun _ ↦ False) (Ok := StartPlace lib) hlib
          hy hK (fun q h ↦ hWr₀ q (hW q h)) (fun q hq hin ↦ hq.elim (fun hF ↦ hFW q (hW q hin) hF) (· hin)) hD hpl hinv h))
      hp hmM Lift.noReadOn_none with
    hrun | ⟨m', s', hm, hm', hQ, hp', hq', -, hst⟩
  · exact .inl hrun
  have hdF : ∀ q, InRange (addrOf dtorsKeyLabel) 8 q → F q ∨ ¬ InRange a len q := fun q hq ↦
    .inr fun hin ↦ hD q hin hq
  have hcd := carry_upto hy hG hcnt hown (fun q hq ↦ .inr fun hin ↦ hca q hq (hKi.sub q (hK q hin))) hdF
    hp hm hm' hp' hq' hst hc
  exact .inr ⟨m', s', hm, hm', hQ, hp', hcd.1, hcd.2, hst, dkept_of hy hG hdF hp.1.1.1 hm' hq' hst⟩

/-- **An access of a kept word that the thread alone writes, up to `M`** (`wordO_upto_st` without the states). -/
theorem wordO_upto {Wr₀ : BitVec 64 → Prop} (hFW : ∀ q, Wr₀ q → ¬ F q)
    (hca : StartCountApart L i box tp dp p wp np nl num) {a : BitVec 64} {len : Nat}
    (hK : ∀ q, InRange a len q → Kp q)
    (hW : ∀ q, InRange a len q → Wr₀ q)
    (hD : ∀ q, InRange a len q → ¬ InRange (addrOf dtorsKeyLabel) 8 q) {Ok₀ : Int64 → Prop}
    (hpl : ∀ pc, Ok₀ pc → StartPlace lib pc) (hinv : ∀ s, Ok₀ s.pc → Inv s)
    {Q : MachineState → Prop} {s : MachineState}
    {m : Nat} (h : Eventually (fun s P ↦ Sym.step1Acc (InRange a len) (InRange a len) Host.exe s P ∧ Ok₀ s.pc) Q s)
    (hp : SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s m) (hmM : m ≤ M) {v : Nat}
    (hc : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (v + o m))
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b)
    (hWr₀ : ∀ q, Wr₀ q → StartWr L i box tp wp num q := by exact fun _ h ↦ StartWrO.wr h) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m' s', m ≤ m' ∧ m' ≤ M ∧ Q s' ∧ SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s' m' ∧
        WordAt ((r.s m').view (arch lib Call Spawn) i) tp 8 (v + o m') ∧
        (¬ WordAt ((r.s m).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) :=
  (wordO_upto_st hsys hsp hlib hy hG hcnt hown hFW hca hK hW hD hpl hinv h hp hmM hc hKi hWr₀).imp_right
    fun ⟨m', s', h1, h2, h3, h4, h5, h6, _⟩ ↦ ⟨m', s', h1, h2, h3, h4, h5, h6⟩

/-- **An access of a kept word that the thread alone writes, up to `M`** (`wordO_upto_st` at the start's functions,
`CodePc`). -/
theorem word_upto_st {Wr₀ : BitVec 64 → Prop} (hFW : ∀ q, Wr₀ q → ¬ F q)
    (hca : StartCountApart L i box tp dp p wp np nl num) {a : BitVec 64} {len : Nat}
    (hK : ∀ q, InRange a len q → Kp q)
    (hW : ∀ q, InRange a len q → Wr₀ q)
    (hD : ∀ q, InRange a len q → ¬ InRange (addrOf dtorsKeyLabel) 8 q) {Ok₀ : Int64 → Prop}
    (hok₀ : ∀ pc, Ok₀ pc → CodePc pc) (hinv : ∀ s, Ok₀ s.pc → Inv s) {Q : MachineState → Prop} {s : MachineState}
    {m : Nat} (h : Eventually (fun s P ↦ Sym.step1Acc (InRange a len) (InRange a len) Host.exe s P ∧ Ok₀ s.pc) Q s)
    (hp : SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s m) (hmM : m ≤ M) {v : Nat}
    (hc : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (v + o m))
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b)
    (hWr₀ : ∀ q, Wr₀ q → StartWr L i box tp wp num q := by exact fun _ h ↦ StartWrO.wr h) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m' s', m ≤ m' ∧ m' ≤ M ∧ Q s' ∧ SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s' m' ∧
        WordAt ((r.s m').view (arch lib Call Spawn) i) tp 8 (v + o m') ∧
        (¬ WordAt ((r.s m).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) ∧
        (∀ j, m ≤ j → j < m' → StandsAt r i Inv j) ∧ DKept r i m m' :=
  wordO_upto_st hsys hsp hlib hy hG hcnt hown hFW hca hK hW hD (fun _ h ↦ .inr (.inl (hok₀ _ h))) hinv h hp hmM hc
    hKi hWr₀

/-- **An access of a kept word that the thread alone writes, up to `M`** (`word_upto_st` without the states). -/
theorem word_upto {Wr₀ : BitVec 64 → Prop} (hFW : ∀ q, Wr₀ q → ¬ F q)
    (hca : StartCountApart L i box tp dp p wp np nl num) {a : BitVec 64} {len : Nat}
    (hK : ∀ q, InRange a len q → Kp q)
    (hW : ∀ q, InRange a len q → Wr₀ q)
    (hD : ∀ q, InRange a len q → ¬ InRange (addrOf dtorsKeyLabel) 8 q) {Ok₀ : Int64 → Prop}
    (hok₀ : ∀ pc, Ok₀ pc → CodePc pc) (hinv : ∀ s, Ok₀ s.pc → Inv s) {Q : MachineState → Prop} {s : MachineState}
    {m : Nat} (h : Eventually (fun s P ↦ Sym.step1Acc (InRange a len) (InRange a len) Host.exe s P ∧ Ok₀ s.pc) Q s)
    (hp : SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s m) (hmM : m ≤ M) {v : Nat}
    (hc : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (v + o m))
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b)
    (hWr₀ : ∀ q, Wr₀ q → StartWr L i box tp wp num q := by exact fun _ h ↦ StartWrO.wr h) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m' s', m ≤ m' ∧ m' ≤ M ∧ Q s' ∧ SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s' m' ∧
        WordAt ((r.s m').view (arch lib Call Spawn) i) tp 8 (v + o m') ∧
        (¬ WordAt ((r.s m).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) :=
  (word_upto_st hsys hsp hlib hy hG hcnt hown hFW hca hK hW hD hok₀ hinv h hp hmM hc hKi hWr₀).imp_right
    fun ⟨m', s', h1, h2, h3, h4, h5, h6, _⟩ ↦ ⟨m', s', h1, h2, h3, h4, h5, h6⟩

/-- **A read of kept bytes, up to `M`** (`ro_stepP` by `spos_keep`), from places `Ok₀` of the program that are places
of the start: the start runs at `M`, or reached the read's end at a fresh moment `m'`, the count on the view its `v`
plus the others', and `DTORS` still set on the view if it was; thread `i` stood at states of `Inv` from `m` up to
`m'`, and its steps kept `DTORS`' bytes (`DKept`). -/
theorem roO_upto_st {a : BitVec 64} {len : Nat} (hK : ∀ q, InRange a len q → Kp q)
    {Ok₀ : Int64 → Prop} (hpl : ∀ pc, Ok₀ pc → StartPlace lib pc)
    (hinv : ∀ s, Ok₀ s.pc → Inv s)
    {Q : MachineState → Prop} {s : MachineState} {m : Nat}
    (h : Eventually (fun s P ↦ Sym.step1Acc (InRange a len) (fun _ ↦ False) Host.exe s P ∧ Ok₀ s.pc) Q s)
    (hp : SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s m) (hmM : m ≤ M) {v : Nat}
    (hc : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (v + o m))
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m' s', m ≤ m' ∧ m' ≤ M ∧ Q s' ∧ SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s' m' ∧
        WordAt ((r.s m').view (arch lib Call Spawn) i) tp 8 (v + o m') ∧
        (¬ WordAt ((r.s m).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) ∧
        (∀ j, m ≤ j → j < m' → StandsAt r i Inv j) ∧ DKept r i m m' := by
  rcases spos_keep hsys hsp r i n hy.trans hG (F₂ := fun _ ↦ True) (fun _ _ ↦ trivial) hy.keep
      (fun g hg q hq ↦ hy.not_own hg hq) (W := fun _ ↦ False)
      (Lift.eventually_rel (fun _ _ h ↦ h.mono (fun _ h ↦ h) (fun _ h ↦ h)
          (fun q h ↦ .inl (hKi.sub q (hK q h)))
          (fun _ h ↦ h))
        (ro_stepP (W' := fun _ ↦ False) (Ok := StartPlace lib) hlib hy hK hpl hinv h))
      hp hmM Lift.noReadOn_none with
    hrun | ⟨m', s', hm, hm', hQ, hp', hq', -, hst⟩
  · exact .inl hrun
  have hcd := carry_upto hy hG hcnt hown (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) hp hm hm' hp' hq' hst hc
  exact .inr ⟨m', s', hm, hm', hQ, hp', hcd.1, hcd.2, hst,
    dkept_of hy hG (fun _ _ ↦ trivial) hp.1.1.1 hm' hq' hst⟩

/-- **A read of kept bytes, up to `M`** (`roO_upto_st` at the start's functions, `CodePc`). -/
theorem ro_upto_st {a : BitVec 64} {len : Nat} (hK : ∀ q, InRange a len q → Kp q)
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
          ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) ∧
        (∀ j, m ≤ j → j < m' → StandsAt r i Inv j) ∧ DKept r i m m' :=
  roO_upto_st hsys hsp hlib hy hG hcnt hown hK (fun _ h ↦ .inr (.inl (hok₀ _ h))) hinv h hp hmM hc hKi

/-- **A read of kept bytes, up to `M`** (`ro_upto_st` without the states). -/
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
          ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) :=
  (ro_upto_st hsys hsp hlib hy hG hcnt hown hK hok₀ hinv h hp hmM hc hKi).imp_right
    fun ⟨m', s', h1, h2, h3, h4, h5, h6, _, _⟩ ↦ ⟨m', s', h1, h2, h3, h4, h5, h6⟩

/-- **A walk on a frame in the start's stack region, up to `M`** (`frame_keep`): the start runs at `M`, or reached
the walk's end at a fresh moment `m'`, the count on the view its `v` plus the others', and `DTORS` still set on the
view if it was; thread `i` stood at states of `Inv` from `m` up to `m'`, and its steps kept `DTORS`' bytes
(`DKept`). -/
theorem fr_upto_st (hFW : ∀ q, StartWrO L i tb box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp)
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
          ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) ∧
        (∀ j, m ≤ j → j < m' → StandsAt r i Inv j) ∧ DKept r i m m' := by
  rcases frame_keep (hKi := hKi) hsys hsp r i n hlib hy hG (b := b) (len := len) (fun q hq ↦ hstk q (hfr q hq))
      (fun q hF hq ↦ hFW q (.inl (hstk q (hfr q hq))) hF) (fun q hq hd ↦ hap q (off_dtors hd) (hfr q hq))
      (Ok := StartPlace lib) (fun _ h ↦ .inr (.inl (hok₀ _ h))) hinv h hp
      hmM with
    hrun | ⟨m', s', hm, hm', hQ, hp', hq', -, hst⟩
  · exact .inl hrun
  have hdF : ∀ q, InRange (addrOf dtorsKeyLabel) 8 q → F q ∨ ¬ InRange b len q := fun q hq ↦
    .inr fun hf ↦ hap q (off_dtors hq) (hfr q hf)
  have hcd := carry_upto hy hG hcnt hown
    (fun q hq ↦ .inr fun hf ↦ hap q (off_tp (in_wide hq (by decide))) (hfr q hf)) hdF hp hm hm' hp' hq' hst hc
  exact .inr ⟨m', s', hm, hm', hQ, hp', hcd.1, hcd.2, hst, dkept_of hy hG hdF hp.1.1.1 hm' hq' hst⟩

/-- **A walk on a frame in the start's stack region, up to `M`** (`fr_upto_st` without the states). -/
theorem fr_upto (hFW : ∀ q, StartWrO L i tb box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp)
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
          ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) :=
  (fr_upto_st hsys hsp hlib hy hG hcnt hown hFW hstk hap hfr hok₀ hinv h hp hmM hc hKi).imp_right
    fun ⟨m', s', h1, h2, h3, h4, h5, h6, _, _⟩ ↦ ⟨m', s', h1, h2, h3, h4, h5, h6⟩

end

end ProverAsm.Threads.Start
