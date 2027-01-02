import ProverX64V3Clmul.Runtime.Threads.AltStretch

/-!
# A host with one label moved (BETWEEN-ALTLIB, round 6)

`moveHost K x f n`: the program of `K` with `x`'s label and `n` bytes of `nops` before it, laid out from `f`, where
`f + n = K`'s start. Every directive of `K` keeps its address (at index `k + 2`), every label but `x` its place (the
first `.label x` is now the new one, at `f`), and the library, refusal and thread pointer are `K`'s. So a placement
whose `x` is at fake bytes is a host, and the landed theorems hold there.

- `moveExe`, `shifted_addrOf`, `shifted_label`, `shifted_dirs`: the laid out program, directive by directive.
- `moveHost`: its `Host` fields (`addr_determines_offset` given no address of `K` is `f`, `library.off` given `f` is
  no entry of the library); `placed_move`: a function placed at `k` in `K` is placed at `k + 2`.
- `shifted_step`: a step from a pc other than `f` whose directives name no label but `K`'s own, and not `x`, is the
  same in both hosts (Kraken's `Directives.interp_mono` with `K`'s labels but `x`).
- `Eventually.offEntry`: a landed run (beside the library) is a machine run to its end or to the first entry of the
  library: a library call splits the stretch there.
- `Eventually.untilStop`, `moveBackAcc`: **the conversion**. A run of the moved host is a run of `K` to
  the same end, or to the first pc where `Moved` holds: `f`, or a pc whose directive names `x` (or a label `K` does
  not resolve). No proof that the run avoids those pcs: the run ends there.
- `moved_run`: two landed runs, each at a host with `x` moved to its own fake `fᵢ`, converted once and followed by the
  real run at `K` (`runsRun_two`) to the first end either reaches. No footprint is asked of them: a real step writes
  only bytes placement 1 maps, of `F₁` or `MineE`, and `MineE` meets `IdleW` only in `E` (`hEI`).
-/

namespace ProverAsm.Threads.AltLib

open NativeRustcX64

/-- A run to `P` under `R` is a run under `R'` to `P` or to the first state in `Stop`, if `R` and `R'` agree off
`Stop`. -/
theorem _root_.Eventually.untilStop {σ : Type} {R R' : σ → (σ → Prop) → Prop} {Stop P : σ → Prop}
    (h : ∀ s P, ¬ Stop s → R s P → R' s P) {s : σ} (hr : Eventually R P s) :
    Eventually R' (fun t ↦ P t ∨ Stop t) s := by
  induction hr with
  | done s hp => exact .done s (.inl hp)
  | step s mid hs _ ih =>
    by_cases hS : Stop s
    · exact .done s (.inr hS)
    · exact .step s _ (h s mid hS hs) ih

/-- **A run beside the library is a machine run to the same end or to the first entry of the library**, from the
thread's base. Each step off an entry is the machine's (`Host.stepOn`), so accesses any bytes. -/
theorem _root_.Eventually.offEntry [H : Host] {P : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1 Host.exe) P s) (hb : s.data.fsBase = Host.tp) :
    Eventually (Sym.step1Acc (fun _ ↦ True) (fun _ ↦ True) Host.exe)
      (fun t ↦ (P t ∧ t.data.fsBase = Host.tp) ∨ Host.library.entry t.pc) s :=
  (h.atBase hb).untilStop fun _ _ he hst ↦ Kraken.Effects.AllAcc.of_all (hst.resolve_left fun h ↦ he h.1).2

section Move
variable (K : Host) (x : Label) (f : Int64) (d : Bool) (n : Nat)

/-- The `n` bytes after the moved label: data (zeros) when `d`, which an entry of the library may be at, else `nops`. -/
def padD : Bool → Nat → Directive
  | true, n => .byteArray ⟨Array.replicate n 0⟩
  | false, n => .nops n

/-- The directives put before `K`'s program: `x`'s label, then `n` bytes of padding. -/
abbrev movePre : Program := [.label x, padD d n]

/-- The moved program. -/
abbrev moveProg : Program := movePre x d n ++ K.prog

/-- Its layout: from `f`, `K`'s sizes two directives on. -/
@[instance_reducible] def moveLayout : Kraken.Layout (moveProg K x d n) where
  start := f
  instrSize i := K.layout.instrSize (i - 2)
  instrSize_pos _ := K.layout.instrSize_pos _
  alignSize i := K.layout.alignSize (i - 2)

/-- The moved program laid out: the two directives at `f`, then `K`'s. -/
def shifted : Executable := ⟨f, ⟨.label x, 0⟩ :: ⟨padD d n, n⟩ :: (@Host.exe K).program⟩

theorem moveLayout_size (i : Nat) : (moveLayout K x f d n).size (i + 2) = K.layout.size i := by
  unfold Kraken.Layout.size
  simp only [moveProg, movePre, List.cons_append, List.nil_append, List.getElem?_cons_succ]
  split <;> simp_all <;> rfl

theorem moveLayout_size_one : (moveLayout K x f d n).size 1 = n := by
  cases d <;> simp [Kraken.Layout.size, moveProg, movePre, padD, ByteArray.size]

theorem moveExe : (moveLayout K x f d n).apply (moveProg K x d n) = shifted K x f d n := by
  have h1 := moveLayout_size_one K x f d n
  simp only [Kraken.Layout.apply, moveProg, movePre, List.cons_append, List.nil_append, List.mapIdx_cons, shifted,
    Host.exe, moveLayout_size] at h1 ⊢
  rw [h1]
  rfl

variable {K x f d n}
variable (hs : f + Int64.ofNat n = K.layout.start)
include hs

theorem shifted_rest : ({ startAddr := f + Int64.ofNat 0 + Int64.ofNat n, program := (@Host.exe K).program } :
    Executable) = @Host.exe K := by
  rw [show f + Int64.ofNat 0 = f from Int64.add_zero f, hs]; rfl

theorem shifted_withAddresses : (shifted K x f d n).withAddresses =
    ⟨⟨.label x, 0⟩, f⟩ :: ⟨⟨padD d n, n⟩, f + Int64.ofNat 0⟩ :: (@Host.exe K).withAddresses := by
  rw [shifted, Kraken.Executable.withAddresses, Kraken.Executable.withAddresses, shifted_rest hs]

omit hs in
theorem shifted_sizeBefore (k : Nat) : (shifted K x f d n).sizeBefore (k + 2) = n + (@Host.exe K).sizeBefore k := by
  simp [Kraken.Executable.sizeBefore, shifted, List.take_succ_cons]

omit hs in
theorem shifted_addrOf_lt {j : Nat} (hj : j < 2) : (shifted K x f d n).addrOf j = f := by
  match j, hj with
  | 0, _ | 1, _ => simp [Kraken.Executable.addrOf, Kraken.Executable.sizeBefore, shifted]

theorem shifted_addrOf (k : Nat) : (shifted K x f d n).addrOf (k + 2) = (@Host.exe K).addrOf k := by
  rw [Kraken.Executable.addrOf, shifted_sizeBefore, Int64.ofNat_add, ← Int64.add_assoc]
  change f + _ + _ = _
  rw [hs]; rfl

theorem shifted_label {l : Label} (hl : l ≠ x) :
    (Kraken.Executable.labels (shifted K x f d n)).label? l = (Kraken.Executable.labels (@Host.exe K)).label? l := by
  change List.findSome? _ _ = List.findSome? _ _
  rw [shifted_withAddresses hs]
  cases d <;> simp [Kraken.Directive.isLabel, Ne.symm hl, padD]

/-- The moved label is at `f`: the first label of a name wins. -/
theorem shifted_label_self : (Kraken.Executable.labels (shifted K x f d n)).label? x = some f := by
  change List.findSome? _ _ = _
  rw [shifted_withAddresses hs]
  simp [Kraken.Directive.isLabel]

theorem shifted_dirs {pc : Int64} (hpc : pc ≠ f) :
    (shifted K x f d n).directivesAtAddress pc = (@Host.exe K).directivesAtAddress pc := by
  simp only [Kraken.Executable.directivesAtAddress, shifted_withAddresses hs]
  simp [Ne.symm hpc]

omit hs in
/-- **The pcs where the conversion ends**: `f`, or a pc whose directives name `x`, or a label `K` does not resolve. -/
def Moved (K : Host) (x : Label) (f pc : Int64) : Prop :=
  pc = f ∨ ∃ c ∈ (@Host.exe K).directivesAtAddress pc, ∃ l ∈ Directive.usedLabels c.directive,
    l = x ∨ (Kraken.Executable.labels (@Host.exe K)).label? l = none

/-- **A step off the moved pcs is the same in both hosts.** -/
theorem shifted_step {st : MachineState} (hm : ¬ Moved K x f st.pc) (ret : MachineState → Effects) :
    (shifted K x f d n).step st ret = (@Host.exe K).step st ret := by
  have hpc : st.pc ≠ f := fun h ↦ hm (.inl h)
  let L₀ : Kraken.Labels := ⟨fun l ↦ if l = x then none else (Kraken.Executable.labels (@Host.exe K)).label? l⟩
  have h₀ : ∀ l, L₀.label? l = if l = x then none else (Kraken.Executable.labels (@Host.exe K)).label? l :=
    fun _ ↦ rfl
  have h₁ : L₀ ⊆ Kraken.Executable.labels (shifted K x f d n) := fun l a ha ↦ by
    by_cases hl : l = x
    · rw [h₀] at ha; simp [hl] at ha
    · rw [shifted_label hs hl]; rw [h₀] at ha; simpa [hl] using ha
  have h₂ : L₀ ⊆ Kraken.Executable.labels (@Host.exe K) := fun l a ha ↦ by
    by_cases hl : l = x
    · rw [h₀] at ha; simp [hl] at ha
    · rw [h₀] at ha; simpa [hl] using ha
  have hb : ∀ c ∈ (@Host.exe K).directivesAtAddress st.pc, ∀ l ∈ Directive.usedLabels c.directive, (L₀.label? l).isSome :=
    fun c hc l hl ↦ by
      have : ¬ (l = x ∨ (Kraken.Executable.labels (@Host.exe K)).label? l = none) := fun h ↦ hm (.inr ⟨c, hc, l, hl, h⟩)
      simp only [not_or] at this
      rw [h₀]; simp [this.1, Option.isSome_iff_ne_none, this.2]
  unfold Executable.step
  dsimp only
  rw [shifted_dirs hs hpc, ← Directives.interp_mono h₁ _ hb, Directives.interp_mono h₂ _ hb]

end Move

/-! ## The host -/

section Host
variable (K : Host) (x : Label) (f : Int64) (d : Bool) (n : Nat)

/-- **A moved host with the library `L`**: `K` with `x`'s label at `f`, followed by `n` bytes of padding (data when
`d`). Given `f + n` is `K`'s start (`hs`) and no directive of `K` is at `f` (`hf`). -/
@[reducible] def moveHostWith (hs : f + Int64.ofNat n = K.layout.start) (hf : ∀ k, (@Host.exe K).addrOf k ≠ f)
    (L : HostLib (moveProg K x d n) (moveLayout K x f d n)) : Host where
  prog := moveProg K x d n
  layout := moveLayout K x f d n
  addr_determines_offset j k h := by
    rw [moveExe] at h ⊢
    match j, k with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 => rfl
    | 0, k + 2 | 1, k + 2 =>
      rw [shifted_addrOf hs, shifted_addrOf_lt (by omega)] at h; exact absurd h.symm (hf k)
    | j + 2, 0 | j + 2, 1 =>
      rw [shifted_addrOf hs, shifted_addrOf_lt (by omega)] at h; exact absurd h (hf j)
    | j + 2, k + 2 =>
      rw [shifted_addrOf hs, shifted_addrOf hs] at h
      rw [shifted_sizeBefore, shifted_sizeBefore]; exact congrArg (n + ·) (K.addr_determines_offset j k h)
  library := L
  refuses := K.refuses
  tp := K.tp

/-- **`K`'s library at the moved program**, given `f` is none of its entries (`hE`). -/
def moveLib (hs : f + Int64.ofNat n = K.layout.start) (hE : ¬ K.library.entry f) :
    HostLib (moveProg K x d n) (moveLayout K x f d n) where
  entry := K.library.entry
  ans := K.library.ans
  off := fun k d' hd hz he ↦ by
    rw [moveExe] at he
    match k, hd with
    | 0, hd => simp [Kraken.Layout.size] at hz
    | 1, hd => rw [shifted_addrOf_lt (by omega)] at he; exact absurd he hE
    | k + 2, hd =>
      rw [shifted_addrOf hs] at he
      rw [moveLayout_size] at hz
      exact K.library.off k d' (by simpa using hd) hz he
  fs := K.library.fs

/-- **The moved host**: `K` with `x`'s label at `f`, `n` bytes of `nops`, and `K`'s library. -/
@[reducible] def moveHost (hs : f + Int64.ofNat n = K.layout.start) (hf : ∀ k, (@Host.exe K).addrOf k ≠ f)
    (hE : ¬ K.library.entry f) : Host :=
  moveHostWith K x f false n hs hf (moveLib K x f false n hs hE)

variable {K x f d n} {hs : f + Int64.ofNat n = K.layout.start} {hf : ∀ k, (@Host.exe K).addrOf k ≠ f}
  {L : HostLib (moveProg K x d n) (moveLayout K x f d n)}

theorem moveHost_exe : @Host.exe (moveHostWith K x f d n hs hf L) = shifted K x f d n := moveExe K x f d n

/-- The moved host's directives are `K`'s, two on. -/
theorem moveHost_addrOf (k : Nat) : @Host.addrOf (moveHostWith K x f d n hs hf L) (k + 2) = @Host.addrOf K k := by
  change (@Host.exe (moveHostWith K x f d n hs hf L)).addrOf (k + 2) = _
  rw [moveHost_exe, shifted_addrOf hs]; rfl

/-- **A function placed at `k` in `K`, with no `.label x`, is placed at `k + 2` in the moved host.** -/
theorem placed_move {F : List Directive} {k : Nat} (hp : @Placed K F k) (hx : x ∉ Kraken.Program.labels F) :
    @Placed (moveHostWith K x f d n hs hf L) F (k + 2) := by
  refine ⟨?_, fun j hj ↦ ?_⟩
  · change F.IsPrefix ((movePre x d n ++ K.prog).drop (k + 2))
    rw [show (movePre x d n ++ K.prog).drop (k + 2) = K.prog.drop k by simp]; exact hp.1
  · have h := hp.2 j hj
    have hm := List.getElem_mem hj
    unfold labelFirst at h ⊢
    generalize F[j] = d' at h hm ⊢
    cases d' with
    | label l =>
      have hlx : l ≠ x := fun e ↦ hx (List.mem_filterMap.mpr ⟨_, hm, by simp [e]⟩)
      change List.findIdx? _ (movePre x d n ++ K.prog) = _
      simp only [movePre, List.cons_append, List.nil_append, List.findIdx?_cons]
      cases d <;> simp [Ne.symm hlx, h, padD] <;> omega
    | _ => trivial

/-- **The conversion, within a footprint**: a run of the moved host is a run of `K` to the same end, or to the first
moved pc. -/
theorem moveBackAcc {Rd Wr : BitVec 64 → Prop} {P : MachineState → Prop} {s : MachineState}
    (hr : Eventually (Sym.step1Acc Rd Wr (@Host.exe (moveHostWith K x f d n hs hf L))) P s) :
    Eventually (Sym.step1Acc Rd Wr (@Host.exe K)) (fun t ↦ P t ∨ Moved K x f t.pc) s :=
  hr.untilStop fun st Q hm h ↦ by
    unfold Sym.step1Acc at h ⊢
    rwa [moveHost_exe, shifted_step hs hm] at h

end Host

/-! ## The stretch from two moved hosts -/

section Run
open ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

variable [K : Host] {lib : Int64 → Prop} {G : Type} {Calls : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Calls Spawn)} {tb : BitVec 64} {L : PoolLayout} {E Z : BitVec 64 → Prop}
  {H : List (BitVec 64 × Nat)} {F₁ F₂ : BitVec 64 → Prop}

/-- **A stretch at the moments of the run, from two moved hosts**: the landed run `h₁` at the host with `x` at `f₁`
and `h₂` at the one with `x` at `f₂`, each from the thread's base, give thread 0's run to the first end either
reaches: the landed one, or the first entry of the library (a library call splits the stretch there), or the first
pc where `Moved` holds. -/
theorem moved_run (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) (hT : TextOk lib)
    (hlow : ∀ k q, F₁ q ∨ F₂ q → ((r.s k).view (arch lib Calls Spawn) 0).get? q = none)
    (hM₁ : ∀ q, F₁ q → ¬ MineZ L E Z H q) (hM₂ : ∀ q, F₂ q → ¬ MineZ L E Z H q) (hF : ∀ q, F₁ q → ¬ F₂ q)
    (hFI : ∀ q, F₁ q → ¬ IdleW L q) (hEI : ∀ q, E q → ¬ IdleW L q)
    {x : Label} {f₁ f₂ : Int64} {n₁ n₂ : Nat} {hs₁ : f₁ + Int64.ofNat n₁ = K.layout.start}
    {hs₂ : f₂ + Int64.ofNat n₂ = K.layout.start} {hf₁ : ∀ k, (@Host.exe K).addrOf k ≠ f₁}
    {hf₂ : ∀ k, (@Host.exe K).addrOf k ≠ f₂} {hE₁ : ¬ K.library.entry f₁} {hE₂ : ¬ K.library.entry f₂}
    {Q₁ Q₂ : MachineState → Prop} {s : MachineState} {m₂ : MachineData}
    (h₁ : Eventually (@step1 (moveHost K x f₁ n₁ hs₁ hf₁ hE₁) (@Host.exe (moveHost K x f₁ n₁ hs₁ hf₁ hE₁))) Q₁ s)
    (h₂ : Eventually (@step1 (moveHost K x f₂ n₂ hs₂ hf₂ hE₂) (@Host.exe (moveHost K x f₂ n₂ hs₂ hf₂ hE₂))) Q₂
      ⟨m₂, s.pc⟩)
    (hb₁ : s.data.fsBase = Host.tp) (hb₂ : m₂.fsBase = Host.tp)
    (hs : Shape F₁ (MineZ L E Z H) s.data) (h2 : Second F₂ (MineZ L E Z H) s.data m₂) :
    RunsRun lib Calls Spawn r tb L E Z
      (EndTwo F₂ (MineZ L E Z H) H
        (fun t ↦ ((Q₁ t ∧ t.data.fsBase = Host.tp) ∨ Host.library.entry t.pc) ∨ Moved K x f₁ t.pc)
        (fun t ↦ ((Q₂ t ∧ t.data.fsBase = Host.tp) ∨ Host.library.entry t.pc) ∨ Moved K x f₂ t.pc)) s H := by
  have r₁ := moveBackAcc (Eventually.offEntry (H := moveHost K x f₁ n₁ hs₁ hf₁ hE₁) h₁ hb₁)
  have r₂ := (moveBackAcc (Eventually.offEntry (H := moveHost K x f₂ n₂ hs₂ hf₂ hE₂) h₂ hb₂)).ofAcc
  refine runsRun_two hsys hsp hT hlow hM₁ hM₂ hF (fun q _ h ↦ ?_) s r₁ m₂ hs h2
    (r₂.of_imp fun st _ h (_ : ¬ lib st.pc) ↦ h)
  rcases h with h | ⟨h | h, -⟩
  · exact hFI q h
  · exact fun hi ↦ hi.elim h.2.2.1 h.2.2.2
  · exact hEI q h

end Run

end ProverAsm.Threads.AltLib
