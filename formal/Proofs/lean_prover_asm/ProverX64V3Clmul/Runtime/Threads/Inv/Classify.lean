import ProverX64V3Clmul.Runtime.Threads.Pool.Store
import ProverX64V3Clmul.Runtime.Threads.Pool.Mapped
import ProverX64V3Clmul.Runtime.Threads.Start.Count

/-!
# Classified steps: the invariant's hypotheses on any `Arch`, and x86's steps classified

The plan owner's route (0): no second machine. The invariant is stated on the run's own states (`Sys L M B G` of
ANY `Arch`), through a classification of its steps:

- `Cls`: how the invariant reads a state: the tracked bytes' values (`byte`), an entry's bytes and flags
  (`ebytes`, `nt`, `fence`), each thread's pool place (`place`: step number `k` of the dispatcher's or worker's pool
  code) or claim (`claim`);
- `Classified`: every move (`Moves`) from a pool place is that place's pool step (`Pool k`: its entries and its
  effect on the tracked words, as the pin's instruction `k`), from a claim is a claim step (`Claim`: entries within
  the claim's output, reads within input and output), and any other writes no tracked byte.

`X64.arch` is one instance (proved once, per instruction of the pool's code: the ~25 cases); the toy `Abs.arch` a
second, showing the hypotheses can be met. Fairness is the run's own, and `Atomic`/`LibOff` are facts of the x86
steps (the classification's cases carry them).

Proved here, the first hard case: **the opening's plain store `movq $0, d(%r)` on `X64.arch`** (`store0_moves`): the
move's end is the next directive with `0` at the 8 bytes, and its entries are exactly `entriesOf false [span8 a]` of
the end's memory plus the `Changed` entries, which name no byte of the span: buffered (not a draining step), so the
entry joins thread 0's buffer.
-/

namespace ProverAsm.Threads.Inv

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverAsm.Threads.Pool

/-- **How the invariant reads a state of an `Arch`**. -/
structure Cls (L M B : Type) where
  byte : M → BitVec 64 → Option UInt8
  ebytes : B → List (BitVec 64 × Option UInt8)
  nt : B → Bool
  fence : B → Bool
  place : L → Option Nat
  claim : L → Prop

/-- **The steps of `A` are classified** by `C`, for the tracked bytes `Trk`, the pool's steps `Pool k` (from the
place `k`: the end, the entries, the memory the step saw) and the claims' steps `Claim`. -/
def Classified {L M B G : Type} (A : Arch L M B G) (C : Cls L M B) (Trk : BitVec 64 → Prop)
    (Pool : Nat → L → M → L → List B → Prop) (Claim : L → M → L → List B → Prop) : Prop :=
  ∀ tb g s m g' l es, Moves A tb g (s, m) g' (l, es) →
    (∃ k, C.place s = some k ∧ Pool k s m l es) ∨ (C.claim s ∧ Claim s m l es) ∨
      (C.place s = none ∧ ¬ C.claim s ∧ ∀ e ∈ es, ∀ x ∈ C.ebytes e, ¬ Trk x.1)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **The opening's plain store on `X64.arch`** (`movq $0, d(%r)` at directive `j`, off the library, neither
streaming nor a fence): every move from it ends at the next directive with `0` stored at the 8 bytes at `a`, the
registers as before, and its entries are `entriesOf false [span8 a]` of the end's memory followed by `Changed`
entries, none on the span. -/
theorem store0_moves {j : Nat} {r : Reg64} {d : Int64} (hj : Host.prog[j]? = some (storeZero r d))
    {s : MachineState} {dm : DataMem} {a : BitVec 64} (hpc : s.pc = Host.addrOf j) (hnl : ¬ lib s.pc)
    (hsf : sfAt s.pc = false) (hnt : ntAt s.pc = false)
    (ha : operandAddr .W64 { base := some (.reg r), idx := none, disp := .int64 d } s.data.regs
      ⟨Host.addrOf j, Host.addrOf (j + 1)⟩ = a)
    (hnw : a.toNat + 8 ≤ 2 ^ 64) {v : Int} (hld : Mem.loadInt dm a 8 = some v)
    {tb : BitVec 64} {g g' : G} {l : MachineState} {es : List Ent}
    (h : Moves (arch lib Call Spawn) tb g (s, dm) g' (l, es)) :
    l.pc = Host.addrOf (j + 1) ∧ l.data = { s.data with dmem := Mem.storeInt dm a 8 0 } ∧
      ∃ cs, Changed false dm l.data.dmem [span8 a hnw] cs ∧ es = entriesOf false [span8 a hnw] l.data.dmem ++ cs := by
  have hst := store_stepS (s := { s.data with dmem := dm }) hj ha hnw hld
  refine h.2 (fun _ x ↦ x.1.pc = Host.addrOf (j + 1) ∧ x.1.data = { s.data with dmem := Mem.storeInt dm a 8 0 } ∧
      ∃ cs, Changed false dm x.1.data.dmem [span8 a hnw] cs ∧
        x.2 = entriesOf false [span8 a hnw] x.1.data.dmem ++ cs) (.inr ⟨hnl, ?_⟩)
  have hv : view s dm = ⟨{ s.data with dmem := dm }, Host.addrOf j⟩ := by simp [view, hpc]
  change stepS Host.exe (view s dm) _
  rw [hv]
  refine stepS.mono (fun st _ ws hw cs hcs ↦ ?_) hst
  obtain ⟨h1, h2, rfl⟩ := hw
  have hnt' : ntAt (s, dm).1.pc = false := hnt
  have hsf' : sfAt (s, dm).1.pc = false := hsf
  rw [hnt'] at hcs
  exact ⟨h1, h2, cs, hcs, by rw [hsf', hnt']; simp⟩

/-- **A library step's entries on `X64.arch` stay within the call's writes and the library's bytes** (a claim's
`memcpy`, or a fenced call's streaming bytes): each entry names a byte of `Call.wr` or owned by the library before or
after. So a library call of a claim whose `wr` is within the claim's output writes no other tracked byte. -/
theorem lib_moves_within {s : MachineState} {dm : DataMem} (hl : lib s.pc) {tb : BitVec 64} {g g' : G}
    {l : MachineState} {es : List Ent} (h : Moves (arch lib Call Spawn) tb g (s, dm) g' (l, es)) :
    ∀ e ∈ es, ∀ x ∈ e.bytes, Call.wr tb g (view s dm) x.1 ∨ Call.own g x.1 ∨ Call.own g' x.1 := by
  have hW := moves_frame hl h
  have hE : ∀ e ∈ es, ∀ x ∈ e.bytes, (Call.wr tb g (view s dm) x.1 ∨ Call.own g x.1 ∨ Call.own g' x.1) ∨
      dm.get? x.1 ≠ l.data.dmem.get? x.1 := by
    refine h.2 (fun g' x ↦ ∀ e ∈ x.2, ∀ y ∈ e.bytes, (Call.wr tb g (view s dm) y.1 ∨ Call.own g y.1 ∨
      Call.own g' y.1) ∨ dm.get? y.1 ≠ x.1.data.dmem.get? y.1) ?_
    rcases h.1 with ⟨-, hc⟩ | ⟨hn, -⟩
    · refine .inl ⟨hl, Call.mono _ _ _ _ _ (fun g'' st _ es' he e he' y hy ↦ ?_) hc⟩
      obtain ⟨a, v, f, rfl, hw⟩ := he.2.2 e he'
      simp only [List.mem_singleton] at hy
      subst hy
      exact hw
    · exact absurd hl hn
  intro e he x hx
  rcases hE e he x hx with h' | h'
  · exact h'
  · by_contra hn
    exact h' (hW x.1 hn).symm

/-- **An untracked step on `X64.arch`** (off the library; draining or not, e.g. a `lock` on a byte the invariant
does not track, or a stack store): if its write spans avoid the tracked bytes `Trk` and its end keeps their values,
none of its entries (the fence marker, `entriesOf`, the `Changed` ones) names a tracked byte: `Classified`'s third
case. -/
theorem quiet_moves {Trk : BitVec 64 → Prop} {s : MachineState} {dm : DataMem} (hnl : ¬ lib s.pc)
    (hq : stepS Host.exe (view s dm) fun st _ ws ↦ (∀ sp ∈ ws, ∀ a ∈ addrs sp, ¬ Trk a) ∧
      ∀ a, Trk a → st.data.dmem.get? a = dm.get? a)
    {tb : BitVec 64} {g g' : G} {l : MachineState} {es : List Ent}
    (h : Moves (arch lib Call Spawn) tb g (s, dm) g' (l, es)) : ∀ e ∈ es, ∀ x ∈ e.bytes, ¬ Trk x.1 := by
  refine h.2 (fun _ x ↦ ∀ e ∈ x.2, ∀ y ∈ e.bytes, ¬ Trk y.1) (.inr ⟨hnl, ?_⟩)
  refine stepS.mono (fun st _ ws ⟨hw, hk⟩ cs hcs e he y hy ↦ ?_) hq
  simp only [List.mem_append] at he
  rcases he with (he | he) | he
  · split at he
    · simp only [List.mem_singleton] at he; subst he; cases hy
    · cases he
  · have hm : y.1 ∈ ((entriesOf (ntAt s.pc) ws st.data.dmem).flatMap Ent.bytes).map Prod.fst :=
      List.mem_map.mpr ⟨y, List.mem_flatMap.mpr ⟨e, he, hy⟩, rfl⟩
    rw [entries_bytes_fst] at hm
    obtain ⟨sp, hsp, ha⟩ := List.mem_flatMap.mp hm
    exact hw sp hsp _ ha
  · obtain ⟨a, rfl, -, hne⟩ := hcs.2 e he
    simp only [List.mem_singleton] at hy
    subst hy
    exact fun ht ↦ hne (hk a ht).symm

/-- **A claim's streaming store on `X64.arch`** (`vmovntdq`, off the library, no `sfence`): if its write spans lie
in `W` (the claim's output) and its end keeps every byte off `W`, every entry is a streaming one (`nt`), no fence, on
bytes of `W` only: what `BufFenced` and the claim's ownership need of it. -/
theorem stream_moves {W : BitVec 64 → Prop} {s : MachineState} {dm : DataMem} (hnl : ¬ lib s.pc)
    (hnt : ntAt s.pc = true) (hsf : sfAt s.pc = false)
    (hq : stepS Host.exe (view s dm) fun st _ ws ↦ (∀ sp ∈ ws, ∀ a ∈ addrs sp, W a) ∧
      ∀ a, ¬ W a → st.data.dmem.get? a = dm.get? a)
    {tb : BitVec 64} {g g' : G} {l : MachineState} {es : List Ent}
    (h : Moves (arch lib Call Spawn) tb g (s, dm) g' (l, es)) :
    ∀ e ∈ es, e.nt = true ∧ e.fence = false ∧ ∀ x ∈ e.bytes, W x.1 := by
  refine h.2 (fun _ x ↦ ∀ e ∈ x.2, e.nt = true ∧ e.fence = false ∧ ∀ y ∈ e.bytes, W y.1) (.inr ⟨hnl, ?_⟩)
  refine stepS.mono (fun st _ ws ⟨hw, hk⟩ cs hcs e he ↦ ?_) hq
  have hnt' : ntAt (s, dm).1.pc = true := hnt
  have hsf' : sfAt (s, dm).1.pc = false := hsf
  rw [hnt'] at hcs he
  rw [hsf'] at he
  simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.mem_append] at he
  rcases he with he | he
  · refine ⟨entries_nt _ _ _ e he, ?_, fun y hy ↦ ?_⟩
    · unfold entriesOf at he
      simp only [List.mem_flatMap] at he
      obtain ⟨sp, -, he⟩ := he
      split at he
      · simp only [List.mem_singleton] at he; subst he; rfl
      · simp only [List.mem_map] at he; obtain ⟨a, -, rfl⟩ := he; rfl
    · have hm : y.1 ∈ ((entriesOf true ws st.data.dmem).flatMap Ent.bytes).map Prod.fst :=
        List.mem_map.mpr ⟨y, List.mem_flatMap.mpr ⟨e, he, hy⟩, rfl⟩
      rw [entries_bytes_fst] at hm
      obtain ⟨sp, hsp, ha⟩ := List.mem_flatMap.mp hm
      exact hw sp hsp _ ha
  · obtain ⟨a, rfl, -, hne⟩ := hcs.2 e he
    refine ⟨rfl, rfl, fun y hy ↦ ?_⟩
    simp only [List.mem_singleton] at hy
    subst hy
    exact Classical.byContradiction fun hn ↦ hne (hk a hn).symm

/-- **The generation's `lock incq` on `X64.arch`, as a step of the run** (the landed `Start.rmw_mem`, an `IncStep`
at directive `j` of the placed code): the thread's buffer is empty before and after (a draining step), the word at
`a` is one more on memory, no other byte of memory changes, and the thread stands at the next directive, its
registers kept. -/
theorem inc_step (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlib : LibOffInstr lib) {code : List Directive} {k j : Nat} {rb : Reg64} {po : Int} (hp : Placed code k)
    {as ow op e} (hc : code[j]? = some (.instr (.regular as ow (.lock op e)))) (hrs : Start.IncStep code j rb po)
    {a : BitVec 64} {i : Nat} {S S' : Sys MachineState DataMem Ent G} {t : Thr MachineState}
    (h : Step (arch lib Call Spawn) i S S') (ht : S.thr i = some t) (hr : t.mode = .run)
    (hpc : t.st.pc = Host.addrOf (k + j)) (hb : reg t.st.data rb = a + BitVec.ofInt 64 po)
    (hmap : Mapped (S.view (arch lib Call Spawn) i) a 8) (hnw : NoWrap a 8) :
    S.buf i = [] ∧ S'.buf i = [] ∧ ∃ l, S'.thr i = some { t with st := l } ∧ l.pc = Host.addrOf (k + j + 1) ∧
      (∀ r, reg l.data r = reg t.st.data r) ∧
      WordAt S'.mem a 8 ((NativeRustcX64.Sym.bin .add .W64 (.load 0 0 8) (.lit 1)).eval
        (Start.envF a 8 { t.st.data with dmem := S.mem } 0)).toNat ∧
      SameOutside S.mem S'.mem (InRange a 8) := by
  obtain ⟨h0, h1, l, hl, hpc', hr', -, hw, hs⟩ := Start.rmw_mem hsys hsp hlib hp hc hrs.1 h ht hr hpc hb hmap hnw
  exact ⟨h0, h1, l, hl, hpc', hr', hw, hs⟩

end

end ProverAsm.Threads.Inv
