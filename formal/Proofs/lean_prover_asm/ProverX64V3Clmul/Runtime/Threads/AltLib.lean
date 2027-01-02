import ProverX64V3Clmul.Runtime.Threads.FrameRun
import Elf.X64.LibStep
import Bridge.ProverAsm.Statement.Runtime

/-!
# Another library beside the same code (trial, BETWEEN-ALTLIB)

The landed theorems hold for every host and every runtime that meets its contracts. This file tests the plan of
instantiating them at ANOTHER library beside the same code, one that owns no byte of the real library:

- `replayLib`, `altHost`: the same program, layout and thread pointer, the library's entries the real one's, its
  answers any relation `A` that keeps FS (`Host.withLib`). Nothing else constrains a host.
- `spec_of_ans`: at such a host a contract holds as soon as every answer `A` gives from a state of the precondition
  is a return in the post. A state from which `A` gives no answer meets every contract (`LibStep.mute_spec`), so a
  replay of the real run's answers needs no answer elsewhere.
- `rtMin`: a runtime whose invariant values only what `Runtime.inv_rec` forces (the named workers' `CURRENT` words,
  a pending worker's start block) and fixes the threads. It owns no other byte.
- `inv_of_own_unmapped`, `freePost_same`: the clause that breaks the replay of `free` at such a runtime. An
  invariant whose states own no mapped byte is a condition on the state alone. `FreeSpec` is stated for every
  runtime state `σ` with the block `(p, n)` live; where the runtime's invariant does not fix `n`, a state with a
  shorter `n` is among them, and its post forbids any change past `p + n`.
- `freePost_lazy`: the other side: a `free` that keeps memory (the block left to nobody) meets `FreePost` for every
  state. A never-reusing library meets the allocator's contracts at the least runtime, but it is not the real run.
- `step1_merge`: bytes of a small memory that the real memory does not map are never touched by a real step that
  succeeds; so fake bookkeeping of the other library (placed where the real run maps nothing) costs no walk.
-/

namespace ProverAsm.Threads.AltLib

open NativeRustcX64 NativeRustc ProverAsm.Runtime

/-! ## The host with another library -/

section Host

/-- **The library with the entries of `K`'s and the answers `A`**: at an entry, the call entered at `s` may end in
any `t` with `A s t`. -/
@[reducible] def replayLib (K : Host) (A : MachineState → MachineState → Prop)
    (hA : ∀ s t, A s t → t.data.fsBase = s.data.fsBase) : @LibStep.Lib K :=
  { entry := K.library.entry, ans := A, off := K.library.off, fs := hA }

/-- **The same program beside the library `replayLib K A`.** Only `library` differs from `K`. -/
@[reducible] def altHost (K : Host) (A : MachineState → MachineState → Prop)
    (hA : ∀ s t, A s t → t.data.fsBase = s.data.fsBase) : Host :=
  K.withLib (replayLib K A hA)

/-- A function placed in `K` is placed in the other host: the program is the same. -/
theorem placed_alt {K : Host} {A : MachineState → MachineState → Prop} {hA} {F : List Directive} {k : Nat}
    (h : @Placed K F k) : @Placed (altHost K A hA) F k := h

/-- **A contract of the other library from its answers alone**: at an entry, if every answer of `A` from a state of
`P` is a return satisfying `Q`, the contract holds at the other host. No answer at all is allowed: the contract then
holds vacuously (the runs stop there). -/
theorem spec_of_ans {K : Host} {A : MachineState → MachineState → Prop} {hA} {entry : Int64}
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (hE : K.library.entry entry)
    (h : ∀ m, P m → ∀ t, A ⟨m, entry⟩ t →
      t.pc = retOf m ∧ rspOf t.data = rspOf m + 8#64 ∧ Q m t.data) :
    @NativeRustcX64.Spec (altHost K A hA) entry P Q :=
  HostLib.Spec.host fun m hm ↦ .step _ (fun t ↦ t.pc = retOf m ∧ rspOf t.data = rspOf m + 8#64 ∧ Q m t.data)
    (.inl ⟨hE, fun t ht ↦ h m hm t ht⟩) fun _ ht ↦ .done _ ht

end Host

/-! ## A runtime owning only what the thread law forces -/

section Rt

theorem inRange_add {a : BitVec 64} {n i : Nat} (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

/-- A word stays where its bytes stay. -/
theorem wordAt_congr {d d' : DataMem} {a : BitVec 64} {n v : Nat}
    (hs : ∀ q, InRange a n q → d'.get? q = d.get? q) (h : WordAt d a n v) : WordAt d' a n v := by
  obtain ⟨hm, hw⟩ := h
  refine ⟨fun i hi ↦ by rw [hs _ (inRange_add hi)]; exact hm i hi, ?_⟩
  rw [← hw]
  unfold wordOf
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  rw [hs _ (inRange_add (List.mem_range.mp hi))]

/-- `ThreadRec` reads only bytes its state owns. -/
theorem threadRec_frame {cur : BitVec 64} {σ : RtState} {d d' : DataMem} {i : Nat}
    (hs : ∀ p, σ.own p → d'.get? p = d.get? p) (h : ThreadRec cur σ d i) : ThreadRec cur σ d' i := by
  obtain ⟨ho, v, hw, hne, hz⟩ := h
  refine ⟨ho, v, wordAt_congr (fun q hq ↦ hs q (ho q hq)) hw, hne, fun h0 ↦ ?_⟩
  obtain ⟨ha, hw'⟩ := hz h0
  exact ⟨ha, wordAt_congr (fun q hq ↦ hs q (ha q hq)) hw'⟩

/-- **The least runtime** with the budget `B`, `CURRENT` at `cur`, the threads' blocks `T₀` and records `R₀`: its
invariant fixes the threads and asks the thread law of each named worker (`ThreadRec`), nothing else. Its states may
own any bytes; only the `CURRENT` words of the named workers (and a pending worker's start block) must be owned and
mapped. -/
def rtMin (B : Nat) (cur : BitVec 64) (T₀ R₀ : Nat → BitVec 64) : Runtime where
  budget := B
  current := cur
  pre _ := True
  Inv σ d := σ.tls = T₀ ∧ σ.thr = R₀ ∧ ∀ i, 0 < i → T₀ i ≠ 0 → ThreadRec cur σ d i
  inv_frame _ _ _ h hs := ⟨h.1, h.2.1, fun i hi ht ↦ threadRec_frame hs (h.2.2 i hi ht)⟩
  inv_rec _ _ h i hi ht := h.2.2 i hi (h.1 ▸ ht)
  inv_tls _ _ _ h h' _ _ _ := ⟨h'.1.trans h.1.symm ▸ rfl, h'.2.1.trans h.2.1.symm ▸ rfl⟩

/-- The least runtime fits the pinned code and every budget from `B` on (`RuntimeFits`), with the real `CURRENT`. -/
theorem rtMin_fits [Kraken.Labels] {B S : Nat} {T₀ R₀ : Nat → BitVec 64} (hB : B ≤ S) :
    RuntimeFits (rtMin B (addrOf currentDtpoffLabel) T₀ R₀) S :=
  ⟨hB, rfl, fun _ ↦ trivial⟩

end Rt

/-- **A runtime whose state owns no mapped byte reads nothing of memory**: if `σ`'s own bytes are unmapped in both
`d` and `d'`, `Inv σ d` gives `Inv σ d'` (`inv_frame`). So such an invariant is a condition on `σ` alone and cannot
tie the live blocks, or their sizes, to the memory: at a call, every state it admits with the caller's premises is one
the contracts are stated for. -/
theorem inv_of_own_unmapped (rt : Runtime) {σ : RtState} {d d' : DataMem} (h : rt.Inv σ d)
    (hd : ∀ p, σ.own p → d.get? p = none) (hd' : ∀ p, σ.own p → d'.get? p = none) : rt.Inv σ d' :=
  rt.inv_frame σ d d' h fun p hp ↦ (hd' p hp).trans (hd p hp).symm

/-! ## The clause that breaks a replayed `free` -/

/-- **`free`'s post forbids a change past the size its state names**: a byte mapped at the call, off the block
`(p, n)` that the state `σ` names, off `σ`'s own memory and off the call's scratch stack, holds its value after the
call. `FreeSpec` is stated for EVERY `σ` at which `FreePre` holds; if the runtime's invariant does not fix the live
blocks' sizes, a state naming `(p, 1)` is among them, and a replayed answer that writes or unmaps `p + 1` (glibc
writes its bookkeeping in the block, or unmaps it) meets no post for it. -/
theorem freePost_same [Kraken.Labels] {rt : Runtime} {S n : Nat} {σ : RtState} {m m' : MachineData}
    (h : FreePost rt S σ n m m') {q : BitVec 64} (hq : ¬ InRange (reg m .rdi) n q) (ho : ¬ σ.own q)
    (hsc : ¬ scratch m S q) (hmap : (m.dmem.get? q).isSome) : m'.dmem.get? q = m.dmem.get? q := by
  obtain ⟨σ', hc, -⟩ := h
  have hmap' : ¬ (m.dmem.get? q).isNone := by
    cases h : m.dmem.get? q <;> simp_all
  rcases hc with ⟨-, hp, -⟩ | ⟨-, hp, -⟩
  · exact hp.2.2.2.1 q fun h ↦ h.elim ho (·.elim hsc (·.elim id (hmap' ·)))
  · exact hp.2.2.2.1 q fun h ↦ h.elim ho (·.elim hsc (·.elim hq (hmap' ·)))

/-- **A lazy `free` meets `FreePost` for every state**: an answer that keeps the memory and the callee-saved registers
(the block's bytes left to nobody) is a post of `free` at the least runtime, whatever block `(p, n)` the state names.
So a never-reusing library (a fresh block at each allocation, nothing given back at a free) meets `FreeSpec` at every
runtime state; what it cannot do is follow a real run that reuses or rewrites a freed block. -/
theorem freePost_lazy [Kraken.Labels] {B S n : Nat} {cur : BitVec 64} {T₀ R₀ : Nat → BitVec 64} {σ : RtState}
    {m m' : MachineData} (hpre : FreePre (rtMin B cur T₀ R₀) S σ n m)
    (hreg : ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r) (hmem : m'.dmem = m.dmem) :
    FreePost (rtMin B cur T₀ R₀) S σ n m m' := by
  obtain ⟨⟨-, hinv, ⟨hown, hdis, hmap⟩, -, ⟨hgot, hgl, hgp⟩, -⟩, -⟩ := hpre
  have hsub : ∀ L : List (BitVec 64 × Nat), ∀ b ∈ L.erase (reg m .rdi, n), b ∈ L := fun _ _ hb ↦ List.mem_of_mem_erase hb
  have hpost : ∀ L : List (BitVec 64 × Nat), (∀ b ∈ L, b ∈ σ.live) → L.Sublist σ.live →
      ∀ G Rel : BitVec 64 → Prop, RtPostRel (rtMin B cur T₀ R₀) S σ { σ with live := L } G Rel m m' := by
    intro L hl hsl G Rel
    refine ⟨⟨hreg, fun p _ h ↦ by rw [hmem]; exact h⟩, ?_, ⟨fun b hb ↦ hown b (hl b hb), hdis.sublist hsl,
      fun b hb ↦ by rw [hmem]; exact hmap b (hl b hb)⟩, fun p _ ↦ by rw [hmem], fun p hp ↦ .inl hp,
      ⟨fun l hl' ↦ by rw [hmem]; exact hgot l hl', fun b hb ↦ hgl b (hl b hb), hgp⟩, rfl, rfl⟩
    rw [hmem]
    exact hinv
  have hk : HoleKept m m' := fun p _ h ↦ by rw [hmem]; exact h
  by_cases h0 : reg m .rdi = 0
  · exact ⟨{ σ with live := σ.live }, .inl ⟨h0, hpost σ.live (fun _ h ↦ h) (List.Sublist.refl _) _ _, rfl⟩, hk⟩
  · exact ⟨{ σ with live := σ.live.erase (reg m .rdi, n) },
      .inr ⟨h0, hpost _ (hsub σ.live) List.erase_sublist _ _, rfl⟩, hk⟩

/-! ## Fake bytes where the real memory maps nothing -/

section Merge
variable [Host]

/-- `d₀` agrees with `d` wherever both map a byte. -/
def Over (d₀ d : DataMem) : Prop := ∀ q b, d₀.get? q = some b → (d.get? q).isSome → d.get? q = some b

/-- The bytes both memories map. -/
def Both (d₀ d : DataMem) (q : BitVec 64) : Prop := MappedIn d₀ q ∧ MappedIn d q

omit [Host] in
/-- Two checked posts of the same effects: both, with the accesses in both sets. -/
theorem _root_.Kraken.Effects.AllAcc.meet {Rd Wr Rd' Wr' : BitVec 64 → Prop} {P Q : MachineState → Prop} {e : Effects}
    (h : e.AllAcc Rd Wr P) (h' : e.AllAcc Rd' Wr' Q) :
    e.AllAcc (fun q ↦ Rd q ∧ Rd' q) (fun q ↦ Wr q ∧ Wr' q) fun s ↦ P s ∧ Q s := by
  induction e with
  | done a => exact ⟨h, h'⟩
  | @undefined _ _ cont ih => exact fun v => ih v (h v) (h' v)
  | require_read_access sp cont ih =>
    exact ⟨fun a h1 h2 ↦ ⟨h.1 a h1 h2, h'.1 a h1 h2⟩, ih () h.2 h'.2⟩
  | require_write_access sp cont ih =>
    exact ⟨fun a h1 h2 ↦ ⟨h.1 a h1 h2, h'.1 a h1 h2⟩, ih () h.2 h'.2⟩
  | require_exec_access p cont ih => exact ih () h h'
  | _ => exact h.elim

/-- A step keeps which bytes are mapped. -/
theorem step1_dom {m : MachineData} {pc : Int64} {P : MachineState → Prop} (h : _root_.step1 Host.exe ⟨m, pc⟩ P) :
    _root_.step1 Host.exe ⟨m, pc⟩ fun st ↦ P st ∧ ∀ q, st.data.dmem.get? q = none ↔ m.dmem.get? q = none := by
  have := step1_frame_dmem (d₀ := m.dmem) (d₂₀ := m.dmem) (d₂ := m.dmem) (MemFrame.init (MemSub.refl _))
    (show _root_.step1 Host.exe ⟨m, pc⟩ P from h)
    (Q := fun st ↦ P st ∧ ∀ q, st.data.dmem.get? q = none ↔ m.dmem.get? q = none)
    fun m₁ d₂' pc' hf hp ↦ by
      have he : d₂' = m₁.dmem := MemFrame.eq_self (by
        refine ⟨hf.sub, fun q ↦ ?_, hf.out⟩
        exact hf.dom q)
      subst he
      exact ⟨hp, hf.dom⟩
  simpa using this

/-- The merge: `d`'s bytes, and `d₀`'s where `d` maps nothing. -/
def merge (d₀ d : DataMem) : DataMem := d₀ ∪ d

omit [Host] in
theorem merge_get? {d₀ d : DataMem} {q : BitVec 64} : (merge d₀ d).get? q = (d.get? q).or (d₀.get? q) :=
  Std.ExtHashMap.getElem?_union

/-- **Fake bytes where the real memory maps nothing are never touched.** A step that succeeds from the small memory
`d₀` and from the real one `m.dmem`, which agree where both map a byte (`Over`), accesses only bytes both map, and
each of its real ends is an end of the small step, with the same registers and place, agreeing again where both map
a byte, each memory keeping its domain. So the other library may keep its bookkeeping at bytes the real run never
maps: the real run never reads them. -/
theorem step1_merge {m : MachineData} {pc : Int64} {d₀ : DataMem} {P P' : MachineState → Prop} (hag : Over d₀ m.dmem)
    (h0 : _root_.step1 Host.exe ⟨{ m with dmem := d₀ }, pc⟩ P) (h : _root_.step1 Host.exe ⟨m, pc⟩ P') :
    Sym.step1Acc (Both d₀ m.dmem) (Both d₀ m.dmem) Host.exe ⟨m, pc⟩ fun st ↦ P' st ∧
      ∃ m₁, P ⟨m₁, st.pc⟩ ∧ st.data = { m₁ with dmem := st.data.dmem } ∧ Over m₁.dmem st.data.dmem ∧
        (∀ q, m₁.dmem.get? q = none ↔ d₀.get? q = none) ∧ (∀ q, st.data.dmem.get? q = none ↔ m.dmem.get? q = none) := by
  -- The merge agrees with the real memory on its domain and with the small one on its.
  have hR : Ag (MappedIn m.dmem) (MappedIn m.dmem) m.dmem (merge d₀ m.dmem) := fun q hq ↦ by
    have hs : (m.dmem.get? q).isSome := hq.elim id id
    show m.dmem.get? q = (merge d₀ m.dmem).get? q
    rw [merge_get?]
    cases e : m.dmem.get? q with
    | none => rw [e] at hs; exact absurd hs (by simp)
    | some b => rfl
  have hS : Ag (MappedIn d₀) (MappedIn d₀) d₀ (merge d₀ m.dmem) := fun q hq ↦ by
    have hs : (d₀.get? q).isSome := hq.elim id id
    show d₀.get? q = (merge d₀ m.dmem).get? q
    rw [merge_get?]
    cases e : d₀.get? q with
    | none => rw [e] at hs; exact absurd hs (by simp)
    | some b =>
      cases e' : m.dmem.get? q with
      | none => rfl
      | some b' => rw [← e', hag q b e (by rw [e']; rfl)]; rfl
  -- The real step and the small one, with their domains, each within its memory's mapped bytes.
  have hr := step1_mapped (step1_dom h)
  have hs := step1_mapped (step1_dom h0)
  -- Both read on the merge, then both at once there.
  have hr' := step1Acc_agree hR hr
  have hs' := step1Acc_agree hS hs
  have hb := Kraken.Effects.AllAcc.meet hr' hs'
  -- Back on the real memory, which agrees with the merge on the bytes both map.
  have hback : Ag (fun q ↦ MappedIn m.dmem q ∧ MappedIn d₀ q) (fun q ↦ MappedIn m.dmem q ∧ MappedIn d₀ q) (merge d₀ m.dmem) m.dmem :=
    fun q hq ↦ (hR q (.inl (hq.elim (·.1) (·.1)))).symm
  have hb' := step1Acc_agree (m := { m with dmem := merge d₀ m.dmem }) (d₂ := m.dmem) hback hb
  have hfin := Kraken.Effects.AllAcc.meet hr hb'
  refine Kraken.Effects.AllAcc.mono (fun q h ↦ ⟨h.2.2, h.1⟩) (fun q h ↦ ⟨h.2.2, h.1⟩)
    (Kraken.Effects.AllAcc.post ?_ hfin)
  rintro st ⟨⟨hP', hdom⟩, m₃, ⟨⟨m₂, -, -, -⟩, m₁, ⟨hP, hdom₁⟩, hag₁, he₁⟩, hag₃, he₃⟩
  refine ⟨hP', m₁, hP, ?_, ?_, hdom₁, hdom⟩
  · rw [he₃]; simp only at he₁ ⊢; rw [he₁]
  · intro q b hb hst
    have hm1 : MappedIn d₀ q := by
      unfold MappedIn; cases e : d₀.get? q with
      | none => rw [(hdom₁ q).2 e] at hb; cases hb
      | some _ => rfl
    have hmm : MappedIn m.dmem q := by
      unfold MappedIn; cases e : m.dmem.get? q with
      | none => rw [(hdom q).2 e] at hst; exact absurd hst (by simp)
      | some _ => rfl
    have e3 : m₃.dmem.get? q = st.data.dmem.get? q := hag₃ q (.inl ⟨hmm, hm1⟩)
    have e1 : m₁.dmem.get? q = m₃.dmem.get? q := hag₁ q (.inl hm1)
    rw [← e3, ← e1, hb]

end Merge

end ProverAsm.Threads.AltLib
