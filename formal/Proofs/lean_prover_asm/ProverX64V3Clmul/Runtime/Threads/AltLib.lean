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
- Round 2, the pin: `rtC` owns a counter (at non-canonical addresses) and admits at call `i` only the state `gs i` (`rtC_pin`). A
  real `free` and a real allocation, stripped, are posts at `gs i` (`freePost_strip`, `allocated_strip`, through
  `rtPostRel_strip'`).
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

/-! ## Round 2: the counter runtime and the replay of a real `free`

The other library owns a counter at `τ` (in the non-canonical range `[2 ^ 56, 2 ^ 64 - 2 ^ 56)`, where no process maps a byte) and the fake words of
its bookkeeping (`O`, its only own bytes). `gs i` is the runtime state at the `i`th library call of the given real run;
`rtC` admits at a memory exactly the state that the counter names. So at call `i` the contracts are asked of `gs i`
alone, and a real post, stripped, is one of them (`freePost_strip`). -/

section Counter

/-- **The counter runtime**: a memory whose counter, the `L` bytes at `τ`, reads `i < M` admits the state `gs i` only,
with the thread law of the named workers (their `CURRENT` words among the fake bytes when the workers' blocks are fake).
The width is chosen per prefix: a prefix of `k` steps makes at most `k` library calls, so `L` bytes with `k < 256 ^ L`
count them all, and no bound on the run is needed. -/
def rtC (B L : Nat) (cur τ : BitVec 64) (gs : Nat → RtState) (M : Nat)
    (hτ : ∀ i q, InRange τ L q → (gs i).own q) : Runtime where
  budget := B
  current := cur
  pre _ := True
  Inv σ d := ∃ i < M, WordAt d τ L i ∧ σ = gs i ∧ ∀ j, 0 < j → σ.tls j ≠ 0 → ThreadRec cur σ d j
  inv_frame σ d d' h hs := by
    obtain ⟨i, hi, hw, he, hr⟩ := h
    subst he
    exact ⟨i, hi, wordAt_congr (fun q hq ↦ hs q (hτ i q hq)) hw, rfl, fun j hj ht ↦ threadRec_frame hs (hr j hj ht)⟩
  inv_rec σ d h j hj ht := by
    obtain ⟨_, _, _, _, hr⟩ := h
    exact hr j hj ht
  inv_tls σ σ' d h h' _ _ _ := by
    obtain ⟨i, -, hw, he, -⟩ := h
    obtain ⟨i', -, hw', he', -⟩ := h'
    have hii : i' = i := hw'.2.symm.trans hw.2
    subst he he' hii
    exact ⟨rfl, rfl⟩

/-- **The pin**: at a memory whose counter reads `i`, the counter runtime admits `gs i` and no other state. So each
contract, stated for every admitted state, is asked at call `i` of `gs i` alone. -/
theorem rtC_pin {B L : Nat} {cur τ : BitVec 64} {gs : Nat → RtState} {M : Nat} {hτ} {σ : RtState} {d : DataMem} {i : Nat}
    (h : (rtC B L cur τ gs M hτ).Inv σ d) (hw : WordAt d τ L i) : σ = gs i := by
  obtain ⟨j, -, hj, he, -⟩ := h
  rw [he, show j = i from hj.2.symm.trans hw.2]

/-- **The stripped memory** `a` of the real memory `d`, the real library owning `own`: off the other library's bytes `O`,
a byte the library owns or of `W` (the bytes others write, all but thread 0's) is unmapped, any other is the real one. -/
def Strip (own W O : BitVec 64 → Prop) (d a : DataMem) : Prop :=
  ∀ q, ¬ O q → ((own q ∨ W q) → a.get? q = none) ∧ (¬ (own q ∨ W q) → a.get? q = d.get? q)

variable {W W' O : BitVec 64 → Prop}

theorem Strip.real {own : BitVec 64 → Prop} {d a : DataMem} (hs : Strip own W O d a) {q : BitVec 64} (hO : ¬ O q)
    (hm : (a.get? q).isSome) : ¬ (own q ∨ W q) ∧ a.get? q = d.get? q := by
  have hn : ¬ (own q ∨ W q) := fun h ↦ by rw [(hs q hO).1 h] at hm; cases hm
  exact ⟨hn, (hs q hO).2 hn⟩

theorem scratch_ret {m : MachineData} {S : Nat} {q : BitVec 64} (h : scratch m S q) : scratchRet m S q := by
  unfold scratch InRange at h
  unfold scratchRet InRange
  omega

/-- **What a real call did**, the library owning `own` before it and `own'` after it, writing the caller's bytes `Wr`
and releasing `Rel`: the callee-saved registers kept, every mapped byte off `own'` and `Rel` still mapped, and every
byte off `Wr`, the library's and the unmapped as it was. The thread model's return of a call (`LibCallAt`:
`RealRet.ofLib`) and a sequential contract's (`RtPostRel`: `RealRet.ofRtPostRel`) each give it. -/
structure RealRet (own own' Wr Rel : BitVec 64 → Prop) (m m' : MachineData) : Prop where
  regs : ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r
  kept : KeptOff (fun q ↦ own q ∨ own' q ∨ Rel q) m.dmem m'.dmem
  same : SameOutside m.dmem m'.dmem (fun q ↦ Wr q ∨ own q ∨ own' q ∨ (m.dmem.get? q).isNone)

variable {own own' Wr G Rel : BitVec 64 → Prop} {m m' : MachineData} {a a' : DataMem} {S : Nat}

/-- **The thread model's return of a call is a real return**: `LibCallAt`'s post, with the library's state going
from `g` to `g'`. -/
theorem RealRet.ofLib (h : SameOutside m.dmem m'.dmem (fun q ↦ Wr q ∨ own q ∨ own' q) ∧
      SavedOff (fun q ↦ own' q ∨ Rel q) m m') : RealRet own own' Wr Rel m m' :=
  ⟨h.2.1, fun q hq ↦ h.2.2 q fun h' ↦ hq (.inr h'),
    fun q hq ↦ h.1 q fun h' ↦ hq (h'.elim .inl fun h' ↦ .inr (h'.elim .inl fun h' ↦ .inr (.inl h')))⟩

/-- **A sequential contract's return is a real return**, the runtime going from `σr` to `σr'`. -/
theorem RealRet.ofRtPostRel [Kraken.Labels] {rt : Runtime} {σr σr' : RtState}
    (h : RtPostRel rt S σr σr' G Rel m m') : RealRet σr.own σr'.own (fun q ↦ scratch m S q ∨ G q) Rel m m' :=
  ⟨h.1.1, fun q hq ↦ h.1.2 q fun h' ↦ hq (h'.elim .inl fun h' ↦ .inr (.inr h')),
    fun q hq ↦ h.2.2.2.1 q fun h' ↦ hq (h'.elim (fun h ↦ .inr (.inl h))
    fun h' ↦ h'.elim (fun h ↦ .inl (.inl h)) fun h' ↦ h'.elim (fun h ↦ .inl (.inr h)) fun h ↦ .inr (.inr (.inr h)))⟩

/-- A stripped byte that the real call keeps is kept in the stripped memories. -/
theorem strip_same (hR : RealRet own own' Wr Rel m m') (hs : Strip own W O m.dmem a) (hs' : Strip own' W' O m'.dmem a')
    (hWW : ∀ q, W' q → W q ∨ G q) {q : BitVec 64} (hO : ¬ O q) (hm : (a.get? q).isSome) (hWr : ¬ Wr q) (hG : ¬ G q)
    (hno : ¬ own' q) : a'.get? q = a.get? q := by
  obtain ⟨hn, ha⟩ := hs.real hO hm
  have hnone : ¬ (m.dmem.get? q).isNone := by rw [← ha]; cases e : a.get? q <;> simp_all
  have hsame : m'.dmem.get? q = m.dmem.get? q :=
    hR.same q fun h ↦ h.elim hWr (·.elim (fun h ↦ hn (.inl h)) (·.elim hno hnone))
  rw [(hs' q hO).2 (fun h ↦ h.elim hno fun h ↦ (hWW q h).elim (fun h ↦ hn (.inr h)) hG), hsame, ha]

/-- A stripped byte off what the real call may release stays mapped. -/
theorem strip_kept (hR : RealRet own own' Wr Rel m m') (hs : Strip own W O m.dmem a) (hs' : Strip own' W' O m'.dmem a')
    (hWW : ∀ q, W' q → W q ∨ G q) {q : BitVec 64} (hO : ¬ O q) (hm : (a.get? q).isSome) (hRel : ¬ Rel q) (hG : ¬ G q)
    (hno : ¬ own' q) : (a'.get? q).isSome := by
  obtain ⟨hn, ha⟩ := hs.real hO hm
  have hmm : (m.dmem.get? q).isSome := by rw [← ha]; exact hm
  rw [(hs' q hO).2 (fun h ↦ h.elim hno fun h ↦ (hWW q h).elim (fun h ↦ hn (.inr h)) hG)]
  exact hR.kept q (fun h ↦ h.elim (fun h ↦ hn (.inl h)) (·.elim hno hRel)) hmm

/-- **The library gains none of the stripped bytes** off `G`, from a sequential post (`RtPostRel`'s gain clause). In the
thread model it is `Between.own`: the library owns no byte of thread 0's after the call. -/
theorem gain_strip [Kraken.Labels] {rt : Runtime} {σr σr' : RtState} (h : RtPostRel rt S σr σr' G Rel m m')
    (hs : Strip σr.own W O m.dmem a) {q : BitVec 64} (hO : ¬ O q) (hm : (a.get? q).isSome) (hG : ¬ G q) :
    ¬ σr'.own q := fun ho ↦ by
  obtain ⟨hn, ha⟩ := hs.real hO hm
  have hnone : ¬ (m.dmem.get? q).isNone := by rw [← ha]; cases e : a.get? q <;> simp_all
  exact (h.2.2.2.2.1 q ho).elim (fun h ↦ hn (.inl h)) (·.elim hnone hG)

variable [Kraken.Labels]

/-- **A real return, stripped, is a return of the counter runtime**: from a real return (`RealRet`) whose writes are
the scratch stack, the call's bytes `G` or the other library's bytes `O`, the stripped memories, the library owning
none of the stripped bytes after the call but `G`'s, the state `gs i` at the call (its slots), the next state
`gs (i + 1)` with the same own bytes `O` and the same threads, its live blocks in place after the call (`hla'`) and off
the slots, and the counter runtime's invariant after the call, the stripped call takes the counter runtime from
`gs i` to `gs (i + 1)`. -/
theorem rtPostRel_strip' {B L : Nat} {cur τ : BitVec 64} {gs : Nat → RtState} {M : Nat} {hτ} {i : Nat}
    (hR : RealRet own own' Wr G m m') (hWr : ∀ q, Wr q → scratch m S q ∨ G q ∨ O q) (hs : Strip own W O m.dmem a)
    (hs' : Strip own' W' O m'.dmem a') (hWW : ∀ q, W' q → W q ∨ G q)
    (hno : ∀ q, ¬ O q → (a.get? q).isSome → ¬ G q → ¬ own' q) (hown : ∀ j, (gs j).own = O)
    (hgot : GotSlots (gs i) a) (hgs : GotOffStack m S) (hla' : LiveApart (gs (i + 1)) a')
    (hgl' : ∀ b ∈ (gs (i + 1)).live, GotApart b.1 b.2)
    (hgG : ∀ l ∈ runtimeSyms, ∀ k < 8, ¬ G (gotAddr l + BitVec.ofNat 64 k))
    (hth : SameThreads (gs i) (gs (i + 1))) (hinv : (rtC B L cur τ gs M hτ).Inv (gs (i + 1)) a') :
    RtPostRel (rtC B L cur τ gs M hτ) S (gs i) (gs (i + 1)) G G { m with dmem := a } { m' with dmem := a' } := by
  have hO : ∀ q, O q = (gs i).own q := fun q ↦ by rw [hown]
  have hnW : ∀ q, ¬ O q → ¬ scratch m S q → ¬ G q → ¬ Wr q := fun q h1 h2 h3 h ↦
    (hWr q h).elim h2 (·.elim h3 h1)
  obtain ⟨hgw, -, hgp⟩ := hgot
  refine ⟨⟨hR.regs, fun q hq hm ↦ ?_⟩, hinv, hla', fun q hq ↦ ?_, fun q hq ↦ .inl (by rw [hown] at hq ⊢; exact hq),
    ⟨fun l hl' ↦ ?_, hgl', hgp⟩, hth⟩
  · -- KeptOff: a byte off the runtime's and off what the call releases.
    have hOq : ¬ O q := fun h ↦ hq (.inl (by rw [← hO]; exact h))
    have hG : ¬ G q := fun hg ↦ hq (.inr hg)
    exact strip_kept hR hs hs' hWW hOq hm hG hG (hno q hOq hm hG)
  · -- SameOutside: a byte off the runtime's, the scratch stack, the call's bytes and the unmapped.
    have hOq : ¬ O q := fun h ↦ hq (.inl (by rw [← hO]; exact h))
    by_cases hm : (a.get? q).isSome
    · have hsc : ¬ scratch m S q := fun h ↦ hq (.inr (.inl h))
      have hG : ¬ G q := fun h ↦ hq (.inr (.inr (.inl h)))
      exact strip_same hR hs hs' hWW hOq hm (hnW q hOq hsc hG) hG (hno q hOq hm hG)
    · exact absurd (by rw [Option.isNone_iff_eq_none]; exact Option.not_isSome_iff_eq_none.mp hm)
        fun h ↦ hq (.inr (.inr (.inr h)))
  · -- The slots: kept bytes.
    obtain ⟨hw, hnw, hno'⟩ := hgw l hl'
    refine ⟨wordAt_congr (fun q hq ↦ ?_) hw, hnw, fun k hk ↦ by rw [hown]; rw [hown] at hno'; exact hno' k hk⟩
    obtain ⟨k, hk, rfl⟩ : ∃ k < 8, q = gotAddr l + BitVec.ofNat 64 k :=
      ⟨(q - gotAddr l).toNat, hq, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm,
        BitVec.sub_add_cancel]⟩
    have hOk : ¬ O (gotAddr l + BitVec.ofNat 64 k) := fun h ↦ hno' k hk (by rw [← hO]; exact h)
    have hsc : ¬ scratch m S (gotAddr l + BitVec.ofNat 64 k) := fun h ↦ hgs l hl' k hk (scratch_ret h)
    exact strip_same hR hs hs' hWW hOk (hw.1 k hk) (hnW _ hOk hsc (hgG l hl' k hk)) (hgG l hl' k hk)
      (hno _ hOk (hw.1 k hk) (hgG l hl' k hk))

omit [Kraken.Labels] in
/-- **The live blocks kept by a call stay in place**: a sublist of `σ`'s blocks, away from what the call may write or
release, is in place after it. -/
theorem liveApart_strip {σ σn : RtState} (hR : RealRet own own' Wr G m m')
    (hs : Strip own W O m.dmem a) (hs' : Strip own' W' O m'.dmem a') (hWW : ∀ q, W' q → W q ∨ G q)
    (hno : ∀ q, ¬ O q → (a.get? q).isSome → ¬ G q → ¬ own' q)
    (hown : σ.own = O) (hown' : σn.own = O)
    (hla : LiveApart σ a) (hsub : σn.live.Sublist σ.live)
    (hfar : ∀ b ∈ σn.live, ∀ k < b.2, ¬ G (b.1 + BitVec.ofNat 64 k)) : LiveApart σn a' := by
  have hl : ∀ b ∈ σn.live, b ∈ σ.live := fun b hb ↦ hsub.subset hb
  obtain ⟨hlo, hld, hlm⟩ := hla
  refine ⟨fun b hb k hk ↦ by rw [hown']; rw [hown] at hlo; exact hlo b (hl b hb) k hk, hld.sublist hsub, fun b hb ↦ ?_⟩
  obtain ⟨hmap, rest⟩ := hlm b (hl b hb)
  refine ⟨fun k hk ↦ ?_, rest⟩
  have hOk : ¬ O (b.1 + BitVec.ofNat 64 k) := fun h ↦ hlo b (hl b hb) k hk (by rw [hown]; exact h)
  exact strip_kept hR hs hs' hWW hOk (hmap k hk) (hfar b hb k hk) (hfar b hb k hk) (hno _ hOk (hmap k hk) (hfar b hb k hk))

/-- `rtPostRel_strip'` for a call that keeps a sublist of the live blocks, away from what it writes or releases. -/
theorem rtPostRel_strip {B L : Nat} {cur τ : BitVec 64} {gs : Nat → RtState} {M : Nat} {hτ} {i : Nat}
    (hR : RealRet own own' Wr G m m') (hWr : ∀ q, Wr q → scratch m S q ∨ G q ∨ O q) (hs : Strip own W O m.dmem a)
    (hs' : Strip own' W' O m'.dmem a') (hWW : ∀ q, W' q → W q ∨ G q)
    (hno : ∀ q, ¬ O q → (a.get? q).isSome → ¬ G q → ¬ own' q) (hown : ∀ j, (gs j).own = O)
    (hla : LiveApart (gs i) a) (hgot : GotSlots (gs i) a) (hgs : GotOffStack m S)
    (hsub : (gs (i + 1)).live.Sublist (gs i).live)
    (hfar : ∀ b ∈ (gs (i + 1)).live, ∀ k < b.2, ¬ G (b.1 + BitVec.ofNat 64 k))
    (hgG : ∀ l ∈ runtimeSyms, ∀ k < 8, ¬ G (gotAddr l + BitVec.ofNat 64 k))
    (hth : SameThreads (gs i) (gs (i + 1))) (hinv : (rtC B L cur τ gs M hτ).Inv (gs (i + 1)) a') :
    RtPostRel (rtC B L cur τ gs M hτ) S (gs i) (gs (i + 1)) G G { m with dmem := a } { m' with dmem := a' } :=
  rtPostRel_strip' hR hWr hs hs' hWW hno hown hgot hgs
    (liveApart_strip hR hs hs' hWW hno (hown i) (hown (i + 1)) hla hsub hfar)
    (fun b hb ↦ hgot.2.1 b (hsub.subset hb)) hgG hth hinv

omit [Kraken.Labels] in
/-- The stripped memory keeps the hole unmapped, as the real call does. -/
theorem holeKept_strip (hk : HoleKept m m') (hhole : HoleUnmapped m.dmem) (hOh : ∀ q, O q → ¬ InHole q)
    (hs' : Strip own' W' O m'.dmem a') : HoleKept { m with dmem := a } { m' with dmem := a' } := fun q hq _ ↦ by
  have hO : ¬ O q := fun h ↦ hOh q h hq
  by_cases hw : own' q ∨ W' q
  · rw [(hs' q hO).1 hw]; rfl
  · rw [(hs' q hO).2 hw]; exact hk q hq (hhole q hq)

omit [Kraken.Labels] in
/-- Two runs of bytes, one all unmapped and one all mapped, are apart. -/
theorem apart_of_mapped {d : DataMem} {p b : BitVec 64} {n k : Nat} (hp : ∀ j < n, d.get? (p + BitVec.ofNat 64 j) = none)
    (hb : ∀ j < k, (d.get? (b + BitVec.ofNat 64 j)).isSome) (hpn : NoWrap p n) (hbk : NoWrap b k) (hk : 0 < k)
    (hn : 0 < n) : Apart p n b k := by
  unfold NoWrap at hpn hbk
  unfold Apart
  refine Classical.byContradiction fun hne ↦ ?_
  have := p.isLt
  have := b.isLt
  by_cases hle : p.toNat ≤ b.toNat
  · have hj : b.toNat - p.toNat < n := by omega
    have he : p + BitVec.ofNat 64 (b.toNat - p.toNat) = b + BitVec.ofNat 64 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (a := b.toNat - p.toNat) (by omega), Nat.zero_mod, Nat.add_zero,
        Nat.mod_eq_of_lt (a := b.toNat) (by omega), show p.toNat + (b.toNat - p.toNat) = b.toNat by omega,
        Nat.mod_eq_of_lt (by omega)]
    have h1 := hp _ hj
    have h2 := hb 0 hk
    rw [he, h1] at *
    simp_all
  · have hj : p.toNat - b.toNat < k := by omega
    have he : b + BitVec.ofNat 64 (p.toNat - b.toNat) = p + BitVec.ofNat 64 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (a := p.toNat - b.toNat) (by omega), Nat.zero_mod, Nat.add_zero,
        Nat.mod_eq_of_lt (a := p.toNat) (by omega), show b.toNat + (p.toNat - b.toNat) = p.toNat by omega,
        Nat.mod_eq_of_lt (by omega)]
    have h1 := hp 0 hn
    have h2 := hb _ hj
    rw [he, h1] at h2
    cases h2

/-- **A real allocation, stripped, is an allocation of the counter runtime at the call's state.** The real call
returned (`RealRet`, releasing nothing) writing its scratch stack or the other library's bytes (the caller's `errno`
word is among them); on success its block `(p, n)` was the library's or unmapped, is mapped after the call, none of
the library's, off the call's stack, and of a size and place that a live block has (`hsz`). The memories are stripped
with the other library's bytes `O` off the hole, a byte of `O` that the real call leaves mapped being one that was
mapped before it and not the library's (`hOnew`: the counter and the fake blocks lie in the non-canonical range, where
the real process maps nothing; the caller's `errno` word is thread 0's); the next state adds the block, or keeps the
blocks on a failure. Then the stripped call is an allocation at the counter runtime for `gs i`. -/
theorem allocated_strip {B L n : Nat} {cur τ : BitVec 64} {gs : Nat → RtState} {M : Nat} {hτ} {i : Nat}
    {align : BitVec 64 → Prop} {why : Prop}
    (hR : RealRet own own' Wr (fun _ ↦ False) m m') (hWr : ∀ q, Wr q → scratch m S q ∨ O q) (hk : HoleKept m m')
    (hc : (reg m' .rax = 0 ∧ why) ∨ (reg m' .rax ≠ 0 ∧ Mapped m'.dmem (reg m' .rax) n ∧ NoWrap (reg m' .rax) n ∧
      (∀ j < n, (own (reg m' .rax + BitVec.ofNat 64 j) ∨ (m.dmem.get? (reg m' .rax + BitVec.ofNat 64 j)).isNone) ∧
        ¬ own' (reg m' .rax + BitVec.ofNat 64 j) ∧ ¬ scratchRet m S (reg m' .rax + BitVec.ofNat 64 j)) ∧
      align (reg m' .rax)))
    (hsz : 0 < n ∧ n < 2 ^ 61 ∧ (reg m' .rax).toNat + n < 2 ^ 64)
    (hhole : HoleUnmapped m.dmem) (hOh : ∀ q, O q → ¬ InHole q)
    (hOnew : ∀ q, O q → (m'.dmem.get? q).isSome → (m.dmem.get? q).isSome ∧ ¬ own q)
    (hs : Strip own W O m.dmem a) (hs' : Strip own' W' O m'.dmem a') (hWW : ∀ q, W' q → W q ∨ False)
    (hnW : reg m' .rax ≠ 0 → ∀ j < n, ¬ W' (reg m' .rax + BitVec.ofNat 64 j))
    (hno : ∀ q, ¬ O q → (a.get? q).isSome → ¬ own' q) (hown : ∀ j, (gs j).own = O)
    (hpre : RtPre (rtC B L cur τ gs M hτ) S (gs i) { m with dmem := a })
    (hlive0 : reg m' .rax = 0 → (gs (i + 1)).live = (gs i).live)
    (hlive : reg m' .rax ≠ 0 → (gs (i + 1)).live = (reg m' .rax, n) :: (gs i).live)
    (hth : SameThreads (gs i) (gs (i + 1))) (hinv : (rtC B L cur τ gs M hτ).Inv (gs (i + 1)) a') :
    Allocated (rtC B L cur τ gs M hτ) S (gs i) (gs (i + 1)) { m with dmem := a } { m' with dmem := a' } (reg m' .rax) n
      align why := by
  obtain ⟨-, -, hla, -, hgot, hgs⟩ := hpre
  have hhk := holeKept_strip (a := a) hk hhole hOh hs'
  have hWr' : ∀ q, Wr q → scratch m S q ∨ (fun _ ↦ False) q ∨ O q := fun q h ↦ (hWr q h).imp_right .inr
  have hno' : ∀ q, ¬ O q → (a.get? q).isSome → ¬ (fun _ ↦ False) q → ¬ own' q := fun q h1 h2 _ ↦ hno q h1 h2
  rcases hc with ⟨h0, hwhy⟩ | ⟨h0, hHm, hHw, hHb, hal⟩
  · exact ⟨rtPostRel_strip hR hWr' hs hs' hWW hno' hown hla hgot hgs (by rw [hlive0 h0]; exact List.Sublist.refl _)
      (fun _ _ _ _ h ↦ h) (fun _ _ _ _ h ↦ h) hth hinv, .inl ⟨h0, hlive0 h0, hwhy⟩, hhk⟩
  -- The new block: mapped after the call, unmapped in the stripped memory before it, off the fake bytes.
  have hlo : ∀ j < n, ¬ O (reg m' .rax + BitVec.ofNat 64 j) := fun j hj hO ↦ by
    obtain ⟨hmb, hnob⟩ := hOnew _ hO (hHm j hj)
    rcases (hHb j hj).1 with h | h
    · exact hnob h
    · rw [Option.isNone_iff_eq_none.mp h] at hmb; simp at hmb
  have hnew : ∀ j < n, (a'.get? (reg m' .rax + BitVec.ofNat 64 j)).isSome := fun j hj ↦ by
    rw [(hs' _ (hlo j hj)).2 (fun h ↦ h.elim (hHb j hj).2.1 (hnW h0 j hj))]
    exact hHm j hj
  have hunm : ∀ j < n, a.get? (reg m' .rax + BitVec.ofNat 64 j) = none := fun j hj ↦ by
    by_cases hw : own (reg m' .rax + BitVec.ofNat 64 j) ∨ W (reg m' .rax + BitVec.ofNat 64 j)
    · exact (hs _ (hlo j hj)).1 hw
    · rw [(hs _ (hlo j hj)).2 hw]
      rcases (hHb j hj).1 with h | h
      · exact absurd (.inl h) hw
      · cases e : m.dmem.get? (reg m' .rax + BitVec.ofNat 64 j) <;> simp_all
  have hold := liveApart_strip (σn := { gs i with live := (gs i).live }) hR hs hs' hWW hno' (hown i) (hown i) hla
    (List.Sublist.refl _) (fun _ _ _ _ h ↦ h)
  obtain ⟨hrpos, hr61, hrend⟩ := hsz
  have hla' : LiveApart (gs (i + 1)) a' := by
    rw [LiveApart, LiveDisjoint, LiveMapped, hlive h0, hown (i + 1)]
    obtain ⟨ho, hd, hm⟩ := hold
    refine ⟨?_, List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, hd⟩, ?_⟩
    · intro b hb j hj
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hlo j hj
      · have := ho b hb j hj; rwa [hown i] at this
    · obtain ⟨hbm, hbw, -, -, hbpos, -⟩ := hla.2.2 b hb
      exact apart_of_mapped hunm hbm hHw hbw hbpos hrpos
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨hnew, hHw, h0, hr61, hrpos, hrend⟩
      · exact hm b hb
  -- The new block is off the slots: they are mapped in the stripped memory before the call, the block is not.
  have hgnew : GotApart (reg m' .rax) n := fun l hl k hk hin ↦ by
    obtain ⟨j, hj, he⟩ : ∃ j < n, gotAddr l + BitVec.ofNat 64 k = reg m' .rax + BitVec.ofNat 64 j :=
      ⟨(gotAddr l + BitVec.ofNat 64 k - reg m' .rax).toNat, hin, by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm (reg m' .rax), BitVec.sub_add_cancel]⟩
    have := (hgot.1 l hl).1.1 k hk
    rw [he, hunm j hj] at this
    cases this
  refine ⟨rtPostRel_strip' hR hWr' hs hs' hWW hno' hown hgot hgs hla' (fun b hb ↦ ?_) (fun _ _ _ _ h ↦ h) hth hinv,
    .inr ⟨h0, ⟨hnew, hHw, fun j hj ↦ ⟨.inr (.inl (by rw [hunm j hj]; rfl)),
      fun hO ↦ hlo j hj (by rwa [hown] at hO), (hHb j hj).2.2⟩⟩, hal, hlive h0⟩, hhk⟩
  rw [hlive h0] at hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact hgnew
  · exact hgot.2.1 b hb

omit [Kraken.Labels] in
/-- Two members of a pairwise list, one after erasing the other, are related one way or the other. -/
theorem pairwise_erase {α : Type} [BEq α] [LawfulBEq α] {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → ∀ {x y : α}, x ∈ l → y ∈ l.erase x → R x y ∨ R y x
  | [], _, _, _, hx, _ => absurd hx List.not_mem_nil
  | h :: t, hp, x, y, hx, hy => by
    rw [List.pairwise_cons] at hp
    rw [List.erase_cons] at hy
    by_cases e : h = x
    · subst e
      simp only [beq_self_eq_true, ↓reduceIte] at hy
      exact .inl (hp.1 y hy)
    · have hb : (h == x) = false := beq_false_of_ne e
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hy
      have hxt : x ∈ t := (List.mem_cons.mp hx).resolve_left (Ne.symm e)
      rcases hy with rfl | hy
      · exact .inr (hp.1 x hxt)
      · exact pairwise_erase hp.2 hxt hy

omit [Kraken.Labels] in
theorem not_inRange_of_apart {a b q : BitVec 64} {n k : Nat} (h : Apart a n b k ∨ Apart b k a n) (ha : NoWrap a n)
    (hb : NoWrap b k) (hq : InRange b k q) : ¬ InRange a n q := by
  unfold NoWrap at ha hb
  unfold Apart at h
  unfold InRange at hq ⊢
  rw [BitVec.toNat_sub] at hq ⊢
  have := q.isLt
  have := a.isLt
  have := b.isLt
  intro hq'
  by_cases h1 : a.toNat ≤ q.toNat <;> by_cases h2 : b.toNat ≤ q.toNat
  · rw [show 2 ^ 64 - a.toNat + q.toNat = 2 ^ 64 + (q.toNat - a.toNat) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)] at hq'
    rw [show 2 ^ 64 - b.toNat + q.toNat = 2 ^ 64 + (q.toNat - b.toNat) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)] at hq
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hq
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hq'
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hq
    omega

/-- **A real `free`, stripped, is a `free` of the counter runtime at the call's state.** The real call, of the block
`(p, n)` that `gs i` names (the caller aligns the sizes: a block's size is told by its address, `AllocCalls`), returned
(`RealRet`) writing its scratch stack, the block or the other library's bytes and releasing the block; the library gains
none of the stripped bytes off the block; the memories are stripped with the other library's bytes `O` off the hole;
the next state drops the block. Then the stripped call is `free`'s post at the counter runtime for `gs i`, the ONE
state the counter admits. -/
theorem freePost_strip {B L n : Nat} {cur τ : BitVec 64} {gs : Nat → RtState} {M : Nat} {hτ} {i : Nat}
    (hR : RealRet own own' Wr (fun q ↦ reg m .rdi ≠ 0 ∧ InRange (reg m .rdi) n q) m m')
    (hWr : ∀ q, Wr q → scratch m S q ∨ (reg m .rdi ≠ 0 ∧ InRange (reg m .rdi) n q) ∨ O q) (hk : HoleKept m m')
    (hhole : HoleUnmapped m.dmem) (hOh : ∀ q, O q → ¬ InHole q)
    (hs : Strip own W O m.dmem a) (hs' : Strip own' W' O m'.dmem a')
    (hWW : ∀ q, W' q → W q ∨ (reg m .rdi ≠ 0 ∧ InRange (reg m .rdi) n q))
    (hno : ∀ q, ¬ O q → (a.get? q).isSome → ¬ (reg m .rdi ≠ 0 ∧ InRange (reg m .rdi) n q) → ¬ own' q)
    (hown : ∀ j, (gs j).own = O)
    (hpre : FreePre (rtC B L cur τ gs M hτ) S (gs i) n { m with dmem := a })
    (hlive0 : reg m .rdi = 0 → (gs (i + 1)).live = (gs i).live)
    (hlive : reg m .rdi ≠ 0 → (gs (i + 1)).live = (gs i).live.erase (reg m .rdi, n))
    (hth : SameThreads (gs i) (gs (i + 1))) (hinv : (rtC B L cur τ gs M hτ).Inv (gs (i + 1)) a') :
    FreePost (rtC B L cur τ gs M hτ) S (gs i) n { m with dmem := a } { m' with dmem := a' } := by
  obtain ⟨⟨-, -, hla, -, hgot, hgs⟩, hblk⟩ := hpre
  refine ⟨gs (i + 1), ?_, holeKept_strip (a := a) hk hhole hOh hs'⟩
  by_cases h0 : reg m .rdi = 0
  · -- `free(NULL)`: the call's bytes are none.
    have hG : (fun q ↦ reg m .rdi ≠ 0 ∧ InRange (reg m .rdi) n q) = fun _ ↦ False :=
      funext fun q ↦ propext ⟨fun h ↦ h.1 h0, False.elim⟩
    rw [hG] at hR
    refine .inl ⟨h0, ?_, hlive0 h0⟩
    exact rtPostRel_strip hR (fun q h ↦ (hWr q h).imp_right (·.imp_left (·.1 h0))) hs hs'
      (fun q h ↦ (hWW q h).imp_right (·.1 h0)) (fun q h1 h2 _ ↦ hno q h1 h2 fun h ↦ h.1 h0) hown hla hgot hgs
      (by rw [hlive0 h0]; exact List.Sublist.refl _) (fun _ _ _ _ h ↦ h) (fun _ _ _ _ h ↦ h) hth hinv
  · have hG : (fun q ↦ reg m .rdi ≠ 0 ∧ InRange (reg m .rdi) n q) = InRange (reg m .rdi) n :=
      funext fun q ↦ propext ⟨(·.2), fun h ↦ ⟨h0, h⟩⟩
    rw [hG] at hR
    have hb := hblk.resolve_left h0
    refine .inr ⟨h0, ?_, hlive h0⟩
    refine rtPostRel_strip hR (fun q h ↦ (hWr q h).imp_right (·.imp_left (·.2))) hs hs'
      (fun q h ↦ (hWW q h).imp_right (·.2)) (fun q h1 h2 h3 ↦ hno q h1 h2 fun h ↦ h3 h.2) hown hla hgot hgs
      (by rw [hlive h0]; exact List.erase_sublist) ?_ ?_ hth hinv
    · -- A block kept live is apart from the freed one.
      intro b hb' k hk'
      rw [hlive h0] at hb'
      have hap := pairwise_erase hla.2.1 hb.1 hb'
      exact not_inRange_of_apart hap hb.2.2.1 (hla.2.2 b (List.mem_of_mem_erase hb')).2.1 (inRange_add hk')
    · -- The slots are apart from the freed block.
      intro l hl k hk' hin
      exact hgot.2.1 _ hb.1 l hl k hk' hin


omit [Kraken.Labels] in
/-- Two runs of bytes that share no byte, neither wrapping around, are apart. -/
theorem apart_of_disjoint {p b : BitVec 64} {n k : Nat} (h : ∀ j < n, ¬ InRange b k (p + BitVec.ofNat 64 j))
    (hpn : NoWrap p n) (hbk : NoWrap b k) (hk : 0 < k) (hn : 0 < n) : Apart p n b k := by
  unfold NoWrap at hpn hbk
  unfold Apart
  refine Classical.byContradiction fun hne ↦ ?_
  have := p.isLt
  have := b.isLt
  by_cases hle : p.toNat ≤ b.toNat
  · have hj : b.toNat - p.toNat < n := by omega
    have he : p + BitVec.ofNat 64 (b.toNat - p.toNat) = b + BitVec.ofNat 64 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (a := b.toNat - p.toNat) (by omega), Nat.zero_mod, Nat.add_zero,
        Nat.mod_eq_of_lt (a := b.toNat) (by omega), show p.toNat + (b.toNat - p.toNat) = b.toNat by omega,
        Nat.mod_eq_of_lt (by omega)]
    exact h _ hj (by rw [he]; exact inRange_add hk)
  · have hj : p.toNat - b.toNat < k := by omega
    have he : p + BitVec.ofNat 64 0 = b + BitVec.ofNat 64 (p.toNat - b.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (a := p.toNat - b.toNat) (by omega), Nat.zero_mod, Nat.add_zero,
        Nat.mod_eq_of_lt (a := p.toNat) (by omega), show b.toNat + (p.toNat - b.toNat) = p.toNat by omega,
        Nat.mod_eq_of_lt (by omega)]
    exact h 0 hn (by rw [he]; exact inRange_add hj)

/-- **A real `realloc`, stripped, is a `realloc` of the counter runtime at the call's state**, for the live block
`(p, n0)` that `gs i` names and the size `n` (RSI). On a failure the real call returned releasing nothing and writing
its stack or the other library's bytes (`hR0`, the old block unchanged); on a success it returned releasing the old
block and writing its stack, the old block or the other library's bytes (`hR1`), and its block `(q, n)` was the
library's, unmapped or the old block, is mapped after the call, none of the library's and off the call's stack, holds
the old block's first bytes, and has a live block's size and place (`hsz`). The memories are stripped with `O` in the
non-canonical range and off the hole; the library gains none of the stripped bytes off the old block; the next state
keeps the blocks on a failure, replaces the old block by the new one on a success. -/
theorem realloc_strip {B L n0 : Nat} {cur τ : BitVec 64} {gs : Nat → RtState} {M : Nat} {hτ} {i : Nat} {why : Prop}
    (hR0 : reg m' .rax = 0 → RealRet own own' Wr (fun _ ↦ False) m m' ∧ ∀ q, Wr q → scratch m S q ∨ O q)
    (hR1 : reg m' .rax ≠ 0 → RealRet own own' Wr (InRange (reg m .rdi) n0) m m' ∧
      ∀ q, Wr q → scratch m S q ∨ InRange (reg m .rdi) n0 q ∨ O q)
    (hk : HoleKept m m')
    (hc : (reg m' .rax = 0 ∧ why) ∨ (reg m' .rax ≠ 0 ∧ Mapped m'.dmem (reg m' .rax) (reg m .rsi).toNat ∧
      NoWrap (reg m' .rax) (reg m .rsi).toNat ∧
      (∀ j < (reg m .rsi).toNat, (own (reg m' .rax + BitVec.ofNat 64 j) ∨
          (m.dmem.get? (reg m' .rax + BitVec.ofNat 64 j)).isNone ∨
          InRange (reg m .rdi) n0 (reg m' .rax + BitVec.ofNat 64 j)) ∧
        ¬ own' (reg m' .rax + BitVec.ofNat 64 j) ∧ ¬ scratchRet m S (reg m' .rax + BitVec.ofNat 64 j)) ∧
      MallocAligned (reg m .rsi).toNat (reg m' .rax) ∧
      BytesAt m'.dmem (reg m' .rax) (bytesOf m.dmem (reg m .rdi) (min n0 (reg m .rsi).toNat))))
    (hsz : 0 < (reg m .rsi).toNat ∧ (reg m .rsi).toNat < 2 ^ 61 ∧ (reg m' .rax).toNat + (reg m .rsi).toNat < 2 ^ 64)
    (hhole : HoleUnmapped m.dmem) (hOh : ∀ q, O q → ¬ InHole q)
    (hOnew : ∀ q, O q → (m'.dmem.get? q).isSome → (m.dmem.get? q).isSome ∧ ¬ own q)
    (hs : Strip own W O m.dmem a) (hs' : Strip own' W' O m'.dmem a')
    (hWW : ∀ q, W' q → W q ∨ (reg m' .rax ≠ 0 ∧ InRange (reg m .rdi) n0 q))
    (hnW : reg m' .rax ≠ 0 → ∀ j < (reg m .rsi).toNat, ¬ W' (reg m' .rax + BitVec.ofNat 64 j))
    (hno : ∀ q, ¬ O q → (a.get? q).isSome → ¬ (reg m' .rax ≠ 0 ∧ InRange (reg m .rdi) n0 q) → ¬ own' q)
    (hown : ∀ j, (gs j).own = O)
    (hpre : RtPre (rtC B L cur τ gs M hτ) S (gs i) { m with dmem := a } ∧ (reg m .rdi, n0) ∈ (gs i).live)
    (hlive0 : reg m' .rax = 0 → (gs (i + 1)).live = (gs i).live)
    (hlive : reg m' .rax ≠ 0 → (gs (i + 1)).live = (reg m' .rax, (reg m .rsi).toNat) :: (gs i).live.erase (reg m .rdi, n0))
    (hth : SameThreads (gs i) (gs (i + 1))) (hinv : (rtC B L cur τ gs M hτ).Inv (gs (i + 1)) a') :
    (∃ σ', ((reg m' .rax = 0 ∧ RtPost (rtC B L cur τ gs M hτ) S (gs i) σ' (fun _ ↦ False) { m with dmem := a }
        { m' with dmem := a' } ∧ σ'.live = (gs i).live ∧ why) ∨
      (reg m' .rax ≠ 0 ∧ RtPostRel (rtC B L cur τ gs M hτ) S (gs i) σ' (InRange (reg m .rdi) n0)
          (InRange (reg m .rdi) n0) { m with dmem := a } { m' with dmem := a' } ∧
        Handed S (gs i) σ' (InRange (reg m .rdi) n0) { m with dmem := a } { m' with dmem := a' } (reg m' .rax)
          (reg m .rsi).toNat ∧
        MallocAligned (reg m .rsi).toNat (reg m' .rax) ∧
        BytesAt a' (reg m' .rax) (bytesOf a (reg m .rdi) (min n0 (reg m .rsi).toNat)) ∧
        σ'.live = (reg m' .rax, (reg m .rsi).toNat) :: (gs i).live.erase (reg m .rdi, n0))) ∧
      HoleKept { m with dmem := a } { m' with dmem := a' }) := by
  obtain ⟨⟨-, -, hla, -, hgot, hgs⟩, hold⟩ := hpre
  have hhk := holeKept_strip (a := a) hk hhole hOh hs'
  refine ⟨gs (i + 1), ?_, hhk⟩
  rcases hc with ⟨h0, hwhy⟩ | ⟨h0, hHm, hHw, hHb, hal, hby⟩
  · obtain ⟨hR, hWr⟩ := hR0 h0
    refine .inl ⟨h0, ?_, hlive0 h0, hwhy⟩
    exact rtPostRel_strip hR (fun q h ↦ (hWr q h).imp_right .inr) hs hs'
      (fun q h ↦ (hWW q h).imp_right fun h' ↦ h'.1 h0) (fun q h1 h2 _ ↦ hno q h1 h2 fun h ↦ h.1 h0) hown hla hgot hgs
      (by rw [hlive0 h0]; exact List.Sublist.refl _) (fun _ _ _ _ h ↦ h) (fun _ _ _ _ h ↦ h) hth hinv
  obtain ⟨hR, hWr⟩ := hR1 h0
  have hWW' : ∀ q, W' q → W q ∨ InRange (reg m .rdi) n0 q := fun q h ↦ (hWW q h).imp_right (·.2)
  have hno' : ∀ q, ¬ O q → (a.get? q).isSome → ¬ InRange (reg m .rdi) n0 q → ¬ own' q :=
    fun q h1 h2 h3 ↦ hno q h1 h2 fun h ↦ h3 h.2
  generalize hpd : reg m .rdi = p at *
  generalize hqd : reg m' .rax = q at *
  generalize hnd : (reg m .rsi).toNat = n at *
  obtain ⟨hlo0, hld, hlm⟩ := hla
  obtain ⟨hpm, hpw, -, -, hp0, -⟩ := hlm _ hold
  have hlo : ∀ j < n, ¬ O (q + BitVec.ofNat 64 j) := fun j hj hO ↦ by
    obtain ⟨hmb, hnob⟩ := hOnew _ hO (hHm j hj)
    rcases (hHb j hj).1 with h | h | h
    · exact hnob h
    · rw [Option.isNone_iff_eq_none.mp h] at hmb; simp at hmb
    · -- A byte of the old block: a live block's, none of the runtime's.
      obtain ⟨k, hk', he⟩ : ∃ k < n0, q + BitVec.ofNat 64 j = p + BitVec.ofNat 64 k :=
        ⟨(q + BitVec.ofNat 64 j - p).toNat, h, by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm p, BitVec.sub_add_cancel]⟩
      exact hlo0 _ hold k hk' (by rw [hown, ← he]; exact hO)
  -- The new block after the call: the real bytes.
  have hnewv : ∀ j < n, a'.get? (q + BitVec.ofNat 64 j) = m'.dmem.get? (q + BitVec.ofNat 64 j) := fun j hj ↦
    (hs' _ (hlo j hj)).2 (fun h ↦ h.elim (hHb j hj).2.1 (hnW h0 j hj))
  have hnew : ∀ j < n, (a'.get? (q + BitVec.ofNat 64 j)).isSome := fun j hj ↦ by rw [hnewv j hj]; exact hHm j hj
  -- Before it: unmapped in the stripped memory, or a byte of the old block.
  have hunm : ∀ j < n, a.get? (q + BitVec.ofNat 64 j) = none ∨ InRange p n0 (q + BitVec.ofNat 64 j) :=
    fun j hj ↦ by
      rcases (hHb j hj).1 with h | h | h
      · exact .inl ((hs _ (hlo j hj)).1 (.inl h))
      · by_cases hw : own (q + BitVec.ofNat 64 j) ∨ W (q + BitVec.ofNat 64 j)
        · exact .inl ((hs _ (hlo j hj)).1 hw)
        · rw [(hs _ (hlo j hj)).2 hw]
          exact .inl (by cases e : m.dmem.get? (q + BitVec.ofNat 64 j) <;> simp_all)
      · exact .inr h
  -- The blocks kept: those of `gs i` but the old one, in place after the call.
  have hkeep := liveApart_strip (σn := { gs i with live := (gs i).live.erase (p, n0) }) hR hs hs' hWW' hno' (hown i)
    (hown i) ⟨hlo0, hld, hlm⟩ List.erase_sublist fun b hb k hk' ↦
      not_inRange_of_apart (pairwise_erase hld hold hb) hpw (hlm b (List.mem_of_mem_erase hb)).2.1 (inRange_add hk')
  obtain ⟨hko, hkd, hkm⟩ := hkeep
  -- The new block is apart from each kept block: its bytes are unmapped before the call or the old block's.
  have hapart : ∀ b ∈ (gs i).live.erase (p, n0), Apart q n b.1 b.2 := fun b hb ↦ by
    obtain ⟨hbm, hbw, -, -, hbpos, -⟩ := hlm b (List.mem_of_mem_erase hb)
    refine apart_of_disjoint (fun j hj hin ↦ ?_) hHw hbw hbpos hsz.1
    obtain ⟨k, hk', he⟩ : ∃ k < b.2, q + BitVec.ofNat 64 j = b.1 + BitVec.ofNat 64 k :=
      ⟨(q + BitVec.ofNat 64 j - b.1).toNat, hin, by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm b.1, BitVec.sub_add_cancel]⟩
    rcases hunm j hj with h | h
    · have := hbm k hk'; rw [← he, h] at this; cases this
    · exact not_inRange_of_apart (pairwise_erase hld hold hb) hpw hbw hin h
  have hla' : LiveApart (gs (i + 1)) a' := by
    rw [LiveApart, LiveDisjoint, LiveMapped, hlive h0, hown (i + 1)]
    refine ⟨?_, List.pairwise_cons.mpr ⟨hapart, hkd⟩, ?_⟩
    · intro b hb j hj
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hlo j hj
      · have := hko b hb j hj; rwa [hown i] at this
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨hnew, hHw, h0, hsz.2.1, hsz.1, hsz.2.2⟩
      · exact hkm b hb
  -- The new block is off the slots: mapped before the call it would be the old block's, which is off them.
  have hgnew : GotApart q n := fun l hl k hk' hin ↦ by
    obtain ⟨j, hj, he⟩ : ∃ j < n, gotAddr l + BitVec.ofNat 64 k = q + BitVec.ofNat 64 j :=
      ⟨(gotAddr l + BitVec.ofNat 64 k - q).toNat, hin, by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm q, BitVec.sub_add_cancel]⟩
    rcases hunm j hj with h | h
    · have := (hgot.1 l hl).1.1 k hk'; rw [he, h] at this; cases this
    · exact hgot.2.1 _ hold l hl k hk' (by rw [he]; exact h)
  refine .inr ⟨h0, rtPostRel_strip' hR hWr hs hs' hWW' hno' hown ⟨hgot.1, hgot.2.1, hgot.2.2⟩ hgs hla'
    (fun b hb ↦ ?_) (fun l hl k hk' ↦ hgot.2.1 _ hold l hl k hk') hth hinv,
    ⟨hnew, hHw, fun j hj ↦ ⟨(hunm j hj).elim (fun h ↦ .inr (.inl (by rw [h]; rfl))) fun h ↦ .inr (.inr h),
      fun hO ↦ hlo j hj (by rwa [hown] at hO), (hHb j hj).2.2⟩⟩, hal, fun j hj ↦ ?_, hlive h0⟩
  · rw [hlive h0] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hgnew
    · exact hgot.2.1 b (List.mem_of_mem_erase hb)
  · -- The old block's first bytes: the real ones, as the old block is mapped in the stripped memory.
    have hjm : j < min n0 n := by simpa [bytesOf] using hj
    have hlen : j < n := Nat.lt_of_lt_of_le hjm (Nat.min_le_right _ _)
    have hj0 : j < n0 := Nat.lt_of_lt_of_le hjm (Nat.min_le_left _ _)
    rw [hnewv j hlen, hby j (by simpa [bytesOf] using hj)]
    have hpa : (a.get? (p + BitVec.ofNat 64 j)).isSome := hpm j hj0
    simp only [bytesOf, List.getElem_map, List.getElem_range]
    rw [(hs.real (fun hO ↦ hlo0 _ hold j hj0 (by rw [hown]; exact hO)) hpa).2]

end Counter

end ProverAsm.Threads.AltLib
