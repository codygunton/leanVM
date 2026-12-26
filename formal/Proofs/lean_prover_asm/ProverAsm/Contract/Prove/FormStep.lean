module

public import ProverAsm.Contract.Prove.FormLaws
public import ProverX64V3Clmul.Hints.Words

/-!
# `Leaves` along a walk

A function that calls others which dispatch carries `Leaves` from its entry `m` to each cut.

* `Leaves.start`: at the entry, nothing done yet.
* `Clean`: a byte that is the function's own at its entry: mapped, not the runtime's, no dispatch's, not `TABLE`'s, in
  no block it is given, no GOT slot's. `Leaves.clean`: later it is still not the runtime's, a dispatch's or `TABLE`'s.
* `Leaves.write`: across writes to clean bytes of the function's stack or of `W`: a walk between two calls, or a callee
  that writes only such bytes (`memcpy`).
-/

namespace ProverAsm.Contract.Prove.Form

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Statement
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt TableMem TableStep tableNew)

public section

variable [Kraken.Labels] {V : EnvVocab} {rt : Runtime} {S : Nat} {σ σ' : RtState} {E E' : V.Env}
  {dt dt' : Option GPowHdr} {W : BitVec 64 → Prop} {Gv bl : List HeapBlock} {m m1 : MachineData}

/-- **`Leaves` at the entry**: nothing written, taken or handed out. -/
theorem Leaves.start (hV : V.Laws) (hrt : RtPre rt S σ m) (hdf : m.df = false) (hst : V.State E σ m.dmem)
    (hoff : ∀ p, V.Bytes E m.dmem p → ¬ σ.own p) (hT : DlogTableAt σ m.dmem dt)
    (htoff : ∀ p, TableMem dt p → ¬ V.Bytes E m.dmem p) : Leaves V rt S σ σ E E dt dt W [] [] m m where
  post := ⟨⟨fun _ _ ↦ rfl, fun _ _ h ↦ h⟩, hrt.2.1, hrt.2.2.1, fun _ _ ↦ rfl, fun _ h ↦ .inl h, hrt.2.2.2.2.1⟩
  workers := ⟨rfl, fun h ↦ ⟨⟨rfl, rfl⟩, h⟩⟩
  own _ h := .inl h
  live _ h := .inl h
  keeps _ h _ := h
  out := ⟨List.nodup_nil, fun _ h ↦ absurd h List.not_mem_nil⟩
  df := hdf
  hole := HoleKept.refl m
  table := hT
  step _ := rfl
  tableSrc b hb := by
    cases dt with
    | none => exact absurd hb List.not_mem_nil
    | some g => exact absurd hb List.not_mem_nil
  tableOff p hp := ⟨htoff p hp, fun ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil⟩
  state := hst
  on _ _ _ h := h
  threads T h := hV.state_threads hst h
  bytes p hp := ⟨hoff p hp, fun ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil, .inl hp⟩
  writes _ hp := .inl hp
  lines _ h := absurd h List.not_mem_nil
  lineSrc _ h := .inl h
  same := hV.same_refl E

/-- **A byte of the function's own** at its entry `m`. -/
@[expose] def Clean (V : EnvVocab) (E : V.Env) (σ : RtState) (dt : Option GPowHdr) (Gv : List HeapBlock)
    (m : MachineData) (p : BitVec 64) : Prop :=
  (m.dmem.get? p).isSome ∧ ¬ σ.own p ∧ ¬ V.Bytes E m.dmem p ∧ ¬ TableMem dt p ∧ ¬ InRegions Gv p ∧ GotApart p 1

/-- A clean byte is none that a call may take or hand out. -/
theorem Clean.not_source (hV : V.Laws) {p : BitVec 64} (h : Clean V E σ dt Gv m p) :
    ¬ Source σ m (Freed V E Gv) p := by
  obtain ⟨hm, ho, hb, -, hg, -⟩ := h
  rintro (h | h | ⟨b, h | h, hp⟩)
  · exact ho h
  · rw [Option.isNone_iff_eq_none.mp h] at hm
    cases hm
  · exact hg ⟨b, h, hp⟩
  · exact hb (.inr (hV.lines_writes b h p hp))

/-- **A clean byte stays clean of what the calls take**: at a later cut it is not the runtime's, not `TABLE`'s, and no
dispatch reads or writes it. -/
theorem Leaves.clean (hV : V.Laws) (h : Leaves V rt S σ σ' E E' dt dt' W Gv bl m m1) {p : BitVec 64}
    (hp : Clean V E σ dt Gv m p) : ¬ σ'.own p ∧ ¬ TableMem dt' p ∧ ¬ V.Bytes E' m1.dmem p := by
  have hns := hp.not_source hV
  obtain ⟨hm, ho, hb, ht, hg, -⟩ := hp
  refine ⟨fun h1 ↦ hns (h.own p h1), ?_, fun h1 ↦ ?_⟩
  · rintro (h1 | ⟨g, rfl, h1⟩)
    · exact ht (.inl h1)
    · cases dt with
      | some g0 =>
        have e : some g = some g0 := h.step rfl
        exact ht (.inr ⟨g, e.symm, h1⟩)
      | none =>
        obtain ⟨b, hbm, hin⟩ := h1
        obtain ⟨i, hi, rfl⟩ := InRange.offset hin
        exact hns (h.tableSrc b hbm i hi)
  · rcases (h.bytes p h1).2.2 with h2 | h2 | h2 | h2
    · exact hb h2
    · exact ho h2
    · rw [Option.isNone_iff_eq_none.mp h2] at hm
      cases hm
    · exact hg h2

/-- **`Leaves` across the function's own writes** `R`, clean bytes of its stack or of `W`. -/
theorem Leaves.write (hV : V.Laws) (h : Leaves V rt S σ σ' E E' dt dt' W Gv bl m m1) {m' : MachineData}
    {R : BitVec 64 → Prop} (hso : SameOutside m1.dmem m'.dmem R) (hk : Kept m1.dmem m'.dmem)
    (hs : SavedOff (fun p ↦ σ.own p ∨ ∃ b, Freed V E Gv b ∧ InRange b.1 b.2 p) m m')
    (hdf : m'.df = false) (hR : ∀ p, R p → Clean V E σ dt Gv m p ∧ (W p ∨ scratch m S p)) :
    Leaves V rt S σ σ' E E' dt dt' W Gv bl m m' := by
  have hc := fun p hp ↦ h.clean hV (hR p hp).1
  have hrd : ∀ q, V.Reads E' m1.dmem q → m'.dmem.get? q = m1.dmem.get? q := fun q hq ↦
    hso q fun hr ↦ (hc q hr).2.2 (.inl hq)
  have hmap : ∀ p, R p → (m1.dmem.get? p).isSome := fun p hp ↦ by
    have hns := (hR p hp).1.not_source hV
    exact h.post.mapped (hR p hp).1.1 (fun ho ↦ hns (.inl ho)) fun hb ↦ hns (.inr (.inr hb))
  have hhole : HoleKept m1 m' := HoleKept.of_sameOutside hso hmap
  have hb := fun p ↦ hV.bytes_congr hrd p
  have hw := fun p ↦ hV.writes_congr hrd p
  obtain ⟨-, hinv, hla, hsame, hown, hgs⟩ := h.post
  exact
    { h with
      post := ⟨hs, rt.inv_frame σ' _ _ hinv fun p hp ↦ hso p fun hr ↦ (hc p hr).1 hp,
        ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk, fun p hp ↦ (hso p fun hr ↦ hp (by
          rcases (hR p hr).2 with h1 | h1
          · exact .inr (.inr (.inl (.inl h1)))
          · exact .inr (.inl h1))).trans (hsame p hp), hown,
        ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgs hso fun l hl i hi hr ↦
          (hR _ hr).1.2.2.2.2.2 l hl i hi (by
            unfold InRange
            rw [BitVec.sub_self]
            decide)⟩
      workers := ⟨h.workers.1, fun hu ↦ ⟨(h.workers.2 hu).1, fun hx ↦ (h.workers.2 hu).2 ((hV.uninit_iff hrd).mp hx)⟩⟩
      df := hdf
      hole := HoleKept.trans h.hole hhole
      table := ProverX64V3Clmul.Hints.DlogTableAt.of_agree h.table hk fun p hp ↦ hso p fun hr ↦ (hc p hr).2.1 hp
      tableOff := fun p hp ↦ ⟨fun h1 ↦ (h.tableOff p hp).1 ((hb p).mp h1), (h.tableOff p hp).2⟩
      state := hV.state_keep h.state hrd hk hhole (ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk)
      bytes := fun p hp ↦ h.bytes p ((hb p).mp hp)
      writes := fun p hp ↦ h.writes p ((hw p).mp hp) }

#guard_axioms Leaves.start
#guard_axioms Leaves.clean
#guard_axioms Leaves.write

end

end ProverAsm.Contract.Prove.Form
