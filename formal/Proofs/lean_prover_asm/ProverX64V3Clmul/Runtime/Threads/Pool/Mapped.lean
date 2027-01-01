import ProverX64V3Clmul.Runtime.Threads.Pool.Self
import ProverAsm.Runtime.RunKept

/-!
# Bytes that stay mapped (threads, step 2: K2)

A byte leaves data memory only by an entry that unmaps it (`Ent`'s `none`). Such entries come only from the library:

- a step of the program keeps every byte of data memory (`step1_kept`: Kraken's stores never unmap one), and its
  entries give their bytes the values at its end (`moves_end`);
- a flush lands an entry of a buffer, so it unmaps only what some entry unmaps;
- a library call changes nothing off its `wr` and the library's bytes (`LibCalls.frame`, `moves_frame`), and every
  contract that the pool's threads call under says that a mapped byte not the library's stays mapped: `LibCallAt`
  (`SavedOff`, so `__errno_location`, the futex, the start's pthread calls and the allocator; `libCallAt_kept`),
  `TlsCall` (`SavedOff`; `tlsCall_kept`) and `MemCallIn` (`UpToScratch`, `BcmpPost`; `memCallIn_kept`). Only
  `FatalEnd` does not, and it ends at a stop. A call with no contract (a `syscall` with other arguments, a function
  of the library with no clause) is not constrained, so which contract a library step of the run is under is each
  thread's fact (`LibKeepsAt`, a premise per move).

So (`mapInv_run`): a set `X` mapped in memory at the run's start, with no buffered entry unmapping a byte of it
(`MapInv`), none of it the library's, stays so while each library step keeps it mapped; and then it is mapped on
every thread's view (`MapInv.view`).
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Threads.Lift (vals_of_nodup flatten_push)

/-! ## Entries that map their bytes -/

/-- Items that do not unmap `q` keep it mapped. -/
theorem some_foldl_put {q : BitVec 64} :
    ∀ (l : List (BitVec 64 × Option UInt8)) (m : DataMem), (∀ x ∈ l, x.1 = q → x.2.isSome) →
      (m.get? q).isSome → ((l.foldl put m).get? q).isSome
  | [], _, _, h => h
  | x :: l, m, hl, hm => by
    rw [List.foldl_cons]
    refine some_foldl_put l _ (fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)) ?_
    rw [get_put]
    split
    · exact hl x List.mem_cons_self (by assumption)
    · exact hm

/-- **No entry of `es` unmaps a byte of `X`.** -/
def MapsX (X : BitVec 64 → Prop) (es : List Ent) : Prop := ∀ e ∈ es, ∀ x ∈ e.bytes, X x.1 → x.2.isSome

/-- Entries that unmap no byte of `X` keep each mapped byte of it mapped. -/
theorem some_foldl_apply {X : BitVec 64 → Prop} {es : List Ent} (h : MapsX X es) {m : DataMem} {q : BitVec 64}
    (hq : X q) (hm : (m.get? q).isSome) : ((es.foldl Ent.apply m).get? q).isSome := by
  rw [foldl_apply]
  refine some_foldl_put _ m (fun x hx hxq ↦ ?_) hm
  obtain ⟨e, he, hxe⟩ := List.mem_flatMap.mp hx
  exact h e he x hxe (by rw [hxq]; exact hq)

/-- **`X` mapped in memory, and no buffered entry unmaps a byte of it.** -/
def MapInv {G : Type} (X : BitVec 64 → Prop) (S : Sys MachineState DataMem Ent G) : Prop :=
  (∀ q, X q → (S.mem.get? q).isSome) ∧ ∀ j, MapsX X (S.buf j).flatten

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **Under `MapInv`, `X` is mapped on every thread's view.** -/
theorem MapInv.view {X : BitVec 64 → Prop} {S : Sys MachineState DataMem Ent G} (h : MapInv X S) (j : Nat)
    {q : BitVec 64} (hq : X q) : ((S.view (arch lib Call Spawn) j).get? q).isSome := by
  rw [view_eq]
  exact some_foldl_apply (h.2 j) hq (h.1 q hq)

/-! ## A step's end -/

omit [Host] in
/-- A tree with a post for its ends and spans is defined. -/
theorem all_of_allS {P : MachineState → List (Std.Rco Kraken.AddressBound) → List (Std.Rco Kraken.AddressBound) → Prop} :
    ∀ (e : Effects) (rs ws : List (Std.Rco Kraken.AddressBound)), AllS P e rs ws → e.All fun _ ↦ True
  | .done _, _, _, _ => trivial
  | @Kraken.Effects.undefined _ _ _ cont, rs, ws, h => fun v ↦ all_of_allS (cont v) rs ws (h v)
  | .require_read_access _ cont, _, ws, h => all_of_allS (cont ()) _ ws h
  | .require_write_access _ cont, rs, _, h => all_of_allS (cont ()) rs _ h
  | .require_exec_access _ cont, rs, ws, h => all_of_allS (cont ()) rs ws h
  | .unimplemented _, _, _, h => h.elim
  | .gp_unaligned .., _, _, h => h.elim
  | .divide_error, _, _, h => h.elim
  | .invalid_opcode, _, _, h => h.elim
  | .unaligned_sp _, _, _, h => h.elim
  | .nonmem_load .., _, _, h => h.elim
  | .nonmem_store .., _, _, h => h.elim
  | .nonmem_rmw .., _, _, h => h.elim

omit [Host] in
/-- A post for the ends and spans, and one for the ends, together. -/
theorem allS_and {P : MachineState → List (Std.Rco Kraken.AddressBound) → List (Std.Rco Kraken.AddressBound) → Prop}
    {Q : MachineState → Prop} :
    ∀ (e : Effects) (rs ws : List (Std.Rco Kraken.AddressBound)), AllS P e rs ws → e.All Q →
      AllS (fun st rs ws ↦ P st rs ws ∧ Q st) e rs ws
  | .done _, _, _, h, hq => ⟨h, hq⟩
  | @Kraken.Effects.undefined _ _ _ cont, rs, ws, h, hq => fun v ↦ allS_and (cont v) rs ws (h v) (hq v)
  | .require_read_access _ cont, _, ws, h, hq => allS_and (cont ()) _ ws h hq
  | .require_write_access _ cont, rs, _, h, hq => allS_and (cont ()) rs _ h hq
  | .require_exec_access _ cont, rs, ws, h, hq => allS_and (cont ()) rs ws h hq
  | .unimplemented _, _, _, h, _ => h.elim
  | .gp_unaligned .., _, _, h, _ => h.elim
  | .divide_error, _, _, h, _ => h.elim
  | .invalid_opcode, _, _, h, _ => h.elim
  | .unaligned_sp _, _, _, h, _ => h.elim
  | .nonmem_load .., _, _, h, _ => h.elim
  | .nonmem_store .., _, _, h, _ => h.elim
  | .nonmem_rmw .., _, _, h, _ => h.elim

/-- **A step's entries and its end `l`**: each entry gives its bytes their values at `l`, the entries turn the memory
`d` the step saw into `l`'s, and a step of the program keeps every byte of data memory (`step1_kept`). -/
theorem moves_end {tb : BitVec 64} {g g' : G} {s : MachineState} {d : DataMem} {l : MachineState} {es : List Ent}
    (h : Moves (arch lib Call Spawn) tb g (s, d) g' (l, es)) :
    (∀ e ∈ es, ∀ x ∈ e.bytes, x.2 = l.data.dmem.get? x.1) ∧ es.foldl Ent.apply d = l.data.dmem ∧
      (¬ lib s.pc → Kept d l.data.dmem) := by
  refine h.2 (fun _ x ↦ (∀ e ∈ x.2, ∀ y ∈ e.bytes, y.2 = x.1.data.dmem.get? y.1) ∧
    x.2.foldl Ent.apply d = x.1.data.dmem ∧ (¬ lib s.pc → Kept d x.1.data.dmem)) ?_
  rcases h.1 with ⟨hl, hc⟩ | ⟨hl, hc⟩
  · refine .inl ⟨hl, Call.mono _ _ _ _ _ (fun g' st _ es he ↦ ⟨fun e he' y hy ↦ ?_, he.1, fun hn ↦ absurd hl hn⟩) hc⟩
    rw [← he.1, foldl_apply]
    exact vals_of_nodup _ d (by rw [List.map_flatMap]; exact he.2.1) y (List.mem_flatMap.mpr ⟨e, he', hy⟩)
  · refine .inr ⟨hl, ?_⟩
    have hk := step1_kept (st := view s d) (all_of_allS _ _ _ hc)
    refine stepS.mono (fun st _ ws hb cs hcs ↦ ⟨fun e he y hy ↦ ?_, view_entries hcs _, fun _ ↦ hb.2⟩)
      (allS_and _ _ _ hc hk)
    simp only [List.mem_append] at he
    rcases he with (he | he) | he
    · split at he
      · simp only [List.mem_singleton] at he; subst he; cases hy
      · cases he
    · exact entriesOf_val _ _ _ e he y hy
    · obtain ⟨a, rfl, -, -⟩ := hcs.2 e he
      simp only [List.mem_singleton] at hy; subst hy; rfl

/-- **A library call's end by a fact every call gives** (`R`, as a contract's conjunct): it holds at the end of the
step. -/
theorem moves_lib {tb : BitVec 64} {g g' : G} {s : MachineState} {d : DataMem} {l : MachineState} {es : List Ent}
    {R : G → MachineState → Prop} (hl : lib s.pc)
    (hR : ∀ P, Call.call tb g (view s d) P → Call.call tb g (view s d) fun g' st ↦ P g' st ∧ R g' st)
    (h : Moves (arch lib Call Spawn) tb g (s, d) g' (l, es)) : R g' l := by
  refine h.2 (fun g' x ↦ R g' x.1) ?_
  rcases h.1 with ⟨-, hc⟩ | ⟨hn, -⟩
  · exact .inl ⟨hl, Call.mono _ _ _ _ _ (fun _ _ hp _ _ ↦ hp.2) (hR _ hc)⟩
  · exact absurd hl hn

/-- **`LibCalls.frame` at a call's end**: a byte off the call's `wr` and the library's bytes before and after it is
as the caller saw it. -/
theorem moves_frame {tb : BitVec 64} {g g' : G} {s : MachineState} {d : DataMem} {l : MachineState} {es : List Ent}
    (hl : lib s.pc) (h : Moves (arch lib Call Spawn) tb g (s, d) g' (l, es)) :
    SameOutside d l.data.dmem fun q ↦ Call.wr tb g (view s d) q ∨ Call.own g q ∨ Call.own g' q :=
  moves_lib (R := fun g' st ↦ SameOutside d st.data.dmem fun q ↦ Call.wr tb g (view s d) q ∨ Call.own g q ∨
    Call.own g' q) hl (fun _ hc ↦ Call.frame _ _ _ _ hc) h

end

/-! ## The contracts keep data memory -/

/-- **A call by `LibCallAt` keeps every byte of data memory but the library's and `Rel`** (`SavedOff`). -/
theorem libCallAt_kept [Kraken.Labels] {G : Type} {rt : Runtime} {C : LibCalls G} {l : Label}
    {R W Rel : MachineData → BitVec 64 → Prop} {Pre : MachineData → Prop} {Post : G → MachineData → MachineData → Prop}
    {g : G} {st : MachineState} {P : G → MachineState → Prop} (h : LibCallAt rt C l R W Rel Pre Post g st P) :
    LibCallAt rt C l R W Rel Pre Post g st fun g' st' ↦ P g' st' ∧
      KeptOff (fun q ↦ C.own g' q ∨ Rel st.data q) st.data.dmem st'.data.dmem := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, fun g' st' hr ↦ ⟨h8 g' st' hr, hr.2.2.2.1.2⟩⟩

/-- **`__tls_get_addr` keeps every byte of data memory but the library's** (`SavedOff`). -/
theorem tlsCall_kept [Kraken.Labels] {rt : Runtime} {ok : Prop} {own : BitVec 64 → Prop} {off tb : BitVec 64}
    {st : MachineState} {P : MachineState → Prop} (h : TlsCall rt ok own off tb st P) :
    TlsCall rt ok own off tb st fun st' ↦ P st' ∧ KeptOff own st.data.dmem st'.data.dmem :=
  ⟨h.1, h.2.1, fun st' hr ↦ ⟨h.2.2 st' hr, hr.2.2.2.2.1.2⟩⟩

/-- **`memcpy`, `memmove`, `memset` and `bcmp` keep every byte of data memory** (`UpToScratch`, `BcmpPost`). -/
theorem memCallIn_kept [Kraken.Labels] {rt : Runtime} {Rd Wr : BitVec 64 → Prop} {st : MachineState}
    {P : MachineState → Prop} (h : MemCallIn rt Rd Wr st P) :
    MemCallIn rt Rd Wr st fun st' ↦ P st' ∧ Kept st.data.dmem st'.data.dmem := by
  rcases h with ⟨S, h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨S, h1, h2, h3, h4, h5, h6, h7⟩ |
    ⟨S, h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨S, h1, h2, h3, h4, h5, h6, h7⟩
  · exact .inl ⟨S, h1, h2, h3, h4, h5, h6, h7, fun st' hr ↦ ⟨h8 st' hr, hr.2.2.1.2⟩⟩
  · exact .inr (.inl ⟨S, h1, h2, h3, h4, h5, h6, fun st' hr ↦ ⟨h7 st' hr, hr.2.2.1.2⟩⟩)
  · exact .inr (.inr (.inl ⟨S, h1, h2, h3, h4, h5, h6, h7, fun st' hr ↦ ⟨h8 st' hr, hr.2.2.1.2⟩⟩))
  · exact .inr (.inr (.inr ⟨S, h1, h2, h3, h4, h5, h6, fun st' hr ↦ ⟨h7 st' hr, hr.2.2.1.2.2.2⟩⟩))

/-! ## Along a run -/

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

variable (lib Call Spawn) in
/-- **The library steps at the move `m` keep `X` mapped** (K2's premise on the library, per move): if the mover
`who m` stands at a place of the library, each end of its call to the library's state at `m + 1` keeps every byte
of `X` mapped on its view mapped; and each end of a spawn does. `libKeepsAt_of` gives it from the library's
contracts (`MapsKept`, `SpawnOk`) when none of `X` is the library's at `m + 1`. -/
def LibKeepsAt (r : Run (arch lib Call Spawn)) (X : BitVec 64 → Prop) (m : Nat) : Prop :=
  ∀ t, (r.s m).thr (r.who m) = some t →
    (lib t.st.pc → ∀ l es, Moves (arch lib Call Spawn) t.tb (r.s m).lib
      (t.st, (r.s m).view (arch lib Call Spawn) (r.who m)) (r.s (m + 1)).lib (l, es) →
      ∀ q, X q → (((r.s m).view (arch lib Call Spawn) (r.who m)).get? q).isSome → (l.data.dmem.get? q).isSome) ∧
    ∀ l o, Spawn t.tb (r.s m).lib (view t.st ((r.s m).view (arch lib Call Spawn) (r.who m))) (r.s (m + 1)).lib l o →
      ∀ q, X q → (((r.s m).view (arch lib Call Spawn) (r.who m)).get? q).isSome → (l.data.dmem.get? q).isSome

/-- **`LibKeepsAt` from the library's contracts**: every call unmaps no byte the library does not own at its end
(`MapsKept`, `LibContracts.mapsKept`) and neither does `pthread_create` (`SpawnOk`'s `SavedOff`), so a set `X` none
of whose bytes is the library's at `m + 1` stays mapped. -/
theorem libKeepsAt_of {rt : Runtime} {L : PoolLayout} {r : Run (arch lib Call Spawn)} {X : BitVec 64 → Prop}
    {m : Nat} (hMK : MapsKept Call) (hSO : SpawnOk Call Spawn rt L)
    (hX : ∀ q, X q → ¬ Call.own (r.s (m + 1)).lib q) : LibKeepsAt lib Call Spawn r X m := fun _ _ ↦
  ⟨fun hl _ _ hm q hq hs ↦ moves_lib (R := fun g' st ↦ ∀ q, ¬ Call.own g' q →
      (((r.s m).view (arch lib Call Spawn) (r.who m)).get? q).isSome → (st.data.dmem.get? q).isSome) hl
      (fun _ hc ↦ hMK _ _ _ _ hc) hm q (hX q hq) hs,
    fun _ _ hsp q hq hs ↦ (hSO _ _ _ _ _ _ hsp).1.2.2.2.1.2 q (hX q hq) hs⟩

/-- **One step keeps `MapInv`**, none of `X` the library's after it, its library call or spawn keeping `X` mapped
(`hL`): a program step by `moves_end`; what lands at once is the library's (`landed_off`); a step that drains writes
memory with its end. -/
theorem mapInv_step {S S' : Sys MachineState DataMem Ent G} {i : Nat} (h : Step (arch lib Call Spawn) i S S')
    {X : BitVec 64 → Prop} (hI : MapInv X S) (hown : ∀ q, X q → ¬ Call.own S'.lib q)
    (hL : ∀ t, S.thr i = some t →
      (lib t.st.pc → ∀ l es, Moves (arch lib Call Spawn) t.tb S.lib (t.st, S.view (arch lib Call Spawn) i) S'.lib
        (l, es) → ∀ q, X q → ((S.view (arch lib Call Spawn) i).get? q).isSome → (l.data.dmem.get? q).isSome) ∧
      ∀ l o, Spawn t.tb S.lib (view t.st (S.view (arch lib Call Spawn) i)) S'.lib l o →
        ∀ q, X q → ((S.view (arch lib Call Spawn) i).get? q).isSome → (l.data.dmem.get? q).isSome) :
    MapInv X S' := by
  -- the end of a step that saw `S.view i`, where `X` is mapped
  have hend : ∀ t, S.thr i = some t → ∀ l es d, d = S.view (arch lib Call Spawn) i →
      Moves (arch lib Call Spawn) t.tb S.lib (t.st, d) S'.lib (l, es) → ∀ q, X q → (l.data.dmem.get? q).isSome := by
    intro t ht l es d hd hm q hq
    subst hd
    by_cases hl : lib t.st.pc
    · exact (hL t ht).1 hl _ _ hm q hq (hI.view i hq)
    · exact (moves_end hm).2.2 hl q (hI.view i hq)
  -- a step that drains: its buffer empty, it saw memory
  have hnil : S.buf i = [] → S.view (arch lib Call Spawn) i = S.mem := fun hb ↦ by
    rw [view_eq, hb]; rfl
  cases h with
  | exec ht _ _ _ _ _ hm _ =>
    simp only [Sys.set] at hown
    have hX := hend _ ht _ _ _ rfl hm
    have hv := (moves_end hm).1
    refine ⟨fun q hq ↦ ?_, fun j e he x hx hxq ↦ ?_⟩
    · simp only [Sys.set]
      rw [landed_off (hown q hq)]
      exact hI.1 q hq
    · simp only [Sys.set] at he
      split at he
      · rename_i hj
        subst hj
        rw [flatten_push] at he
        rcases List.mem_append.mp he with he | he
        · exact hI.2 j e he x hx hxq
        · simp only [Arch.held] at he
          rw [hv e (List.mem_filter.mp he).1 x hx]
          exact hX _ hxq
      · exact hI.2 j e he x hx hxq
  | execD ht _ _ _ hb _ hm hv =>
    refine ⟨fun q hq ↦ ?_, fun j ↦ ?_⟩
    · simp only [Sys.set]
      rw [← hv]
      show ((Arch.view _ S.mem _).get? q).isSome
      unfold Arch.view
      rw [show List.foldl (arch lib Call Spawn).apply S.mem _ = _ from (moves_end hm).2.1]
      exact hend _ ht _ _ _ (hnil hb).symm hm q hq
    · simp only [Sys.set]
      split
      · intro e he; simp at he
      · exact hI.2 j
  | sleep _ _ _ _ _ =>
    refine ⟨hI.1, fun j ↦ ?_⟩
    simp only [Sys.set]
    split
    · intro e he; simp at he
    · exact hI.2 j
  | wake W R ht _ hb _ hm hv _ _ =>
    refine ⟨fun q hq ↦ ?_, hI.2⟩
    show ((_ : DataMem).get? q).isSome
    rw [← hv]
    unfold Arch.view
    rw [show List.foldl (arch lib Call Spawn).apply S.mem _ = _ from (moves_end hm).2.1]
    exact hend _ ht _ _ _ (hnil hb).symm hm q hq
  | spurious _ _ =>
    refine ⟨hI.1, fun j ↦ ?_⟩
    simp only [Sys.set]
    split
    · rename_i hj; subst hj; exact hI.2 j
    · exact hI.2 j
  | resume ht _ hb hm hv =>
    refine ⟨fun q hq ↦ ?_, fun j ↦ ?_⟩
    · simp only [Sys.set]
      rw [← hv]
      show ((Arch.view _ S.mem _).get? q).isSome
      unfold Arch.view
      rw [show List.foldl (arch lib Call Spawn).apply S.mem _ = _ from (moves_end hm).2.1]
      exact hend _ ht _ _ _ (hnil hb).symm hm q hq
    · simp only [Sys.set]
      split
      · intro e he; simp at he
      · exact hI.2 j
  | spawn j ht _ hb _ hsp =>
    obtain ⟨hs1, hs2⟩ := hsp
    dsimp only at hs2
    refine ⟨fun q hq ↦ ?_, fun k ↦ ?_⟩
    · show ((_ : DataMem).get? q).isSome
      rw [hs2]
      exact (hL _ ht).2 _ _ (by rw [hnil hb]; exact hs1) q hq (hI.view i hq)
    · show MapsX X (if k = j then [] else S.buf k).flatten
      split
      · intro e he; simp at he
      · exact hI.2 k

/-- **A flush keeps `MapInv`**: it lands an entry of a buffer, which unmaps no byte of `X`. -/
theorem mapInv_flush {S S' : Sys MachineState DataMem Ent G} {j : Nat} (h : Flush (arch lib Call Spawn) j S S')
    {X : BitVec 64 → Prop} (hI : MapInv X S) : MapInv X S' := by
  obtain ⟨-, hoth, -, hcase⟩ := flush_split h
  rcases hcase with ⟨hmem, hfl⟩ | ⟨A, e, B, hb, hb', hmem, -⟩
  · refine ⟨fun q hq ↦ hmem ▸ hI.1 q hq, fun j' ↦ ?_⟩
    by_cases hj : j' = j
    · subst hj; rw [hfl]; exact hI.2 _
    · rw [hoth j' hj]; exact hI.2 j'
  · refine ⟨fun q hq ↦ ?_, fun j' ↦ ?_⟩
    · rw [hmem]
      show ((([e] : List Ent).foldl Ent.apply S.mem).get? q).isSome
      refine some_foldl_apply (fun e' he' ↦ ?_) hq (hI.1 q hq)
      rw [List.mem_singleton] at he'
      subst he'
      exact hI.2 j e' (by rw [hb]; simp)
    · by_cases hj : j' = j
      · subst hj
        rw [hb']
        intro e' he'
        exact hI.2 j' e' (by rw [hb]; rcases List.mem_append.mp he' with h | h <;> simp [h])
      · rw [hoth j' hj]; exact hI.2 j'

/-- **`MapInv` along a run up to `N`**, from the run's start, none of `X` the library's after each move before `N`
and each library step before `N` keeping `X` mapped (`LibKeepsAt`). -/
theorem mapInv_run {r : Run (arch lib Call Spawn)} {X : BitVec 64 → Prop} {N : Nat} (h0 : MapInv X (r.s 0))
    (hown : ∀ m, m < N → ∀ q, X q → ¬ Call.own (r.s (m + 1)).lib q)
    (hL : ∀ m, m < N → LibKeepsAt lib Call Spawn r X m) : ∀ m, m ≤ N → MapInv X (r.s m)
  | 0, _ => h0
  | m + 1, hm => by
    have ih := mapInv_run h0 hown hL m (by omega)
    rcases r.next m with hs | hf | ⟨-, -, he⟩
    · exact mapInv_step hs ih (hown m (by omega)) fun t ht ↦ hL m (by omega) t ht
    · exact mapInv_flush hf ih
    · rw [he]; exact ih

end

end ProverAsm.Threads.Pool
