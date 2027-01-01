import ProverX64V3Clmul.Runtime.Threads.Pool.Rely

/-!
# A thread's own flush leaves its view (threads, step 2)

An entry passes an older entry of an older group only when the two name no common byte (`Ent.Pass`), and the
entries of one group land in any order among themselves. A group's entries that name one byte give it one value
(`GroupOk`): a library call's name distinct bytes (`LibEntries`), an instruction's carry the values of the memory it
ended with (`entriesOf`, `Changed`). So a thread's own flush leaves every byte of its view as it was.

- `GroupOk`, `BufsOk`: one value per byte in each group of each buffer;
- `moves_groupOk`: a step's entries are such a group; `bufsOk_step`, `bufsOk_flush`, `bufsOk_run`: every buffer of a
  run keeps the property, from a start where it holds (`bufsOk_nil`: empty buffers);
- `flush_self`: a flush of thread `i`'s own leaves its view.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Threads ProverAsm.Threads.X64

/-- **One value per byte in a group**: two entries of `g` that name one byte give it one value. -/
def GroupOk (g : List Ent) : Prop :=
  ∀ e ∈ g, ∀ e' ∈ g, ∀ x ∈ e.bytes, ∀ y ∈ e'.bytes, x.1 = y.1 → x.2 = y.2

/-- **One value per byte in each group of each buffer.** -/
def BufsOk (S : Sys MachineState DataMem Ent G) : Prop := ∀ j, ∀ g ∈ S.buf j, GroupOk g

theorem GroupOk.sublist {g g' : List Ent} (hg : GroupOk g) (h : g'.Sublist g) : GroupOk g' :=
  fun e he e' he' ↦ hg e (h.subset he) e' (h.subset he')

theorem bufsOk_nil {S : Sys MachineState DataMem Ent G} (h : ∀ j, S.buf j = []) : BufsOk S :=
  fun j g hg ↦ by rw [h j] at hg; cases hg

/-! ## Bytes under a list of entries -/

theorem get_foldl_put_none {q : BitVec 64} :
    ∀ (l : List (BitVec 64 × Option UInt8)) (m : DataMem), (∀ x ∈ l, x.1 ≠ q) → (l.foldl put m).get? q = m.get? q
  | [], _, _ => rfl
  | x :: l, m, h => by
    rw [List.foldl_cons, get_foldl_put_none l _ fun y hy ↦ h y (List.mem_cons_of_mem _ hy), get_put]
    simp [h x List.mem_cons_self]

/-- Under a list that names `q`, the value at `q` does not depend on the memory below. -/
theorem get_foldl_put_base {q : BitVec 64} :
    ∀ (l : List (BitVec 64 × Option UInt8)) (m m' : DataMem), (∃ x ∈ l, x.1 = q) →
      (l.foldl put m).get? q = (l.foldl put m').get? q
  | [], _, _, ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | x :: l, m, m', ⟨y, hy, hyq⟩ => by
    rw [List.foldl_cons, List.foldl_cons]
    by_cases h : ∃ z ∈ l, z.1 = q
    · exact get_foldl_put_base l _ _ h
    · have hl : ∀ z ∈ l, z.1 ≠ q := fun z hz e ↦ h ⟨z, hz, e⟩
      have hx : x.1 = q := by
        rcases List.mem_cons.1 hy with rfl | hy'
        · exact hyq
        · exact absurd hyq (hl y hy')
      rw [get_foldl_put_none l _ hl, get_foldl_put_none l _ hl, get_put, get_put]
      simp [hx]

/-- Under a list that names `q`, the value at `q` is one of its items'. -/
theorem get_foldl_put_some {q : BitVec 64} :
    ∀ (l : List (BitVec 64 × Option UInt8)) (m : DataMem), (∃ x ∈ l, x.1 = q) →
      ∃ y ∈ l, y.1 = q ∧ (l.foldl put m).get? q = y.2
  | [], _, ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | x :: l, m, ⟨y, hy, hyq⟩ => by
    rw [List.foldl_cons]
    by_cases h : ∃ z ∈ l, z.1 = q
    · obtain ⟨z, hz, h1, h2⟩ := get_foldl_put_some l (put m x) h
      exact ⟨z, List.mem_cons_of_mem _ hz, h1, h2⟩
    · have hl : ∀ z ∈ l, z.1 ≠ q := fun z hz e ↦ h ⟨z, hz, e⟩
      have hx : x.1 = q := by
        rcases List.mem_cons.1 hy with rfl | hy'
        · exact hyq
        · exact absurd hyq (hl y hy')
      exact ⟨x, List.mem_cons_self, hx, by rw [get_foldl_put_none l _ hl, get_put]; simp [hx]⟩

/-- Items that all give `q` the value it holds leave it. -/
theorem get_foldl_put_same {q : BitVec 64} {v : Option UInt8} :
    ∀ (l : List (BitVec 64 × Option UInt8)) (m : DataMem), (∀ x ∈ l, x.1 = q → x.2 = v) → m.get? q = v →
      (l.foldl put m).get? q = v
  | [], _, _, h => h
  | x :: l, m, hl, hm => by
    rw [List.foldl_cons]
    refine get_foldl_put_same l _ (fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)) ?_
    rw [get_put]
    split
    · exact hl x List.mem_cons_self (by assumption)
    · exact hm

/-- **An entry taken out of the middle and landed first** leaves every byte, when each item before it that names a
byte of it gives that byte its value. -/
theorem get_move_first {P E Q : List (BitVec 64 × Option UInt8)} (m : DataMem)
    (hc : ∀ x ∈ P, ∀ y ∈ E, x.1 = y.1 → x.2 = y.2) (q : BitVec 64) :
    ((P ++ Q).foldl put (E.foldl put m)).get? q = ((P ++ E ++ Q).foldl put m).get? q := by
  rw [List.foldl_append, List.foldl_append, List.foldl_append]
  by_cases hQ : ∃ x ∈ Q, x.1 = q
  · exact get_foldl_put_base Q _ _ hQ
  have hQ' : ∀ x ∈ Q, x.1 ≠ q := fun x hx e ↦ hQ ⟨x, hx, e⟩
  rw [get_foldl_put_none Q _ hQ', get_foldl_put_none Q _ hQ']
  by_cases hE : ∃ y ∈ E, y.1 = q
  · obtain ⟨y, hy, hyq, hv⟩ := get_foldl_put_some E m hE
    rw [get_foldl_put_base E (P.foldl put m) m hE, hv]
    exact get_foldl_put_same P _ (fun x hx hxq ↦ hc x hx y hy (hxq.trans hyq.symm)) hv
  · have hE' : ∀ y ∈ E, y.1 ≠ q := fun y hy e ↦ hE ⟨y, hy, e⟩
    rw [get_foldl_put_none E _ hE']
    by_cases hP : ∃ x ∈ P, x.1 = q
    · exact get_foldl_put_base P _ _ hP
    · have hP' : ∀ x ∈ P, x.1 ≠ q := fun x hx e ↦ hP ⟨x, hx, e⟩
      rw [get_foldl_put_none P _ hP', get_foldl_put_none P _ hP', get_foldl_put_none E _ hE']

/-! ## A step's entries -/

/-- Two members of a list whose images, concatenated, have no duplicate, and whose images share an item, are one. -/
theorem eq_of_nodup_flatMap {α β : Type} {f : α → List β} :
    ∀ {es : List α}, (es.flatMap f).Nodup → ∀ {e e' : α} {a : β}, e ∈ es → e' ∈ es → a ∈ f e → a ∈ f e' → e = e'
  | [], _, _, _, _, h, _, _, _ => absurd h List.not_mem_nil
  | d :: rest, hn, e, e', a, he, he', ha, ha' => by
    rw [List.flatMap_cons, List.nodup_append] at hn
    obtain ⟨-, hr, hd⟩ := hn
    rcases List.mem_cons.1 he with rfl | h1 <;> rcases List.mem_cons.1 he' with rfl | h2
    · rfl
    · exact absurd rfl (hd _ ha _ (List.mem_flatMap.2 ⟨e', h2, ha'⟩))
    · exact absurd rfl (hd _ ha' _ (List.mem_flatMap.2 ⟨e, h1, ha⟩))
    · exact eq_of_nodup_flatMap hr h1 h2 ha ha'

/-- Entries whose items give each byte the value it has in `m'` are one group. -/
theorem groupOk_of_val {g : List Ent} {m' : DataMem} (h : ∀ e ∈ g, ∀ x ∈ e.bytes, x.2 = m'.get? x.1) :
    GroupOk g := fun e he e' he' x hx y hy hxy ↦ by rw [h e he x hx, h e' he' y hy, hxy]

theorem entriesOf_val (nt : Bool) (ws : List (Std.Rco Kraken.AddressBound)) (m' : DataMem) :
    ∀ e ∈ entriesOf nt ws m', ∀ x ∈ e.bytes, x.2 = m'.get? x.1 := by
  intro e he x hx
  simp only [entriesOf, List.mem_flatMap] at he
  obtain ⟨sp, -, he⟩ := he
  split at he
  · simp only [List.mem_singleton] at he
    subst he
    simp only [List.mem_map] at hx
    obtain ⟨a, -, rfl⟩ := hx
    rfl
  · simp only [List.mem_map] at he
    obtain ⟨a, -, rfl⟩ := he
    simp only [List.mem_singleton] at hx
    subst hx
    rfl

/-- A library call's entries name distinct bytes, each in one entry of one item. -/
theorem libEntries_groupOk {m m' : DataMem} {W : BitVec 64 → Prop} {fd : Bool} {es : List Ent}
    (h : LibEntries m m' W fd es) : GroupOk es := by
  intro e he e' he' x hx y hy hxy
  obtain ⟨a, v, f, rfl, -⟩ := h.2.2 e he
  obtain ⟨a', v', f', rfl, -⟩ := h.2.2 e' he'
  simp only [List.mem_singleton] at hx hy
  subst hx hy
  simp only at hxy
  subst hxy
  have hee := eq_of_nodup_flatMap h.2.1 he he' (a := a) (by simp) (by simp)
  cases hee
  rfl

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **A step's entries are one group.** -/
theorem moves_groupOk {tb : BitVec 64} {s : MachineState × DataMem} {l : MachineState} {es : List Ent}
    (h : Moves (arch lib Call Spawn) tb s (l, es)) : GroupOk es := by
  refine h.2 (fun s' ↦ GroupOk s'.2) ?_
  rcases h.1 with ⟨hl, hc⟩ | ⟨hl, hc⟩
  · refine .inl ⟨hl, ?_⟩
    have e : (fun st : MachineState ↦ ∀ es, LibEntries s.2 st.data.dmem (Call.wr tb (view s.1 s.2))
          (Call.fenced tb (view s.1 s.2)) es → GroupOk (st, es).2) =
        fun st ↦ ∀ es, LibEntries s.2 st.data.dmem (Call.wr tb (view s.1 s.2)) (Call.fenced tb (view s.1 s.2)) es →
          (fun _ ↦ True) (st, es) :=
      funext fun _ ↦ propext ⟨fun _ _ _ ↦ trivial, fun _ _ he ↦ libEntries_groupOk he⟩
    rw [e]; exact hc
  · refine .inr ⟨hl, ?_⟩
    refine stepS.mono (fun st _ ws _ cs hcs ↦ ?_) hc
    refine groupOk_of_val (m' := st.data.dmem) fun e he x hx ↦ ?_
    simp only [List.mem_append] at he
    rcases he with (he | he) | he
    · split at he
      · simp only [List.mem_singleton] at he; subst he; cases hx
      · cases he
    · exact entriesOf_val _ _ _ e he x hx
    · obtain ⟨a, rfl, -, -⟩ := hcs.2 e he
      simp only [List.mem_singleton] at hx; subst hx; rfl

/-! ## Along a run -/

theorem bufsOk_step {S S' : Sys MachineState DataMem Ent G} {i : Nat} (h : Step (arch lib Call Spawn) i S S')
    (hok : BufsOk S) : BufsOk S' := by
  intro j g hg
  cases h with
  | exec _ _ _ _ _ _ hm _ =>
    simp only [Sys.set] at hg
    split at hg
    · split at hg
      · exact hok i g hg
      · rcases List.mem_append.1 hg with hg | hg
        · exact hok i g hg
        · simp only [List.mem_singleton] at hg
          subst hg
          exact (moves_groupOk hm).sublist List.filter_sublist
    · exact hok j g hg
  | execD => simp only [Sys.set] at hg; split at hg <;> first | cases hg | exact hok j g hg
  | sleep => simp only [Sys.set] at hg; split at hg <;> first | cases hg | exact hok j g hg
  | wake => exact hok j g hg
  | spurious => simp only [Sys.set] at hg; split at hg <;> first | exact hok i g hg | exact hok j g hg
  | resume => simp only [Sys.set] at hg; split at hg <;> first | cases hg | exact hok j g hg
  | spawn k =>
    simp only at hg
    split at hg
    · cases hg
    · exact hok j g hg

theorem bufsOk_flush {S S' : Sys MachineState DataMem Ent G} {i : Nat} (h : Flush (arch lib Call Spawn) i S S')
    (hok : BufsOk S) : BufsOk S' := by
  obtain ⟨-, hoth, hsub, -⟩ := flush_split h
  intro j g hg
  by_cases hj : j = i
  · subst hj
    obtain ⟨g₀, hg₀, hs⟩ := hsub g hg
    exact (hok j g₀ hg₀).sublist hs
  · rw [hoth j hj] at hg; exact hok j g hg

/-- **Every buffer of a run has one value per byte in each group**, from a start where it holds. -/
theorem bufsOk_run (r : Run (arch lib Call Spawn)) (h0 : BufsOk (r.s 0)) : ∀ m, BufsOk (r.s m)
  | 0 => h0
  | m + 1 => by
    rcases r.next m with hs | hf | ⟨-, -, he⟩
    · exact bufsOk_step hs (bufsOk_run r h0 m)
    · exact bufsOk_flush hf (bufsOk_run r h0 m)
    · rw [he]; exact bufsOk_run r h0 m

/-! ## A thread's own flush -/

/-- **A flush of thread `i`'s own leaves its view**: the entry that lands passed only entries of older groups with no
common byte (`Ent.Pass`) or entries of its own group, which give its bytes its values (`GroupOk`). -/
theorem flush_self {S S' : Sys MachineState DataMem Ent G} {i : Nat} (hok : BufsOk S)
    (h : Flush (arch lib Call Spawn) i S S') (q : BitVec 64) :
    (S'.view (arch lib Call Spawn) i).get? q = (S.view (arch lib Call Spawn) i).get? q := by
  obtain ⟨-, -, -, ⟨hm, hb⟩ | ⟨A, e, B, hb, hb', hm, hpass⟩⟩ := flush_split h
  · rw [view_eq, view_eq, hm, hb]
  rw [view_eq, view_eq, hb, hb', hm, foldl_apply, foldl_apply, apply_eq, List.flatMap_append,
    List.flatMap_append, List.flatMap_cons, ← List.append_assoc]
  refine get_move_first _ (fun x hx y hy hxy ↦ ?_) q
  obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.1 hx
  rcases hpass a ha with hp | ⟨g, hg, k, hk, hak⟩
  · exact absurd hxy (hp.2.2.2 x hxa y hy)
  · exact hok i g hg a ((List.take_sublist _ _).subset hak) e (List.mem_of_getElem? hk) x hxa y hy hxy

/-- **A flush of thread `i`'s own keeps every byte of its view**: `keep_other`'s `hself`, for any set. -/
theorem self_keeps {r : Run (arch lib Call Spawn)} (h0 : BufsOk (r.s 0)) {i m : Nat} {K : BitVec 64 → Prop}
    (h : Flush (arch lib Call Spawn) i (r.s m) (r.s (m + 1))) :
    Lift.Keeps K ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i) :=
  fun q _ ↦ flush_self (bufsOk_run r h0 m) h q

end

end ProverAsm.Threads.Pool
