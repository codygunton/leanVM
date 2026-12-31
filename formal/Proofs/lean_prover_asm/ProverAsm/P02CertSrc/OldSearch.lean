module

public import ProverAsm.P02CertSrc.OldLoops
public import ProverAsm.P02CertSrc.OldSplit
import ProverAsm.Heavy

/-!
# The old search finds the certificate's layout

`search_of_facts`: from facts on the functions, on the words of the tables and on what the code names (`SearchFacts`), the old checker's `discoverX64ElfLayout` returns the layout with each object at the address `adr` of its label. The import slots are in some order.

No step is an evaluation: the functions are found by their symbols at the start, the search over each gives what `scan_fn` says, and the maps keep only right addresses (`Good`).

**Not done, so `h_search` of `Frozen.p02_of_facts` stays a hypothesis:**

- `SearchFacts` for the linked file. `scan` is `scan_fn`, for functions with `fnForm`; no generated module has that test yet. The others need: the symbols' sizes and names, the import slots and tables that the code names, and the words of the tables from `LinkedFileFacts.covered`, `images`, `targets` and `statics`.
- `verifyX64Elf` of the old checker accepts this layout: only the header, the image base and the import slots are shown from the certificate (`OldParts.lean`, `OldGot.lean`).
-/

namespace ProverAsm.P02CertSrc

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64 ProverAsm.Runtime.X64
open NativeRustcX64.BinaryBridge hiding X64ElfSpec X64ElfLayout
open OldElf (X64ElfSpec X64ElfLayout RelroItem)

@[expose] public section

/-- The pair has the address of its label. -/
def Right (adr : Label → Option Nat) (l : Label) (v : Nat) : Prop := ∃ x, adr l = some x ∧ (4096 ≤ x → x < 2 ^ 62 → v = x)

/-- The label has an address in the range where the search is right. -/
def InRange' (adr : Label → Option Nat) (l : Label) : Prop := ∃ x, adr l = some x ∧ 4096 ≤ x ∧ x < 2 ^ 62

/-- The item `i` of the table `items` is at the offset `o`. -/
def ItemAt (items : List RelroItem) (o : Nat) (i : RelroItem) : Prop := ∃ pre post, items = pre ++ i :: post ∧ o = (pre.map RelroItem.size).sum

/-- **What the search needs** of the file `f`, the functions `fs` with their places, and the addresses `adr`. -/
structure SearchFacts (spec : X64ElfSpec) (f : File) (fs : List FnAt) (adr : Label → Option Nat) : Prop where
  code : spec.codeFns = fs.map (·.1)
  names : (fs.map (·.1.1)).Nodup
  syms : ∀ g ∈ fs, ∃ s, (f.findSym ("__leanvm_proved_" ++ g.1.1) <|> f.findSym g.1.1) = some s ∧ s.value = g.2.1
  scan : ∀ g ∈ fs, ∃ cs gs rs, OldElf.scanX64Func f g.2.1 g.1.2 = .ok (g.2.2, cs, gs, rs) ∧ Found adr (symsRead g.1.2) (tabsRead g.1.2) gs rs
  gotIn : ∀ g ∈ fs, ∀ s ∈ symsRead g.1.2, s ∈ spec.extGotSyms
  gotAll : ∀ s ∈ spec.extGotSyms, ∃ g ∈ fs, s ∈ symsRead g.1.2
  gotOnce : spec.extGotSyms.Nodup
  gotAt : ∀ s ∈ spec.extGotSyms, InRange' adr (gotLabel s)
  dataAt : ∀ t ∈ spec.dataSecs, InRange' adr t.1
  relroAt : ∀ t ∈ spec.relroSecs, InRange' adr t.1
  rodataAt : ∀ t ∈ spec.rodataSecs, InRange' adr t.1
  dataIn : ∀ t ∈ spec.dataSecs, ∃ g ∈ fs, t.1 ∈ tabsRead g.1.2
  relroIn : ∀ t ∈ spec.relroSecs, (∃ g ∈ fs, t.1 ∈ tabsRead g.1.2) ∨ (∃ u ∈ spec.dataSecs, .sym t.1 ∈ u.2) ∨
    ∃ u ∈ spec.relroSecs, (∃ g ∈ fs, u.1 ∈ tabsRead g.1.2) ∧ .sym t.1 ∈ u.2
  rodataIn : ∀ t ∈ spec.rodataSecs, (∃ g ∈ fs, t.1 ∈ tabsRead g.1.2) ∨ ∃ u ∈ spec.relroSecs, .sym t.1 ∈ u.2 ∨ .rel32 t.1 ∈ u.2
  /-- The word of a static, if it names a relocated table. -/
  dataWord : ∀ t ∈ spec.dataSecs, ∀ o l, ItemAt t.2 o (.sym l) → (∃ u ∈ spec.relroSecs, u.1 = l) → ∀ a, adr t.1 = some a → ∃ x, adr l = some x ∧ OldElf.x64StaticWord f (a + o) = .ok x
  /-- The word of a relocated table. -/
  relroWord : ∀ t ∈ spec.relroSecs, ∀ o l, ItemAt t.2 o (.sym l) → (∃ u ∈ spec.relroSecs, u.1 = l) ∨ (∃ u ∈ spec.rodataSecs, u.1 = l) → ∀ a, adr t.1 = some a → ∃ x, adr l = some x ∧ f.resolveGotSlot (a + o) = .ok x
  /-- The relative word of a jump table. -/
  relroRel : ∀ t ∈ spec.relroSecs, ∀ o l, ItemAt t.2 o (.rel32 l) → ∀ a, adr t.1 = some a → ∃ s, f.vaddrToSlice (a + o) 4 = some s ∧
    Right adr l ((a : Int) + (BitVec.ofNat 32 ((s.data.toList.zip (List.range 4)).foldl (fun acc (b, i) ↦ acc + b.toNat * 256 ^ i) 0)).toInt).toNat

/-- **The maps of the search are right**: each function is known, each size list is one of the certificate's, and each slot and table is at its address. Of a function whose sizes are there, all that the code names is there. -/
structure Good (spec : X64ElfSpec) (fs : List FnAt) (adr : Label → Option Nat) (fM : List (String × Nat)) (sM : List (String × List Nat)) (gM rM : List (Label × Nat)) : Prop where
  fn : ∀ g ∈ fs, ∃ p, (fM.find? fun p ↦ p.1 == g.1.1) = some p ∧ p.2 = g.2.1
  size : ∀ p ∈ sM, ∃ g ∈ fs, p = (g.1.1, g.2.2)
  read : ∀ g ∈ fs, Has sM g.1.1 → (∀ s ∈ symsRead g.1.2, Has gM s) ∧ ∀ l ∈ tabsRead g.1.2, Has rM l
  got : ∀ p ∈ gM, p.1 ∈ spec.extGotSyms ∧ Right adr (gotLabel p.1) p.2
  once : (gM.map (·.1)).Nodup
  tab : ∀ p ∈ rM, Right adr p.1 p.2

end

public section

variable {spec : X64ElfSpec} {f : File} {fs : List FnAt} {adr : Label → Option Nat} {bs : ByteArray}

/-- The four maps, as the loops carry them. -/
abbrev Maps := List (String × Nat) × List (String × List Nat) × List (Label × Nat) × List (Label × Nat)

/-- One function of the pass. -/
def passFn (f : File) (x : String × _root_.Program) (s : Maps) : Except String (ForInStep Maps) :=
  match x with
  | (name, prog) =>
    match s.1.find? (fun p ↦ p.1 == name) with
    | some (_, va) =>
      if (s.2.1.find? (fun p ↦ p.1 == name)).isNone = true then do
        let r ← OldElf.scanX64Func f va prog
        match r with
        | (szs, calls, gots, rodatas) => do
          let fM ← forIn calls s.1 fun x (s : List (String × Nat)) ↦ match x with
            | (k, v) => if (s.find? fun p ↦ p.1 == k).isNone = true then (Pure.pure (ForInStep.yield ((k, v) :: s)) : Except String _) else Pure.pure (ForInStep.yield s)
          let gM ← forIn gots s.2.2.1 fun x (s : List (String × Nat)) ↦ match x with
            | (k, v) => if (s.find? fun p ↦ p.1 == k).isNone = true then (Pure.pure (ForInStep.yield ((k, v) :: s)) : Except String _) else Pure.pure (ForInStep.yield s)
          let rM ← forIn rodatas s.2.2.2 fun x (s : List (String × Nat)) ↦ match x with
            | (k, v) => if (s.find? fun p ↦ p.1 == k).isNone = true then (Pure.pure (ForInStep.yield ((k, v) :: s)) : Except String _) else Pure.pure (ForInStep.yield s)
          pure (ForInStep.yield (fM, (name, szs) :: s.2.1, gM, rM))
      else pure (ForInStep.yield s)
    | _ => pure (ForInStep.yield s)

/-- `scanKnown` of the old search. -/
def scanPass (spec : X64ElfSpec) (f : File) (s : Maps) : Except String Maps :=
  (forIn (List.range (spec.codeFns.length + 1)) s fun _ s ↦ do
    let s ← forIn spec.codeFns s (passFn f)
    pure (ForInStep.yield s)) >>= fun s ↦ pure s

theorem Good.pass (F : SearchFacts spec f fs adr) {g : FnAt} (hg : g ∈ fs) {s : Maps} (h : Good spec fs adr s.1 s.2.1 s.2.2.1 s.2.2.2) :
    Ok (passFn f g.1 s) fun r ↦ ∃ s', r = .yield s' ∧ Good spec fs adr s'.1 s'.2.1 s'.2.2.1 s'.2.2.2 ∧ Has s'.2.1 g.1.1 ∧ ∀ k, Has s.2.1 k → Has s'.2.1 k := by
  obtain ⟨⟨name, prog⟩, va, szs⟩ := g
  obtain ⟨⟨n', va'⟩, e1, rfl⟩ := h.fn _ hg
  unfold passFn
  dsimp only at e1 ⊢
  rw [e1]
  dsimp only
  split
  · next hn =>
    obtain ⟨cs, gs, rs, e2, hF⟩ := F.scan _ hg
    rw [e2]
    refine Ok.bind (Ok.of_eq (P := (· = _)) rfl rfl) fun _ e ↦ ?_
    subst e
    dsimp only
    refine Ok.bind (add_loop cs s.1) fun fM ⟨f1, _, _, _⟩ ↦ ?_
    refine Ok.bind (add_loop gs s.2.2.1) fun gM ⟨g1, g2, g3, g4⟩ ↦ ?_
    refine Ok.bind (add_loop rs s.2.2.2) fun rM ⟨r1, r2, r3, _⟩ ↦ ?_
    refine Ok.pure ⟨_, rfl, ⟨fun g hg ↦ ?_, fun p hp ↦ ?_, fun g' hg' hs ↦ ?_, fun p hp ↦ ?_, g4 h.once, fun p hp ↦ ?_⟩, Has.head, fun k hk ↦ hk.grow (.cons hn)⟩
    · obtain ⟨p, e, e'⟩ := h.fn g hg
      exact ⟨p, f1 _ _ e, e'⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_, hg, rfl⟩
      · exact h.size p hp
    · by_cases e : g'.1.1 = name
      · obtain rfl : g' = ((name, prog), va', szs) := List.inj_on_of_nodup_map F.names hg' hg e
        dsimp only at hF ⊢
        refine ⟨fun s hs ↦ ?_, fun l hl ↦ ?_⟩
        · rw [← hF.slots] at hs
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
          exact g3 p hp
        · rw [← hF.tabs] at hl
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
          exact r3 p hp
      · have hs : Has s.2.1 g'.1.1 := by
          unfold Has at hs ⊢
          dsimp only at hs
          rw [List.find?_cons, beq_eq_false_iff_ne.mpr (Ne.symm e)] at hs
          exact hs
        exact ⟨fun s hs' ↦ ((h.read g' hg' hs).1 s hs').grow g1, fun l hl ↦ ((h.read g' hg' hs).2 l hl).grow r1⟩
    · rcases g2 p hp with hp | hp
      · exact h.got p hp
      · refine ⟨F.gotIn _ hg _ (by rw [← hF.slots]; exact List.mem_map_of_mem hp), ?_⟩
        obtain ⟨l, x, e1, e2, e3⟩ := hF.slotAt p hp
        rw [← gotSymOf_sound e1]
        exact ⟨x, e2, e3⟩
    · rcases r2 p hp with hp | hp
      · exact h.tab p hp
      · exact hF.tabAt p hp
  · next hn => exact Ok.pure ⟨s, rfl, h, Bool.eq_false_iff.mpr hn, fun _ h ↦ h⟩

/-- **After the pass** the sizes of all functions are there. -/
theorem Good.scanPass (F : SearchFacts spec f fs adr) {s : Maps} (h : Good spec fs adr s.1 s.2.1 s.2.2.1 s.2.2.2) :
    Ok (scanPass spec f s) fun s' ↦ Good spec fs adr s'.1 s'.2.1 s'.2.2.1 s'.2.2.2 ∧ ∀ g ∈ fs, Has s'.2.1 g.1.1 := by
  unfold P02CertSrc.scanPass
  have h1 := ok_for (l := List.range (spec.codeFns.length + 1)) (s := s) (f := fun _ s ↦ do
      let s ← forIn spec.codeFns s (passFn f)
      pure (ForInStep.yield s)) (P := fun pre s' ↦ Good spec fs adr s'.1 s'.2.1 s'.2.2.1 s'.2.2.2 ∧ (pre ≠ [] → ∀ g ∈ fs, Has s'.2.1 g.1.1)) ⟨h, fun h ↦ absurd rfl h⟩
    fun pre i post s _ ⟨h, _⟩ ↦ by
      have h2 := ok_for (l := spec.codeFns) (s := s) (f := passFn f) (P := fun pre s' ↦ Good spec fs adr s'.1 s'.2.1 s'.2.2.1 s'.2.2.2 ∧ ∀ x ∈ pre, Has s'.2.1 x.1) ⟨h, fun _ h ↦ absurd h List.not_mem_nil⟩
        fun pre x post s e ⟨h, h'⟩ ↦ by
          have hx : x ∈ fs.map (·.1) := by rw [← F.code, e]; exact List.mem_append_right _ List.mem_cons_self
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
          refine (h.pass F hg).mono fun r ⟨s', e, a, b, c⟩ ↦ ⟨s', e, a, fun x hx ↦ ?_⟩
          rcases List.mem_append.mp hx with hx | hx
          · exact c _ (h' x hx)
          · obtain rfl := List.mem_singleton.mp hx
            exact b
      refine Ok.bind h2 fun s' ⟨a, b⟩ ↦ Ok.pure ⟨s', rfl, a, fun _ g hg ↦ b g.1 (by rw [F.code]; exact List.mem_map_of_mem hg)⟩
  exact Ok.bind h1 fun s' ⟨a, b⟩ ↦ Ok.pure ⟨a, b (by simp)⟩

/-! ## The tables -/

/-- The address of a label. -/
@[expose] def addrD (adr : Label → Option Nat) (l : Label) : Nat := (adr l).getD 0

/-- Each table that is there is at its address. -/
@[expose] def Tab (adr : Label → Option Nat) (rM : List (Label × Nat)) : Prop := ∀ p ∈ rM, Right adr p.1 p.2

theorem Right.value {l : Label} {v : Nat} (h : Right adr l v) (hr : InRange' adr l) : v = addrD adr l := by
  obtain ⟨x, e, h⟩ := h
  obtain ⟨y, e', h1, h2⟩ := hr
  obtain rfl := Option.some.inj (e.symm.trans e')
  unfold addrD
  rw [e, h h1 h2]
  rfl

theorem Tab.find {rM : List (Label × Nat)} {l : Label} (h : Tab adr rM) (hr : InRange' adr l) (hh : Has rM l) : ∃ n, (rM.find? fun p ↦ p.1 == l) = some (n, addrD adr l) := by
  obtain ⟨⟨n, v⟩, hp, e, rfl⟩ := hh.some
  exact ⟨n, e.trans (congrArg (fun v ↦ some (n, v)) ((h _ hp).value hr))⟩

theorem Tab.cons {rM : List (Label × Nat)} {l : Label} {v : Nat} (h : Tab adr rM) (hv : Right adr l v) : Tab adr ((l, v) :: rM) := fun p hp ↦ by
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hv
  · exact h p hp

theorem ok_mapM_map {α β γ : Type} {f : α → Except String β} {h : γ → α} {g : γ → β} : ∀ {l : List γ}, (∀ a ∈ l, f (h a) = .ok (g a)) → (l.map h).mapM f = .ok (l.map g)
  | [], _ => rfl
  | a :: l, hl => by
    rw [List.map_cons, List.mapM_cons, hl a List.mem_cons_self]
    show ((l.map h).mapM f >>= fun bs ↦ Pure.pure (g a :: bs)) = _
    rw [ok_mapM_map fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)]
    rfl

/-- **The loop over the items of a table**: `s.2` is the address of the item. `Q` is what an item leaves. -/
theorem items_loop {body : RelroItem → List (Label × Nat) × Nat → Except String (ForInStep (List (Label × Nat) × Nat))} {items : List RelroItem} {va : Nat} (Q : RelroItem → List (Label × Nat) → Prop)
    (hQ : ∀ i m m', Q i m → Grows m m' → Q i m')
    (hb : ∀ o i, ItemAt items o i → ∀ m, Tab adr m → Ok (body i (m, va + o)) fun r ↦ ∃ m', r = .yield (m', va + o + i.size) ∧ Tab adr m' ∧ Grows m m' ∧ Q i m')
    {m : List (Label × Nat)} (hm : Tab adr m) : Ok (forIn items (m, va) body) fun s ↦ Tab adr s.1 ∧ Grows m s.1 ∧ ∀ i ∈ items, Q i s.1 := by
  refine (ok_for (l := items) (s := (m, va)) (fun pre s ↦ (Tab adr s.1 ∧ Grows m s.1 ∧ ∀ i ∈ pre, Q i s.1) ∧ s.2 = va + (pre.map RelroItem.size).sum)
    ⟨⟨hm, .rfl, fun _ h ↦ absurd h List.not_mem_nil⟩, rfl⟩ ?_).mono fun s h ↦ h.1
  rintro pre i post ⟨m1, o⟩ e ⟨⟨h1, h2, h3⟩, rfl⟩
  refine (hb _ i ⟨pre, post, e, rfl⟩ m1 h1).mono fun r ⟨m', er, a, b, c⟩ ↦ ⟨_, er, ⟨a, h2.trans b, fun j hj ↦ ?_⟩, ?_⟩
  · rcases List.mem_append.mp hj with hj | hj
    · exact hQ _ _ _ (h3 j hj) b
    · obtain rfl := List.mem_singleton.mp hj
      exact c
  · rw [List.map_append, List.sum_append, Nat.add_assoc]
    rfl

/-- The loop over tables, at their addresses. -/
theorem tables_loop {body : (Label × List RelroItem) × Nat → List (Label × Nat) → Except String (ForInStep (List (Label × Nat)))} {tabs : List (Label × List RelroItem)}
    (Q : (Label × List RelroItem) → List (Label × Nat) → Prop) (hQ : ∀ i m m', Q i m → Grows m m' → Q i m')
    (hb : ∀ t ∈ tabs, ∀ m, Tab adr m → Ok (body (t, addrD adr t.1) m) fun r ↦ ∃ m', r = .yield m' ∧ Tab adr m' ∧ Grows m m' ∧ Q t m')
    {m : List (Label × Nat)} (hm : Tab adr m) : Ok (forIn (tabs.zip (tabs.map fun t ↦ addrD adr t.1)) m body) fun s ↦ Tab adr s ∧ Grows m s ∧ ∀ t ∈ tabs, Q t s := by
  have hz : tabs.zip (tabs.map fun t ↦ addrD adr t.1) = tabs.map fun t ↦ (t, addrD adr t.1) := by
    induction tabs with
    | nil => rfl
    | cons t l ih => rw [List.map_cons, List.zip_cons_cons, ih fun t ht ↦ hb t (List.mem_cons_of_mem _ ht)]; rfl
  rw [hz]
  refine (ok_for (s := m) (fun pre s ↦ Tab adr s ∧ Grows m s ∧ ∀ t ∈ pre, Q t.1 s) ⟨hm, .rfl, fun _ h ↦ absurd h List.not_mem_nil⟩ ?_).mono
    fun s ⟨a, b, c⟩ ↦ ⟨a, b, fun t ht ↦ c (t, addrD adr t.1) (List.mem_map.mpr ⟨t, ht, rfl⟩)⟩
  rintro pre x post m1 e ⟨h1, h2, h3⟩
  have hx : x ∈ tabs.map fun t ↦ (t, addrD adr t.1) := by rw [e]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  refine (hb t ht m1 h1).mono fun r ⟨m', er, a, b, c⟩ ↦ ⟨m', er, a, h2.trans b, fun j hj ↦ ?_⟩
  rcases List.mem_append.mp hj with hj | hj
  · exact hQ _ _ _ (h3 j hj) b
  · obtain rfl := List.mem_singleton.mp hj
    exact c

theorem at_addr {t : Label} (h : InRange' adr t) : adr t = some (addrD adr t) := by
  obtain ⟨x, e, -⟩ := h
  unfold addrD
  rw [e]
  rfl

theorem secs_any {γ : Type} {secs : List (Label × γ)} {l : Label} : (secs.any fun x ↦ x.1 == l) = true ↔ ∃ u ∈ secs, u.1 = l := by
  rw [List.any_eq_true]
  exact ⟨fun ⟨u, h, e⟩ ↦ ⟨u, h, beq_iff_eq.mp e⟩, fun ⟨u, h, e⟩ ↦ ⟨u, h, beq_iff_eq.mpr e⟩⟩

/-- **The old search returns the layout with each object at its address.** `dtp` is what `x64DtpoffWindows` returns. -/
theorem search_of_facts (F : SearchFacts spec f fs adr) (hf : NativeRustc.Binary.Elf64.parse bs = .ok f) {dtp : List (String × Nat)} (ht : spec.tlsSyms.isEmpty = false)
    (hd : OldElf.x64DtpoffWindows bs spec.tlsSyms = .ok dtp) :
    ∃ order : List Label, order.Perm spec.extGotSyms ∧ OldElf.discoverX64ElfLayout spec bs = .ok
      { codeAddrs := fs.map (·.2.1), instrSizes := fs.map (·.2.2), rodataAddrs := spec.rodataSecs.map fun t ↦ addrD adr t.1, gotAddrs := order.map fun s ↦ (s, addrD adr (gotLabel s)),
        relroAddrs := spec.relroSecs.map fun t ↦ addrD adr t.1, dataAddrs := spec.dataSecs.map fun t ↦ addrD adr t.1, dtpoffAddrs := dtp } := by
  suffices H : Ok (OldElf.discoverX64ElfLayout spec bs) fun l ↦ ∃ order : List Label, order.Perm spec.extGotSyms ∧ l =
      { codeAddrs := fs.map (·.2.1), instrSizes := fs.map (·.2.2), rodataAddrs := spec.rodataSecs.map fun t ↦ addrD adr t.1, gotAddrs := order.map fun s ↦ (s, addrD adr (gotLabel s)),
        relroAddrs := spec.relroSecs.map fun t ↦ addrD adr t.1, dataAddrs := spec.dataSecs.map fun t ↦ addrD adr t.1, dtpoffAddrs := dtp } by
    obtain ⟨l, e, order, h, rfl⟩ := H
    exact ⟨order, h, e⟩
  unfold OldElf.discoverX64ElfLayout
  refine Ok.bind (Ok.of_eq (P := (· = f)) hf rfl) fun _ e ↦ ?_
  subst e
  -- the functions, by their symbols
  refine Ok.bind (P := fun fM : List (String × Nat) ↦ ∀ g ∈ fs, ∃ p, (fM.find? fun p ↦ p.1 == g.1.1) = some p ∧ p.2 = g.2.1) ?_ fun fM h0 ↦ ?_
  · refine (ok_for (l := spec.codeFns) (s := ([] : List (String × Nat))) (fun pre fM ↦ (∀ p ∈ fM, ∃ g ∈ fs, p = (g.1.1, g.2.1)) ∧ ∀ x ∈ pre, Has fM x.1) ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil⟩ ?_).mono
      fun fM ⟨h1, h2⟩ g hg ↦ ?_
    · rintro pre x post fM e ⟨h1, h2⟩
      have hx : x ∈ fs.map (·.1) := by rw [← F.code, e]; exact List.mem_append_right _ List.mem_cons_self
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      dsimp only
      split
      · next hn =>
        obtain ⟨s, e1, e2⟩ := F.syms g hg
        rw [e1]
        refine Ok.pure ⟨_, rfl, fun p hp ↦ ?_, fun x hx ↦ ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨g, hg, by rw [e2]⟩
          · exact h1 p hp
        · rcases List.mem_append.mp hx with hx | hx
          · exact (h2 x hx).grow (.cons hn)
          · obtain rfl := List.mem_singleton.mp hx
            exact Has.head
      · next hn =>
        refine Ok.pure ⟨_, rfl, h1, fun x hx ↦ ?_⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact h2 x hx
        · obtain rfl := List.mem_singleton.mp hx
          exact Bool.eq_false_iff.mpr hn
    · obtain ⟨p, hp, e, e'⟩ := (h2 g.1 (by rw [F.code]; exact List.mem_map_of_mem hg)).some
      obtain ⟨g', hg', rfl⟩ := h1 p hp
      exact ⟨_, e, by rw [List.inj_on_of_nodup_map F.names hg' hg e']⟩
  -- the pass
  have hG : Good spec fs adr fM [] [] [] := ⟨h0, fun _ h ↦ absurd h List.not_mem_nil, fun g _ h ↦ absurd h Bool.noConfusion, fun _ h ↦ absurd h List.not_mem_nil, List.nodup_nil, fun _ h ↦ absurd h List.not_mem_nil⟩
  refine Ok.bind (Good.scanPass F (s := (fM, [], [], [])) hG) fun ⟨fM, sM, gM, rM⟩ ⟨hG, hS⟩ ↦ ?_
  dsimp only at hG hS ⊢
  -- no function is left to search for
  refine Ok.bind (P := (· = (fM, sM, gM, rM))) ?_ fun _ e ↦ ?_
  · refine ok_for (l := spec.codeFns) (s := (fM, sM, gM, rM)) (fun _ s ↦ s = (fM, sM, gM, rM)) rfl ?_
    rintro pre x post s e rfl
    have hx : x ∈ fs.map (·.1) := by rw [← F.code, e]; exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    obtain ⟨p, e1, -⟩ := hG.fn g hg
    dsimp only
    rw [e1]
    exact Ok.pure ⟨_, rfl, rfl⟩
  subst e
  dsimp only
  have seen : ∀ {l}, (∃ g ∈ fs, l ∈ tabsRead g.1.2) → Has rM l := fun ⟨g, hg, hl⟩ ↦ (hG.read g hg (hS g hg)).2 _ hl
  -- the addresses and the sizes of the functions
  refine Ok.bind (Ok.of_eq (P := (· = fs.map (·.2.1))) (by
    rw [F.code]
    refine ok_mapM_map fun g hg ↦ ?_
    obtain ⟨⟨n, v⟩, e1, e2⟩ := hG.fn g hg
    dsimp only at e2 ⊢
    rw [e1, ← e2]
    rfl) rfl) fun _ e ↦ ?_
  subst e
  refine Ok.bind (Ok.of_eq (P := (· = fs.map (·.2.2))) (by
    rw [F.code]
    refine ok_mapM_map fun g hg ↦ ?_
    obtain ⟨p, hp, e1, e2⟩ := (hS g hg).some
    obtain ⟨g', hg', rfl⟩ := hG.size p hp
    obtain rfl := List.inj_on_of_nodup_map F.names hg' hg e2
    rw [e1]
    rfl) rfl) fun _ e ↦ ?_
  subst e
  -- the statics
  refine Ok.bind (Ok.of_eq (P := (· = spec.dataSecs.map fun t ↦ addrD adr t.1)) (ok_mapM fun t ht ↦ by
    obtain ⟨n, e⟩ := Tab.find hG.tab (F.dataAt t ht) (seen (F.dataIn t ht))
    rw [e]
    rfl) rfl) fun _ e ↦ ?_
  subst e
  -- the relocated tables that a static names
  refine Ok.bind (tables_loop (adr := adr) (tabs := spec.dataSecs) (fun t m ↦ ∀ i ∈ t.2, ∀ l, i = .sym l → (∃ u ∈ spec.relroSecs, u.1 = l) → Has m l) (fun t m m' h hg i hi l e hl ↦ (h i hi l e hl).grow hg) (fun t ht m hm ↦ ?_) hG.tab) fun rM1 ⟨hT1, hG1, hQ1⟩ ↦ ?_
  · dsimp only
    refine Ok.bind (items_loop (adr := adr) (fun i m ↦ ∀ l, i = .sym l → (∃ u ∈ spec.relroSecs, u.1 = l) → Has m l) (fun i m m' h hg l e hl ↦ (h l e hl).grow hg) ?_ hm)
      fun s ⟨a, b, c⟩ ↦ Ok.pure ⟨_, rfl, a, b, c⟩
    intro o i hi m hm
    dsimp only
    split
    · next l =>
      split
      · next hc =>
        obtain ⟨hn, hu⟩ := Bool.and_eq_true_iff.mp hc
        obtain ⟨x, e1, e2⟩ := F.dataWord t ht o l hi (secs_any.mp hu) _ (at_addr (F.dataAt t ht))
        rw [e2]
        exact Ok.pure ⟨_, rfl, hm.cons ⟨x, e1, fun _ _ ↦ rfl⟩, .cons hn, fun l' e _ ↦ by cases e; exact Has.head⟩
      · next hc =>
        refine Ok.pure ⟨_, rfl, hm, .rfl, fun l' e hu ↦ ?_⟩
        cases e
        rw [secs_any.mpr hu, Bool.and_true] at hc
        exact Bool.eq_false_iff.mpr hc
    · next hno => exact Ok.pure ⟨_, rfl, hm, .rfl, fun l e ↦ (hno l e).elim⟩
  -- the relocated tables that another one names
  refine Ok.bind (P := fun rM2 : List (Label × Nat) ↦ Tab adr rM2 ∧ Grows rM1 rM2 ∧ ∀ u ∈ spec.relroSecs, Has rM1 u.1 → ∀ l, .sym l ∈ u.2 → (∃ u ∈ spec.relroSecs, u.1 = l) → Has rM2 l) ?_ fun rM2 ⟨hT2, hG2, hQ2⟩ ↦ ?_
  · cases hE : spec.relroSecs with
    | nil => exact ⟨rM1, rfl, hT1, .rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
    | cons u0 us =>
      rw [← hE]
      refine ok_for_done (P := fun m ↦ Tab adr m ∧ Grows rM1 m) (Q := fun m ↦ Tab adr m ∧ Grows rM1 m ∧ ∀ u ∈ spec.relroSecs, Has rM1 u.1 → ∀ l, .sym l ∈ u.2 → (∃ u ∈ spec.relroSecs, u.1 = l) → Has m l)
        (fun s h ↦ ⟨h.1, h.2.1⟩) (fun _ m ⟨hm, hg⟩ ↦ ?_) (by rw [hE]; exact List.cons_ne_nil _ _) ⟨hT1, .rfl⟩
      refine Ok.bind (ok_for (l := spec.relroSecs) (s := m) (fun pre m' ↦ Tab adr m' ∧ Grows m m' ∧ ∀ u ∈ pre, Has m u.1 → ∀ l, .sym l ∈ u.2 → (∃ u ∈ spec.relroSecs, u.1 = l) → Has m' l)
        ⟨hm, .rfl, fun _ h ↦ absurd h List.not_mem_nil⟩ ?_) fun m' ⟨a, b, c⟩ ↦ ?_
      · rintro pre ⟨lbl, items⟩ post m1 e ⟨h1, h2, h3⟩
        have hu : (lbl, items) ∈ spec.relroSecs := by rw [e]; exact List.mem_append_right _ List.mem_cons_self
        dsimp only
        split
        · next n va e1 =>
          obtain ⟨n', e2⟩ := Tab.find h1 (F.relroAt _ hu) (show Has m1 lbl by unfold Has; rw [e1]; rfl)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e1.symm.trans e2))
          refine Ok.bind (items_loop (adr := adr) (fun i m ↦ ∀ l, i = .sym l → (∃ u ∈ spec.relroSecs, u.1 = l) → Has m l) (fun i m m' h hg l e hl ↦ (h l e hl).grow hg) ?_ h1)
            fun s ⟨a, b, c⟩ ↦ Ok.pure ⟨_, rfl, a, h2.trans b, fun u hu hm l hl hs ↦ ?_⟩
          · intro o i hi m hm
            dsimp only
            split
            · next l =>
              split
              · next hc =>
                obtain ⟨hn, hu'⟩ := Bool.and_eq_true_iff.mp hc
                obtain ⟨x, e1, e2⟩ := F.relroWord _ hu o l hi (.inl (secs_any.mp hu')) _ (at_addr (F.relroAt _ hu))
                rw [e2]
                exact Ok.pure ⟨_, rfl, hm.cons ⟨x, e1, fun _ _ ↦ rfl⟩, .cons hn, fun l' e _ ↦ by cases e; exact Has.head⟩
              · next hc =>
                refine Ok.pure ⟨_, rfl, hm, .rfl, fun l' e hu ↦ ?_⟩
                cases e
                rw [secs_any.mpr hu, Bool.and_true] at hc
                exact Bool.eq_false_iff.mpr hc
            · next hno => exact Ok.pure ⟨_, rfl, hm, .rfl, fun l e ↦ (hno l e).elim⟩
          · rcases List.mem_append.mp hu with hu | hu
            · exact (h3 u hu hm l hl hs).grow b
            · obtain rfl := List.mem_singleton.mp hu
              exact c _ hl l rfl hs
        · next hno =>
          refine Ok.pure ⟨_, rfl, h1, h2, fun u hu' hm l hl hs ↦ ?_⟩
          rcases List.mem_append.mp hu' with hu' | hu'
          · exact h3 u hu' hm l hl hs
          · obtain rfl := List.mem_singleton.mp hu'
            obtain ⟨⟨n, v⟩, -, e, -⟩ := (hm.grow h2).some
            exact absurd e (hno n v)
      · have hq : Tab adr m' ∧ Grows rM1 m' ∧ ∀ u ∈ spec.relroSecs, Has rM1 u.1 → ∀ l, .sym l ∈ u.2 → (∃ u ∈ spec.relroSecs, u.1 = l) → Has m' l :=
          ⟨a, hg.trans b, fun u hu h ↦ c u hu (h.grow hg)⟩
        split
        · exact Ok.pure (.inr ⟨_, rfl, hq⟩)
        · exact Ok.pure (.inl ⟨_, rfl, hq⟩)
  have relro : ∀ t ∈ spec.relroSecs, Has rM2 t.1 := fun t ht ↦ by
    rcases F.relroIn t ht with h | ⟨u, hu, h⟩ | ⟨u, hu, h, h'⟩
    · exact ((seen h).grow hG1).grow hG2
    · exact (hQ1 u hu _ h _ rfl ⟨t, ht, rfl⟩).grow hG2
    · exact hQ2 u hu ((seen h).grow hG1) _ h' ⟨t, ht, rfl⟩
  refine Ok.bind (Ok.of_eq (P := (· = spec.relroSecs.map fun t ↦ addrD adr t.1)) (ok_mapM fun t ht ↦ by
    obtain ⟨n, e⟩ := Tab.find hT2 (F.relroAt t ht) (relro t ht)
    rw [e]
    rfl) rfl) fun _ e ↦ ?_
  subst e
  -- the labels that a relocated table names
  refine Ok.bind (tables_loop (adr := adr) (tabs := spec.relroSecs) (fun t m ↦ ∀ i ∈ t.2, ∀ l, (i = .sym l ∨ i = .rel32 l) → (∃ u ∈ spec.rodataSecs, u.1 = l) → Has m l) (fun t m m' h hg i hi l e hl ↦ (h i hi l e hl).grow hg) (fun t ht m hm ↦ ?_) hT2) fun rM3 ⟨hT3, hG3, hQ3⟩ ↦ ?_
  · dsimp only
    refine Ok.bind (items_loop (adr := adr) (fun i m ↦ ∀ l, (i = .sym l ∨ i = .rel32 l) → (∃ u ∈ spec.rodataSecs, u.1 = l) → Has m l) (fun i m m' h hg l e hl ↦ (h l e hl).grow hg) ?_ hm)
      fun s ⟨a, b, c⟩ ↦ Ok.pure ⟨_, rfl, a, b, c⟩
    intro o i hi m hm
    dsimp only
    cases i with
    | bytes b => exact Ok.pure ⟨_, rfl, hm, .rfl, fun l e ↦ by rcases e with e | e <;> cases e⟩
    | sym l =>
      dsimp only
      split
      · next hc =>
        obtain ⟨hn, hu⟩ := Bool.and_eq_true_iff.mp hc
        obtain ⟨x, e1, e2⟩ := F.relroWord t ht o l hi (.inr (secs_any.mp hu)) _ (at_addr (F.relroAt t ht))
        rw [e2]
        refine Ok.pure ⟨_, rfl, hm.cons ⟨x, e1, fun _ _ ↦ rfl⟩, .cons hn, fun l' e _ ↦ ?_⟩
        rcases e with e | e <;> cases e
        exact Has.head
      · next hc =>
        refine Ok.pure ⟨_, rfl, hm, .rfl, fun l' e hu ↦ ?_⟩
        rcases e with e | e <;> cases e
        rw [secs_any.mpr hu, Bool.and_true] at hc
        exact Bool.eq_false_iff.mpr hc
    | rel32 l =>
      dsimp only
      split
      · next hn =>
        obtain ⟨s, e1, e2⟩ := F.relroRel t ht o l hi _ (at_addr (F.relroAt t ht))
        rw [e1]
        refine Ok.pure ⟨_, rfl, hm.cons e2, .cons hn, fun l' e _ ↦ ?_⟩
        rcases e with e | e <;> cases e
        exact Has.head
      · next hn =>
        refine Ok.pure ⟨_, rfl, hm, .rfl, fun l' e _ ↦ ?_⟩
        rcases e with e | e <;> cases e
        exact Bool.eq_false_iff.mpr hn
  -- the read-only tables
  have rodata : ∀ t ∈ spec.rodataSecs, Has rM3 t.1 := fun t ht ↦ by
    rcases F.rodataIn t ht with h | ⟨u, hu, h⟩
    · exact (((seen h).grow hG1).grow hG2).grow hG3
    · rcases h with h | h
      · exact hQ3 u hu _ h _ (.inl rfl) ⟨t, ht, rfl⟩
      · exact hQ3 u hu _ h _ (.inr rfl) ⟨t, ht, rfl⟩
  refine Ok.bind (Ok.of_eq (P := (· = spec.rodataSecs.map fun t ↦ addrD adr t.1)) (ok_mapM fun t ht ↦ by
    obtain ⟨n, e⟩ := Tab.find hT3 (F.rodataAt t ht) (rodata t ht)
    rw [e]
    rfl) rfl) fun _ e ↦ ?_
  subst e
  -- the import slots, and the thread-locals
  rw [ht]
  refine Ok.bind (Ok.of_eq (P := (· = dtp)) hd rfl) fun _ e ↦ ?_
  subst e
  refine Ok.pure ⟨(gM.map (·.1)).reverse, ?_, ?_⟩
  · refine (List.reverse_perm _).trans ((List.perm_ext_iff_of_nodup hG.once F.gotOnce).mpr fun s ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      exact (hG.got p hp).1
    · obtain ⟨g, hg, hs⟩ := F.gotAll s h
      obtain ⟨p, hp, -, rfl⟩ := ((hG.read g hg (hS g hg)).1 s hs).some
      exact List.mem_map_of_mem hp
  · congr 1
    rw [← List.map_reverse, List.map_map]
    refine (List.map_id _).symm.trans (List.map_congr_left fun p hp ↦ ?_)
    obtain ⟨h1, h2⟩ := hG.got p (List.mem_reverse.mp hp)
    exact Prod.ext rfl (h2.value (F.gotAt _ h1))

end

#guard_axioms search_of_facts

end ProverAsm.P02CertSrc
